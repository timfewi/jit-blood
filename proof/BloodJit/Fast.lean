import BloodJit.Main

/-!
# Definitions for the checker

`assemble`, `Prog.wf` and `runFn` search lists for every call, which takes quadratic time.
The checker runs the versions below. They look functions and context bytes up in arrays
and agree with the originals.
-/

namespace BloodJit

/-- Start of every function, followed by the end of the image. -/
def starts : Prog → Nat → List Nat
  | [], pos => [pos]
  | fn :: fns, pos => pos :: starts fns (pos + fn.len)

def startsOnto (table : Array Nat) : Prog → Nat → Array Nat
  | [], pos => table.push pos
  | fn :: fns, pos => startsOnto (table.push pos) fns (pos + fn.len)

theorem startsOnto_eq : ∀ (fns : Prog) (pos : Nat) (table : Array Nat),
    startsOnto table fns pos = table ++ (starts fns pos).toArray
  | [], pos, table => by simp [startsOnto, starts]
  | fn :: fns, pos, table => by simp [startsOnto, starts, startsOnto_eq fns]

theorem starts_get {p : Prog} : ∀ (rest done : Prog), p = done ++ rest → ∀ (i pos : Nat),
    (starts rest (fnPos p done.length))[i]? = some pos → pos = fnPos p (done.length + i) := by
  intro rest
  induction rest with
  | nil =>
    intro done _ i pos h
    cases i with
    | zero => simpa [starts] using h.symm
    | succ i => simp [starts] at h
  | cons g rest ih =>
    intro done hp i pos h
    cases i with
    | zero => simpa [starts] using h.symm
    | succ i =>
      have hnext : fnPos p (done.length + 1) = fnPos p done.length + g.len := by
        have : p[done.length]? = some g := by rw [hp]; simp
        simp [fnPos, this]
      simp only [starts, List.getElem?_cons_succ, ← hnext] at h
      have := ih (done ++ [g]) (by simp [hp]) i pos (by simpa using h)
      rw [this]; congr 1; simp; omega

def position (p : Prog) (table : Array Nat) (f : Nat) : Nat :=
  match table[f]? with
  | some pos => pos
  | none => fnPos p f

def assembleFast (p : Prog) (main : Nat) : Option (List Byte) :=
  let table := startsOnto #[] p fnBase
  assembleAt (position p table) p main

theorem position_eq (p : Prog) : position p (starts p fnBase).toArray = fnPos p := by
  funext f
  unfold position
  split
  · next pos h => simpa using starts_get p [] rfl f pos (by simpa [fnPos] using h)
  · rfl

theorem assembleFast_eq (p : Prog) (main : Nat) : assembleFast p main = assemble p main := by
  simp only [assembleFast, assemble, startsOnto_eq, Array.empty_append, position_eq]

/-- Length of the image, known without generating it. -/
def imageLength (p : Prog) : Nat :=
  (startsOnto #[] p fnBase).back?.getD 0 + 15 * (p.map (siteCount ·.body)).sum

def wfFast (p : Prog) : Bool :=
  let table := p.toArray
  p.all fun fn => fn.arity ≤ fn.locals && fn.body.wf (table[·]?) fn.locals

theorem wfFast_eq (p : Prog) : wfFast p = p.wf := by
  simp only [wfFast, Prog.wf, List.getElem?_toArray]

/-! ## The interpreter -/

section
variable (find : Nat → Option Fn) (size : Word) (byte : Nat → Option Byte)

mutual

/-- `eval` with a second index for nested evaluations, which use the native stack. Loop
iterations and other tail calls do not consume it. -/
def evalIn : Nat → Nat → Word → Tm → St → Option (Res × St)
  | 0, _, _, _, _ => none
  | _ + 1, 0, _, _, _ => none
  | n + 1, room + 1, d, tm, s =>
    match tm with
    | .lit w => some (.val w, s)
    | .var i => s.locals[i]?.map fun w => (.val w, s)
    | .ctxLen => some (.val size, s)
    | .ctxAt e =>
      match evalIn n room d e s with
      | some (.val w, s) =>
        match byte w.toNat with
        | some b => some (.val (b.setWidth 64), s)
        | none => some (.halt (.trap .bounds), s)
      | r => r
    | .bin op x y =>
      match evalIn n room d x s with
      | some (.val a, s) =>
        match evalIn n room d y s with
        | some (.val b, s) =>
          match op.eval a b with
          | .ok w => some (.val w, s)
          | .error t => some (.halt (.trap t), s)
        | r => r
      | r => r
    | .set i e =>
      match evalIn n room d e s with
      | some (.val w, s) =>
        if i < s.locals.length then some (.val w, { s with locals := s.locals.set i w }) else none
      | r => r
    | .seq x y =>
      match evalIn n room d x s with
      | some (.val _, s) => evalIn n (room + 1) d y s
      | r => r
    | .ite c x y =>
      match evalCndIn n room d c s with
      | some (.holds true, s) => evalIn n (room + 1) d x s
      | some (.holds false, s) => evalIn n (room + 1) d y s
      | some (.stop r, s) => some (r, s)
      | none => none
    | .loop c b =>
      if s.fuel = 0#64 then some (.halt (.trap .fuel), s)
      else
        match evalCndIn n room d c { s with fuel := s.fuel - 1#64 } with
        | some (.holds true, s) =>
          match evalIn n room d b s with
          | some (.val _, s) => evalIn n (room + 1) d (.loop c b) s
          | some (.cont, s) => evalIn n (room + 1) d (.loop c b) s
          | some (.brk, s) => some (.val 0#64, s)
          | r => r
        | some (.holds false, s) => some (.val 0#64, s)
        | some (.stop .cont, s) => evalIn n (room + 1) d (.loop c b) s
        | some (.stop .brk, s) => some (.val 0#64, s)
        | some (.stop r, s) => some (r, s)
        | none => none
    | .ret e =>
      match evalIn n room d e s with
      | some (.val w, s) => some (.ret w, s)
      | r => r
    | .brk => some (.brk, s)
    | .cont => some (.cont, s)
    | .stop t => some (.halt (.trap t), s)
    | .call f args =>
      match find f with
      | none => none
      | some fn =>
        if args.length = fn.arity then
          match evalArgsIn n room d args s with
          | some (.vals ws, s) =>
            if d = 0#64 then some (.halt (.trap .depth), s)
            else if s.fuel = 0#64 then some (.halt (.trap .fuel), s)
            else
              match evalIn n room (d - 1#64) fn.body (fn.enter ws (s.fuel - 1#64) s.answers) with
              | some (.val w, s') => some (.val w, s.after s')
              | some (.ret w, s') => some (.val w, s.after s')
              | some (.brk, s') => some (.val 0#64, s.after s')
              | some (.cont, s') => some (.val 0#64, s.after s')
              | some (.halt h, s') => some (.halt h, s.after s')
              | none => none
          | some (.stop r, s) => some (r, s)
          | none => none
        else none
    | .host f args =>
      match evalArgsIn n room d args s with
      | some (.vals ws, s) =>
        if s.fuel = 0#64 then some (.halt (.trap .fuel), s)
        else
          match s.answers with
          | [] => some (.halt (.ask f ws), { s with fuel := s.fuel - 1#64 })
          | w :: rest => some (.val w, { s with fuel := s.fuel - 1#64, answers := rest })
      | some (.stop r, s) => some (r, s)
      | none => none

def evalArgsIn : Nat → Nat → Word → List Tm → St → Option (ArgRes × St)
  | 0, _, _, _, _ => none
  | _ + 1, 0, _, _, _ => none
  | _ + 1, _ + 1, _, [], s => some (.vals [], s)
  | n + 1, room + 1, d, e :: es, s =>
    match evalIn n room d e s with
    | some (.val w, s) =>
      match evalArgsIn n room d es s with
      | some (.vals ws, s) => some (.vals (w :: ws), s)
      | r => r
    | some (r, s) => some (.stop r, s)
    | none => none

def evalCndIn : Nat → Nat → Word → Cnd → St → Option (CndRes × St)
  | 0, _, _, _, _ => none
  | _ + 1, 0, _, _, _ => none
  | n + 1, room + 1, d, c, s =>
    match c with
    | .tm e =>
      match evalIn n room d e s with
      | some (.val w, s) => some (.holds (w != 0#64), s)
      | some (r, s) => some (.stop r, s)
      | none => none
    | .cmp op x y =>
      match evalIn n room d x s with
      | some (.val a, s) =>
        match evalIn n room d y s with
        | some (.val b, s) => some (.holds (op.holds a b), s)
        | some (r, s) => some (.stop r, s)
        | none => none
      | some (r, s) => some (.stop r, s)
      | none => none
    | .and a b =>
      match evalCndIn n room d a s with
      | some (.holds true, s) => evalCndIn n (room + 1) d b s
      | r => r

end

/-- `runFn` with at most `room` nested evaluations, or `none` if that is not enough. -/
def runIn (main : Nat) (args answers : List Word) (fuel depth : Word) (n room : Nat) : Option Outcome :=
  match find main with
  | none => none
  | some fn =>
    if args.length = fn.arity then
      match evalIn find size byte n room depth fn.body (fn.enter args fuel answers) with
      | some (.val w, s) | some (.ret w, s) => some (.value w s.fuel)
      | some (.brk, s) | some (.cont, s) => some (.value 0#64 s.fuel)
      | some (.halt (.trap t), s) => some (.trap t s.fuel)
      | some (.halt (.ask h ws), s) => some (.ask h ws s.fuel)
      | none => none
    else none

end

section
variable {p : Prog} {ctx : List Byte}

local notation "evalP" => evalIn (p[·]?) (BitVec.ofNat 64 ctx.length) (ctx[·]?)
local notation "evalArgsP" => evalArgsIn (p[·]?) (BitVec.ofNat 64 ctx.length) (ctx[·]?)
local notation "evalCndP" => evalCndIn (p[·]?) (BitVec.ofNat 64 ctx.length) (ctx[·]?)

theorem evalIn_sound (n : Nat) :
    (∀ room d tm s q, evalP n room d tm s = some q → eval p ctx n d tm s = some q) ∧
    (∀ room d args s q, evalArgsP n room d args s = some q → evalArgs p ctx n d args s = some q) ∧
    (∀ room d c s q, evalCndP n room d c s = some q → evalCnd p ctx n d c s = some q) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intro _ _ _ _ _ h <;> simp [evalIn, evalArgsIn, evalCndIn] at h
  | succ n ih =>
    obtain ⟨it, ia, ic⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro room d tm s q h
      cases room with
      | zero => simp [evalIn] at h
      | succ room => cases tm <;> rw [evalIn] at h <;> rw [eval] <;> grind
    · intro room d args s q h
      cases room with
      | zero => simp [evalArgsIn] at h
      | succ room => cases args <;> rw [evalArgsIn] at h <;> rw [evalArgs] <;> grind
    · intro room d c s q h
      cases room with
      | zero => simp [evalCndIn] at h
      | succ room => cases c <;> rw [evalCndIn] at h <;> rw [evalCnd] <;> grind

end

def runFast (p : Prog) (ctx : List Byte) (main : Nat) (args answers : List Word)
    (fuel depth : Word) (n room : Nat) : Option Outcome :=
  let table := p.toArray
  let bytes := ctx.toArray
  runIn (table[·]?) (BitVec.ofNat 64 ctx.length) (bytes[·]?) main args answers fuel depth n room

theorem runFast_sound {p : Prog} {ctx : List Byte} {main : Nat} {args answers : List Word}
    {fuel depth : Word} {n room : Nat} {out : Outcome}
    (h : runFast p ctx main args answers fuel depth n room = some out) :
    runFn p ctx main args answers fuel depth n = some out := by
  have := (evalIn_sound (p := p) (ctx := ctx) n).1
  simp only [runFast, List.getElem?_toArray, runIn] at h
  unfold runFn
  grind

end BloodJit
