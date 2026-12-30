import BloodJit.X86

/-!
# Core language

The language the front end lowers `.blood` source to, with a definitional
interpreter. Fuel is part of the language: every loop iteration, every call and every
host call consumes one unit, so each program has exactly one outcome. The host is not
modelled as a function. The interpreter takes the answers given so far and stops at the
first request beyond them, so a statement about all lists of answers covers every host.
-/

namespace BloodJit

inductive Trap
  | overflow | divZero | shift | bounds | fuel | depth | contract
  deriving DecidableEq, Repr

def Trap.code : Trap → Nat
  | overflow => 1 | divZero => 2 | shift => 3 | bounds => 4 | fuel => 5 | depth => 6 | contract => 7

inductive Cmp
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

inductive BinOp
  | add | sub | mul | div | rem | and | or | xor | shl | shr
  | cmp (c : Cmp)
  deriving DecidableEq, Repr

mutual

inductive Tm
  | lit (w : Word)
  | var (i : Nat)
  | ctxLen
  | ctxAt (e : Tm)
  | bin (op : BinOp) (x y : Tm)
  | set (i : Nat) (e : Tm)
  | seq (x y : Tm)
  | ite (c : Cnd) (x y : Tm)
  | loop (c : Cnd) (b : Tm)
  | ret (e : Tm)
  | brk
  | cont
  | stop (t : Trap)
  | call (f : Nat) (args : List Tm)
  | host (f : Word) (args : List Tm)

/-- Conditions compile to branches instead of materialized booleans. -/
inductive Cnd
  | tm (e : Tm)
  | cmp (c : Cmp) (x y : Tm)
  | and (a b : Cnd)

end

/-- `locals` counts every slot of the frame; the first `arity` slots are the parameters. -/
structure Fn where
  arity : Nat
  locals : Nat
  body : Tm

abbrev Prog := List Fn

/-- `answers` are the results of future host calls, in order. -/
structure St where
  locals : List Word
  fuel : Word
  answers : List Word

/-- Why a program stops before its end: a trap, or a host call without an answer. -/
inductive Halt
  | trap (t : Trap)
  | ask (f : Word) (args : List Word)
  deriving DecidableEq, Repr

/-- The status word for a host call that waits for its answer. -/
def askCode : Nat := 8

def Halt.code : Halt → Nat
  | trap t => t.code
  | ask _ _ => askCode

inductive Res
  | val (w : Word)
  | ret (w : Word)
  | brk
  | cont
  | halt (h : Halt)

inductive ArgRes
  | vals (ws : List Word)
  | stop (r : Res)

inductive CndRes
  | holds (b : Bool)
  | stop (r : Res)

/-- The state in which a function body starts. -/
def Fn.enter (fn : Fn) (args : List Word) (fuel : Word) (answers : List Word) : St :=
  { locals := args ++ List.replicate (fn.locals - fn.arity) 0#64, fuel, answers }

/-- The caller's state after a call that ended in `callee`. -/
def St.after (caller callee : St) : St := { callee with locals := caller.locals }

def ofBool (b : Bool) : Word := if b then 1#64 else 0#64

def checked (n : Nat) : Except Trap Word :=
  if n < 2 ^ 64 then .ok (BitVec.ofNat 64 n) else .error .overflow

def Cmp.holds (c : Cmp) (x y : Word) : Bool :=
  match c with
  | .eq => x == y
  | .ne => x != y
  | .lt => decide (x.toNat < y.toNat)
  | .le => decide (x.toNat ≤ y.toNat)
  | .gt => decide (y.toNat < x.toNat)
  | .ge => decide (y.toNat ≤ x.toNat)

def BinOp.eval (op : BinOp) (x y : Word) : Except Trap Word :=
  match op with
  | .add => checked (x.toNat + y.toNat)
  | .sub => if x.toNat < y.toNat then .error .overflow else .ok (x - y)
  | .mul => checked (x.toNat * y.toNat)
  | .div => if y = 0#64 then .error .divZero else .ok (BitVec.ofNat 64 (x.toNat / y.toNat))
  | .rem => if y = 0#64 then .error .divZero else .ok (BitVec.ofNat 64 (x.toNat % y.toNat))
  | .and => .ok (x &&& y)
  | .or => .ok (x ||| y)
  | .xor => .ok (x ^^^ y)
  | .shl => if y.toNat < 64 then .ok (x <<< y.toNat) else .error .shift
  | .shr => if y.toNat < 64 then .ok (x >>> y.toNat) else .error .shift
  | .cmp c => .ok (ofBool (c.holds x y))

mutual

/-- `none` means that the step index `n` ran out or that the term is ill-formed. -/
def eval (p : Prog) (ctx : List Byte) : Nat → Word → Tm → St → Option (Res × St)
  | 0, _, _, _ => none
  | n + 1, d, tm, s =>
    match tm with
    | .lit w => some (.val w, s)
    | .var i => s.locals[i]?.map fun w => (.val w, s)
    | .ctxLen => some (.val (BitVec.ofNat 64 ctx.length), s)
    | .ctxAt e =>
      match eval p ctx n d e s with
      | some (.val w, s) =>
        match ctx[w.toNat]? with
        | some b => some (.val (b.setWidth 64), s)
        | none => some (.halt (.trap .bounds), s)
      | r => r
    | .bin op x y =>
      match eval p ctx n d x s with
      | some (.val a, s) =>
        match eval p ctx n d y s with
        | some (.val b, s) =>
          match op.eval a b with
          | .ok w => some (.val w, s)
          | .error t => some (.halt (.trap t), s)
        | r => r
      | r => r
    | .set i e =>
      match eval p ctx n d e s with
      | some (.val w, s) =>
        if i < s.locals.length then some (.val w, { s with locals := s.locals.set i w }) else none
      | r => r
    | .seq x y =>
      match eval p ctx n d x s with
      | some (.val _, s) => eval p ctx n d y s
      | r => r
    | .ite c x y =>
      match evalCnd p ctx n d c s with
      | some (.holds true, s) => eval p ctx n d x s
      | some (.holds false, s) => eval p ctx n d y s
      | some (.stop r, s) => some (r, s)
      | none => none
    | .loop c b =>
      if s.fuel = 0#64 then some (.halt (.trap .fuel), s)
      else
        match evalCnd p ctx n d c { s with fuel := s.fuel - 1#64 } with
        | some (.holds true, s) =>
          match eval p ctx n d b s with
          | some (.val _, s) => eval p ctx n d (.loop c b) s
          | some (.cont, s) => eval p ctx n d (.loop c b) s
          | some (.brk, s) => some (.val 0#64, s)
          | r => r
        | some (.holds false, s) => some (.val 0#64, s)
        | some (.stop .cont, s) => eval p ctx n d (.loop c b) s
        | some (.stop .brk, s) => some (.val 0#64, s)
        | some (.stop r, s) => some (r, s)
        | none => none
    | .ret e =>
      match eval p ctx n d e s with
      | some (.val w, s) => some (.ret w, s)
      | r => r
    | .brk => some (.brk, s)
    | .cont => some (.cont, s)
    | .stop t => some (.halt (.trap t), s)
    | .call f args =>
      match p[f]? with
      | none => none
      | some fn =>
        if args.length = fn.arity then
          match evalArgs p ctx n d args s with
          | some (.vals ws, s) =>
            if d = 0#64 then some (.halt (.trap .depth), s)
            else if s.fuel = 0#64 then some (.halt (.trap .fuel), s)
            else
              match eval p ctx n (d - 1#64) fn.body (fn.enter ws (s.fuel - 1#64) s.answers) with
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
      match evalArgs p ctx n d args s with
      | some (.vals ws, s) =>
        if s.fuel = 0#64 then some (.halt (.trap .fuel), s)
        else
          match s.answers with
          | [] => some (.halt (.ask f ws), { s with fuel := s.fuel - 1#64 })
          | w :: rest => some (.val w, { s with fuel := s.fuel - 1#64, answers := rest })
      | some (.stop r, s) => some (r, s)
      | none => none

def evalArgs (p : Prog) (ctx : List Byte) : Nat → Word → List Tm → St → Option (ArgRes × St)
  | 0, _, _, _ => none
  | _ + 1, _, [], s => some (.vals [], s)
  | n + 1, d, e :: es, s =>
    match eval p ctx n d e s with
    | some (.val w, s) =>
      match evalArgs p ctx n d es s with
      | some (.vals ws, s) => some (.vals (w :: ws), s)
      | r => r
    | some (r, s) => some (.stop r, s)
    | none => none

def evalCnd (p : Prog) (ctx : List Byte) : Nat → Word → Cnd → St → Option (CndRes × St)
  | 0, _, _, _ => none
  | n + 1, d, c, s =>
    match c with
    | .tm e =>
      match eval p ctx n d e s with
      | some (.val w, s) => some (.holds (w != 0#64), s)
      | some (r, s) => some (.stop r, s)
      | none => none
    | .cmp op x y =>
      match eval p ctx n d x s with
      | some (.val a, s) =>
        match eval p ctx n d y s with
        | some (.val b, s) => some (.holds (op.holds a b), s)
        | some (r, s) => some (.stop r, s)
        | none => none
      | some (r, s) => some (.stop r, s)
      | none => none
    | .and a b =>
      match evalCnd p ctx n d a s with
      | some (.holds true, s) => evalCnd p ctx n d b s
      | r => r

end

inductive Outcome
  | value (w : Word) (fuelLeft : Word)
  | trap (t : Trap) (fuelLeft : Word)
  | ask (f : Word) (args : List Word) (fuelLeft : Word)
  deriving DecidableEq, Repr

/-- Run function `f` of `p` with the answers the host has given so far. The run ends at the
first host call without an answer. The initial call itself consumes neither fuel nor depth. -/
def runFn (p : Prog) (ctx : List Byte) (f : Nat) (args answers : List Word) (fuel depth : Word)
    (n : Nat) : Option Outcome :=
  match p[f]? with
  | none => none
  | some fn =>
    if args.length = fn.arity then
      match eval p ctx n depth fn.body (fn.enter args fuel answers) with
      | some (.val w, s) | some (.ret w, s) => some (.value w s.fuel)
      | some (.brk, s) | some (.cont, s) => some (.value 0#64 s.fuel)
      | some (.halt (.trap t), s) => some (.trap t s.fuel)
      | some (.halt (.ask h ws), s) => some (.ask h ws s.fuel)
      | none => none
    else none

/-! ## Stack demand -/

mutual

/-- Words a term pushes below the current stack pointer, excluding callee frames. -/
def need : Tm → Nat
  | .lit _ | .var _ | .ctxLen | .brk | .cont | .stop _ => 0
  | .ctxAt e | .set _ e | .ret e => need e
  | .bin _ x y => max (need x) (1 + need y)
  | .seq x y => max (need x) (need y)
  | .ite c x y => max (needCnd c) (max (need x) (need y))
  | .loop c b => max (needCnd c) (need b)
  | .call _ args => needArgs args
  | .host _ args => 1 + needArgs args

def needArgs : List Tm → Nat
  | [] => 0
  | e :: es => max (need e) (1 + needArgs es)

def needCnd : Cnd → Nat
  | .tm e => need e
  | .cmp _ x y => max (need x) (1 + need y)
  | .and a b => max (needCnd a) (needCnd b)

end

/-- Words of a frame: return address, saved frame pointer, locals and temporaries. -/
def Fn.frame (fn : Fn) : Nat := 2 + (fn.locals - fn.arity) + need fn.body

def Prog.frame (p : Prog) : Nat := p.foldr (fun fn n => max fn.frame n) 0

end BloodJit
