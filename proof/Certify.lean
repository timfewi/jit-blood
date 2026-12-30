import BloodJit

/-!
# Certificate checker

`jit-blood certificate` writes the lowered program next to the bytes it is about to
run. This tool recomputes those bytes with the verified compiler. For an accepted
certificate `accepted_correct` applies to the bytes the Blood implementation emitted.
A recorded run is also compared with the definitional interpreter.
-/

namespace BloodJit

def accepts (p : Prog) (main : Nat) (code : List Byte) : Bool :=
  wfFast p && assembleFast p main == some code

theorem accepted_correct {E : Env} {p : Prog} {K main : Nat} {fn : Fn} {args : List Word}
    {fuel depth : Word} {m : Mach} {code : List Byte}
    (ok : accepts p main code = true) (loaded : E.code = code)
    (host : assemble p main = some E.code → HostCall E p K main fn args fuel depth m) :
    ∃ out, (∃ n, runFn p E.ctx main args fuel depth n = some out) ∧
      ∃ m', Reach E m m' ∧ Returned E K out m m' := by
  simp only [accepts, wfFast_eq, assembleFast_eq, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨out, evaluates, _, reaches⟩ := jit_correct ok.1 (host (loaded ▸ ok.2))
  exact ⟨out, evaluates, reaches⟩

end BloodJit

open BloodJit

inductive Item
  | tm (t : Tm)
  | cnd (c : Cnd)
  | args (as : List Tm)

structure Run where
  fuel : Word
  depth : Word
  status : Nat
  value : Nat
  left : Nat
  ctx : List Byte
  args : List Word

/-- Extent of a term as a tree. Lines can share operands, so few lines can describe a huge tree. -/
structure Extent where
  size : Nat
  depth : Nat

def sizeLimit : Nat := 2 ^ 24
def depthLimit : Nat := 1000

/-- Nested evaluations of a replay, which fit into a native stack of 8 MiB. -/
def nestingLimit : Nat := 20000

structure Certificate where
  header : Bool := false
  entry : Option Nat := none
  items : Array Item := #[]
  extents : Array Extent := #[]
  size : Nat := 0
  fns : Array Fn := #[]
  code : Option (List Byte) := none
  runs : Array Run := #[]

def word (s : String) : Except String Word :=
  match s.toNat? with
  | some n => if n < 2 ^ 64 then .ok (BitVec.ofNat 64 n) else .error s!"{s} exceeds 64 bits"
  | none => .error s!"{s} is not a number"

def nat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"{s} is not a number"

def digit (c : Char) : Except String Nat :=
  if '0' ≤ c ∧ c ≤ '9' then .ok (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then .ok (c.toNat - 'a'.toNat + 10)
  else .error s!"{c} is not a hex digit"

def bytes (s : String) : Except String (List Byte) := do
  let rec go (acc : Array Byte) : List Char → Except String (Array Byte)
    | [] => .ok acc
    | [_] => .error "odd number of hex digits"
    | a :: b :: rest => do go (acc.push (BitVec.ofNat 8 (16 * (← digit a) + (← digit b)))) rest
  return (← go #[] s.toList).toList

def cmp : String → Except String Cmp
  | "eq" => .ok .eq | "ne" => .ok .ne | "lt" => .ok .lt
  | "le" => .ok .le | "gt" => .ok .gt | "ge" => .ok .ge
  | s => .error s!"unknown comparison {s}"

def binOp : String → Except String BinOp
  | "add" => .ok .add | "sub" => .ok .sub | "mul" => .ok .mul | "div" => .ok .div
  | "rem" => .ok .rem | "and" => .ok .and | "or" => .ok .or | "xor" => .ok .xor
  | "shl" => .ok .shl | "shr" => .ok .shr
  | s => .cmp <$> cmp s

namespace Certificate

def tm (c : Certificate) (s : String) : Except String Tm := do
  match c.items[← nat s]? with
  | some (.tm t) => return t
  | _ => .error s!"{s} is not a term"

def cnd (c : Certificate) (s : String) : Except String Cnd := do
  match c.items[← nat s]? with
  | some (.cnd t) => return t
  | _ => .error s!"{s} is not a condition"

def args (c : Certificate) (s : String) : Except String (List Tm) := do
  match c.items[← nat s]? with
  | some (.args t) => return t
  | _ => .error s!"{s} is not an argument list"

def extent (c : Certificate) (operand : String) : Except String Extent := do
  match c.extents[← nat operand]? with
  | some e => return e
  | none => .error s!"{operand} is not a line"

def add (c : Certificate) (operands : List String) (item : Item) : Except String Certificate := do
  let extents ← operands.mapM c.extent
  let size := extents.foldl (· + ·.size) 1
  let depth := extents.foldl (max · ·.depth) 0 + 1
  if size > sizeLimit then .error "the program is too large"
  if depth > depthLimit then .error "an expression is nested too deeply"
  return { c with items := c.items.push item, extents := c.extents.push { size, depth } }

def addTm (c : Certificate) (operands : List String) (t : Tm) : Except String Certificate :=
  c.add operands (.tm t)

def addCnd (c : Certificate) (operands : List String) (t : Cnd) : Except String Certificate :=
  c.add operands (.cnd t)

def addFn (c : Certificate) (body : String) (fn : Fn) : Except String Certificate := do
  let size := c.size + (← c.extent body).size + 1
  if size > sizeLimit then .error "the program is too large"
  return { c with fns := c.fns.push fn, size }

def line (c : Certificate) (text : String) : Except String Certificate := do
  match text.splitOn " " with
  | ["jit-blood", "1"] =>
    if c.header then .error "duplicate header"
    return { c with header := true }
  | ["entry", n] =>
    if c.entry.isSome then .error "duplicate entry record"
    return { c with entry := some (← nat n) }
  | ["lit", w] => c.addTm [] (.lit (← word w))
  | ["var", i] => c.addTm [] (.var (← nat i))
  | ["len"] => c.addTm [] .ctxLen
  | ["at", e] => c.addTm [e] (.ctxAt (← c.tm e))
  | ["bin", op, x, y] => c.addTm [x, y] (.bin (← binOp op) (← c.tm x) (← c.tm y))
  | ["set", i, e] => c.addTm [e] (.set (← nat i) (← c.tm e))
  | ["seq", x, y] => c.addTm [x, y] (.seq (← c.tm x) (← c.tm y))
  | ["ite", b, x, y] => c.addTm [b, x, y] (.ite (← c.cnd b) (← c.tm x) (← c.tm y))
  | ["loop", b, x] => c.addTm [b, x] (.loop (← c.cnd b) (← c.tm x))
  | ["ret", e] => c.addTm [e] (.ret (← c.tm e))
  | ["brk"] => c.addTm [] .brk
  | ["cont"] => c.addTm [] .cont
  | ["call", f, as] => c.addTm [as] (.call (← nat f) (← c.args as))
  | ["nil"] => c.add [] (.args [])
  | ["cons", e, es] => c.add [e, es] (.args ((← c.tm e) :: (← c.args es)))
  | ["term", e] => c.addCnd [e] (.tm (← c.tm e))
  | ["cmp", op, x, y] => c.addCnd [x, y] (.cmp (← cmp op) (← c.tm x) (← c.tm y))
  | ["both", x, y] => c.addCnd [x, y] (.and (← c.cnd x) (← c.cnd y))
  | ["fn", arity, locals, body] =>
    c.addFn body { arity := ← nat arity, locals := ← nat locals, body := ← c.tm body }
  | ["code", hex] =>
    if c.code.isSome then .error "duplicate code record"
    return { c with code := some (← bytes hex) }
  | "run" :: fuel :: depth :: status :: value :: left :: ctx :: rest =>
    let run : Run := {
      fuel := ← word fuel, depth := ← word depth, status := ← nat status
      value := ← nat value, left := ← nat left
      ctx := ← bytes (if ctx == "-" then "" else ctx), args := ← rest.mapM word }
    return { c with runs := c.runs.push run }
  | _ => .error s!"unknown line {text.take 60}"

def parse (text : String) : Except String Certificate := do
  (text.splitOn "\n").foldlM (init := {}) fun c l => if l.isEmpty then return c else c.line l

/-- Where the emitted bytes first differ from the verified compiler. -/
def firstDifference : Nat → List Byte → List Byte → Nat
  | n, a :: as, b :: bs => if a == b then firstDifference (n + 1) as bs else n
  | n, _, _ => n

def checkRun (p : Prog) (main : Nat) (r : Run) : Except String Unit := do
  let steps := 2 ^ 40
  let some out := runFast p r.ctx main r.args r.fuel r.depth steps nestingLimit
    | .error "the replay has no result, for example because its calls nest too deeply"
  let observed := (r.status, if r.status == 0 then r.value else 0, r.left)
  let expected := match out with
    | .value w left => (0, w.toNat, left.toNat)
    | .trap t left => (t.code, 0, left.toNat)
  unless observed == expected do
    .error s!"machine reported {observed}, interpreter {expected}"

def check (c : Certificate) : Except String String := do
  unless c.header do .error "missing header"
  let some entry := c.entry | .error "missing entry record"
  let some found := c.code | .error "missing code record"
  let p : Prog := c.fns.toList
  unless imageLength p == found.length do
    .error s!"the verified compiler needs {imageLength p} bytes, found {found.length}"
  unless accepts p entry found do
    unless wfFast p do .error "the program is not well-formed"
    match assembleFast p entry with
    | none => .error "the verified compiler refuses this program"
    | some code => .error s!"code differs at byte {firstDifference 0 code found}"
  c.runs.forM (checkRun p entry)
  return s!"{found.length} bytes, {c.runs.size} runs"

end Certificate

section Tests

def hexByte (b : Byte) : String :=
  let digits := "0123456789abcdef".toList
  String.ofList [digits[b.toNat / 16]!, digits[b.toNat % 16]!]

def sampleProgram : Prog := [{ arity := 0, locals := 0, body := .lit 5#64 }]

def sampleCode : String :=
  String.join (((assemble sampleProgram 0).getD []).map hexByte)

def verdict (lines : List String) : Bool :=
  match Certificate.parse ("\n".intercalate lines) >>= Certificate.check with
  | .ok _ => true
  | .error _ => false

def sample : List String := ["jit-blood 1", "entry 0", "lit 5", "fn 0 0 0"]

#guard verdict (sample ++ ["code " ++ sampleCode])
#guard verdict (sample ++ ["code " ++ sampleCode, "run 9 9 0 5 9 -"])
#guard !verdict (sample ++ ["code " ++ sampleCode, "run 9 9 0 6 9 -"])
#guard !verdict (sample ++ ["code " ++ sampleCode, "run 9 9 0 5 8 -"])
#guard !verdict (sample ++ ["code " ++ sampleCode, "run 18446744073709551616 0 0 5 0 -"])
#guard !verdict (sample ++ ["code " ++ sampleCode, "run 0 18446744073709551616 0 5 0 -"])
#guard !verdict (sample ++ ["code 00", "code " ++ sampleCode])
#guard !verdict (sample ++ ["code " ++ sampleCode ++ "c3"])
#guard !verdict (sample ++ ["entry 0", "code " ++ sampleCode])
#guard !verdict sample
#guard !verdict (["entry 0", "lit 5", "fn 0 0 0"] ++ ["code " ++ sampleCode])

/-- Many functions that all call the last one, which a search for every call cannot check in time. -/
def crowded (count : Nat) : List String :=
  let last : Fn := { arity := 0, locals := 0, body := .lit 5#64 }
  let caller : Fn := { last with body := .call count [] }
  let code := (assembleFast (List.replicate count caller ++ [last]) 0).getD []
  ["jit-blood 1", "entry 0", "nil", s!"call {count} 0", "lit 5"] ++
    List.replicate count "fn 0 0 1" ++ ["fn 0 0 2", "code " ++ String.join (code.map hexByte)]

/-- Each line doubles the tree of the line before. -/
def doubled (count : Nat) : List String :=
  ["jit-blood 1", "entry 0", "lit 5"] ++ (List.range count).map (fun i => s!"seq {i} {i}") ++
    [s!"fn 0 0 {count}", "code 00"]

/-- Functions whose locals would need gigabytes of code. -/
def padded (count : Nat) : List String :=
  ["jit-blood 1", "entry 0", "lit 5"] ++ List.replicate count "fn 0 1048573 0" ++ ["code 00"]

/-- A program whose body has the given depth. -/
def nested (depth : Nat) : List String :=
  let body := (List.range (depth - 1)).foldl (fun t _ => .ctxAt t) (.lit 0#64)
  let code := (assembleFast [{ arity := 0, locals := 0, body }] 0).getD []
  ["jit-blood 1", "entry 0", "lit 0"] ++ (List.range (depth - 1)).map (fun i => s!"at {i}") ++
    [s!"fn 0 0 {depth - 1}", "code " ++ String.join (code.map hexByte)]

#guard verdict (nested 1000)
#guard !verdict (nested 1001)
#guard imageLength sampleProgram == ((assemble sampleProgram 0).getD []).length
#guard !verdict (padded 1000)
#guard verdict (crowded 2000)
#guard !verdict (doubled 100)

end Tests

def main (files : List String) : IO UInt32 := do
  if files.isEmpty then
    IO.eprintln "usage: certify CERTIFICATE..."
    return 2
  let mut failures := 0
  for file in files do
    match Certificate.parse (← IO.FS.readFile file) >>= Certificate.check with
    | .ok summary => IO.println s!"certified {file}: {summary}"
    | .error reason =>
      IO.eprintln s!"rejected {file}: {reason}"
      failures := failures + 1
  return if failures == 0 then 0 else 1
