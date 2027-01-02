import BloodJit
import Std.Data.HashMap

/-!
# Certificate checker

`jit-blood certificate` writes the lowered program next to the bytes it is about to
run. This tool recomputes those bytes with the verified compiler. For an accepted
certificate `accepted_correct` applies to the bytes the Blood implementation emitted.
A recorded run is also compared with the definitional interpreter, including every request
to the host. The first request is the outcome without an answer, the second one the outcome
with the first answer, and so on. The checker also demands that a program calls each function
of the host with one number of arguments, as `jit_reports_exactly` needs.
-/

namespace BloodJit

def accepts (p : Prog) (main : Nat) (code : List Byte) : Bool :=
  wfFast p && assembleFast p main == some code

theorem accepted_correct {E : Env} {p : Prog} {K main : Nat} {fn : Fn} {args answers : List Word}
    {fuel depth : Word} {m : Mach} {code : List Byte}
    (ok : accepts p main code = true) (loaded : E.code = code)
    (host : assemble p main = some E.code → HostCall E p K main fn args answers fuel depth m) :
    ∃ out, (∃ n, runFn p E.ctx main args answers fuel depth n = some out) ∧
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

/-- How a run ended: status, value and remaining fuel. -/
structure End where
  status : Nat
  value : Nat
  left : Nat

/-- A run with its requests to the host and the answers in the order of their occurrence. -/
structure Run where
  fuel : Word
  depth : Word
  ctx : List Byte
  args : List Word
  asks : Array Outcome := #[]
  answers : Array Word := #[]
  ending : Option End := none

/-- The program runs and the host is not to be asked. -/
def Run.active (r : Run) : Bool := r.ending.isNone && r.asks.size == r.answers.size

/-- The program waits for an answer. -/
def Run.waiting (r : Run) : Bool := r.ending.isNone && r.asks.size == r.answers.size + 1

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
  /-- The number of arguments in the first call of each function of the host. -/
  hosts : Std.HashMap Nat Nat := {}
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

def trap (s : String) : Except String Trap :=
  match allTraps.find? fun t => toString t.code == s with
  | some t => .ok t
  | none => .error s!"unknown trap {s}"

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

/-- Changes the last run if it is in the required state. -/
def continueRun (c : Certificate) (ready : Run → Bool) (f : Run → Run) : Except String Certificate :=
  match c.runs.back? with
  | none => .error "a record belongs to no run"
  | some run =>
    if ready run then .ok { c with runs := c.runs.pop.push (f run) }
    else .error "the records of a run are out of order"

def line (c : Certificate) (text : String) : Except String Certificate := do
  match text.splitOn " " with
  | ["jit-blood", "3"] =>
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
  | ["stop", t] => c.addTm [] (.stop (← trap t))
  | ["call", f, as] => c.addTm [as] (.call (← nat f) (← c.args as))
  | ["host", f, as] =>
    let f ← word f
    let args ← c.args as
    { c with hosts := c.hosts.insertIfNew f.toNat args.length }.addTm [as] (.host f args)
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
  | "run" :: fuel :: depth :: ctx :: rest =>
    if c.runs.back?.any Run.active then .error "a run has no end"
    let run : Run := {
      fuel := ← word fuel, depth := ← word depth
      ctx := ← bytes (if ctx == "-" then "" else ctx), args := ← rest.mapM word }
    return { c with runs := c.runs.push run }
  | "ask" :: left :: f :: rest =>
    let ask := Outcome.ask (← word f) (← rest.mapM word) (← word left)
    c.continueRun Run.active fun run => { run with asks := run.asks.push ask }
  | ["answer", value] =>
    let value ← word value
    c.continueRun Run.waiting fun run => { run with answers := run.answers.push value }
  | ["end", status, value, left] =>
    let ending : End := { status := ← nat status, value := ← nat value, left := ← nat left }
    c.continueRun Run.active fun run => { run with ending := some ending }
  | _ => .error s!"unknown line {text.take 60}"

def parse (text : String) : Except String Certificate := do
  (text.splitOn "\n").foldlM (init := {}) fun c l => if l.isEmpty then return c else c.line l

/-- Where the emitted bytes first differ from the verified compiler. -/
def firstDifference : Nat → List Byte → List Byte → Nat
  | n, a :: as, b :: bs => if a == b then firstDifference (n + 1) as bs else n
  | n, _, _ => n

/-- The record of a run that has ended. A request has a record of its own. -/
def observe : Outcome → Option End
  | .value w left => some { status := 0, value := w.toNat, left := left.toNat }
  | .trap t left => some { status := t.code, value := 0, left := left.toNat }
  | .ask _ _ _ => none

/-- The outcome with the first `count` answers. -/
def replay (p : Prog) (main : Nat) (r : Run) (count : Nat) : Except String Outcome :=
  match runFast p r.ctx main r.args (r.answers.toList.take count) r.fuel r.depth (2 ^ 40) nestingLimit with
  | some out => .ok out
  | none => .error "the replay has no result, for example because its calls nest too deeply"

def checkRun (p : Prog) (main : Nat) (r : Run) : Except String Unit := do
  for (ask, count) in r.asks.toList.zipIdx do
    let out ← replay p main r count
    unless out == ask do
      .error s!"request {count + 1}: the machine reported {repr ask}, the interpreter {repr out}"
  if let some found := r.ending then
    let some expected := observe (← replay p main r r.answers.size)
      | .error "the interpreter waits for an answer, so the run has no end yet"
    let value := if found.status == 0 then found.value else 0
    unless (found.status, value, found.left) == (expected.status, expected.value, expected.left) do
      .error s!"the machine reported {(found.status, value, found.left)}, the interpreter \
        {(expected.status, expected.value, expected.left)}"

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
  unless p.obeys fun f => c.hosts[f.toNat]? do
    .error "a function of the host is called with different numbers of arguments"
  if c.runs.back?.any Run.active then .error "a run has no end"
  c.runs.forM (checkRun p entry)
  return s!"{found.length} bytes, {c.runs.size} runs"

/-- A successful check supplies the program, code and signature premises of `jit_reports_exactly`. -/
theorem check_sound {c : Certificate} {summary : String} (ok : c.check = .ok summary) :
    let p : Prog := c.fns.toList
    ∃ entry code, c.entry = some entry ∧ c.code = some code ∧ p.wf = true ∧
      assemble p entry = some code ∧ p.obeys (fun f => c.hosts[f.toNat]?) = true := by
  simp only [check, bind, Except.bind, accepts, wfFast_eq, assembleFast_eq, Bool.and_eq_true,
    beq_iff_eq] at ok
  grind

/-- Two accepted certificates for the same program and entry agree on every byte. -/
theorem code_unique {a b : Certificate} {sa sb : String} (ha : a.check = .ok sa) (hb : b.check = .ok sb)
    (program : a.fns = b.fns) (entry : a.entry = b.entry) : a.code = b.code := by
  obtain ⟨i, x, hi, hx, _, ax, _⟩ := check_sound ha
  obtain ⟨j, y, hj, hy, _, ay, _⟩ := check_sound hb
  grind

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

def sample : List String := ["jit-blood 3", "entry 0", "lit 5", "fn 0 0 0", "code " ++ sampleCode]

#guard verdict sample
#guard verdict (sample ++ ["run 9 9 -", "end 0 5 9"])
#guard !verdict (sample ++ ["run 9 9 -"])
#guard !verdict (sample ++ ["end 0 5 9"])
#guard !verdict (sample ++ ["run 9 9 -", "end 0 5 9", "end 0 5 9"])
#guard !verdict (sample ++ ["run 9 9 -", "run 9 9 -", "end 0 5 9"])
#guard !verdict (sample ++ ["run 9 9 -", "end 0 6 9"])
#guard !verdict (sample ++ ["run 9 9 -", "end 0 5 8"])
#guard !verdict (sample ++ ["run 9 9 -", "end 8 5 9"])
#guard !verdict (sample ++ ["run 18446744073709551616 0 -", "end 0 5 0"])
#guard !verdict (sample ++ ["run 0 18446744073709551616 -", "end 0 5 0"])
#guard !verdict (sample ++ ["code " ++ sampleCode])
#guard !verdict (sample.dropLast ++ ["code " ++ sampleCode ++ "c3"])
#guard !verdict (sample ++ ["entry 0"])
#guard !verdict sample.dropLast
#guard !verdict (sample.drop 1)

/-- Stops with trap `written`, compiled as trap `t`. -/
def stopping (t : Trap) (written : Nat) : List String :=
  let program : Prog := [{ arity := 0, locals := 0, body := .stop t }]
  ["jit-blood 3", "entry 0", s!"stop {written}", "fn 0 0 0",
    "code " ++ String.join (((assemble program 0).getD []).map hexByte), "run 9 9 -"]

#guard allTraps.all fun t => verdict (stopping t t.code ++ [s!"end {t.code} 0 9"])
#guard !verdict (stopping .contract 4 ++ ["end 4 0 9"])
#guard !verdict (stopping .contract 7 ++ ["end 4 0 9"])
#guard !verdict (stopping .contract 0 ++ ["end 7 0 9"])
#guard !verdict (stopping .contract 8 ++ ["end 7 0 9"])

/-- Asks host function 9 twice, with 5 and with the first answer, and returns the second one. -/
def askingProgram : Prog := [{ arity := 0, locals := 0, body := .host 9#64 [.host 9#64 [.lit 5#64]] }]

def asking : List String :=
  ["jit-blood 3", "entry 0", "lit 5", "nil", "cons 0 1", "host 9 2", "cons 3 1", "host 9 4", "fn 0 0 5",
    "code " ++ String.join (((assemble askingProgram 0).getD []).map hexByte), "run 4 0 -"]

#guard verdict (asking ++ ["ask 3 9 5"])
#guard verdict (asking ++ ["ask 3 9 5", "run 4 0 -", "ask 3 9 5"])
#guard verdict (asking ++ ["ask 3 9 5", "answer 6", "ask 2 9 6"])
#guard verdict (asking ++ ["ask 3 9 5", "answer 6", "ask 2 9 6", "answer 7", "end 0 7 2"])
#guard !verdict asking
#guard !verdict (asking ++ ["answer 6"])
#guard !verdict (asking ++ ["ask 3 9 5", "ask 2 9 6"])
#guard !verdict (asking ++ ["ask 3 9 5", "answer 6"])
#guard !verdict (asking ++ ["ask 3 9 5", "end 0 7 2"])
#guard !verdict (asking ++ ["end 8 0 3"])
#guard !verdict (asking ++ ["ask 3 9 5", "answer 6", "end 8 0 2"])
#guard !verdict (asking ++ ["ask 2 9 5"])
#guard !verdict (asking ++ ["ask 3 8 5"])
#guard !verdict (asking ++ ["ask 3 9 4"])
#guard !verdict (asking ++ ["ask 3 9 5", "answer 6", "ask 2 9 5", "answer 7", "end 0 7 2"])
#guard !verdict (asking ++ ["ask 3 9 5", "answer 6", "ask 2 9 6", "answer 7", "end 0 6 2"])
#guard !verdict (asking ++ ["ask 3 9 5", "answer 6", "end 0 7 2"])

/-- Calls host functions 9 and `other`, one without an argument and one with 5. -/
def calling (other : Nat) : List String :=
  let program : Prog :=
    [{ arity := 0, locals := 0, body := .seq (.host 9#64 []) (.host (BitVec.ofNat 64 other) [.lit 5#64]) }]
  ["jit-blood 3", "entry 0", "lit 5", "nil", "cons 0 1", "host 9 1", s!"host {other} 2", "seq 3 4", "fn 0 0 5",
    "code " ++ String.join (((assemble program 0).getD []).map hexByte)]

#guard verdict (calling 8)
#guard !verdict (calling 9)

/-- Many functions that all call the last one, which a search for every call cannot check in time. -/
def crowded (count : Nat) : List String :=
  let last : Fn := { arity := 0, locals := 0, body := .lit 5#64 }
  let caller : Fn := { last with body := .call count [] }
  let code := (assembleFast (List.replicate count caller ++ [last]) 0).getD []
  ["jit-blood 3", "entry 0", "nil", s!"call {count} 0", "lit 5"] ++
    List.replicate count "fn 0 0 1" ++ ["fn 0 0 2", "code " ++ String.join (code.map hexByte)]

/-- Each line doubles the tree of the line before. -/
def doubled (count : Nat) : List String :=
  ["jit-blood 3", "entry 0", "lit 5"] ++ (List.range count).map (fun i => s!"seq {i} {i}") ++
    [s!"fn 0 0 {count}", "code 00"]

/-- A large tree inside of a deep one. Its size takes one pass, and not one for each level. -/
def towering (count depth : Nat) : List String :=
  ["jit-blood 3", "entry 0", "lit 5"] ++ (List.range count).map (fun i => s!"seq {i} {i}") ++
    (List.range depth).map (fun i => s!"at {count + i}") ++ [s!"fn 0 0 {count + depth}", "code 00"]

/-- Functions whose locals would need gigabytes of code. -/
def padded (count : Nat) : List String :=
  ["jit-blood 3", "entry 0", "lit 5"] ++ List.replicate count "fn 0 1048573 0" ++ ["code 00"]

/-- A program whose body has the given depth. -/
def nested (depth : Nat) : List String :=
  let body := (List.range (depth - 1)).foldl (fun t _ => .ctxAt t) (.lit 0#64)
  let code := (assembleFast [{ arity := 0, locals := 0, body }] 0).getD []
  ["jit-blood 3", "entry 0", "lit 0"] ++ (List.range (depth - 1)).map (fun i => s!"at {i}") ++
    [s!"fn 0 0 {depth - 1}", "code " ++ String.join (code.map hexByte)]

#guard verdict (nested 1000)
#guard !verdict (nested 1001)
#guard [sampleProgram, askingProgram].all fun p => imageLength p == ((assemble p 0).getD []).length
#guard !verdict (padded 1000)
#guard verdict (crowded 2000)
#guard !verdict (doubled 100)
#guard !verdict (towering 16 980)
#guard (Sites.mk 600 #[(550, .fuel)]).trapAt .fuel 550 == 600
#guard (Sites.mk 600 #[(550, .fuel)]).trapAt .fuel 540 == trapPos .fuel
#guard (Sites.mk 600 #[(550, .fuel)]).trapAt .depth 550 == trapPos .depth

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
