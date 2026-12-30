import BloodJit.X86

namespace BloodJit

theorem decode_encode (i : Instr) (rest : List Byte) :
    decode (encode i ++ rest) = some (i, size i) := by
  cases i with
  | movImm d imm =>
    have h : decode (encode (.movImm d imm) ++ rest)
        = (read64 (le64 imm ++ rest)).map fun v => (.movImm d v, 10) := by cases d <;> rfl
    rw [h, read64_le64]; rfl
  | movRR d s => cases d <;> cases s <;> rfl
  | load d b disp =>
    have h : decode (encode (.load d b disp) ++ rest)
        = (read32 (le32 disp ++ rest)).bind fun v => some (.load d b v, 7) := by
      cases d <;> cases b <;> rfl
    rw [h, read32_le32]; rfl
  | store b disp s =>
    have h : decode (encode (.store b disp s) ++ rest)
        = (read32 (le32 disp ++ rest)).bind fun v => some (.store b v s, 7) := by
      cases s <;> cases b <;> rfl
    rw [h, read32_le32]; rfl
  | lea d b disp =>
    have h : decode (encode (.lea d b disp) ++ rest)
        = (read32 (le32 disp ++ rest)).bind fun v => some (.lea d b v, 7) := by
      cases d <;> cases b <;> rfl
    rw [h, read32_le32]; rfl
  | push r => cases r <;> rfl
  | pop r => cases r <;> rfl
  | alu op d s => cases op <;> cases d <;> cases s <;> rfl
  | test x y => cases x <;> cases y <;> rfl
  | addImm d imm =>
    have h : decode (encode (.addImm d imm) ++ rest)
        = (read32 (le32 imm ++ rest)).map fun v => (.addImm d v, 7) := by cases d <;> rfl
    rw [h, read32_le32]; rfl
  | subImm d imm =>
    have h : decode (encode (.subImm d imm) ++ rest)
        = (read32 (le32 imm ++ rest)).map fun v => (.subImm d v, 7) := by cases d <;> rfl
    rw [h, read32_le32]; rfl
  | mul s => cases s <;> rfl
  | div s => cases s <;> rfl
  | shl => rfl
  | shr => rfl
  | loadCtx => rfl
  | setcc c => cases c <;> rfl
  | jmp rel =>
    have h : decode (encode (.jmp rel) ++ rest)
        = (read32 (le32 rel ++ rest)).map fun v => (.jmp v, 5) := rfl
    rw [h, read32_le32]; rfl
  | jcc c rel =>
    have h : decode (encode (.jcc c rel) ++ rest)
        = (read32 (le32 rel ++ rest)).map fun v => (.jcc c v, 6) := by cases c <;> rfl
    rw [h, read32_le32]; rfl
  | call rel =>
    have h : decode (encode (.call rel) ++ rest)
        = (read32 (le32 rel ++ rest)).map fun v => (.call v, 5) := rfl
    rw [h, read32_le32]; rfl
  | ret => rfl

end BloodJit
