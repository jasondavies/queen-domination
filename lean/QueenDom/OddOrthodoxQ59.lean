/-
  QueenDom/OddOrthodoxQ59.lean

  Kernel-verified end-to-end exclusion of orthodox 30-queen covers on Q_59 (m = 15).
  Pure Lean 4 core (no Mathlib, no `sorry`, no `native_decide`).
-/
import QueenDom.OddOrthodoxHoleCheckers

namespace QueenDom.OddOrthodoxQ59

open QueenDom.OddOrthodoxProfiles
open QueenDom.OddOrthodoxPureCheckers
open QueenDom.OddOrthodoxHoleCheckers

private theorem ee_ok : eeExcluded 15 = true := by decide
private theorem eo0_ok : eo0Excluded 15 = true := by decide
private theorem eo1_ok : eo1Excluded 15 = true := by decide
private theorem oo0_ok : oo0Excluded 15 = true := by decide
private theorem oo1_ok : oo1Excluded 15 = true := by decide

private theorem oo2_r0 : oo2RowExcluded 15 0 = true := by decide
private theorem oo2_r1 : oo2RowExcluded 15 1 = true := by decide
private theorem oo2_r2 : oo2RowExcluded 15 2 = true := by decide
private theorem oo2_r3 : oo2RowExcluded 15 3 = true := by decide
private theorem oo2_r4 : oo2RowExcluded 15 4 = true := by decide
private theorem oo2_r5 : oo2RowExcluded 15 5 = true := by decide
private theorem oo2_r6 : oo2RowExcluded 15 6 = true := by decide
private theorem oo2_r7 : oo2RowExcluded 15 7 = true := by decide
private theorem oo2_r8 : oo2RowExcluded 15 8 = true := by decide
private theorem oo2_r9 : oo2RowExcluded 15 9 = true := by decide
private theorem oo2_r10 : oo2RowExcluded 15 10 = true := by decide
private theorem oo2_r11 : oo2RowExcluded 15 11 = true := by decide
private theorem oo2_r12 : oo2RowExcluded 15 12 = true := by decide
private theorem oo2_r13 : oo2RowExcluded 15 13 = true := by decide
private theorem oo2_r14 : oo2RowExcluded 15 14 = true := by decide

private theorem oo2_ok : ∀ i < 15, oo2RowExcluded 15 i = true := by
  intro i hi
  match i with
  | 0 => exact oo2_r0
  | 1 => exact oo2_r1
  | 2 => exact oo2_r2
  | 3 => exact oo2_r3
  | 4 => exact oo2_r4
  | 5 => exact oo2_r5
  | 6 => exact oo2_r6
  | 7 => exact oo2_r7
  | 8 => exact oo2_r8
  | 9 => exact oo2_r9
  | 10 => exact oo2_r10
  | 11 => exact oo2_r11
  | 12 => exact oo2_r12
  | 13 => exact oo2_r13
  | 14 => exact oo2_r14
  | _ + 15 => omega

theorem no_orthodox_cover_q59 : ¬ HasOrthodoxCover 15 :=
  no_orthodox_of_checks (by omega) ee_ok eo0_ok eo1_ok oo0_ok oo1_ok oo2_ok

#print axioms no_orthodox_cover_q59

end QueenDom.OddOrthodoxQ59
