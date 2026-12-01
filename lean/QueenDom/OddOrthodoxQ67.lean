/-
  QueenDom/OddOrthodoxQ67.lean

  Kernel-verified end-to-end exclusion of orthodox 34-queen covers on Q_67 (m = 17),
  composing the EE moment-enumerator survivor check (`eeQ67OnlyCandidates`) with
  `QueenDom.Q67Orthodox.no_q67_ee_candidate` and the 5 remaining orthodox profiles.
  Pure Lean 4 core (no Mathlib, no `sorry`, no `native_decide`).
-/
import QueenDom.OddOrthodoxHoleCheckers

namespace QueenDom.OddOrthodoxQ67

open QueenDom.OddOrthodoxProfiles
open QueenDom.OddOrthodoxPureCheckers
open QueenDom.OddOrthodoxHoleCheckers

private theorem ee67_ok : eeQ67OnlyCandidates = true := by decide
set_option maxHeartbeats 800000 in
private theorem eo0_ok : eo0Excluded 17 = true := by decide
private theorem eo1_ok : eo1Excluded 17 = true := by decide
private theorem oo0_ok : oo0Excluded 17 = true := by decide
private theorem oo1_ok : oo1Excluded 17 = true := by decide

private theorem oo2_r0 : oo2RowExcluded 17 0 = true := by decide
private theorem oo2_r1 : oo2RowExcluded 17 1 = true := by decide
private theorem oo2_r2 : oo2RowExcluded 17 2 = true := by decide
private theorem oo2_r3 : oo2RowExcluded 17 3 = true := by decide
private theorem oo2_r4 : oo2RowExcluded 17 4 = true := by decide
private theorem oo2_r5 : oo2RowExcluded 17 5 = true := by decide
private theorem oo2_r6 : oo2RowExcluded 17 6 = true := by decide
private theorem oo2_r7 : oo2RowExcluded 17 7 = true := by decide
private theorem oo2_r8 : oo2RowExcluded 17 8 = true := by decide
private theorem oo2_r9 : oo2RowExcluded 17 9 = true := by decide
private theorem oo2_r10 : oo2RowExcluded 17 10 = true := by decide
private theorem oo2_r11 : oo2RowExcluded 17 11 = true := by decide
private theorem oo2_r12 : oo2RowExcluded 17 12 = true := by decide
private theorem oo2_r13 : oo2RowExcluded 17 13 = true := by decide
private theorem oo2_r14 : oo2RowExcluded 17 14 = true := by decide
private theorem oo2_r15 : oo2RowExcluded 17 15 = true := by decide
private theorem oo2_r16 : oo2RowExcluded 17 16 = true := by decide

private theorem oo2_ok : ∀ i < 17, oo2RowExcluded 17 i = true := by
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
  | 15 => exact oo2_r15
  | 16 => exact oo2_r16
  | _ + 17 => omega

theorem no_orthodox_cover_q67 : ¬ HasOrthodoxCover 17 :=
  no_orthodox_q67_of_checks ee67_ok eo0_ok eo1_ok oo0_ok oo1_ok oo2_ok

#print axioms no_orthodox_cover_q67

end QueenDom.OddOrthodoxQ67
