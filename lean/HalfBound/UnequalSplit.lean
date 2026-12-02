/-
  Lemma `hb:unequal-split` of "Dominating n × n chessboards with n/2 queens"
  (paper/queen-domination-half-bound.tex):

    On `Q_{4m}`, a half-size cover using both colours in unequal numbers has
    `m ≡ 1 (mod 4)`, colour counts `m - 1` and `m + 1`, and distinct occupied
    rows and columns.

  Pure Lean 4 core: no Mathlib, no `sorry`, no `native_decide`.
-/
import HalfBound.Board

namespace HalfBound

open QueenDom.BoardCore QueenDom.GridNullstellensatz HalfBound.GridMean

/-- **Lemma `hb:unequal-split`**: on `Q_{4m}`, a bichromatic half-size cover
with unequal colour counts satisfies `m ≡ 1 (mod 4)`, colour counts
`{m - 1, m + 1}`, and distinct occupied rows and columns. -/
theorem unequal_split (n m : Nat) (hn : n = 4 * m) (D : HalfCover n)
    (hmono : ¬ Monochromatic D) (hne : ¬ EqualColours D) :
    m % 4 = 1 ∧
    ((colourCount D 0 = m - 1 ∧ colourCount D 1 = m + 1) ∨
     (colourCount D 0 = m + 1 ∧ colourCount D 1 = m - 1)) ∧
    (D.queens.map Prod.fst).Nodup ∧ (D.queens.map Prod.snd).Nodup := by
  have hk : n = 2 * (n / 2) := by omega
  have hk2 : n / 2 = 2 * m := by omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h
    · exfalso; apply hmono
      intro p hp
      have h0' : D.queens.length = 0 := by rw [D.card]; omega
      rw [List.length_eq_zero_iff] at h0'
      rw [h0'] at hp; cases hp
    · exact h
  have htot := colourCount_total D
  unfold EqualColours at hne
  have hcols : ∀ p < 2, emptyColsPar D p ≠ [] := by
    rcases cols_nonempty_or D hk (by omega) hmono with h | h
    · exact h
    · exfalso; apply hne; omega
  have hrows : ∀ p < 2, emptyRowsPar D p ≠ [] := by
    rcases rows_nonempty_or D hk (by omega) hmono with h | h
    · exact h
    · exfalso; apply hne; omega
  have g00 := grid_bound_colour D 0 0 0 rfl (hcols 0 (by decide)) (hrows 0 (by decide))
  have g01 := grid_bound_colour D 0 1 1 rfl (hcols 0 (by decide)) (hrows 1 (by decide))
  have g10 := grid_bound_colour D 1 0 1 rfl (hcols 1 (by decide)) (hrows 0 (by decide))
  have g11 := grid_bound_colour D 1 1 0 rfl (hcols 1 (by decide)) (hrows 1 (by decide))
  have bc0 := emptyCols_bound D hk 0 (by decide)
  have bc1 := emptyCols_bound D hk 1 (by decide)
  have br0 := emptyRows_bound D hk 0 (by decide)
  have br1 := emptyRows_bound D hk 1 (by decide)
  have hcs := count_split D.queens
  have hcc := colourCount_eq D
  have hcard := D.card
  have hcols_nd : (D.queens.map Prod.fst).Nodup :=
    nodup_cols_of_empty_half D hk (by omega)
  have hrows_nd : (D.queens.map Prod.snd).Nodup :=
    nodup_rows_of_empty_half D hk (by omega)
  have hcounts : (colourCount D 0 = m - 1 ∧ colourCount D 1 = m + 1) ∨
      (colourCount D 0 = m + 1 ∧ colourCount D 1 = m - 1) := by omega
  refine ⟨?_, hcounts, hcols_nd, hrows_nd⟩
  rcases (show m = 1 ∨ 3 ≤ m by omega) with rfl | hm3
  · rfl
  -- minority colour `c` has `m - 1` queens; one empty column parity `i` has `m - 1` members
  have hstep : ∀ (c i : Nat), c < 2 → i < 2 →
      colourCount D c + 1 = m → (emptyColsPar D i).length + 1 = m → m % 4 = 1 := by
    intro c i hc hi hmin hci
    let j := (i + c) % 2
    let d := (1 + c) % 2
    have hpar := equality_grid_parity D i j c d ((m - 1) / 2) ((m + 1) / 2) hc
      (by omega) rfl (by omega) (by omega) (by
        rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [j] <;> omega)
      (by omega) (by omega) (by omega)
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> simp [d] at hpar <;> omega
  rcases (show colourCount D 0 + 1 = m ∨ colourCount D 1 + 1 = m by omega) with hmin | hmin <;>
  rcases (show (emptyColsPar D 0).length + 1 = m ∨ (emptyColsPar D 1).length + 1 = m by omega)
    with hci | hci
  · exact hstep 0 0 (by decide) (by decide) hmin hci
  · exact hstep 0 1 (by decide) (by decide) hmin hci
  · exact hstep 1 0 (by decide) (by decide) hmin hci
  · exact hstep 1 1 (by decide) (by decide) hmin hci

end HalfBound
