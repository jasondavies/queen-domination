/-
  Section `odd:profiles` of "Dominating n × n chessboards with n/2 queens"
  (paper/queen-domination-half-bound.tex):

    For `n ≡ 10 (mod 16)` every half-size cover of `Q_n` is monochromatic.

  Pure Lean 4 core: no Mathlib, no `sorry`, no `native_decide`.

  Write `n = 8h + 2`, `k = n/2 = 4h + 1`.  For a bichromatic cover:
  * all four parity classes of empty lines are nonempty;
  * the grid bound forces colour counts `2h, 2h+1` and the parity profiles
    `(h+1, h)` of half-sizes on both axes;
  * an axis with `k + 1` empty lines is impossible (`no_wide_cols`,
    `no_wide_rows`): three applications of the grid mean give a common column
    mean for all empty columns and all queen columns, contradicting
    `single_repeat_congruence` (Lemma `hb:single-repeat-congruence`);
  * with exactly `k` empty lines per axis the minority queens split `h, h`
    between the two cross parity classes, and the grid mean makes their
    column sum even; so `h` is even.
-/
import HalfBound.Board

namespace HalfBound

open QueenDom.BoardCore QueenDom.GridNullstellensatz HalfBound.GridMean

/-! ## Basic profile inequalities -/

theorem odd_nonempty (D : HalfCover n) (hn : n = 8 * h + 2) (hmono : ¬ Monochromatic D) :
    (∀ p < 2, emptyColsPar D p ≠ []) ∧ (∀ p < 2, emptyRowsPar D p ≠ []) := by
  have hk : n = 2 * (n / 2) := by omega
  have htot := colourCount_total D
  constructor
  · rcases cols_nonempty_or D hk (by omega) hmono with h | h
    · exact h
    · exfalso; omega
  · rcases rows_nonempty_or D hk (by omega) hmono with h | h
    · exact h
    · exfalso; omega

/-- The common bundle of numerical facts used below. -/
theorem odd_facts (D : HalfCover n) (hn : n = 8 * h + 2) (hmono : ¬ Monochromatic D) :
    let c0 := (emptyColsPar D 0).length
    let c1 := (emptyColsPar D 1).length
    let r0 := (emptyRowsPar D 0).length
    let r1 := (emptyRowsPar D 1).length
    (c0 + 1) / 2 + (r0 + 1) / 2 ≤ colourCount D 0 + 1 ∧
    (c0 + 1) / 2 + (r1 + 1) / 2 ≤ colourCount D 1 + 1 ∧
    (c1 + 1) / 2 + (r0 + 1) / 2 ≤ colourCount D 1 + 1 ∧
    (c1 + 1) / 2 + (r1 + 1) / 2 ≤ colourCount D 0 + 1 ∧
    4 * h + 1 ≤ c0 + nCol D.queens 0 ∧ 4 * h + 1 ≤ c1 + nCol D.queens 1 ∧
    4 * h + 1 ≤ r0 + nRow D.queens 0 ∧ 4 * h + 1 ≤ r1 + nRow D.queens 1 ∧
    colourCount D 0 + colourCount D 1 = 4 * h + 1 := by
  have hk : n = 2 * (4 * h + 1) := by omega
  obtain ⟨hcols, hrows⟩ := odd_nonempty D hn hmono
  have htot := colourCount_total D
  refine ⟨grid_bound_colour D 0 0 0 rfl (hcols 0 (by decide)) (hrows 0 (by decide)),
    grid_bound_colour D 0 1 1 rfl (hcols 0 (by decide)) (hrows 1 (by decide)),
    grid_bound_colour D 1 0 1 rfl (hcols 1 (by decide)) (hrows 0 (by decide)),
    grid_bound_colour D 1 1 0 rfl (hcols 1 (by decide)) (hrows 1 (by decide)),
    emptyCols_bound D hk 0 (by decide), emptyCols_bound D hk 1 (by decide),
    emptyRows_bound D hk 0 (by decide), emptyRows_bound D hk 1 (by decide), by omega⟩

/-! ## Excluding an axis with `k + 1` empty lines -/

/-- Three grid means on the wide profile force a common mean for the `k + 1`
empty columns and `k` queen columns, contradicting `single_repeat_congruence`. -/
theorem wide_case (D : HalfCover n) (hn : n = 8 * h + 2) (h1 : 1 ≤ h)
    (H L c c' j1 j2 j3 : Nat) (hHL : H + L = 1) (hcc : c + c' = 1)
    (p1 : (H + j1) % 2 = c') (p2 : (H + j2) % 2 = c) (p3 : (L + j3) % 2 = c)
    (hcH : (emptyColsPar D H).length = 2 * (h + 1)) (hcL : (emptyColsPar D L).length = 2 * h)
    (hb1 : ((emptyRowsPar D j1).length + 1) / 2 = h + 1)
    (hb2 : ((emptyRowsPar D j2).length + 1) / 2 = h)
    (hb3 : ((emptyRowsPar D j3).length + 1) / 2 = h + 1)
    (hGc : colourCount D c = 2 * h) (hGc' : colourCount D c' = 2 * h + 1) : False := by
  have E1 := grid_mean_colour D H j1 c' (h + 1) (h + 1) p1 hcH (by omega) hb1 (by omega) (by omega)
  have E2 := grid_mean_colour D H j2 c (h + 1) h p2 hcH (by omega) hb2 h1 (by omega)
  have E3 := grid_mean_colour D L j3 c h (h + 1) p3 hcL h1 hb3 (by omega) (by omega)
  rw [hGc'] at E1
  rw [hGc] at E2 E3
  push_cast at E1 E2 E3
  have hS : sumInt (intList (emptyColsPar D 0)) + sumInt (intList (emptyColsPar D 1)) =
      sumInt (intList (emptyColsPar D H)) + sumInt (intList (emptyColsPar D L)) := by
    rcases (show H = 0 ∧ L = 1 ∨ H = 1 ∧ L = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hU : sumU D.queens = sumU (colQ D c') + sumU (colQ D c) := by
    have hsplit := sumU_colour_split D.queens
    rcases (show c = 0 ∧ c' = 1 ∨ c = 1 ∧ c' = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (unfold colQ; omega)
  have hSL : sumInt (intList (emptyColsPar D L)) = sumU (colQ D c) :=
    Int.eq_of_mul_eq_mul_left (by omega) E3
  have hSH : sumInt (intList (emptyColsPar D H)) =
      2 * ((h : Int) + 1) * (sumU (colQ D c') - sumU (colQ D c)) := by grind
  have hz : 2 * ((h : Int) + 1) *
      (sumU (colQ D c) - 2 * (h : Int) * (sumU (colQ D c') - sumU (colQ D c))) = 0 := by grind
  have hUm : sumU (colQ D c) = 2 * (h : Int) * (sumU (colQ D c') - sumU (colQ D c)) := by
    rcases Int.mul_eq_zero.mp hz with h' | h' <;> omega
  have hkI : ((n / 2 : Nat) : Int) = 4 * (h : Int) + 1 := by omega
  apply single_repeat_congruence D (by omega) (by omega)
  · rcases (show H = 0 ∧ L = 1 ∨ H = 1 ∧ L = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rw [hS, hU, hkI]
    grind

/-- No column axis has `k + 1` empty lines. -/
theorem no_wide_cols (D : HalfCover n) (hn : n = 8 * h + 2) (h1 : 1 ≤ h)
    (hmono : ¬ Monochromatic D) :
    (emptyColsPar D 0).length + (emptyColsPar D 1).length ≠ 4 * h + 2 := by
  intro hwide
  obtain ⟨g00, g01, g10, g11, bc0, bc1, br0, br1, htot⟩ := odd_facts D hn hmono
  have hcs := count_split D.queens
  have hcard := D.card
  have hk : n / 2 = 4 * h + 1 := by omega
  have hgo : ∀ (c H : Nat), c < 2 → H < 2 → colourCount D c = 2 * h →
      (emptyColsPar D H).length = 2 * (h + 1) → False := by
    intro c H hc hH hGc hcH
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
    rcases (show H = 0 ∨ H = 1 by omega) with rfl | rfl
    · exact wide_case D hn h1 0 1 0 1 1 0 1 rfl rfl rfl rfl rfl hcH (by omega)
        (by omega) (by omega) (by omega) hGc (by omega)
    · exact wide_case D hn h1 1 0 0 1 0 1 0 rfl rfl rfl rfl rfl hcH (by omega)
        (by omega) (by omega) (by omega) hGc (by omega)
    · exact wide_case D hn h1 0 1 1 0 0 1 0 rfl rfl rfl rfl rfl hcH (by omega)
        (by omega) (by omega) (by omega) hGc (by omega)
    · exact wide_case D hn h1 1 0 1 0 1 0 1 rfl rfl rfl rfl rfl hcH (by omega)
        (by omega) (by omega) (by omega) hGc (by omega)
  rcases (show colourCount D 0 = 2 * h ∨ colourCount D 1 = 2 * h by omega) with hc | hc <;>
  rcases (show (emptyColsPar D 0).length = 2 * (h + 1) ∨ (emptyColsPar D 1).length = 2 * (h + 1)
      by omega) with hH | hH
  · exact hgo 0 0 (by decide) (by decide) hc hH
  · exact hgo 0 1 (by decide) (by decide) hc hH
  · exact hgo 1 0 (by decide) (by decide) hc hH
  · exact hgo 1 1 (by decide) (by decide) hc hH

theorem no_wide_rows (D : HalfCover n) (hn : n = 8 * h + 2) (h1 : 1 ≤ h)
    (hmono : ¬ Monochromatic D) :
    (emptyRowsPar D 0).length + (emptyRowsPar D 1).length ≠ 4 * h + 2 := by
  have := no_wide_cols (transpose D) hn h1 (fun hm => hmono (transpose_mono D hm))
  rwa [transpose_emptyCols, transpose_emptyCols] at this

/-! ## Parity contradiction for `n ≡ 10 (mod 16)` -/

/-- In the profile `(2h+2, 2h-1)` the two colours' column means coincide with
the mean of the high class, so the minority column sum is `2h·t`. -/
theorem high_case_even (D : HalfCover n) (h : Nat) (h1 : 1 ≤ h)
    (H j1 j2 c c' d : Nat) (hc2 : c < 2) (hd : (1 + c) % 2 = d)
    (p1 : (H + j1) % 2 = c') (p2 : (H + j2) % 2 = c)
    (hcH : (emptyColsPar D H).length = 2 * (h + 1))
    (hb1 : ((emptyRowsPar D j1).length + 1) / 2 = h + 1)
    (hb2 : ((emptyRowsPar D j2).length + 1) / 2 = h)
    (hGc : colourCount D c = 2 * h) (hGc' : colourCount D c' = 2 * h + 1) :
    cnt D.queens 1 d % 2 = 0 := by
  have E1 := grid_mean_colour D H j1 c' (h + 1) (h + 1) p1 hcH (by omega) hb1 (by omega) (by omega)
  have E2 := grid_mean_colour D H j2 c (h + 1) h p2 hcH (by omega) hb2 h1 (by omega)
  rw [hGc'] at E1
  rw [hGc] at E2
  generalize sumInt (intList (emptyColsPar D H)) = S at E1 E2
  generalize hUM : sumU (colQ D c') = UM at E1
  generalize hUm : sumU (colQ D c) = Um at E2
  push_cast at E1 E2
  have hS : S = 2 * ((h : Int) + 1) * (UM - Um) := by grind
  have hz : 2 * ((h : Int) + 1) * (Um - 2 * h * (UM - Um)) = 0 := by grind
  have hUm' : Um = 2 * ((h : Int) * (UM - Um)) := by
    rcases Int.mul_eq_zero.mp hz with h' | h'
    · omega
    · grind
  have hp := sumU_colour_par D.queens c d hc2 hd
  unfold colQ at hUm
  rw [hUm] at hp
  omega

/-- **Section `odd:profiles`**: for `n ≡ 10 (mod 16)` every half-size cover
of `Q_n` is monochromatic. -/
theorem odd_10_mod_16 (n : Nat) (hn16 : n % 16 = 10) : AllHalfCoversMono n := by
  intro D
  refine Classical.byContradiction fun hmono => ?_
  obtain ⟨h, hn, hodd⟩ : ∃ h, n = 8 * h + 2 ∧ h % 2 = 1 := ⟨n / 8, by omega, by omega⟩
  have h1 : 1 ≤ h := by omega
  obtain ⟨g00, g01, g10, g11, bc0, bc1, br0, br1, htot⟩ := odd_facts D hn hmono
  have wc := no_wide_cols D hn h1 hmono
  have wr := no_wide_rows D hn h1 hmono
  have hcs := count_split D.queens
  have hcc := colourCount_eq D
  have hcard := D.card
  have hk : n / 2 = 4 * h + 1 := by omega
  have hlow : ∀ (c i : Nat), c < 2 → i < 2 → colourCount D c = 2 * h →
      (emptyColsPar D i).length = 2 * h → False := by
    intro c i hc hi hGc hci
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have := equality_grid_parity D 0 0 0 1 h (h + 1) (by decide) rfl rfl hci h1
        (by omega) (by omega) hGc (by omega); omega
    · have := equality_grid_parity D 1 1 0 1 h (h + 1) (by decide) rfl rfl hci h1
        (by omega) (by omega) hGc (by omega); omega
    · have := equality_grid_parity D 0 1 1 0 h (h + 1) (by decide) rfl rfl hci h1
        (by omega) (by omega) hGc (by omega); omega
    · have := equality_grid_parity D 1 0 1 0 h (h + 1) (by decide) rfl rfl hci h1
        (by omega) (by omega) hGc (by omega); omega
  have hhigh : ∀ (c H : Nat), c < 2 → H < 2 → colourCount D c = 2 * h →
      (emptyColsPar D H).length = 2 * (h + 1) → False := by
    intro c H hc hH hGc hcH
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
    rcases (show H = 0 ∨ H = 1 by omega) with rfl | rfl
    · have := high_case_even D h h1 0 1 0 0 1 1 (by decide) rfl rfl rfl hcH
        (by omega) (by omega) hGc (by omega); omega
    · have := high_case_even D h h1 1 0 1 0 1 1 (by decide) rfl rfl rfl hcH
        (by omega) (by omega) hGc (by omega); omega
    · have := high_case_even D h h1 0 0 1 1 0 0 (by decide) rfl rfl rfl hcH
        (by omega) (by omega) hGc (by omega); omega
    · have := high_case_even D h h1 1 1 0 1 0 0 (by decide) rfl rfl rfl hcH
        (by omega) (by omega) hGc (by omega); omega
  rcases (show colourCount D 0 = 2 * h ∨ colourCount D 1 = 2 * h by omega) with hc | hc <;>
  rcases (show (emptyColsPar D 0).length = 2 * h ∨ (emptyColsPar D 1).length = 2 * h ∨
      (emptyColsPar D 0).length = 2 * (h + 1) ∨ (emptyColsPar D 1).length = 2 * (h + 1) by omega)
    with hp | hp | hp | hp
  · exact hlow 0 0 (by decide) (by decide) hc hp
  · exact hlow 0 1 (by decide) (by decide) hc hp
  · exact hhigh 0 0 (by decide) (by decide) hc hp
  · exact hhigh 0 1 (by decide) (by decide) hc hp
  · exact hlow 1 0 (by decide) (by decide) hc hp
  · exact hlow 1 1 (by decide) (by decide) hc hp
  · exact hhigh 1 0 (by decide) (by decide) hc hp
  · exact hhigh 1 1 (by decide) (by decide) hc hp

end HalfBound
