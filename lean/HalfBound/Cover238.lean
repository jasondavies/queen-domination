/-
  Section `sec:construction` of "Dominating n × n chessboards with n/2 queens"
  (paper/queen-domination-half-bound.tex, Appendix `app:coordinates`):

    * `cover238`       : a monochromatic 119-queen dominating set `D_119` on `Q_238`;
    * `cover238_indep` : an independent monochromatic 120-queen dominating set `D_120` on `Q_238`;
    * `cover237`       : a 119-queen dominating set on `Q_237` (deleting empty row/col 0 of `D_119`);
    * `cover239`       : a 120-queen dominating set on `Q_239` (adjoining corner `(238, 238)` to `D_119`).

  Domination is proved algebraically from the four diagonal arithmetic progressions
  of Section 2 (no 238 × 238 brute-force search).
  Pure Lean 4 core: no Mathlib, no `sorry`, no `native_decide`.
-/
import HalfBound.Board

namespace HalfBound

open QueenDom.BoardCore

/-! ## Small reflection helpers -/

/-- A dominating set is *independent* if no two distinct queens attack each other. -/
def Independent {n k : Nat} (D : DomSet n k) : Prop :=
  ∀ p ∈ D.queens, ∀ q ∈ D.queens, p ≠ q → ¬ attacks p q

private def prog4 (a : Int) (m : Nat) : List Int :=
  (List.range m).map (fun i : Nat => a + 4 * (i : Int))

private theorem mem_prog4 (a z : Int) (m : Nat)
    (hlo : a ≤ z) (hhi : z ≤ a + 4 * ((m : Int) - 1)) (hmod : (z - a) % 4 = 0) :
    z ∈ prog4 a m := by
  refine List.mem_map.mpr ⟨((z - a) / 4).toNat, List.mem_range.mpr (by omega), by omega⟩

private theorem exists_of_all_any {α β : Type} [BEq β] [LawfulBEq β]
    (L : List β) (Q : List α) (f : α → β)
    (h : L.all (fun z => Q.any (fun q => f q == z)) = true) {z : β} (hz : z ∈ L) :
    ∃ q ∈ Q, f q = z := by
  obtain ⟨q, hq, hfz⟩ := List.any_eq_true.mp (List.all_eq_true.mp h z hz)
  exact ⟨q, hq, beq_iff_eq.mp hfz⟩

private def isNodup {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.any (· == x) && isNodup xs

private theorem nodup_of_isNodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, isNodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [isNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_isNodup h.2⟩
    intro hmem
    have : xs.any (· == x) = true := List.any_eq_true.mpr ⟨x, hmem, beq_self_eq_true x⟩
    rw [this] at h
    cases h.1

private theorem eq_of_nodup_map {α β : Type} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {p q : α} (hp : p ∈ l) (hq : q ∈ l) (heq : f p = f q) : p = q := by
  induction l with
  | nil => cases hp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.mem_cons] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · exact absurd (List.mem_map.mpr ⟨q, hq, heq.symm⟩) hnd.1
    · exact absurd (List.mem_map.mpr ⟨p, hp, heq⟩) hnd.1
    · exact ih hnd.2 hp hq

private theorem independent_of_nodup_lines {n k : Nat} (D : DomSet n k)
    (hC : (D.queens.map Prod.fst).Nodup) (hR : (D.queens.map Prod.snd).Nodup)
    (hT : (D.queens.map diagT).Nodup) (hS : (D.queens.map diagS).Nodup) :
    Independent D := by
  intro p hp q hq hne hatt
  unfold attacks at hatt
  rcases hatt with h | h | h | h
  · exact hne (eq_of_nodup_map hC hp hq h)
  · exact hne (eq_of_nodup_map hR hp hq h)
  · exact hne (eq_of_nodup_map hT hp hq h)
  · exact hne (eq_of_nodup_map hS hp hq h)

private def oddQueens (rows : List Nat) : List Coord :=
  (List.range rows.length).zipWith (fun i r => (2 * i + 1, r)) rows

/-! ## The 119-queen placement `D_119` on `Q_238` -/

def rows119 : List Nat :=
  [ 75, 165, 179, 173,  51, 193, 159,  81,  87,  49,  31, 117, 107,  73, 127, 209,  55,
   221,  19, 157, 151,  69,  47, 153, 171,  13, 191, 169, 227, 213,  67, 197,   7,  53,
   195,  37,  11, 233, 219,   1, 231,  33, 125, 135,  35, 115,  97, 123, 105, 143, 133,
    91, 141, 237,  89,  25, 215,  99, 207,  29, 137,  21, 211, 147,  23,  95, 145, 103,
    93, 131, 113, 139, 121, 201, 101, 111, 203,   5, 235,  17,   3, 225, 199,  41, 183,
   229,  39,  61, 177,   9, 175,  45, 223,  65,  59, 189, 167,  85,  79, 217,  15, 181,
    27, 109, 163, 129, 119, 205, 187, 149, 155,  77,  43, 185,  63,  57,  71, 161,  83]

def queens119 : List Coord := oddQueens rows119

private theorem q119_len : queens119.length = 119 := by decide
private theorem q119_nodup : isNodup queens119 = true := by decide
private theorem q119_bounds : queens119.all (fun q => decide (q.1 < 238 ∧ q.2 < 238)) = true := by decide
private theorem q119_odd : queens119.all (fun q => q.1 % 2 == 1 && q.2 % 2 == 1) = true := by decide
private theorem q119_cols :
    (List.range 119).all (fun i => queens119.any (fun q => q.1 == 2 * i + 1)) = true := by decide
private theorem q119_rows :
    (List.range 119).all (fun i => queens119.any (fun q => q.2 == 2 * i + 1)) = true := by decide
private theorem q119_T0 :
    (prog4 (-48) 25).all (fun t => queens119.any (fun q => diagT q == t)) = true := by decide
private theorem q119_T2 :
    (prog4 (-186) 94).all (fun t => queens119.any (fun q => diagT q == t)) = true := by decide
private theorem q119_S0 :
    (prog4 (-184) 93).all (fun s => queens119.any (fun q => diagS q - 236 == s)) = true := by decide
private theorem q119_S2 :
    (prog4 (-46) 24).all (fun s => queens119.any (fun q => diagS q - 236 == s)) = true := by decide

/-- `D_119`: a monochromatic half-size dominating set of 119 queens on `Q_238`. -/
def cover238 : HalfCover 238 where
  queens := queens119
  nodup := nodup_of_isNodup q119_nodup
  card := q119_len
  inBounds := fun q hq => by
    have h := of_decide_eq_true (List.all_eq_true.mp q119_bounds q hq)
    exact h
  dominates := by
    intro x hx y hy
    by_cases hx1 : x % 2 = 1
    · have hmem := List.all_eq_true.mp q119_cols (x / 2) (List.mem_range.mpr (by omega))
      obtain ⟨q, hq, hqx⟩ := List.any_eq_true.mp hmem
      exact ⟨q, hq, Or.inl (by have := beq_iff_eq.mp hqx; omega)⟩
    by_cases hy1 : y % 2 = 1
    · have hmem := List.all_eq_true.mp q119_rows (y / 2) (List.mem_range.mpr (by omega))
      obtain ⟨q, hq, hqy⟩ := List.any_eq_true.mp hmem
      exact ⟨q, hq, Or.inr (Or.inl (by have := beq_iff_eq.mp hqy; omega))⟩
    -- Even-even square: `t = y - x`, `s = x + y - 236`, `t ≡ s (mod 4)`, `|t| + |s| ≤ 236`
    let t : Int := diagT (x, y)
    let s : Int := diagS (x, y) - 236
    have ht_even : t % 4 = 0 ∨ t % 4 = 2 := by unfold t diagT; omega
    rcases ht_even with h0 | h2
    · by_cases ht : -48 ≤ t ∧ t ≤ 48
      · obtain ⟨q, hq, hqt⟩ := exists_of_all_any _ queens119 diagT q119_T0
          (mem_prog4 (-48) t 25 ht.1 (by omega) (by omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inl hqt))⟩
      · obtain ⟨q, hq, hqs⟩ := exists_of_all_any _ queens119 (fun q => diagS q - 236) q119_S0
          (mem_prog4 (-184) s 93 (by unfold t s diagT diagS at *; omega)
            (by unfold t s diagT diagS at *; omega) (by unfold t s diagT diagS at *; omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inr (by unfold s at hqs; omega)))⟩
    · by_cases ht : -186 ≤ t ∧ t ≤ 186
      · obtain ⟨q, hq, hqt⟩ := exists_of_all_any _ queens119 diagT q119_T2
          (mem_prog4 (-186) t 94 ht.1 (by omega) (by omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inl hqt))⟩
      · obtain ⟨q, hq, hqs⟩ := exists_of_all_any _ queens119 (fun q => diagS q - 236) q119_S2
          (mem_prog4 (-46) s 24 (by unfold t s diagT diagS at *; omega)
            (by unfold t s diagT diagS at *; omega) (by unfold t s diagT diagS at *; omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inr (by unfold s at hqs; omega)))⟩

theorem cover238_mono : Monochromatic cover238 := by
  intro p hp q hq
  have hp' := List.all_eq_true.mp q119_odd p hp
  have hq' := List.all_eq_true.mp q119_odd q hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hp' hq'
  unfold sqColor; omega

/-! ## Neighbouring boards `Q_237` and `Q_239` (Section `sec:construction`) -/

/-- Deleting empty row 0 and column 0 of `D_119` gives a 119-queen cover of `Q_237`. -/
def cover237 : DomSet 237 119 where
  queens := queens119.map (fun q => (q.1 - 1, q.2 - 1))
  nodup := nodup_map_of_inj (nodup_of_isNodup q119_nodup) (fun a ha b hb h => by
    have ha' := List.all_eq_true.mp q119_odd a ha
    have hb' := List.all_eq_true.mp q119_odd b hb
    simp only [Bool.and_eq_true, beq_iff_eq] at ha' hb'
    injection h with h1 h2
    exact Prod.ext (by omega) (by omega))
  card := by rw [List.length_map, q119_len]
  inBounds := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hb := of_decide_eq_true (List.all_eq_true.mp q119_bounds p hp)
    have ho := List.all_eq_true.mp q119_odd p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at ho
    exact ⟨by omega, by omega⟩
  dominates := by
    intro x hx y hy
    obtain ⟨p, hp, hatt⟩ := cover238.dominates (x + 1) (by omega) (y + 1) (by omega)
    have ho := List.all_eq_true.mp q119_odd p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at ho
    refine ⟨(p.1 - 1, p.2 - 1), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    unfold attacks diagT diagS at hatt ⊢
    simp only at hatt ⊢
    omega

/-- Adjoining row/column 238 with a queen at `(238, 238)` gives a 120-queen cover of `Q_239`. -/
def cover239 : DomSet 239 120 where
  queens := (238, 238) :: queens119
  nodup := List.nodup_cons.mpr ⟨fun hmem => by
    have hb := of_decide_eq_true (List.all_eq_true.mp q119_bounds (238, 238) hmem)
    omega, nodup_of_isNodup q119_nodup⟩
  card := by simp [q119_len]
  inBounds := fun q hq => by
    rw [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨by omega, by omega⟩
    · have hb := of_decide_eq_true (List.all_eq_true.mp q119_bounds q hq)
      exact ⟨by omega, by omega⟩
  dominates := by
    intro x hx y hy
    by_cases hbx : x = 238
    · exact ⟨(238, 238), List.mem_cons_self .., Or.inl hbx.symm⟩
    by_cases hby : y = 238
    · exact ⟨(238, 238), List.mem_cons_self .., Or.inr (Or.inl hby.symm)⟩
    obtain ⟨q, hq, hatt⟩ := cover238.dominates x (by omega) y (by omega)
    exact ⟨q, List.mem_cons_of_mem _ hq, hatt⟩

/-! ## The independent 120-queen placement `D_120` on `Q_238` -/

def rows120 : List Nat :=
  [151,  57, 163,  81, 187, 165,  95,  77, 191, 121, 203, 113,  29, 105,  71,  97,  23,
   201,  67,  41,  79, 189, 169,  65,  27,  17, 175,  61, 107,  13,   3, 193, 227, 237,
    55, 205, 199, 185,   7, 217, 157, 123, 179, 229, 195,   5, 129, 103, 145, 111, 219,
   147,  85, 139, 223,  83,  89, 213, 101,  69, 137,  25, 149, 155,  15,  99, 153,  91,
    19, 127,  93, 135, 109, 233,  43,   9,  59, 115, 131,  21, 231,  53,  39,  33, 183,
     1,  11,  45, 235, 225, 207, 177,  63, 221, 211, 173, 119,  49, 159, 197, 171,  37,
   215, 141, 167, 133, 209, 125,  35, 117,  47, 161, 143,  73,  51,  31,  75, 181,  87]

def queens120 : List Coord := (0, 0) :: oddQueens rows120

private theorem q120_len : queens120.length = 120 := by decide
private theorem q120_nodup : isNodup queens120 = true := by decide
private theorem q120_bounds : queens120.all (fun q => decide (q.1 < 238 ∧ q.2 < 238)) = true := by decide
private theorem q120_cols :
    (List.range 119).all (fun i => queens120.any (fun q => q.1 == 2 * i + 1)) = true := by decide
private theorem q120_rows :
    (List.range 119).all (fun i => queens120.any (fun q => q.2 == 2 * i + 1)) = true := by decide
private theorem q120_T0 :
    (prog4 (-48) 25).all (fun t => queens120.any (fun q => diagT q == t)) = true := by decide
private theorem q120_T2 :
    (prog4 (-182) 92).all (fun t => queens120.any (fun q => diagT q == t)) = true := by decide
private theorem q120_S0 :
    (prog4 (-180) 92).all (fun s => queens120.any (fun q => diagS q - 236 == s)) = true := by decide
private theorem q120_S2 :
    (prog4 (-46) 25).all (fun s => queens120.any (fun q => diagS q - 236 == s)) = true := by decide
private theorem q120_ndC : isNodup (queens120.map Prod.fst) = true := by decide
private theorem q120_ndR : isNodup (queens120.map Prod.snd) = true := by decide
private theorem q120_ndT : isNodup (queens120.map diagT) = true := by decide
private theorem q120_ndS : isNodup (queens120.map diagS) = true := by decide

/-- `D_120`: an independent dominating set of 120 queens on `Q_238`. -/
def cover238_indep : DomSet 238 120 where
  queens := queens120
  nodup := nodup_of_isNodup q120_nodup
  card := q120_len
  inBounds := fun q hq => by
    have h := of_decide_eq_true (List.all_eq_true.mp q120_bounds q hq)
    exact h
  dominates := by
    intro x hx y hy
    by_cases hx0 : x = 0
    · exact ⟨(0, 0), List.mem_cons_self .., Or.inl hx0.symm⟩
    by_cases hy0 : y = 0
    · exact ⟨(0, 0), List.mem_cons_self .., Or.inr (Or.inl hy0.symm)⟩
    by_cases hx1 : x % 2 = 1
    · have hmem := List.all_eq_true.mp q120_cols (x / 2) (List.mem_range.mpr (by omega))
      obtain ⟨q, hq, hqx⟩ := List.any_eq_true.mp hmem
      exact ⟨q, hq, Or.inl (by have := beq_iff_eq.mp hqx; omega)⟩
    by_cases hy1 : y % 2 = 1
    · have hmem := List.all_eq_true.mp q120_rows (y / 2) (List.mem_range.mpr (by omega))
      obtain ⟨q, hq, hqy⟩ := List.any_eq_true.mp hmem
      exact ⟨q, hq, Or.inr (Or.inl (by have := beq_iff_eq.mp hqy; omega))⟩
    -- Remaining squares: `x, y ∈ {2, 4, ..., 236}`, `|t| + |s - 2| ≤ 234`
    let t : Int := diagT (x, y)
    let s : Int := diagS (x, y) - 236
    have ht_even : t % 4 = 0 ∨ t % 4 = 2 := by unfold t diagT; omega
    rcases ht_even with h0 | h2
    · by_cases ht : -48 ≤ t ∧ t ≤ 48
      · obtain ⟨q, hq, hqt⟩ := exists_of_all_any _ queens120 diagT q120_T0
          (mem_prog4 (-48) t 25 ht.1 (by omega) (by omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inl hqt))⟩
      · obtain ⟨q, hq, hqs⟩ := exists_of_all_any _ queens120 (fun q => diagS q - 236) q120_S0
          (mem_prog4 (-180) s 92 (by unfold t s diagT diagS at *; omega)
            (by unfold t s diagT diagS at *; omega) (by unfold t s diagT diagS at *; omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inr (by unfold s at hqs; omega)))⟩
    · by_cases ht : -182 ≤ t ∧ t ≤ 182
      · obtain ⟨q, hq, hqt⟩ := exists_of_all_any _ queens120 diagT q120_T2
          (mem_prog4 (-182) t 92 ht.1 (by omega) (by omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inl hqt))⟩
      · obtain ⟨q, hq, hqs⟩ := exists_of_all_any _ queens120 (fun q => diagS q - 236) q120_S2
          (mem_prog4 (-46) s 25 (by unfold t s diagT diagS at *; omega)
            (by unfold t s diagT diagS at *; omega) (by unfold t s diagT diagS at *; omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inr (by unfold s at hqs; omega)))⟩

theorem cover238_indep_independent : Independent cover238_indep :=
  independent_of_nodup_lines cover238_indep
    (nodup_of_isNodup q120_ndC) (nodup_of_isNodup q120_ndR)
    (nodup_of_isNodup q120_ndT) (nodup_of_isNodup q120_ndS)

end HalfBound
