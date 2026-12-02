/-
  Monochromatic half-size covers for the six intermediate equality orders
  `n ∈ {6, 10, 12, 18, 30, 130}` (Weakley 2022, Proposition 21).

  Together with `cover2`, `cover4_mono` (in `Skeleton.lean`) and `cover238`
  (in `Cover238.lean`), this eliminates the external existence assumption
  `External.weakley_p21_exist`, making the existential direction of
  Theorems `thm:mono` and `thm:classification` completely unconditional.

  Every cover is orthodox on odd coordinates `(2i + 1, rows[i])` and is
  verified algebraically from its four mod-4 diagonal progressions (no
  square-by-square brute force).

  Pure Lean 4 core: no Mathlib, no `sorry`, no `native_decide`.
-/
import HalfBound.Board

namespace HalfBound

open QueenDom.BoardCore

private def sProg4 (a : Int) (m : Nat) : List Int :=
  (List.range m).map (fun i : Nat => a + 4 * (i : Int))

private theorem mem_sProg4 (a z : Int) (m : Nat)
    (hlo : a ≤ z) (hhi : z ≤ a + 4 * ((m : Int) - 1)) (hmod : (z - a) % 4 = 0) :
    z ∈ sProg4 a m :=
  List.mem_map.mpr ⟨((z - a) / 4).toNat, List.mem_range.mpr (by omega), by omega⟩

private theorem sExists_of_all_any {α β : Type} [BEq β] [LawfulBEq β]
    (L : List β) (Q : List α) (f : α → β)
    (h : L.all (fun z => Q.any (fun q => f q == z)) = true) {z : β} (hz : z ∈ L) :
    ∃ q ∈ Q, f q = z := by
  obtain ⟨q, hq, hfz⟩ := List.any_eq_true.mp (List.all_eq_true.mp h z hz)
  exact ⟨q, hq, beq_iff_eq.mp hfz⟩

private def sIsNodup {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.any (· == x) && sIsNodup xs

private theorem sNodup_of_isNodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, sIsNodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [sIsNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, sNodup_of_isNodup h.2⟩
    intro hmem
    have : xs.any (· == x) = true := List.any_eq_true.mpr ⟨x, hmem, beq_self_eq_true x⟩
    rw [this] at h
    cases h.1

private def sOddQueens (rows : List Nat) : List Coord :=
  (List.range rows.length).zipWith (fun i r => (2 * i + 1, r)) rows

/-- Unified algebraic builder for an orthodox odd-coordinate `HalfCover (2 * k)`
whose shifted diagonal labels cover four symmetric mod-4 progressions.
For `k` odd (`M = 2k - 2 ≡ 0 mod 4`), `t ≡ s (mod 4)`, so we require
`t0 + s0 + 4 ≥ M` and `t2 + s2 + 4 ≥ M`.
For `k` even (`M ≡ 2 mod 4`), `t ≢ s (mod 4)`, so we require
`t0 + s2 + 4 ≥ M` and `t2 + s0 + 4 ≥ M`. -/
private def mkOddHalfCover (k : Nat) (rows : List Nat)
    (t0 t2 s0 s2 : Int) (cT0 cT2 cS0 cS2 : Nat)
    (hLen : (sOddQueens rows).length = k)
    (hNd : sIsNodup (sOddQueens rows) = true)
    (hBnd : (sOddQueens rows).all (fun q => decide (q.1 < 2 * k ∧ q.2 < 2 * k)) = true)
    (hCols : (List.range k).all (fun i => (sOddQueens rows).any (fun q => q.1 == 2 * i + 1)) = true)
    (hRows : (List.range k).all (fun i => (sOddQueens rows).any (fun q => q.2 == 2 * i + 1)) = true)
    (hT0 : (sProg4 (-t0) cT0).all (fun t => (sOddQueens rows).any (fun q => diagT q == t)) = true)
    (hT2 : (sProg4 (-t2) cT2).all (fun t => (sOddQueens rows).any (fun q => diagT q == t)) = true)
    (hS0 : (sProg4 (-s0) cS0).all
      (fun s => (sOddQueens rows).any (fun q => diagS q - (2 * k - 2 : Int) == s)) = true)
    (hS2 : (sProg4 (-s2) cS2).all
      (fun s => (sOddQueens rows).any (fun q => diagS q - (2 * k - 2 : Int) == s)) = true)
    (ht0m : t0 % 4 = 0) (ht0c : 2 * t0 = 4 * ((cT0 : Int) - 1))
    (ht2m : t2 % 4 = 2) (ht2c : 2 * t2 = 4 * ((cT2 : Int) - 1))
    (hs0m : s0 % 4 = 0) (hs0c : 2 * s0 = 4 * ((cS0 : Int) - 1))
    (hs2m : s2 % 4 = 2) (hs2c : 2 * s2 = 4 * ((cS2 : Int) - 1))
    (hCov : (k % 2 = 1 ∧ 2 * (k : Int) - 2 ≤ t0 + s0 + 4 ∧ 2 * (k : Int) - 2 ≤ t2 + s2 + 4) ∨
            (k % 2 = 0 ∧ 2 * (k : Int) - 2 ≤ t0 + s2 + 4 ∧ 2 * (k : Int) - 2 ≤ t2 + s0 + 4)) :
    HalfCover (2 * k) where
  queens := sOddQueens rows
  nodup := sNodup_of_isNodup hNd
  card := by simpa [show 2 * k / 2 = k by omega] using hLen
  inBounds := fun q hq => by
    have h := of_decide_eq_true (List.all_eq_true.mp hBnd q hq)
    exact h
  dominates := by
    intro x hx y hy
    by_cases hx1 : x % 2 = 1
    · have hmem := List.all_eq_true.mp hCols (x / 2) (List.mem_range.mpr (by omega))
      obtain ⟨q, hq, hqx⟩ := List.any_eq_true.mp hmem
      exact ⟨q, hq, Or.inl (by have := beq_iff_eq.mp hqx; omega)⟩
    by_cases hy1 : y % 2 = 1
    · have hmem := List.all_eq_true.mp hRows (y / 2) (List.mem_range.mpr (by omega))
      obtain ⟨q, hq, hqy⟩ := List.any_eq_true.mp hmem
      exact ⟨q, hq, Or.inr (Or.inl (by have := beq_iff_eq.mp hqy; omega))⟩
    let M : Int := 2 * (k : Int) - 2
    let t : Int := diagT (x, y)
    let s : Int := diagS (x, y) - M
    have ht_even : t % 4 = 0 ∨ t % 4 = 2 := by unfold t diagT; omega
    rcases ht_even with h0 | h2
    · by_cases ht : -t0 ≤ t ∧ t ≤ t0
      · obtain ⟨q, hq, hqt⟩ := sExists_of_all_any _ _ diagT hT0
          (mem_sProg4 (-t0) t cT0 ht.1 (by omega) (by omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inl hqt))⟩
      · rcases hCov with ⟨hk1, hB0, _⟩ | ⟨hk0, hB0, _⟩
        · obtain ⟨q, hq, hqs⟩ := sExists_of_all_any _ _ (fun q => diagS q - M) hS0
            (mem_sProg4 (-s0) s cS0 (by unfold t s M diagT diagS at *; omega)
              (by unfold t s M diagT diagS at *; omega)
              (by unfold t s M diagT diagS at *; omega))
          exact ⟨q, hq, Or.inr (Or.inr (Or.inr (by unfold s at hqs; omega)))⟩
        · obtain ⟨q, hq, hqs⟩ := sExists_of_all_any _ _ (fun q => diagS q - M) hS2
            (mem_sProg4 (-s2) s cS2 (by unfold t s M diagT diagS at *; omega)
              (by unfold t s M diagT diagS at *; omega)
              (by unfold t s M diagT diagS at *; omega))
          exact ⟨q, hq, Or.inr (Or.inr (Or.inr (by unfold s at hqs; omega)))⟩
    · by_cases ht : -t2 ≤ t ∧ t ≤ t2
      · obtain ⟨q, hq, hqt⟩ := sExists_of_all_any _ _ diagT hT2
          (mem_sProg4 (-t2) t cT2 ht.1 (by omega) (by omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inl hqt))⟩
      · rcases hCov with ⟨hk1, _, hB2⟩ | ⟨hk0, _, hB2⟩
        · obtain ⟨q, hq, hqs⟩ := sExists_of_all_any _ _ (fun q => diagS q - M) hS2
            (mem_sProg4 (-s2) s cS2 (by unfold t s M diagT diagS at *; omega)
              (by unfold t s M diagT diagS at *; omega)
              (by unfold t s M diagT diagS at *; omega))
          exact ⟨q, hq, Or.inr (Or.inr (Or.inr (by unfold s at hqs; omega)))⟩
        · obtain ⟨q, hq, hqs⟩ := sExists_of_all_any _ _ (fun q => diagS q - M) hS0
            (mem_sProg4 (-s0) s cS0 (by unfold t s M diagT diagS at *; omega)
              (by unfold t s M diagT diagS at *; omega)
              (by unfold t s M diagT diagS at *; omega))
          exact ⟨q, hq, Or.inr (Or.inr (Or.inr (by unfold s at hqs; omega)))⟩

private theorem mono_of_all_odd {n k : Nat} {D : DomSet n k}
    (hodd : D.queens.all (fun q => q.1 % 2 == 1 && q.2 % 2 == 1) = true) :
    Monochromatic D := by
  intro p hp q hq
  have hp' := List.all_eq_true.mp hodd p hp
  have hq' := List.all_eq_true.mp hodd q hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hp' hq'
  unfold sqColor; omega

/-! ## The six covers: orders 6, 10, 12, 18, 30, 130 -/

def rows6 : List Nat := [3, 1, 5]
def cover6 : HalfCover 6 :=
  mkOddHalfCover 3 rows6 0 2 0 (-2) 1 2 1 0
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (Or.inl ⟨by omega, by omega, by omega⟩)
theorem cover6_mono : Monochromatic cover6 := mono_of_all_odd (by decide)

def rows10 : List Nat := [7, 1, 5, 9, 3]
def cover10 : HalfCover 10 :=
  mkOddHalfCover 5 rows10 0 6 4 (-2) 1 4 3 0
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (Or.inl ⟨by omega, by omega, by omega⟩)
theorem cover10_mono : Monochromatic cover10 := mono_of_all_odd (by decide)

def rows12 : List Nat := [3, 9, 5, 1, 7, 11]
def cover12 : HalfCover 12 :=
  mkOddHalfCover 6 rows12 0 6 0 6 1 4 1 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (Or.inr ⟨by omega, by omega, by omega⟩)
theorem cover12_mono : Monochromatic cover12 := mono_of_all_odd (by decide)

def rows18 : List Nat := [5, 15, 13, 3, 7, 11, 1, 17, 9]
def cover18 : HalfCover 18 :=
  mkOddHalfCover 9 rows18 12 2 0 10 7 2 1 6
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (Or.inl ⟨by omega, by omega, by omega⟩)
theorem cover18_mono : Monochromatic cover18 := mono_of_all_odd (by decide)

def rows30 : List Nat := [15, 5, 23, 29, 3, 9, 17, 11, 27, 25, 21, 1, 7, 13, 19]
def cover30 : HalfCover 30 :=
  mkOddHalfCover 15 rows30 4 22 20 2 3 12 11 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (Or.inl ⟨by omega, by omega, by omega⟩)
theorem cover30_mono : Monochromatic cover30 := mono_of_all_odd (by decide)

def rows130 : List Nat :=
  [ 85,  27,  97,  87,  45,  23,  65,  59, 117,  95,  89,  15,  41, 123,  29,  39,  17,
     7, 125,  99, 105,  19,   1, 119,  75, 107,  63,  73,  51,  81,  43,  49,  55,  69,
    83,  77,   9, 115, 109,  53, 129,  61,  13,   3,  37, 111, 121,  35,  21,  31,   5,
    91, 101,  71, 113,  11,  57,  67,  25,  79,  33, 103,  93,  47, 127]
def cover130 : HalfCover 130 :=
  mkOddHalfCover 65 rows130 100 26 24 98 51 14 13 50
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (Or.inl ⟨by omega, by omega, by omega⟩)
theorem cover130_mono : Monochromatic cover130 := mono_of_all_odd (by decide)

end HalfBound
