import HalfBound.Binomial
import HalfBound.Moments

/-!
# Equality of Variances on Even Square Grids (`Lemma~\ref{lem:even-square-variance}`)

Formalizes Section 8 (`paper/half-bound/even-square-variance.tex`, `Lemma~\ref{lem:even-square-variance}`):
if `g ≥ 4` is even and a `g × g` grid `X × Y` (`X.Nodup`, `Y.Nodup`) is covered by `g` difference
and `g` sum diagonal occurrences `D, S`, then in centred coordinates (`sumInt X = sumInt Y = 0`),
`((sumInt S)² - (sumInt D)²) * (sumSq X - sumSq Y) = 0`,
and in general coordinates (zero fractions):
`((sumInt S - sumInt Y - sumInt X)² - (sumInt D - sumInt Y + sumInt X)²) * (g * (sumSq X - sumSq Y) - ((sumInt X)² - (sumInt Y)²)) = 0`.
-/

namespace HalfBound.EvenSquareVariance

open QueenDom.BoardCore
open QueenDom.GridNullstellensatz
open HalfBound.Binomial
open HalfBound.Moments

/-! ## Elementary symmetric polynomials and root-product expansion -/

/-- The `k`-th elementary symmetric polynomial of a list of integers. -/
def elemSym : List Int → Nat → Int
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | a :: as, k + 1 => elemSym as (k + 1) + a * elemSym as k

theorem elemSym_zero (L : List Int) : elemSym L 0 = 1 := by
  cases L <;> rfl

theorem elemSym_gt : ∀ (L : List Int) (k : Nat), L.length < k → elemSym L k = 0 := by
  intro L
  induction L with
  | nil => intro k hk; cases k with | zero => omega | succ k' => rfl
  | cons a as ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k' =>
      simp only [elemSym, List.length_cons] at hk ⊢
      rw [ih (k' + 1) (by omega), ih k' (by omega)]; simp

theorem elemSym_one (L : List Int) : elemSym L 1 = sumInt L := by
  induction L with
  | nil => rfl
  | cons a as ih => simp only [elemSym, elemSym_zero, sumInt, ih]; omega

theorem elemSym_two (L : List Int) : 2 * elemSym L 2 = sumInt L * sumInt L - sumSq L := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [sumSq] at ih
    simp only [elemSym, elemSym_one, sumInt, sumSq, List.map_cons]
    have h1 : 2 * (elemSym as 2 + a * sumInt as) = 2 * elemSym as 2 + 2 * a * sumInt as := by grind
    rw [h1, ih]; grind

theorem elemSym_cons_two (a : Int) (L : List Int) :
    elemSym (a :: L) 2 = elemSym L 2 + a * sumInt L := by
  simp only [elemSym, elemSym_one]

/-- Monic root-product expansion:
`∏_{r ∈ L} (t - r) = ∑_{k=0}^{|L|} (-1)^k * elemSym L k * t^{|L| - k}`. -/
theorem prod_sub_expand (L : List Int) (t : Int) :
    prodInt (L.map (fun r => t - r)) =
      sumInt ((List.range (L.length + 1)).map (fun k => (-1 : Int) ^ k * elemSym L k * t ^ (L.length - k))) := by
  induction L with
  | nil => simp [prodInt, sumInt, elemSym]
  | cons a as ih =>
    simp only [List.map_cons, prodInt, ih, List.length_cons]
    let m := as.length
    have hmul : ∀ (c : Int) (l : List Int), c * sumInt l = sumInt (l.map (c * ·)) := by
      intro c l; induction l with
      | nil => simp [sumInt]
      | cons x xs ihx => simp only [List.map_cons, sumInt, ihx, Int.mul_add]
    have hadd : ∀ (n : Nat) (f g : Nat → Int),
        sumInt ((List.range n).map f) + sumInt ((List.range n).map g) =
        sumInt ((List.range n).map (fun k => f k + g k)) := by
      intro n f g; induction n with
      | zero => rfl
      | succ n ihn =>
        simp only [List.range_succ, List.map_append, List.map_singleton, sumInt_append, sumInt, Int.add_zero]
        omega
    have hsplit : (t - a) * sumInt ((List.range (m + 1)).map (fun k => (-1 : Int) ^ k * elemSym as k * t ^ (m - k))) =
        sumInt ((List.range (m + 1)).map (fun k => (-1 : Int) ^ k * elemSym as k * t ^ (m + 1 - k))) +
        sumInt ((List.range (m + 1)).map (fun k => (-1 : Int) ^ (k + 1) * (a * elemSym as k) * t ^ (m - k))) := by
      rw [Int.sub_mul, hmul t, hmul a, List.map_map, List.map_map]
      have h1 : (List.range (m + 1)).map ((t * ·) ∘ (fun k => (-1 : Int) ^ k * elemSym as k * t ^ (m - k))) =
          (List.range (m + 1)).map (fun k => (-1 : Int) ^ k * elemSym as k * t ^ (m + 1 - k)) := by
        apply List.map_congr_left; intro k hk
        rw [List.mem_range] at hk
        simp only [Function.comp_def]
        have e : m + 1 - k = (m - k) + 1 := by omega
        rw [e, Int.pow_succ]; grind
      have h2 : sumInt ((List.range (m + 1)).map ((a * ·) ∘ (fun k => (-1 : Int) ^ k * elemSym as k * t ^ (m - k)))) =
          - sumInt ((List.range (m + 1)).map (fun k => (-1 : Int) ^ (k + 1) * (a * elemSym as k) * t ^ (m - k))) := by
        have hneg : ∀ l : List Int, -sumInt l = sumInt (l.map (-·)) := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ihx => simp only [List.map_cons, sumInt, ← ihx]; omega
        rw [hneg, List.map_map]
        congr 1; apply List.map_congr_left; intro k _
        simp only [Function.comp_def, Int.pow_succ]; grind
      rw [h1, h2]; omega
    rw [hsplit]
    -- Reindex the second sum from `k = 0..m` to `j = k + 1 = 1..m+1` and add `k = 0` term!
    have hshift : ∀ (n : Nat) (f : Nat → Int),
        sumInt ((List.range (n + 1)).map f) =
        f 0 + sumInt ((List.range n).map (fun k => f (k + 1))) := by
      intro n f; induction n with
      | zero => simp [sumInt]
      | succ n ihn =>
        rw [List.range_succ, List.map_append, List.map_singleton, sumInt_append, sumInt, sumInt,
            Int.add_zero, ihn, List.range_succ, List.map_append, List.map_singleton, sumInt_append,
            sumInt, sumInt, Int.add_zero]
        omega
    -- Rewrite LHS first sum: add 0 at `k = m + 1`
    have hlhs1 : sumInt ((List.range (m + 1)).map (fun k => (-1 : Int) ^ k * elemSym as k * t ^ (m + 1 - k))) =
        sumInt ((List.range (m + 2)).map (fun k => (-1 : Int) ^ k * elemSym as k * t ^ (m + 1 - k))) := by
      symm
      rw [List.range_succ, List.map_append, List.map_singleton, sumInt_append, sumInt, sumInt,
          elemSym_gt as (m + 1) (by omega)]
      simp
    rw [hlhs1, hshift (m + 1), hshift (m + 1)]
    simp only [Int.pow_zero, elemSym_zero, Int.one_mul, Nat.sub_zero, elemSym]
    -- Match the `m + 1`-element tail sums term-by-term!
    have htail :
        sumInt ((List.range (m + 1)).map (fun k => (-1 : Int) ^ (k + 1) * elemSym as (k + 1) * t ^ (m + 1 - (k + 1)))) +
        sumInt ((List.range (m + 1)).map (fun k => (-1 : Int) ^ (k + 1) * (a * elemSym as k) * t ^ (m - k))) =
        sumInt ((List.range (m + 1)).map (fun k => (-1 : Int) ^ (k + 1) * elemSym (a :: as) (k + 1) * t ^ (m + 1 - (k + 1)))) := by
      rw [hadd]
      congr 1; apply List.map_congr_left; intro k _
      have e : m + 1 - (k + 1) = m - k := by omega
      rw [e]; simp only [elemSym]; grind
    rw [Int.add_assoc, htail]; rfl

/-! ## Bilinear expansion of `wSum2 pA pB (diagLinePoly D S)` -/

private theorem wSum2_zero_of_all (pA pB : List (Int × Int)) (F : Int → Int → Int)
    (hF : ∀ p ∈ pA, ∀ q ∈ pB, F p.1 q.1 = 0) : wSum2 pA pB F = 0 := by
  unfold wSum2
  apply wSum_zero
  intro p hp
  apply wSum_zero
  intro q hq
  exact hF p hp q hq

/-- `wSum2` of a double `List.range` sum commutes with the double sum. -/
private theorem wSum2_sumRange (pA pB : List (Int × Int)) (n : Nat) (F : Nat → Int → Int → Int) :
    wSum2 pA pB (fun a b => sumInt ((List.range n).map (fun k => F k a b))) =
      sumInt ((List.range n).map (fun k => wSum2 pA pB (F k))) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.map_nil, sumInt]
    exact wSum2_zero_of_all pA pB _ (fun _ _ _ _ => rfl)
  | succ n ih =>
    have hfn : (fun a b => sumInt ((List.range (n + 1)).map (fun k => F k a b))) =
        (fun a b => sumInt ((List.range n).map (fun k => F k a b)) + F n a b) := by
      funext a b
      simp only [List.range_succ, List.map_append, List.map_singleton, sumInt_append, sumInt, Int.add_zero]
    rw [hfn, wSum2_add, ih, List.range_succ, List.map_append, List.map_singleton, sumInt_append,
        sumInt, sumInt, Int.add_zero]

private theorem sumInt_all_zero_esv {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ a ∈ l, f a = 0) : sumInt (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, sumInt, hf a (List.mem_cons_self ..),
      ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)), Int.add_zero]

private theorem wSum2_prod_mono (pA pB : List (Int × Int)) (d s : Nat) :
    wSum2 pA pB (fun a b => (b - a) ^ d * (b + a) ^ s) =
      sumInt ((List.range (d + s + 1)).map (fun k : Nat =>
        bCoeff d s (k : Int) * wSum pA (· ^ k) * wSum pB (· ^ (d + s - k)))) := by
  have hfn : (fun a b => (b - a) ^ d * (b + a) ^ s) =
      (fun a b => sumInt ((List.range (d + s + 1)).map (fun k : Nat =>
        bCoeff d s (k : Int) * (a ^ k * b ^ (d + s - k))))) := by
    funext a b; exact binomial_poly_expand d s a b
  rw [hfn, wSum2_sumRange]
  congr 1; apply List.map_congr_left; intro k _
  rw [wSum2_const_mul, wSum2_sep, Int.mul_assoc]

/-- Exact expansion of `wSum2 pA pB (diagLinePoly D S)` in elementary symmetric polynomials
of `D` and `S`. -/
theorem wSum2_diagLinePoly_expand (pA pB : List (Int × Int)) (D S : List Int) (M : Nat)
    (hD : D.length = M) (hS : S.length = M) :
    wSum2 pA pB (diagLinePoly D S) =
      sumInt ((List.range (M + 1)).map (fun p =>
        sumInt ((List.range (M + 1)).map (fun q =>
          (-1 : Int) ^ (p + q) * elemSym D p * elemSym S q *
          wSum2 pA pB (fun a b => (b - a) ^ (M - p) * (b + a) ^ (M - q)))))) := by
  have hmul : ∀ (c : Int) (l : List Int), c * sumInt l = sumInt (l.map (c * ·)) := by
    intro c l; induction l with
    | nil => simp [sumInt]
    | cons x xs ihx => simp only [List.map_cons, sumInt, ihx, Int.mul_add]
  have hmul_r : ∀ (l : List Int) (c : Int), sumInt l * c = sumInt (l.map (· * c)) := by
    intro l c; rw [Int.mul_comm, hmul]; congr 1; apply List.map_congr_left; intro x _; exact Int.mul_comm ..
  have hfn : diagLinePoly D S =
      (fun a b => sumInt ((List.range (M + 1)).map (fun p =>
        sumInt ((List.range (M + 1)).map (fun q =>
          ((-1 : Int) ^ (p + q) * elemSym D p * elemSym S q) *
          ((b - a) ^ (M - p) * (b + a) ^ (M - q))))))) := by
    funext a b
    unfold diagLinePoly
    rw [prod_sub_expand D (b - a), prod_sub_expand S (b + a), hD, hS]
    rw [hmul_r, List.map_map]
    congr 1; apply List.map_congr_left; intro p _
    simp only [Function.comp_def, hmul, List.map_map]
    congr 1; apply List.map_congr_left; intro q _
    simp only [Int.pow_add]; grind
  rw [hfn, wSum2_sumRange]
  congr 1; apply List.map_congr_left; intro p _
  rw [wSum2_sumRange]
  congr 1; apply List.map_congr_left; intro q _
  exact wSum2_const_mul pA pB _ _

/-! ## Binomial coefficient lemmas for even `g ≥ 4` -/

private theorem neg_one_pow_odd (n : Nat) (hn : n % 2 = 1) : (-1 : Int) ^ n = -1 := by
  have h : ∀ m : Nat, (-1 : Int) ^ (2 * m + 1) = -1 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Int.pow_add, ih]; decide
  rw [show n = 2 * (n / 2) + 1 by omega]; exact h (n / 2)

private theorem prodInt_zero_of_zero_mem_esv (l : List Int) (h : (0 : Int) ∈ l) : prodInt l = 0 := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons x xs ih =>
    simp only [prodInt]
    rcases List.mem_cons.mp h with rfl | hxs
    · exact Int.zero_mul _
    · rw [ih hxs, Int.mul_zero]

private theorem chooseNat_pos_esv : ∀ (n k : Nat), k ≤ n → 0 < chooseNat n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have h0 : k = 0 := by omega
    rw [h0]; simp [chooseNat]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [chooseNat]
    | succ k' =>
      by_cases h : k' < n
      · simp only [chooseNat]
        have h1 := ih k' (by omega)
        have h2 := ih (k' + 1) (by omega)
        omega
      · have hkeq : k' = n := by omega
        rw [hkeq]; simp only [chooseNat]
        have h1 := ih n (Nat.le_refl n); omega

/-- For even `g = 2*h ≥ 4`: `bCoeff (g - 2) g (g - 1) ≠ 0`. -/
private theorem bCoeff_step2_ne_zero (h : Nat) (hh : 2 ≤ h) :
    bCoeff (2 * h - 2) (2 * h) (2 * h - 1 : Nat) ≠ 0 := by
  have h1 := bCoeff_succ_right (2 * h - 2) (2 * h - 1) (2 * h - 1 : Nat)
  have h2 := bCoeff_succ_right (2 * h - 2) (2 * h - 2) (2 * h - 1 : Nat)
  have h3 := bCoeff_succ_right (2 * h - 2) (2 * h - 2) ((2 * h - 1 : Nat) - 1)
  rw [show (2 * h - 1) + 1 = 2 * h by omega] at h1
  rw [show (2 * h - 2) + 1 = 2 * h - 1 by omega] at h2 h3
  have ho1 : bCoeff (2 * h - 2) (2 * h - 2) (2 * h - 1 : Nat) = 0 := by
    have := bCoeff_diag_odd (2 * h - 2) (h - 1)
    rw [show 2 * (h - 1) + 1 = 2 * h - 1 by omega] at this
    exact this
  have ho2 : bCoeff (2 * h - 2) (2 * h - 2) (((2 * h - 1 : Nat) : Int) - 1 - 1) = 0 := by
    have := bCoeff_diag_odd (2 * h - 2) (h - 2)
    have e : (((2 * h - 1 : Nat) : Int) - 1 - 1) = ((2 * (h - 2) + 1 : Nat) : Int) := by omega
    rw [e]; exact this
  have hev : bCoeff (2 * h - 2) (2 * h - 2) (((2 * h - 1 : Nat) : Int) - 1) =
      (-1 : Int) ^ (h - 1) * (chooseNat (2 * h - 2) (h - 1) : Int) := by
    have := bCoeff_diag_even (2 * h - 2) (h - 1)
    have e : (((2 * h - 1 : Nat) : Int) - 1) = ((2 * (h - 1) : Nat) : Int) := by omega
    rw [e]; exact this
  have hval : bCoeff (2 * h - 2) (2 * h) (2 * h - 1 : Nat) =
      2 * ((-1 : Int) ^ (h - 1) * (chooseNat (2 * h - 2) (h - 1) : Int)) := by omega
  rw [hval]
  have hcpos := chooseNat_pos_esv (2 * h - 2) (h - 1) (by omega)
  have hsign : (-1 : Int) ^ (h - 1) = 1 ∨ (-1 : Int) ^ (h - 1) = -1 := by
    induction (h - 1) with
    | zero => left; rfl
    | succ m ihm =>
      rw [Int.pow_succ]; rcases ihm with h' | h' <;> rw [h'] <;> omega
  rcases hsign with hs | hs <;> rw [hs] <;> omega

/-- For even `g = 2*h ≥ 4`: `bCoeff (g - 1) (g + 1) (g - 1) ≠ 0`. -/
private theorem bCoeff_plus2_ne_zero (h : Nat) (hh : 2 ≤ h) :
    bCoeff (2 * h - 1) (2 * h + 1) (2 * h - 1 : Nat) ≠ 0 := by
  have h1 := bCoeff_succ_right (2 * h - 1) (2 * h) (2 * h - 1 : Nat)
  have h2 := bCoeff_succ_right (2 * h - 1) (2 * h - 1) (2 * h - 1 : Nat)
  have h3 := bCoeff_succ_right (2 * h - 1) (2 * h - 1) ((2 * h - 1 : Nat) - 1)
  rw [show (2 * h - 1) + 1 = 2 * h by omega] at h2 h3
  have ho1 : bCoeff (2 * h - 1) (2 * h - 1) (2 * h - 1 : Nat) = 0 := by
    have := bCoeff_diag_odd (2 * h - 1) (h - 1)
    rw [show 2 * (h - 1) + 1 = 2 * h - 1 by omega] at this
    exact this
  have ho2 : bCoeff (2 * h - 1) (2 * h - 1) (((2 * h - 1 : Nat) : Int) - 1 - 1) = 0 := by
    have := bCoeff_diag_odd (2 * h - 1) (h - 2)
    have e : (((2 * h - 1 : Nat) : Int) - 1 - 1) = ((2 * (h - 2) + 1 : Nat) : Int) := by omega
    rw [e]; exact this
  have hev : bCoeff (2 * h - 1) (2 * h - 1) (((2 * h - 1 : Nat) : Int) - 1) =
      (-1 : Int) ^ (h - 1) * (chooseNat (2 * h - 1) (h - 1) : Int) := by
    have := bCoeff_diag_even (2 * h - 1) (h - 1)
    have e : (((2 * h - 1 : Nat) : Int) - 1) = ((2 * (h - 1) : Nat) : Int) := by omega
    rw [e]; exact this
  have hval : bCoeff (2 * h - 1) (2 * h + 1) (2 * h - 1 : Nat) =
      2 * ((-1 : Int) ^ (h - 1) * (chooseNat (2 * h - 1) (h - 1) : Int)) := by omega
  rw [hval]
  have hcpos := chooseNat_pos_esv (2 * h - 1) (h - 1) (by omega)
  have hsign : (-1 : Int) ^ (h - 1) = 1 ∨ (-1 : Int) ^ (h - 1) = -1 := by
    induction (h - 1) with
    | zero => left; rfl
    | succ m ihm =>
      rw [Int.pow_succ]; rcases ihm with h' | h' <;> rw [h'] <;> omega
  rcases hsign with hs | hs <;> rw [hs] <;> omega

/-- For even `g ≥ 4`: `bCoeff (g - 3) (g + 1) (g - 1) = 0` by odd-order reversal symmetry. -/
private theorem bCoeff_fourth_zero (g : Nat) (hg4 : 4 ≤ g) (hgev : g % 2 = 0) :
    bCoeff (g - 3) (g + 1) (g - 1 : Nat) = 0 := by
  have hrev := bCoeff_rev (g - 3) (g + 1) (g - 1 : Nat)
  have e : ((g - 3 : Nat) : Int) + ((g + 1 : Nat) : Int) - ((g - 1 : Nat) : Int) = ((g - 1 : Nat) : Int) := by omega
  rw [e] at hrev
  have hneg : (-1 : Int) ^ (g - 3) = -1 := neg_one_pow_odd (g - 3) (by omega)
  rw [hneg] at hrev; omega

/-! ## Helper: vanishing of `wSum2 pA pB ((b - a)^d * (b + a)^s)` on centred weights -/

private theorem wSum2_zero_of_lt (pA pB : List (Int × Int)) (g d s : Nat)
    (hA_lo : ∀ k < g - 1, wSum pA (· ^ k) = 0)
    (hB_lo : ∀ k < g - 1, wSum pB (· ^ k) = 0)
    (hds : d + s < 2 * g - 2) :
    wSum2 pA pB (fun a b => (b - a) ^ d * (b + a) ^ s) = 0 := by
  rw [wSum2_prod_mono]
  apply sumInt_all_zero_esv
  intro k hk; rw [List.mem_range] at hk
  by_cases h1 : k < g - 1
  · rw [hA_lo k h1]; simp
  · rw [hB_lo (d + s - k) (by omega)]; simp

private theorem wSum2_eq_2g_sub_2 (pA pB : List (Int × Int)) (g d s : Nat) (hg : 2 ≤ g)
    (hA_lo : ∀ k < g - 1, wSum pA (· ^ k) = 0)
    (hB_lo : ∀ k < g - 1, wSum pB (· ^ k) = 0)
    (hds : d + s = 2 * g - 2) :
    wSum2 pA pB (fun a b => (b - a) ^ d * (b + a) ^ s) =
      bCoeff d s (g - 1 : Nat) * wSum pA (· ^ (g - 1)) * wSum pB (· ^ (g - 1)) := by
  rw [wSum2_prod_mono]
  have hsingle : ∀ (l : List Nat) (f : Nat → Int) (a : Nat),
      l.Nodup → a ∈ l → (∀ b ∈ l, b ≠ a → f b = 0) → sumInt (l.map f) = f a := by
    intro l f a hnd ha hz
    induction l with
    | nil => exact absurd ha List.not_mem_nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, sumInt]
      by_cases hxa : x = a
      · subst hxa
        rw [sumInt_all_zero_esv xs f (fun b hb => hz b (List.mem_cons_of_mem _ hb) (fun h => hnd.1 (h ▸ hb))), Int.add_zero]
      · rw [hz x (List.mem_cons_self ..) hxa, Int.zero_add,
            ih hnd.2 ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa)) (fun b hb hba => hz b (List.mem_cons_of_mem _ hb) hba)]
  rw [hsingle _ _ (g - 1) List.nodup_range (List.mem_range.mpr (by omega))]
  · rw [show d + s - (g - 1) = g - 1 by omega]
  · intro k hk hne; rw [List.mem_range] at hk
    by_cases h1 : k < g - 1
    · rw [hA_lo k h1]; simp
    · rw [hB_lo (d + s - k) (by omega)]; simp

private theorem wSum2_zero_of_2g_sub_1 (pA pB : List (Int × Int)) (g d s : Nat) (hg : 2 ≤ g)
    (hA_lo : ∀ k < g - 1, wSum pA (· ^ k) = 0)
    (hA_g : wSum pA (· ^ g) = 0)
    (hB_lo : ∀ k < g - 1, wSum pB (· ^ k) = 0)
    (hB_g : wSum pB (· ^ g) = 0)
    (hds : d + s = 2 * g - 1) :
    wSum2 pA pB (fun a b => (b - a) ^ d * (b + a) ^ s) = 0 := by
  rw [wSum2_prod_mono]
  apply sumInt_all_zero_esv
  intro k hk; rw [List.mem_range] at hk
  by_cases h1 : k < g - 1
  · rw [hA_lo k h1]; simp
  · by_cases h2 : k = g - 1
    · rw [h2, show d + s - (g - 1) = g by omega, hB_g]; simp
    · by_cases h3 : k = g
      · rw [h3, hA_g]; simp
      · rw [hB_lo (d + s - k) (by omega)]; simp

private theorem wSum2_zero_diag_even_deg (pA pB : List (Int × Int)) (g p : Nat)
    (hg4 : 4 ≤ g) (hgev : g % 2 = 0) (hp : p = g ∨ p = g + 1)
    (hA_lo : ∀ k < g - 1, wSum pA (· ^ k) = 0)
    (hA_g : wSum pA (· ^ g) = 0)
    (hB_lo : ∀ k < g - 1, wSum pB (· ^ k) = 0)
    (hB_g : wSum pB (· ^ g) = 0) :
    wSum2 pA pB (fun a b => (b - a) ^ p * (b + a) ^ p) = 0 := by
  rw [wSum2_prod_mono]
  apply sumInt_all_zero_esv
  intro k hk; rw [List.mem_range] at hk
  by_cases hodd : k % 2 = 1
  · have h0 : bCoeff p p k = 0 := by
      have := bCoeff_diag_odd p (k / 2)
      rw [show 2 * (k / 2) + 1 = k by omega] at this
      exact this
    rw [h0]; simp
  · -- `k` is even!
    by_cases h1 : k < g - 1
    · rw [hA_lo k h1]; simp
    · by_cases h2 : k = g
      · rw [h2, hA_g]; simp
      · -- Since `g` and `k` are both even and `k ≥ g - 1` and `k ≠ g`, we have `k ≥ g + 2`!
        have hk_ge : g + 2 ≤ k := by omega
        rcases hp with hp1 | hp1
        · rw [hp1, hB_lo (g + g - k) (by omega)]; simp
        · rw [hp1]
          by_cases hk2 : k = g + 2
          · rw [hk2, show g + 1 + (g + 1) - (g + 2) = g by omega, hB_g]; simp
          · rw [hB_lo (g + 1 + (g + 1) - k) (by omega)]; simp

/-! ## Main Theorem: `Lemma~\ref{lem:even-square-variance}` -/

/-- **Centred Equality of Variances (`Lemma~\ref{lem:even-square-variance}`)**:
for even `g ≥ 4`, a `g × g` centred grid `X × Y` (`sumInt X = sumInt Y = 0`, `X.Nodup`, `Y.Nodup`)
covered by `g` difference labels `D` and `g` sum labels `S` satisfies:
`((sumInt S)² - (sumInt D)²) * (sumSq X - sumSq Y) = 0`. -/
theorem even_square_variance_centred (X Y D S : List Int) (g : Nat)
    (hg4 : 4 ≤ g) (hgev : g % 2 = 0)
    (hXlen : X.length = g) (hYlen : Y.length = g)
    (hDlen : D.length = g) (hSlen : S.length = g)
    (hXnd : X.Nodup) (hYnd : Y.Nodup)
    (hX0 : sumInt X = 0) (hY0 : sumInt Y = 0)
    (hcov : ∀ x ∈ X, ∀ y ∈ Y, (y - x) ∈ D ∨ (y + x) ∈ S) :
    (sumInt S * sumInt S - sumInt D * sumInt D) * (sumSq X - sumSq Y) = 0 := by
  have hXne : X ≠ [] := by intro h; rw [h] at hXlen; simp at hXlen; omega
  have hYne : Y ≠ [] := by intro h; rw [h] at hYlen; simp at hYlen; omega
  obtain ⟨pA, hAsupp, hAlo, hAtop, hAnext, hA2⟩ := exists_lagrange_weights'' X hXne hXnd
  obtain ⟨pB, hBsupp, hBlo, hBtop, hBnext, hB2⟩ := exists_lagrange_weights'' Y hYne hYnd
  let cX := vandermonde X
  let cY := vandermonde Y
  have hcX : cX ≠ 0 := vandermonde_ne_zero hXnd
  have hcY : cY ≠ 0 := vandermonde_ne_zero hYnd
  rw [hXlen] at hAlo hAtop hAnext hA2
  rw [hYlen] at hBlo hBtop hBnext hB2
  have hX0' : (sumInt X) ^ 2 = 0 := by rw [hX0]; rfl
  have hY0' : (sumInt Y) ^ 2 = 0 := by rw [hY0]; rfl
  rw [hX0, Int.zero_mul] at hAnext
  rw [hX0', Int.zero_add] at hA2
  rw [hY0, Int.zero_mul] at hBnext
  rw [hY0', Int.zero_add] at hB2
  -- Helper: `diagLinePoly D S` vanishes on `X × Y`
  have hvan : ∀ x ∈ X, ∀ y ∈ Y, diagLinePoly D S x y = 0 := by
    intro x hx y hy
    unfold diagLinePoly
    rcases hcov x hx y hy with hd | hs
    · rw [prodInt_zero_of_zero_mem_esv _ (List.mem_map.mpr ⟨y - x, hd, by omega⟩), Int.zero_mul]
    · rw [prodInt_zero_of_zero_mem_esv _ (List.mem_map.mpr ⟨y + x, hs, by omega⟩), Int.mul_zero]
  -- **Step 1**: Apply `wSum2 pA pB` to `diagLinePoly D S` to prove `elemSym D 2 = elemSym S 2`.
  have hzero1 : wSum2 pA pB (diagLinePoly D S) = 0 :=
    wSum2_zero_of_all pA pB _ (fun p hp q hq => hvan p.1 (hAsupp p hp) q.1 (hBsupp q hq))
  have hexp1 := wSum2_diagLinePoly_expand pA pB D S g hDlen hSlen
  rw [hzero1] at hexp1
  have hsum1 :
      sumInt ((List.range (g + 1)).map (fun p =>
        sumInt ((List.range (g + 1)).map (fun q =>
          (-1 : Int) ^ (p + q) * elemSym D p * elemSym S q *
          wSum2 pA pB (fun a b => (b - a) ^ (g - p) * (b + a) ^ (g - q)))))) =
      bCoeff (g - 2) g (g - 1 : Nat) * cX * cY * (elemSym D 2 - elemSym S 2) := by
    -- Peel off `p = 0, 1, 2` and show all `p ≥ 3` give 0!
    have hpeel : ∀ (n : Nat) (f : Nat → Int), 3 ≤ n → (∀ i < n, 3 ≤ i → f i = 0) →
        sumInt ((List.range n).map f) = f 0 + f 1 + f 2 := by
      intro n f hn hrest
      have h0 : ∀ m, 3 ≤ m → (∀ i < m, 3 ≤ i → f i = 0) → sumInt ((List.range m).map f) = f 0 + f 1 + f 2 := by
        intro m; induction m with
        | zero => intro h; omega
        | succ m ihm =>
          intro hm hzm
          by_cases hm3 : m = 2
          · subst hm3; simp [List.range_succ, sumInt]; omega
          · rw [List.range_succ, List.map_append, List.map_singleton, sumInt_append, sumInt, sumInt,
                Int.add_zero, hzm m (by omega) (by omega), Int.add_zero]
            exact ihm (by omega) (fun i hi h3 => hzm i (by omega) h3)
      exact h0 n hn hrest
    rw [hpeel (g + 1) _ (by omega)]
    · -- Evaluate `p = 0`, `p = 1`, `p = 2`!
      have hp0 : sumInt ((List.range (g + 1)).map (fun q =>
            (-1 : Int) ^ (0 + q) * elemSym D 0 * elemSym S q *
            wSum2 pA pB (fun a b => (b - a) ^ (g - 0) * (b + a) ^ (g - q)))) =
          - (bCoeff (g - 2) g (g - 1 : Nat) * cX * cY * elemSym S 2) := by
        rw [hpeel (g + 1) _ (by omega)]
        · have t0 : wSum2 pA pB (fun a b => (b - a) ^ (g - 0) * (b + a) ^ (g - 0)) = 0 := by
            simpa using wSum2_zero_diag_even_deg pA pB g g hg4 hgev (Or.inl rfl) hAlo hAnext hBlo hBnext
          have t1 : wSum2 pA pB (fun a b => (b - a) ^ (g - 0) * (b + a) ^ (g - 1)) = 0 :=
            wSum2_zero_of_2g_sub_1 pA pB g (g - 0) (g - 1) (by omega) hAlo hAnext hBlo hBnext (by omega)
          have t2 : wSum2 pA pB (fun a b => (b - a) ^ (g - 0) * (b + a) ^ (g - 2)) =
              bCoeff g (g - 2) (g - 1 : Nat) * cX * cY := by
            rw [Nat.sub_zero, wSum2_eq_2g_sub_2 pA pB g g (g - 2) (by omega) hAlo hBlo (by omega), hAtop, hBtop]
          have hsw : bCoeff g (g - 2) (g - 1 : Nat) = - bCoeff (g - 2) g (g - 1 : Nat) := by
            have := bCoeff_swap g (g - 2) (g - 1)
            have hodd : (-1 : Int) ^ (g - 1) = -1 := neg_one_pow_odd (g - 1) (by omega)
            rw [hodd] at this; omega
          rw [t0, t1, t2, hsw]; simp only [elemSym_zero]; grind
        · intro q hq hq3
          rw [wSum2_zero_of_lt pA pB g (g - 0) (g - q) hAlo hBlo (by omega)]; simp
      have hp1 : sumInt ((List.range (g + 1)).map (fun q =>
            (-1 : Int) ^ (1 + q) * elemSym D 1 * elemSym S q *
            wSum2 pA pB (fun a b => (b - a) ^ (g - 1) * (b + a) ^ (g - q)))) = 0 := by
        apply sumInt_all_zero_esv; intro q hq; rw [List.mem_range] at hq
        by_cases hq0 : q = 0
        · rw [hq0, wSum2_zero_of_2g_sub_1 pA pB g (g - 1) (g - 0) (by omega) hAlo hAnext hBlo hBnext (by omega)]; simp
        · by_cases hq1 : q = 1
          · rw [hq1, wSum2_eq_2g_sub_2 pA pB g (g - 1) (g - 1) (by omega) hAlo hBlo (by omega)]
            have h0 : bCoeff (g - 1) (g - 1) (g - 1 : Nat) = 0 := by
              have := bCoeff_diag_odd (g - 1) (g / 2 - 1)
              rw [show 2 * (g / 2 - 1) + 1 = g - 1 by omega] at this; exact this
            rw [h0]; simp
          · rw [wSum2_zero_of_lt pA pB g (g - 1) (g - q) hAlo hBlo (by omega)]; simp
      have hp2 : sumInt ((List.range (g + 1)).map (fun q =>
            (-1 : Int) ^ (2 + q) * elemSym D 2 * elemSym S q *
            wSum2 pA pB (fun a b => (b - a) ^ (g - 2) * (b + a) ^ (g - q)))) =
          bCoeff (g - 2) g (g - 1 : Nat) * cX * cY * elemSym D 2 := by
        rw [hpeel (g + 1) _ (by omega)]
        · have t0 : wSum2 pA pB (fun a b => (b - a) ^ (g - 2) * (b + a) ^ (g - 0)) =
              bCoeff (g - 2) g (g - 1 : Nat) * cX * cY := by
            rw [Nat.sub_zero, wSum2_eq_2g_sub_2 pA pB g (g - 2) g (by omega) hAlo hBlo (by omega), hAtop, hBtop]
          have t1 : wSum2 pA pB (fun a b => (b - a) ^ (g - 2) * (b + a) ^ (g - 1)) = 0 :=
            wSum2_zero_of_lt pA pB g (g - 2) (g - 1) hAlo hBlo (by omega)
          have t2 : wSum2 pA pB (fun a b => (b - a) ^ (g - 2) * (b + a) ^ (g - 2)) = 0 :=
            wSum2_zero_of_lt pA pB g (g - 2) (g - 2) hAlo hBlo (by omega)
          rw [t0, t1, t2]; simp only [elemSym_zero]; grind
        · intro q hq hq3
          rw [wSum2_zero_of_lt pA pB g (g - 2) (g - q) hAlo hBlo (by omega)]; simp
      rw [hp0, hp1, hp2]; grind
    · intro p hp hp3
      apply sumInt_all_zero_esv; intro q _
      rw [wSum2_zero_of_lt pA pB g (g - p) (g - q) hAlo hBlo (by omega)]; simp
  have he2_eq : elemSym D 2 = elemSym S 2 := by
    have hprod0 : (bCoeff (g - 2) g (g - 1 : Nat) * cX * cY) * (elemSym D 2 - elemSym S 2) = 0 := by
      rw [← hexp1] at hsum1; exact hsum1.symm
    have hbnz : bCoeff (g - 2) g (g - 1 : Nat) ≠ 0 := by
      have := bCoeff_step2_ne_zero (g / 2) (by omega)
      rwa [show 2 * (g / 2) = g by omega] at this
    have hcnz : bCoeff (g - 2) g (g - 1 : Nat) * cX * cY ≠ 0 :=
      Int.mul_ne_zero (Int.mul_ne_zero hbnz hcX) hcY
    rcases Int.mul_eq_zero.mp hprod0 with h1 | h2
    · exact absurd h1 hcnz
    · omega
  -- **Step 2**: Adjoin virtual queen (`D⁺ = (-sumInt D) :: D`, `S⁺ = (-sumInt S) :: S`) so both sums vanish!
  let Dp := (-sumInt D) :: D
  let Sp := (-sumInt S) :: S
  have hDplen : Dp.length = g + 1 := by simp [Dp, hDlen]
  have hSplen : Sp.length = g + 1 := by simp [Sp, hSlen]
  have hDp1 : elemSym Dp 1 = 0 := by simp [Dp, elemSym_one, sumInt]; omega
  have hSp1 : elemSym Sp 1 = 0 := by simp [Sp, elemSym_one, sumInt]; omega
  have hDpSp2 : elemSym Dp 2 - elemSym Sp 2 = sumInt S * sumInt S - sumInt D * sumInt D := by
    simp only [Dp, Sp, elemSym_cons_two, Int.neg_mul]; omega
  have hvan2 : ∀ x ∈ X, ∀ y ∈ Y, diagLinePoly Dp Sp x y = 0 := by
    intro x hx y hy
    have h0 := hvan x hx y hy
    simp only [diagLinePoly, Dp, Sp, List.map_cons, prodInt] at h0 ⊢
    have e : ((y - x - -sumInt D) * prodInt (D.map (fun d => y - x - d))) *
             ((y + x - -sumInt S) * prodInt (S.map (fun s => y + x - s))) =
             ((y - x - -sumInt D) * (y + x - -sumInt S)) *
             (prodInt (D.map (fun d => y - x - d)) * prodInt (S.map (fun s => y + x - s))) := by grind
    rw [e, h0, Int.mul_zero]
  have hzero2 : wSum2 pA pB (diagLinePoly Dp Sp) = 0 :=
    wSum2_zero_of_all pA pB _ (fun p hp q hq => hvan2 p.1 (hAsupp p hp) q.1 (hBsupp q hq))
  have hexp2 := wSum2_diagLinePoly_expand pA pB Dp Sp (g + 1) hDplen hSplen
  rw [hzero2] at hexp2
  -- Compute the ONLY surviving terms: `(p, q) = (2, 0)` and `(0, 2)`!
  have h20 : 2 * wSum2 pA pB (fun a b => (b - a) ^ (g - 1) * (b + a) ^ (g + 1)) =
      bCoeff (g - 1) (g + 1) (g - 1 : Nat) * cX * cY * (sumSq Y - sumSq X) := by
    rw [wSum2_prod_mono]
    have hpair : ∀ (l : List Nat) (f : Nat → Int) (a b : Nat),
        l.Nodup → a ∈ l → b ∈ l → a ≠ b → (∀ x ∈ l, x ≠ a → x ≠ b → f x = 0) →
        sumInt (l.map f) = f a + f b := by
      intro l f a b hnd ha hb hab hz
      induction l with
      | nil => exact absurd ha List.not_mem_nil
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, sumInt]
        by_cases hxa : x = a
        · subst hxa
          have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
          have hsingle : ∀ (m : List Nat) (u : Nat), m.Nodup → u ∈ m →
              (∀ y ∈ m, y ≠ u → f y = 0) → sumInt (m.map f) = f u := by
            intro m u hmnd hu hzu; induction m with
            | nil => exact absurd hu List.not_mem_nil
            | cons y ys ihy =>
              rw [List.nodup_cons] at hmnd; simp only [List.map_cons, sumInt]
              by_cases hyu : y = u
              · subst hyu
                rw [sumInt_all_zero_esv ys f (fun z hz' => hzu z (List.mem_cons_of_mem _ hz') (fun h => hmnd.1 (h ▸ hz'))), Int.add_zero]
              · rw [hzu y (List.mem_cons_self ..) hyu, Int.zero_add,
                    ihy hmnd.2 ((List.mem_cons.mp hu).resolve_left (Ne.symm hyu)) (fun z hz' hzu' => hzu z (List.mem_cons_of_mem _ hz') hzu')]
          rw [hsingle xs b hnd.2 hb' (fun y hy hyb => hz y (List.mem_cons_of_mem _ hy) (fun h => hnd.1 (h ▸ hy)) hyb)]
        · by_cases hxb : x = b
          · subst hxb
            have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left hab
            have hsingle : ∀ (m : List Nat) (u : Nat), m.Nodup → u ∈ m →
                (∀ y ∈ m, y ≠ u → f y = 0) → sumInt (m.map f) = f u := by
              intro m u hmnd hu hzu; induction m with
              | nil => exact absurd hu List.not_mem_nil
              | cons y ys ihy =>
                rw [List.nodup_cons] at hmnd; simp only [List.map_cons, sumInt]
                by_cases hyu : y = u
                · subst hyu
                  rw [sumInt_all_zero_esv ys f (fun z hz' => hzu z (List.mem_cons_of_mem _ hz') (fun h => hmnd.1 (h ▸ hz'))), Int.add_zero]
                · rw [hzu y (List.mem_cons_self ..) hyu, Int.zero_add,
                      ihy hmnd.2 ((List.mem_cons.mp hu).resolve_left (Ne.symm hyu)) (fun z hz' hzu' => hzu z (List.mem_cons_of_mem _ hz') hzu')]
            rw [hsingle xs a hnd.2 ha' (fun y hy hya => hz y (List.mem_cons_of_mem _ hy) hya (fun h => hnd.1 (h ▸ hy))), Int.add_comm]
          · rw [hz x (List.mem_cons_self ..) hxa hxb, Int.zero_add,
                ih hnd.2 ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa))
                  ((List.mem_cons.mp hb).resolve_left (Ne.symm hxb))
                  (fun y hy hya hyb => hz y (List.mem_cons_of_mem _ hy) hya hyb)]
    rw [hpair _ _ (g - 1) (g + 1) List.nodup_range (List.mem_range.mpr (by omega))
        (List.mem_range.mpr (by omega)) (by omega)]
    · rw [show g - 1 + (g + 1) - (g - 1) = g + 1 by omega,
          show g - 1 + (g + 1) - (g + 1) = g - 1 by omega, hAtop, hBtop]
      have hrev : bCoeff (g - 1) (g + 1) (g + 1 : Nat) = - bCoeff (g - 1) (g + 1) (g - 1 : Nat) := by
        have hr := bCoeff_rev (g - 1) (g + 1) (g + 1 : Nat)
        have e : ((g - 1 : Nat) : Int) + ((g + 1 : Nat) : Int) - ((g + 1 : Nat) : Int) = ((g - 1 : Nat) : Int) := by omega
        rw [e] at hr
        have hodd : (-1 : Int) ^ (g - 1) = -1 := neg_one_pow_odd (g - 1) (by omega)
        rw [hodd] at hr; omega
      rw [hrev]
      have hl : 2 * (bCoeff (g - 1) (g + 1) (g - 1 : Nat) * cX * wSum pB (· ^ (g + 1)) +
          -bCoeff (g - 1) (g + 1) (g - 1 : Nat) * wSum pA (· ^ (g + 1)) * cY) =
          bCoeff (g - 1) (g + 1) (g - 1 : Nat) * cX * (2 * wSum pB (· ^ (g + 1))) -
          bCoeff (g - 1) (g + 1) (g - 1 : Nat) * (2 * wSum pA (· ^ (g + 1))) * cY := by grind
      rw [hl, hA2, hB2]; grind
    · intro k hk hne1 hne2; rw [List.mem_range] at hk
      by_cases h1 : k < g - 1
      · rw [hAlo k h1]; simp
      · by_cases h2 : k = g
        · rw [h2, hAnext]; simp
        · rw [hBlo (g - 1 + (g + 1) - k) (by omega)]; simp
  have h02 : 2 * wSum2 pA pB (fun a b => (b - a) ^ (g + 1) * (b + a) ^ (g - 1)) =
      - (bCoeff (g - 1) (g + 1) (g - 1 : Nat) * cX * cY * (sumSq Y - sumSq X)) := by
    rw [wSum2_prod_mono]
    have hsw : ∀ k : Nat, bCoeff (g + 1) (g - 1) (k : Int) = (-1 : Int) ^ k * bCoeff (g - 1) (g + 1) (k : Int) :=
      fun k => bCoeff_swap (g - 1) (g + 1) k
    have hneg : ∀ k ∈ List.range (g + 1 + (g - 1) + 1),
        bCoeff (g + 1) (g - 1) (k : Int) * wSum pA (· ^ k) * wSum pB (· ^ (g + 1 + (g - 1) - k)) =
        - (bCoeff (g - 1) (g + 1) (k : Int) * wSum pA (· ^ k) * wSum pB (· ^ (g - 1 + (g + 1) - k))) := by
      intro k hk; rw [List.mem_range] at hk
      rw [show g + 1 + (g - 1) - k = g - 1 + (g + 1) - k by omega]
      by_cases h1 : k < g - 1
      · rw [hAlo k h1]; simp
      · by_cases h2 : k = g
        · rw [h2, hAnext]; simp
        · by_cases h3 : k > g + 1
          · rw [hBlo (g - 1 + (g + 1) - k) (by omega)]; simp
          · have hk_odd : (-1 : Int) ^ k = -1 := neg_one_pow_odd k (by omega)
            rw [hsw k, hk_odd]; grind
    have hmap_neg : ∀ (l : List Int), sumInt (l.map (-·)) = -sumInt l := by
      intro l; induction l with | nil => rfl | cons x xs ih => simp [sumInt, ih]; omega
    have heq_l : (List.range (g + 1 + (g - 1) + 1)).map (fun k : Nat =>
          bCoeff (g + 1) (g - 1) (k : Int) * wSum pA (· ^ k) * wSum pB (· ^ (g + 1 + (g - 1) - k))) =
        ((List.range (g - 1 + (g + 1) + 1)).map (fun k : Nat =>
          bCoeff (g - 1) (g + 1) (k : Int) * wSum pA (· ^ k) * wSum pB (· ^ (g - 1 + (g + 1) - k)))).map (-·) := by
      rw [List.map_map, show g + 1 + (g - 1) + 1 = g - 1 + (g + 1) + 1 by omega]
      apply List.map_congr_left; intro k hk
      exact hneg k (by rwa [show g + 1 + (g - 1) + 1 = g - 1 + (g + 1) + 1 by omega])
    rw [heq_l, hmap_neg, ← wSum2_prod_mono]; omega
  -- Evaluate the double sum in `hexp2`: EVERY term except `(2, 0)` and `(0, 2)` vanishes!
  have hsum2 :
      2 * sumInt ((List.range (g + 2)).map (fun p =>
        sumInt ((List.range (g + 2)).map (fun q =>
          (-1 : Int) ^ (p + q) * elemSym Dp p * elemSym Sp q *
          wSum2 pA pB (fun a b => (b - a) ^ (g + 1 - p) * (b + a) ^ (g + 1 - q)))))) =
      bCoeff (g - 1) (g + 1) (g - 1 : Nat) * cX * cY * (sumSq Y - sumSq X) * (elemSym Dp 2 - elemSym Sp 2) := by
    have hpeel5 : ∀ (n : Nat) (f : Nat → Int), 5 ≤ n → (∀ i < n, 5 ≤ i → f i = 0) →
        sumInt ((List.range n).map f) = f 0 + f 1 + f 2 + f 3 + f 4 := by
      intro n f hn hrest
      have h0 : ∀ m, 5 ≤ m → (∀ i < m, 5 ≤ i → f i = 0) → sumInt ((List.range m).map f) = f 0 + f 1 + f 2 + f 3 + f 4 := by
        intro m; induction m with
        | zero => intro h; omega
        | succ m ihm =>
          intro hm hzm
          by_cases hm5 : m = 4
          · subst hm5; simp [List.range_succ, sumInt]; omega
          · rw [List.range_succ, List.map_append, List.map_singleton, sumInt_append, sumInt, sumInt,
                Int.add_zero, hzm m (by omega) (by omega), Int.add_zero]
            exact ihm (by omega) (fun i hi h5 => hzm i (by omega) h5)
      exact h0 n hn hrest
    have hterm_zero : ∀ p q, p < g + 2 → q < g + 2 →
        ¬ (p = 2 ∧ q = 0) → ¬ (p = 0 ∧ q = 2) →
        (-1 : Int) ^ (p + q) * elemSym Dp p * elemSym Sp q *
          wSum2 pA pB (fun a b => (b - a) ^ (g + 1 - p) * (b + a) ^ (g + 1 - q)) = 0 := by
      intro p q hp hq hne20 hne02
      by_cases hp1 : p = 1
      · rw [hp1, hDp1]; simp
      · by_cases hq1 : q = 1
        · rw [hq1, hSp1]; simp
        · by_cases hgt : 5 ≤ p + q
          · rw [wSum2_zero_of_lt pA pB g (g + 1 - p) (g + 1 - q) hAlo hBlo (by omega)]; simp
          · -- Remaining `(p, q)` with `p ≠ 1, q ≠ 1, p + q ≤ 4` and `(p,q) ≠ (2,0), (0,2)`:
            -- `(0,0), (3,0), (0,3), (4,0), (2,2), (0,4)`!
            have hcases : (p = 0 ∧ q = 0) ∨ (p = 3 ∧ q = 0) ∨ (p = 0 ∧ q = 3) ∨
                (p = 4 ∧ q = 0) ∨ (p = 2 ∧ q = 2) ∨ (p = 0 ∧ q = 4) := by omega
            rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have h0 := wSum2_zero_diag_even_deg pA pB g (g + 1) hg4 hgev (Or.inr rfl) hAlo hAnext hBlo hBnext
              simp only [Nat.sub_zero, h0, Int.mul_zero]
            · rw [wSum2_zero_of_2g_sub_1 pA pB g (g + 1 - 3) (g + 1 - 0) (by omega) hAlo hAnext hBlo hBnext (by omega)]; simp
            · rw [wSum2_zero_of_2g_sub_1 pA pB g (g + 1 - 0) (g + 1 - 3) (by omega) hAlo hAnext hBlo hBnext (by omega)]; simp
            · rw [wSum2_eq_2g_sub_2 pA pB g (g + 1 - 4) (g + 1 - 0) (by omega) hAlo hBlo (by omega)]
              rw [show g + 1 - 4 = g - 3 by omega, Nat.sub_zero, bCoeff_fourth_zero g hg4 hgev]; simp
            · rw [wSum2_eq_2g_sub_2 pA pB g (g + 1 - 2) (g + 1 - 2) (by omega) hAlo hBlo (by omega)]
              rw [show g + 1 - 2 = g - 1 by omega]
              have h0 : bCoeff (g - 1) (g - 1) (g - 1 : Nat) = 0 := by
                have := bCoeff_diag_odd (g - 1) (g / 2 - 1)
                rw [show 2 * (g / 2 - 1) + 1 = g - 1 by omega] at this; exact this
              rw [h0]; simp
            · rw [wSum2_eq_2g_sub_2 pA pB g (g + 1 - 0) (g + 1 - 4) (by omega) hAlo hBlo (by omega)]
              rw [show g + 1 - 4 = g - 3 by omega, Nat.sub_zero, bCoeff_swap, bCoeff_fourth_zero g hg4 hgev]; simp
    have hrow : ∀ p < g + 2, p ≠ 0 → p ≠ 2 →
        sumInt ((List.range (g + 2)).map (fun q =>
          (-1 : Int) ^ (p + q) * elemSym Dp p * elemSym Sp q *
          wSum2 pA pB (fun a b => (b - a) ^ (g + 1 - p) * (b + a) ^ (g + 1 - q)))) = 0 := by
      intro p hp hp0 hp2
      apply sumInt_all_zero_esv; intro q hq; rw [List.mem_range] at hq
      exact hterm_zero p q hp hq (by omega) (by omega)
    rw [hpeel5 (g + 2) _ (by omega) (fun p hp hp5 => hrow p hp (by omega) (by omega))]
    rw [hrow 1 (by omega) (by omega) (by omega), hrow 3 (by omega) (by omega) (by omega),
        hrow 4 (by omega) (by omega) (by omega)]
    -- Row `p = 0`: only `q = 2` survives!
    have hrow0 : sumInt ((List.range (g + 2)).map (fun q =>
          (-1 : Int) ^ (0 + q) * elemSym Dp 0 * elemSym Sp q *
          wSum2 pA pB (fun a b => (b - a) ^ (g + 1 - 0) * (b + a) ^ (g + 1 - q)))) =
        elemSym Sp 2 * wSum2 pA pB (fun a b => (b - a) ^ (g + 1) * (b + a) ^ (g - 1)) := by
      rw [hpeel5 (g + 2) _ (by omega) (fun q hq hq5 => hterm_zero 0 q (by omega) hq (by omega) (by omega))]
      rw [hterm_zero 0 0 (by omega) (by omega) (by omega) (by omega),
          hterm_zero 0 1 (by omega) (by omega) (by omega) (by omega),
          hterm_zero 0 3 (by omega) (by omega) (by omega) (by omega),
          hterm_zero 0 4 (by omega) (by omega) (by omega) (by omega)]
      simp only [Nat.zero_add, Nat.sub_zero, elemSym_zero, show g + 1 - 2 = g - 1 by omega]
      have : (-1 : Int) ^ (2 : Nat) = 1 := rfl
      rw [this]; simp only [Int.one_mul, Int.mul_one, Int.add_zero, Int.zero_add]
    -- Row `p = 2`: only `q = 0` survives!
    have hrow2 : sumInt ((List.range (g + 2)).map (fun q =>
          (-1 : Int) ^ (2 + q) * elemSym Dp 2 * elemSym Sp q *
          wSum2 pA pB (fun a b => (b - a) ^ (g + 1 - 2) * (b + a) ^ (g + 1 - q)))) =
        elemSym Dp 2 * wSum2 pA pB (fun a b => (b - a) ^ (g - 1) * (b + a) ^ (g + 1)) := by
      rw [hpeel5 (g + 2) _ (by omega) (fun q hq hq5 => hterm_zero 2 q (by omega) hq (by omega) (by omega))]
      rw [hterm_zero 2 1 (by omega) (by omega) (by omega) (by omega),
          hterm_zero 2 2 (by omega) (by omega) (by omega) (by omega),
          hterm_zero 2 3 (by omega) (by omega) (by omega) (by omega),
          hterm_zero 2 4 (by omega) (by omega) (by omega) (by omega)]
      simp only [Nat.add_zero, Nat.sub_zero, elemSym_zero, show g + 1 - 2 = g - 1 by omega]
      have : (-1 : Int) ^ (2 : Nat) = 1 := rfl
      rw [this]; simp only [Int.one_mul, Int.mul_one, Int.add_zero]
    rw [hrow0, hrow2]
    have hl : 2 * (elemSym Sp 2 * wSum2 pA pB (fun a b => (b - a) ^ (g + 1) * (b + a) ^ (g - 1)) +
        0 + elemSym Dp 2 * wSum2 pA pB (fun a b => (b - a) ^ (g - 1) * (b + a) ^ (g + 1)) + 0 + 0) =
        elemSym Sp 2 * (2 * wSum2 pA pB (fun a b => (b - a) ^ (g + 1) * (b + a) ^ (g - 1))) +
        elemSym Dp 2 * (2 * wSum2 pA pB (fun a b => (b - a) ^ (g - 1) * (b + a) ^ (g + 1))) := by grind
    rw [hl, h02, h20]; grind
  -- Combine `hexp2` and `hsum2`, cancel nonzero coefficient!
  have hprod0 : (bCoeff (g - 1) (g + 1) (g - 1 : Nat) * cX * cY) *
      ((sumSq Y - sumSq X) * (elemSym Dp 2 - elemSym Sp 2)) = 0 := by
    have h0 : 2 * sumInt ((List.range (g + 2)).map (fun p =>
        sumInt ((List.range (g + 2)).map (fun q =>
          (-1 : Int) ^ (p + q) * elemSym Dp p * elemSym Sp q *
          wSum2 pA pB (fun a b => (b - a) ^ (g + 1 - p) * (b + a) ^ (g + 1 - q)))))) = 0 := by
      rw [← hexp2]; rfl
    rw [hsum2] at h0; grind
  have hbnz : bCoeff (g - 1) (g + 1) (g - 1 : Nat) ≠ 0 := by
    have := bCoeff_plus2_ne_zero (g / 2) (by omega)
    rwa [show 2 * (g / 2) = g by omega] at this
  have hcnz : bCoeff (g - 1) (g + 1) (g - 1 : Nat) * cX * cY ≠ 0 :=
    Int.mul_ne_zero (Int.mul_ne_zero hbnz hcX) hcY
  rcases Int.mul_eq_zero.mp hprod0 with h1 | h2
  · exact absurd h1 hcnz
  · rw [hDpSp2] at h2; grind

/-- **General Equality of Variances (`Lemma~\ref{lem:even-square-variance}`)**:
fraction-free uncentred form for any `g × g` grid `X × Y` of even size `g ≥ 4`. -/
theorem even_square_variance (X Y D S : List Int) (g : Nat)
    (hg4 : 4 ≤ g) (hgev : g % 2 = 0)
    (hXlen : X.length = g) (hYlen : Y.length = g)
    (hDlen : D.length = g) (hSlen : S.length = g)
    (hXnd : X.Nodup) (hYnd : Y.Nodup)
    (hcov : ∀ x ∈ X, ∀ y ∈ Y, (y - x) ∈ D ∨ (y + x) ∈ S) :
    ((sumInt S - sumInt Y - sumInt X) ^ 2 - (sumInt D - sumInt Y + sumInt X) ^ 2) *
    ((g : Int) * (sumSq X - sumSq Y) - (sumInt X * sumInt X - sumInt Y * sumInt Y)) = 0 := by
  let gI : Int := (g : Int)
  let sX := sumInt X
  let sY := sumInt Y
  let X' := X.map (fun x => gI * x - sX)
  let Y' := Y.map (fun y => gI * y - sY)
  let D' := D.map (fun d => gI * d - (sY - sX))
  let S' := S.map (fun s => gI * s - (sY + sX))
  have hsum_aff : ∀ (L : List Int) (a b : Int),
      sumInt (L.map (fun z => a * z - b)) = a * sumInt L - (L.length : Int) * b := by
    intro L a b; induction L with
    | nil => simp [sumInt]
    | cons z zs ih => simp only [List.map_cons, sumInt, List.length_cons, ih]; push_cast; grind
  have hsq_aff : ∀ (L : List Int) (a b : Int),
      sumSq (L.map (fun z => a * z - b)) =
        a * a * sumSq L - 2 * a * b * sumInt L + (L.length : Int) * b * b := by
    intro L a b; induction L with
    | nil => simp [sumSq, sumInt]
    | cons z zs ih =>
      simp only [sumSq, List.map_cons, sumInt, List.length_cons] at ih ⊢
      rw [ih]; push_cast; grind
  have hnd_aff : ∀ (L : List Int) (b : Int), L.Nodup → (L.map (fun z => gI * z - b)).Nodup := by
    intro L b hnd
    have hinj : ∀ x y : Int, gI * x - b = gI * y - b → x = y := by
      intro x y h
      have h1 : gI * (x - y) = 0 := by grind
      rcases Int.mul_eq_zero.mp h1 with h2 | h2
      · exfalso; simp only [gI] at h2; omega
      · omega
    induction L with
    | nil => exact List.nodup_nil
    | cons z zs ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2⟩
      obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hm
      exact hnd.1 (hinj w z hweq ▸ hw)
  have hX'0 : sumInt X' = 0 := by
    simp only [X', hsum_aff, hXlen, gI, sX]; grind
  have hY'0 : sumInt Y' = 0 := by
    simp only [Y', hsum_aff, hYlen, gI, sY]; grind
  have hcov' : ∀ x' ∈ X', ∀ y' ∈ Y', (y' - x') ∈ D' ∨ (y' + x') ∈ S' := by
    intro x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    rcases hcov x hx y hy with hd | hs
    · left; exact List.mem_map.mpr ⟨y - x, hd, by grind⟩
    · right; exact List.mem_map.mpr ⟨y + x, hs, by grind⟩
  have hres := even_square_variance_centred X' Y' D' S' g hg4 hgev
    (by simp [X', hXlen]) (by simp [Y', hYlen]) (by simp [D', hDlen]) (by simp [S', hSlen])
    (hnd_aff X sX hXnd) (hnd_aff Y sY hYnd) hX'0 hY'0 hcov'
  have hSD' : sumInt S' * sumInt S' - sumInt D' * sumInt D' =
      gI * gI * ((sumInt S - sY - sX) ^ 2 - (sumInt D - sY + sX) ^ 2) := by
    simp only [S', D', hsum_aff, hSlen, hDlen, gI, sX, sY]; grind
  have hXY' : sumSq X' - sumSq Y' =
      gI * (gI * (sumSq X - sumSq Y) - (sX * sX - sY * sY)) := by
    simp only [X', Y', hsq_aff, hXlen, hYlen, gI, sX, sY]; grind
  rw [hSD', hXY'] at hres
  have hgnz : gI * gI * gI ≠ 0 := by
    have hg0 : gI ≠ 0 := by simp only [gI]; omega
    exact Int.mul_ne_zero (Int.mul_ne_zero hg0 hg0) hg0
  have hfac : (gI * gI * gI) *
      (((sumInt S - sY - sX) ^ 2 - (sumInt D - sY + sX) ^ 2) *
       (gI * (sumSq X - sumSq Y) - (sX * sX - sY * sY))) = 0 := by
    clear hnd_aff hcov hcov' hsum_aff hsq_aff hSD' hXY' hX'0 hY'0 hXnd hYnd hXlen hYlen hDlen hSlen hg4 hgev
    grind
  rcases Int.mul_eq_zero.mp hfac with h1 | h2
  · exact absurd h1 hgnz
  · exact h2

end HalfBound.EvenSquareVariance
