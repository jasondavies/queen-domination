/-
  Kong's line-weight test and Weakley's Theorem 18 profile formulation
  (Section `sec:weights` of paper/queen-domination-half-bound.tex).

  Main results (all pure Lean 4 core: no Mathlib, no `sorry`, no `native_decide`):
    * `WeakleyProfile`      : the four prescribed line multisets `I_k, I_k, T_r, S_r ∪ {a_r}`
    * `kong_pointwise_short`, `kong_pointwise_long` :
        exact continuous piecewise-affine verification of Kong's inequality
        `F(u) + F(v) + P_r(u - v) + P_r(u + v) ≥ 10^6` via 4-triangle subdivision
        of the uniform 25-thousandth knot grid
    * `kong_weight_excludes`: O(knots) exact unrounded line-weight refutation of any
        Weakley profile `(k, e, d)` for which `avail < required`
-/
import HalfBound.Board

namespace HalfBound.MonoWeight

open QueenDom.BoardCore

/-! ## Weakley's Theorem 18 diagonal profiles -/

/-- The `k` shifted odd coordinates `I_k = [2 - k, 4 - k, ..., k]`. -/
def shiftedCoords (k : Nat) : List Int :=
  (List.range k).map (fun i : Nat => (2 - (k : Int)) + 2 * (i : Int))

/-- Required differences `T_r = [2 - r, 6 - r, ..., r - 2]` (`r / 2` terms, for even `r`). -/
def groupDiffs (r : Nat) : List Int :=
  (List.range (r / 2)).map (fun i : Nat => (2 - (r : Int)) + 4 * (i : Int))

/-- Required sums `S_r = [4 - r, 8 - r, ..., r - 4]` (`r / 2 - 1` terms, for even `r`). -/
def groupSums (r : Nat) : List Int :=
  (List.range (r / 2 - 1)).map (fun i : Nat => (4 - (r : Int)) + 4 * (i : Int))

/-- The additional sum occurrence `a_r ∈ {k - d, k + d}` with `a_r ≡ r (mod 4)`. -/
def extraSum (k d r : Nat) : Int :=
  if ((k : Int) - (d : Int)) % 4 == ((r : Int) % 4) then (k : Int) - (d : Int)
  else (k : Int) + (d : Int)

/-- A Weakley Theorem 18 placement realization for odd `k ≥ 3` and odd `1 ≤ e, d ≤ k`:
`Q` is a list of `k` integer pairs `(x, y)` whose column, row, difference (`y - x`),
and sum (`x + y`) multisets match the prescribed Weakley lists. -/
structure WeakleyProfile (k e d : Nat) (Q : List (Int × Int)) : Prop where
  hk3 : 3 ≤ k
  hk_odd : k % 2 = 1
  he_lo : 1 ≤ e
  he_hi : e ≤ k
  he_odd : e % 2 = 1
  hd_lo : 1 ≤ d
  hd_hi : d ≤ k
  hd_odd : d % 2 = 1
  dioph : 3 * (d * d + (k - 1) * (e * e)) = k * (k * k + 2)
  card : Q.length = k
  permX : (Q.map Prod.fst).Perm (shiftedCoords k)
  permY : (Q.map Prod.snd).Perm (shiftedCoords k)
  permT : (Q.map (fun q => q.2 - q.1)).Perm (groupDiffs (k - e) ++ groupDiffs (k + e))
  permS : (Q.map (fun q => q.1 + q.2)).Perm
    (groupSums (k - e) ++ [extraSum k d (k - e)] ++ groupSums (k + e) ++ [extraSum k d (k + e)])

/-! ## Kong's curves on the uniform knot grid (scaled by 24 to exact integers) -/

/-- `24 * 10^6`, the scaled target per regular queen. -/
def TARGET24 : Int := 24000000

/-- `24 * F(i / 40)` for `i = 0, ..., 40` (Kong Lemma 5.1 / Appendix A). -/
def ROW24 : List Int :=
  [500000, 500000, 489602, 479203, 458405, 437608, 406411, 375215, 333620,
   292025, 240031, 188037, 157078, 128899, 103500,  80880,  61041,  43981,
    29702,  18202,   9482,   3541,    381,      0,   2400,   7579,  15538,
    26277,  39796,  56094,  75173, 103277, 131382, 149087, 179285, 212263,
   248020, 286558, 327875, 371972, 418849].map (24 * ·)

/-- `24 * P_S(i / 40)` for `i = 0, ..., 17` (linearly extended from 0.424 to 0.425 = 17/40,
exact on `[0, 0.424]`, integer-valued after scaling by 24). -/
def SHORT24 : List Int :=
  ([0, 0, 5200, 10399, 20798, 31197, 46795, 62393, 83191, 103988, 129985,
    155982, 187179, 218375, 254771, 291167, 332762].map (24 * ·)) ++ [8984563]

/-- `24 * P_L(i / 40)` for `i = 0, ..., 64` (constant 0 on `[1.575, 1.600]`, exact on `[0, 1.578]`). -/
def LONG24 : List Int :=
  [781301, 781301, 778521, 775742, 770182, 764622, 756283, 747943, 736824,
   725704, 711805, 697906, 681227, 664548, 645089, 625630, 603391, 581152,
   556133, 531115, 503316, 475518, 444939, 414361, 381003, 347645, 311507,
   275369, 250918, 231666, 212414, 198362, 184310, 175457, 166604, 162951,
   159298, 170797, 182297, 191017, 199737, 205678, 211618, 214778, 217939,
   218319, 218700, 216300, 213901, 208722, 203543, 195584, 187625, 176886,
   166147, 152628, 139109, 122811, 106512,  87434,  68355,  46497,  24639,
        0,      0].map (24 * ·)

/-- Lookup in a list with default 0. -/
def getI (vals : List Int) (i : Nat) : Int := vals.getD i 0

/-- Exact evaluation of `H · curve(num / H)` for a uniform-grid piecewise-linear curve
with knot ordinates `vals` at `0, 1, ..., vals.length - 1`, where `0 ≤ num ≤ (vals.length - 1) * H`. -/
def evalH (vals : List Int) (H : Nat) (num : Nat) : Int :=
  let i := min (num / H) (vals.length - 2)
  let r : Int := (num : Int) - (i : Int) * (H : Int)
  ((H : Int) - r) * getI vals i + r * getI vals (i + 1)

/-- `evalH` on any closed knot interval `[i * H, (i + 1) * H]` equals the affine formula. -/
theorem evalH_on_interval (vals : List Int) (_h2 : 2 ≤ vals.length) (H : Nat) (hH : 1 ≤ H)
    (i num : Nat) (hi : i ≤ vals.length - 2)
    (hlo : i * H ≤ num) (hhi : num ≤ (i + 1) * H) :
    evalH vals H num =
      (((i + 1 : Nat) : Int) * (H : Int) - (num : Int)) * getI vals i +
      ((num : Int) - (i : Int) * (H : Int)) * getI vals (i + 1) := by
  unfold evalH
  by_cases hlt : num < (i + 1) * H
  · have hdiv : num / H = i := by
      have h1 : i ≤ num / H := (Nat.le_div_iff_mul_le hH).mpr hlo
      have h2' : num / H < i + 1 := (Nat.div_lt_iff_lt_mul hH).mpr hlt
      omega
    rw [hdiv, Nat.min_eq_left hi]
    grind
  · have heq : num = (i + 1) * H := by omega
    subst heq
    have hdiv : (i + 1) * H / H = i + 1 := Nat.mul_div_cancel (i + 1) hH
    rw [hdiv]
    by_cases htop : i + 1 ≤ vals.length - 2
    · rw [Nat.min_eq_left htop]
      have : ((i + 1) * H : Int) - ((i + 1 : Nat) : Int) * (H : Int) = 0 := by push_cast; omega
      have h1 : (((i + 1) * H : Nat) : Int) = ((i + 1 : Nat) : Int) * (H : Int) := by push_cast; rfl
      rw [h1]; grind
    · rw [Nat.min_eq_right (by omega)]
      have hi_eq : i = vals.length - 2 := by omega
      rw [hi_eq]; push_cast; grind

/-- Evaluating `evalH` at a half-grid point `a / 2` (so `2 * val(a / 2)`):
equals `2 * vals[a/2]` when `a` is even, and `vals[a/2] + vals[a/2 + 1]` when `a` is odd. -/
def evalHalf2 (vals : List Int) (a : Nat) : Int :=
  if a % 2 == 0 then 2 * getI vals (a / 2)
  else getI vals (a / 2) + getI vals (a / 2 + 1)

/-- Vertex-check predicate on the uniform half-grid `(a / 2, b / 2)` for `0 ≤ b ≤ a ≤ 80`,
`a + b` even, `a + b ≤ 2 * maxK`: `2 * (F(a/2) + F(b/2) + P((a-b)/2) + P((a+b)/2)) ≥ 2 * TARGET24`. -/
def checkVert (curve : List Int) (a b : Nat) : Bool :=
  decide (2 * TARGET24 ≤
    evalHalf2 ROW24 a + evalHalf2 ROW24 b + evalHalf2 curve (a - b) + evalHalf2 curve (a + b))

def checkAllVerts (curve : List Int) (maxK : Nat) : Bool :=
  (List.range 81).all fun a =>
    (List.range (a + 1)).all fun b =>
      if (a + b) % 2 == 0 && a + b ≤ 2 * maxK then checkVert curve a b else true

private theorem verts_short_ok : checkAllVerts SHORT24 17 = true := by decide
private theorem verts_long_ok : checkAllVerts LONG24 64 = true := by decide

private theorem lt_div_succ_mul (u H : Nat) (hH : 1 ≤ H) : u < (u / H + 1) * H := by
  rw [Nat.add_mul, Nat.one_mul]
  have h1 := Nat.div_add_mod u H
  have h2 := Nat.mod_lt u hH
  rw [Nat.mul_comm] at h1
  omega

theorem evalH_knot (vals : List Int) (h2 : 2 ≤ vals.length) (H : Nat) (hH : 1 ≤ H)
    (k : Nat) (hk : k ≤ vals.length - 1) :
    evalH vals H (k * H) = (H : Int) * getI vals k := by
  by_cases hlt : k ≤ vals.length - 2
  · have h := evalH_on_interval vals h2 H hH k (k * H) hlt (Nat.le_refl _)
      (Nat.mul_le_mul_right H (by omega))
    rw [h]; push_cast; grind
  · have hkeq : k = vals.length - 1 := by omega
    subst hkeq
    have h := evalH_on_interval vals h2 H hH (vals.length - 2) ((vals.length - 1) * H) (Nat.le_refl _)
      (Nat.mul_le_mul_right H (by omega))
      (by rw [show vals.length - 2 + 1 = vals.length - 1 by omega]; exact Nat.le_refl _)
    rw [h, show vals.length - 2 + 1 = vals.length - 1 by omega]
    have e : (((vals.length - 1) * H : Nat) : Int) - ((vals.length - 2 : Nat) : Int) * (H : Int) = (H : Int) := by
      have : vals.length - 1 = (vals.length - 2) + 1 := by omega
      rw [this]; push_cast; grind
    push_cast at e ⊢; grind

private theorem evalHalf2_two (vals : List Int) (k : Nat) :
    evalHalf2 vals (2 * k) = 2 * getI vals k := by
  unfold evalHalf2
  have h1 : (2 * k) % 2 = 0 := by omega
  have h2 : (2 * k) / 2 = k := by omega
  simp [h1, h2]

private theorem evalHalf2_two_succ (vals : List Int) (k : Nat) :
    evalHalf2 vals (2 * k + 1) = getI vals k + getI vals (k + 1) := by
  unfold evalHalf2
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [h1, h2]

private theorem tri_bottom_id (H du dv f0 f1 g0 g1 p0 p1 q0 q1 : Int) :
    2 * (((H - du) * f0 + du * f1) + ((H - dv) * g0 + dv * g1) +
         ((H - (du - dv)) * p0 + (du - dv) * p1) +
         ((H - (du + dv)) * q0 + (du + dv) * q1)) =
    (H - du - dv) * (2 * f0 + 2 * g0 + 2 * p0 + 2 * q0) +
    (du - dv) * (2 * f1 + 2 * g0 + 2 * p1 + 2 * q1) +
    (2 * dv) * ((f0 + f1) + (g0 + g1) + 2 * p0 + 2 * q1) := by grind

private theorem tri_right_id (H du dv f0 f1 g0 g1 p0 p1 q1 q2 : Int) :
    2 * (((H - du) * f0 + du * f1) + ((H - dv) * g0 + dv * g1) +
         ((H - (du - dv)) * p0 + (du - dv) * p1) +
         ((2 * H - (du + dv)) * q1 + (du + dv - H) * q2)) =
    (du - dv) * (2 * f1 + 2 * g0 + 2 * p1 + 2 * q1) +
    (du + dv - H) * (2 * f1 + 2 * g1 + 2 * p0 + 2 * q2) +
    (2 * (H - du)) * ((f0 + f1) + (g0 + g1) + 2 * p0 + 2 * q1) := by grind

private theorem tri_left_id (H du dv f0 f1 g0 g1 pm p0 q0 q1 : Int) :
    2 * (((H - du) * f0 + du * f1) + ((H - dv) * g0 + dv * g1) +
         ((dv - du) * pm + (H + du - dv) * p0) +
         ((H - (du + dv)) * q0 + (du + dv) * q1)) =
    (dv - du) * (2 * f0 + 2 * g1 + 2 * pm + 2 * q1) +
    (H - du - dv) * (2 * f0 + 2 * g0 + 2 * p0 + 2 * q0) +
    (2 * du) * ((f0 + f1) + (g0 + g1) + 2 * p0 + 2 * q1) := by grind

private theorem tri_top_id (H du dv f0 f1 g0 g1 pm p0 q1 q2 : Int) :
    2 * (((H - du) * f0 + du * f1) + ((H - dv) * g0 + dv * g1) +
         ((dv - du) * pm + (H + du - dv) * p0) +
         ((2 * H - (du + dv)) * q1 + (du + dv - H) * q2)) =
    (du + dv - H) * (2 * f1 + 2 * g1 + 2 * p0 + 2 * q2) +
    (dv - du) * (2 * f0 + 2 * g1 + 2 * pm + 2 * q1) +
    (2 * (H - dv)) * ((f0 + f1) + (g0 + g1) + 2 * p0 + 2 * q1) := by grind

/-- **Continuous pointwise Kong inequality** on the uniform knot grid:
if `checkAllVerts curve maxK = true` (`curve.length = maxK + 1`, `maxK ≥ 1`), then for EVERY
`H ≥ 1` and ALL integers `0 ≤ v ≤ u ≤ 40 * H` with `u + v ≤ maxK * H`,
`evalH ROW24 H u + evalH ROW24 H v + evalH curve H (u - v) + evalH curve H (u + v) ≥ TARGET24 * H`. -/
theorem kong_pointwise (curve : List Int) (maxK : Nat) (hcur : curve.length = maxK + 1)
    (hmax : 1 ≤ maxK) (hverts : checkAllVerts curve maxK = true)
    (H u v : Nat) (hH : 1 ≤ H) (hvu : v ≤ u) (hu40 : u ≤ 40 * H) (hsum : u + v ≤ maxK * H) :
    TARGET24 * (H : Int) ≤
      evalH ROW24 H u + evalH ROW24 H v + evalH curve H (u - v) + evalH curve H (u + v) := by
  have hV : ∀ a b : Nat, a ≤ 80 → b ≤ a → (a + b) % 2 = 0 → a + b ≤ 2 * maxK →
      2 * TARGET24 ≤ evalHalf2 ROW24 a + evalHalf2 ROW24 b +
        evalHalf2 curve (a - b) + evalHalf2 curve (a + b) := by
    intro a b ha hba hev hle
    have h1 := List.all_eq_true.mp hverts a (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr (by omega))
    have hc : ((a + b) % 2 == 0 && decide (a + b ≤ 2 * maxK)) = true := by
      simp [hev, hle]
    rw [hc] at h2
    exact of_decide_eq_true h2
  -- Locate `(u, v)` in a unit cell `[i*H, (i+1)*H] × [j*H, (j+1)*H]` with `0 ≤ j ≤ i ≤ 39`
  let i := min (u / H) 39
  let j := min (v / H) 39
  have hi39 : i ≤ 39 := Nat.min_le_right _ _
  have hj39 : j ≤ 39 := Nat.min_le_right _ _
  have hji : j ≤ i := by
    have hdiv : v / H ≤ u / H := Nat.div_le_div_right hvu
    simp only [i, j]; omega
  have hu_lo : i * H ≤ u :=
    Nat.le_trans (Nat.mul_le_mul_right H (Nat.min_le_left _ _)) (Nat.div_mul_le_self u H)
  have hu_hi : u ≤ (i + 1) * H := by
    by_cases h : u / H ≤ 39
    · have hi' : i = u / H := Nat.min_eq_left h
      rw [hi']; exact Nat.le_of_lt (lt_div_succ_mul u H hH)
    · have hi' : i = 39 := Nat.min_eq_right (by omega)
      rw [hi']; omega
  have hv_lo : j * H ≤ v :=
    Nat.le_trans (Nat.mul_le_mul_right H (Nat.min_le_left _ _)) (Nat.div_mul_le_self v H)
  have hv_hi : v ≤ (j + 1) * H := by
    by_cases h : v / H ≤ 39
    · have hj' : j = v / H := Nat.min_eq_left h
      rw [hj']; exact Nat.le_of_lt (lt_div_succ_mul v H hH)
    · have hj' : j = 39 := Nat.min_eq_right (by omega)
      rw [hj']; omega
  have hRlen : ROW24.length = 41 := by decide
  have hij_le_max : i + j ≤ maxK := by
    have h1 : (i + j) * H ≤ u + v := by rw [Nat.add_mul]; omega
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 hsum) hH
  -- Handle the top-boundary corner `i + j = maxK` first (forces `u = i*H, v = j*H`)
  by_cases htop : i + j = maxK
  · have huv_eq : u + v = (i + j) * H := by
      have h1 : (i + j) * H ≤ u + v := by rw [Nat.add_mul]; omega
      rw [htop] at h1 ⊢; omega
    have hu_eq : u = i * H := by rw [Nat.add_mul] at huv_eq; omega
    have hv_eq : v = j * H := by rw [Nat.add_mul] at huv_eq; omega
    rw [hu_eq, hv_eq, ← Nat.sub_mul, ← Nat.add_mul]
    rw [evalH_knot ROW24 (by omega) H hH i (by omega),
        evalH_knot ROW24 (by omega) H hH j (by omega),
        evalH_knot curve (by omega) H hH (i - j)
          (Nat.le_trans (Nat.sub_le i j) (Nat.le_trans (Nat.le_add_right i j) (by rw [htop, hcur]; omega))),
        evalH_knot curve (by omega) H hH (i + j) (by rw [htop, hcur]; omega)]
    have hv1 := hV (2 * i) (2 * j) (by omega) (by omega) (by omega) (by omega)
    rw [show 2 * i - 2 * j = 2 * (i - j) by omega, show 2 * i + 2 * j = 2 * (i + j) by omega,
        evalHalf2_two, evalHalf2_two, evalHalf2_two, evalHalf2_two] at hv1
    have h1 : TARGET24 ≤ getI ROW24 i + getI ROW24 j + getI curve (i - j) + getI curve (i + j) := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (show (0 : Int) ≤ (H : Int) by omega)
    rw [Int.mul_comm TARGET24 (H : Int)]
    simp only [Int.mul_add] at h2
    exact h2
  -- Now `i + j ≤ maxK - 1`, so `i - j ≤ maxK - 1` as well!
  have hij_lt : i + j ≤ maxK - 1 := by omega
  have hFu := evalH_on_interval ROW24 (by omega) H hH i u (by omega) hu_lo hu_hi
  have hFv := evalH_on_interval ROW24 (by omega) H hH j v (by omega) hv_lo hv_hi
  let du : Int := (u : Int) - (i : Int) * (H : Int)
  let dv : Int := (v : Int) - (j : Int) * (H : Int)
  have hdu0 : 0 ≤ du := by
    have h : ((i * H : Nat) : Int) ≤ (u : Int) := by exact_mod_cast hu_lo
    push_cast at h; simp only [du]; omega
  have hduH : du ≤ (H : Int) := by
    have h : (u : Int) ≤ (((i + 1) * H : Nat) : Int) := by exact_mod_cast hu_hi
    push_cast at h; rw [Int.add_mul, Int.one_mul] at h; simp only [du]; omega
  have hdv0 : 0 ≤ dv := by
    have h : ((j * H : Nat) : Int) ≤ (v : Int) := by exact_mod_cast hv_lo
    push_cast at h; simp only [dv]; omega
  have hdvH : dv ≤ (H : Int) := by
    have h : (v : Int) ≤ (((j + 1) * H : Nat) : Int) := by exact_mod_cast hv_hi
    push_cast at h; rw [Int.add_mul, Int.one_mul] at h; simp only [dv]; omega
  have hcomb : ∀ (w1 w2 w3 v1 v2 v3 val : Int),
      0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w1 + w2 + w3 = (H : Int) →
      2 * TARGET24 ≤ v1 → 2 * TARGET24 ≤ v2 → 2 * TARGET24 ≤ v3 →
      2 * val = w1 * v1 + w2 * v2 + w3 * v3 →
      TARGET24 * (H : Int) ≤ val := by
    intro w1 w2 w3 v1 v2 v3 val hw1 hw2 hw3 hwsum hv1 hv2 hv3 heq
    have h1 : w1 * (2 * TARGET24) ≤ w1 * v1 := Int.mul_le_mul_of_nonneg_left hv1 hw1
    have h2 : w2 * (2 * TARGET24) ≤ w2 * v2 := Int.mul_le_mul_of_nonneg_left hv2 hw2
    have h3 : w3 * (2 * TARGET24) ≤ w3 * v3 := Int.mul_le_mul_of_nonneg_left hv3 hw3
    have h4 : 2 * (TARGET24 * (H : Int)) ≤ 2 * val := by
      have hsum' : (w1 + w2 + w3) * (2 * TARGET24) ≤ w1 * v1 + w2 * v2 + w3 * v3 := by
        simp only [Int.add_mul]; omega
      rw [hwsum, ← heq] at hsum'
      have e : 2 * (TARGET24 * (H : Int)) = (H : Int) * (2 * TARGET24) := by
        rw [Int.mul_comm (H : Int), Int.mul_assoc]
      rw [e]; exact hsum'
    omega
  -- Split into the 4 triangles of the cell `[i, i+1] × [j, j+1]`!
  by_cases h1 : dv ≤ du
  · -- `u - v ∈ [(i - j) * H, (i - j + 1) * H]`
    have hsub_lo : (i - j) * H ≤ u - v := by
      have : (i : Int) * (H : Int) - (j : Int) * (H : Int) ≤ (u : Int) - (v : Int) := by simp only [du, dv] at h1; omega
      have h1' : (((i - j) * H : Nat) : Int) = (i : Int) * (H : Int) - (j : Int) * (H : Int) := by
        rw [Nat.sub_mul, Int.ofNat_sub (Nat.mul_le_mul_right H hji)]; push_cast; rfl
      omega
    have hsub_hi : u - v ≤ (i - j + 1) * H := by
      have : (u : Int) - (v : Int) ≤ ((i : Int) - (j : Int) + 1) * (H : Int) := by
        simp only [du, dv] at hduH hdv0; simp only [Int.add_mul, Int.sub_mul, Int.one_mul]; omega
      have h1' : (((i - j + 1) * H : Nat) : Int) = ((i : Int) - (j : Int) + 1) * (H : Int) := by
        push_cast; rw [Int.ofNat_sub hji]
      omega
    have hij_sub_le : i - j ≤ curve.length - 2 :=
      Nat.le_trans (Nat.sub_le i j) (Nat.le_trans (Nat.le_add_right i j) (by rw [hcur]; omega))
    have hPm := evalH_on_interval curve (by omega) H hH (i - j) (u - v) hij_sub_le hsub_lo hsub_hi
    by_cases h2 : du + dv ≤ (H : Int)
    · -- Triangle 1 (Bottom): vertices `(2i, 2j)`, `(2i+2, 2j)`, `(2i+1, 2j+1)`
      have hsum_lo : (i + j) * H ≤ u + v := by rw [Nat.add_mul]; omega
      have hsum_hi : u + v ≤ (i + j + 1) * H := by
        have : (u : Int) + (v : Int) ≤ ((i : Int) + (j : Int) + 1) * (H : Int) := by
          simp only [du, dv] at h2; simp only [Int.add_mul, Int.one_mul]; omega
        have e : (((i + j + 1) * H : Nat) : Int) = ((i : Int) + (j : Int) + 1) * (H : Int) := by push_cast; rfl
        omega
      have hPp := evalH_on_interval curve (by omega) H hH (i + j) (u + v) (by omega) hsum_lo hsum_hi
      have hv1 := hV (2 * i) (2 * j) (by omega) (by omega) (by omega) (by omega)
      have hv2 := hV (2 * i + 2) (2 * j) (by omega) (by omega) (by omega) (by omega)
      have hv3 := hV (2 * i + 1) (2 * j + 1) (by omega) (by omega) (by omega) (by omega)
      rw [show 2 * i - 2 * j = 2 * (i - j) by omega, show 2 * i + 2 * j = 2 * (i + j) by omega,
          evalHalf2_two, evalHalf2_two, evalHalf2_two, evalHalf2_two] at hv1
      rw [show 2 * i + 2 = 2 * (i + 1) by omega,
          show 2 * (i + 1) - 2 * j = 2 * (i - j + 1) by omega,
          show 2 * (i + 1) + 2 * j = 2 * (i + j + 1) by omega,
          evalHalf2_two, evalHalf2_two, evalHalf2_two, evalHalf2_two] at hv2
      rw [show 2 * i + 1 - (2 * j + 1) = 2 * (i - j) by omega,
          show 2 * i + 1 + (2 * j + 1) = 2 * (i + j + 1) by omega,
          evalHalf2_two_succ, evalHalf2_two_succ, evalHalf2_two, evalHalf2_two] at hv3
      apply hcomb ((H : Int) - du - dv) (du - dv) (2 * dv) _ _ _ _
        (by omega) (by omega) (by omega) (by omega) hv1 hv2 hv3
      rw [hFu, hFv, hPm, hPp]
      have hFu' : (((i + 1 : Nat) : Int) * (H : Int) - (u : Int)) = (H : Int) - du := by
        push_cast; simp only [du, Int.add_mul, Int.one_mul]; omega
      have hFv' : (((j + 1 : Nat) : Int) * (H : Int) - (v : Int)) = (H : Int) - dv := by
        push_cast; simp only [dv, Int.add_mul, Int.one_mul]; omega
      have hPm1 : (((i - j + 1 : Nat) : Int) * (H : Int) - ((u - v : Nat) : Int)) = (H : Int) - (du - dv) := by
        have e1 : ((u - v : Nat) : Int) = (u : Int) - (v : Int) := by omega
        have e2 : ((i - j + 1 : Nat) : Int) = (i : Int) - (j : Int) + 1 := by omega
        rw [e1, e2]; simp only [du, dv, Int.add_mul, Int.sub_mul, Int.one_mul]; omega
      have hPm2 : (((u - v : Nat) : Int) - ((i - j : Nat) : Int) * (H : Int)) = du - dv := by
        have e1 : ((u - v : Nat) : Int) = (u : Int) - (v : Int) := by omega
        have e2 : ((i - j : Nat) : Int) = (i : Int) - (j : Int) := by omega
        rw [e1, e2]; simp only [du, dv, Int.sub_mul]; omega
      have hPp1 : (((i + j + 1 : Nat) : Int) * (H : Int) - ((u + v : Nat) : Int)) = (H : Int) - (du + dv) := by
        push_cast; simp only [du, dv, Int.add_mul, Int.one_mul]; omega
      have hPp2 : (((u + v : Nat) : Int) - ((i + j : Nat) : Int) * (H : Int)) = du + dv := by
        push_cast; simp only [du, dv, Int.add_mul]; omega
      rw [hFu', hFv', hPm1, hPm2, hPp1, hPp2]
      exact tri_bottom_id (H : Int) du dv _ _ _ _ _ _ _ _
    · -- Triangle 2 (Right): `dv ≤ du`, `H < du + dv`, vertices `(2i+2, 2j)`, `(2i+2, 2j+2)`, `(2i+1, 2j+1)`
      have hij_lt2 : i + j + 1 ≤ maxK - 1 := by
        have hlt_int : (((i + j + 1) * H : Nat) : Int) < (u : Int) + (v : Int) := by
          push_cast; simp only [du, dv] at h2; simp only [Int.add_mul, Int.one_mul]; omega
        have hlt_nat : (i + j + 1) * H < u + v := by exact_mod_cast hlt_int
        have : (i + j + 1) * H < maxK * H := Nat.lt_of_lt_of_le hlt_nat hsum
        have hlt : i + j + 1 < maxK := by
          refine Classical.byContradiction fun hge => ?_
          have := Nat.mul_le_mul_right H (show maxK ≤ i + j + 1 by omega); omega
        omega
      have hsum_lo : (i + j + 1) * H ≤ u + v := by
        have h : (((i + j + 1) * H : Nat) : Int) ≤ (u : Int) + (v : Int) := by
          push_cast; simp only [du, dv] at h2; simp only [Int.add_mul, Int.one_mul]; omega
        exact_mod_cast h
      have hsum_hi : u + v ≤ (i + j + 2) * H := by
        have : (u : Int) + (v : Int) ≤ ((i : Int) + (j : Int) + 2) * (H : Int) := by
          simp only [du, dv] at hduH hdvH; simp only [Int.add_mul]; omega
        have e : (((i + j + 2) * H : Nat) : Int) = ((i : Int) + (j : Int) + 2) * (H : Int) := by push_cast; rfl
        omega
      have hPp := evalH_on_interval curve (by omega) H hH (i + j + 1) (u + v) (by omega) hsum_lo hsum_hi
      have hv1 := hV (2 * i + 2) (2 * j) (by omega) (by omega) (by omega) (by omega)
      have hv2 := hV (2 * i + 2) (2 * j + 2) (by omega) (by omega) (by omega) (by omega)
      have hv3 := hV (2 * i + 1) (2 * j + 1) (by omega) (by omega) (by omega) (by omega)
      rw [show 2 * i + 2 = 2 * (i + 1) by omega,
          show 2 * (i + 1) - 2 * j = 2 * (i - j + 1) by omega,
          show 2 * (i + 1) + 2 * j = 2 * (i + j + 1) by omega,
          evalHalf2_two, evalHalf2_two, evalHalf2_two, evalHalf2_two] at hv1
      rw [show 2 * i + 2 = 2 * (i + 1) by omega, show 2 * j + 2 = 2 * (j + 1) by omega,
          show 2 * (i + 1) - 2 * (j + 1) = 2 * (i - j) by omega,
          show 2 * (i + 1) + 2 * (j + 1) = 2 * (i + j + 2) by omega,
          evalHalf2_two, evalHalf2_two, evalHalf2_two, evalHalf2_two] at hv2
      rw [show 2 * i + 1 - (2 * j + 1) = 2 * (i - j) by omega,
          show 2 * i + 1 + (2 * j + 1) = 2 * (i + j + 1) by omega,
          evalHalf2_two_succ, evalHalf2_two_succ, evalHalf2_two, evalHalf2_two] at hv3
      apply hcomb (du - dv) (du + dv - (H : Int)) (2 * ((H : Int) - du)) _ _ _ _
        (by omega) (by omega) (by omega) (by omega) hv1 hv2 hv3
      rw [hFu, hFv, hPm, hPp]
      have hFu' : (((i + 1 : Nat) : Int) * (H : Int) - (u : Int)) = (H : Int) - du := by
        push_cast; simp only [du, Int.add_mul, Int.one_mul]; omega
      have hFv' : (((j + 1 : Nat) : Int) * (H : Int) - (v : Int)) = (H : Int) - dv := by
        push_cast; simp only [dv, Int.add_mul, Int.one_mul]; omega
      have hPm1 : (((i - j + 1 : Nat) : Int) * (H : Int) - ((u - v : Nat) : Int)) = (H : Int) - (du - dv) := by
        have e1 : ((u - v : Nat) : Int) = (u : Int) - (v : Int) := by omega
        have e2 : ((i - j + 1 : Nat) : Int) = (i : Int) - (j : Int) + 1 := by omega
        rw [e1, e2]; simp only [du, dv, Int.add_mul, Int.sub_mul, Int.one_mul]; omega
      have hPm2 : (((u - v : Nat) : Int) - ((i - j : Nat) : Int) * (H : Int)) = du - dv := by
        have e1 : ((u - v : Nat) : Int) = (u : Int) - (v : Int) := by omega
        have e2 : ((i - j : Nat) : Int) = (i : Int) - (j : Int) := by omega
        rw [e1, e2]; simp only [du, dv, Int.sub_mul]; omega
      have hPp1 : (((i + j + 1 + 1 : Nat) : Int) * (H : Int) - ((u + v : Nat) : Int)) = 2 * (H : Int) - (du + dv) := by
        push_cast; simp only [du, dv, Int.add_mul, Int.one_mul]; omega
      have hPp2 : (((u + v : Nat) : Int) - ((i + j + 1 : Nat) : Int) * (H : Int)) = du + dv - (H : Int) := by
        push_cast; simp only [du, dv, Int.add_mul, Int.one_mul]; omega
      rw [hFu', hFv', hPm1, hPm2, hPp1, hPp2]
      exact tri_right_id (H : Int) du dv _ _ _ _ _ _ _ _
  · -- `du < dv`: since `v ≤ u`, this forces `j < i`!
    have hji_lt : j < i := by
      refine Classical.byContradiction fun hge => ?_
      have heq : j = i := by omega
      have hdv' : dv = (v : Int) - (i : Int) * (H : Int) := by simp only [dv, heq]
      rw [hdv'] at h1; simp only [du] at h1; omega
    -- `u - v ∈ [(i - j - 1) * H, (i - j) * H]`
    have hsub_lo : (i - j - 1) * H ≤ u - v := by
      have : ((i : Int) - (j : Int) - 1) * (H : Int) ≤ (u : Int) - (v : Int) := by
        simp only [du, dv] at hdu0 hdvH; simp only [Int.sub_mul, Int.one_mul]; omega
      have e : (((i - j - 1) * H : Nat) : Int) = ((i : Int) - (j : Int) - 1) * (H : Int) := by
        have h1' : 1 ≤ i - j := by omega
        push_cast; rw [Int.ofNat_sub h1', Int.ofNat_sub hji]; rfl
      omega
    have hsub_hi : u - v ≤ (i - j) * H := by
      have : (u : Int) - (v : Int) ≤ ((i : Int) - (j : Int)) * (H : Int) := by
        simp only [du, dv] at h1; simp only [Int.sub_mul]; omega
      have e : (((i - j) * H : Nat) : Int) = ((i : Int) - (j : Int)) * (H : Int) := by
        push_cast; rw [Int.ofNat_sub hji]
      omega
    have hij_sub_le : i - j - 1 ≤ curve.length - 2 :=
      Nat.le_trans (Nat.sub_le _ 1) (Nat.le_trans (Nat.sub_le i j) (Nat.le_trans (Nat.le_add_right i j) (by rw [hcur]; omega)))
    have hPm := evalH_on_interval curve (by omega) H hH (i - j - 1) (u - v) hij_sub_le hsub_lo
      (by rw [show i - j - 1 + 1 = i - j by omega]; exact hsub_hi)
    by_cases h2 : du + dv ≤ (H : Int)
    · -- Triangle 4 (Left): `du < dv`, `du + dv ≤ H`, vertices `(2i, 2j+2)`, `(2i, 2j)`, `(2i+1, 2j+1)`
      have hsum_lo : (i + j) * H ≤ u + v := by rw [Nat.add_mul]; omega
      have hsum_hi : u + v ≤ (i + j + 1) * H := by
        have : (u : Int) + (v : Int) ≤ ((i : Int) + (j : Int) + 1) * (H : Int) := by
          simp only [du, dv] at h2; simp only [Int.add_mul, Int.one_mul]; omega
        have e : (((i + j + 1) * H : Nat) : Int) = ((i : Int) + (j : Int) + 1) * (H : Int) := by push_cast; rfl
        omega
      have hPp := evalH_on_interval curve (by omega) H hH (i + j) (u + v) (by omega) hsum_lo hsum_hi
      have hv1 := hV (2 * i) (2 * j + 2) (by omega) (by omega) (by omega) (by omega)
      have hv2 := hV (2 * i) (2 * j) (by omega) (by omega) (by omega) (by omega)
      have hv3 := hV (2 * i + 1) (2 * j + 1) (by omega) (by omega) (by omega) (by omega)
      rw [show 2 * j + 2 = 2 * (j + 1) by omega,
          show 2 * i - 2 * (j + 1) = 2 * (i - j - 1) by omega,
          show 2 * i + 2 * (j + 1) = 2 * (i + j + 1) by omega,
          evalHalf2_two, evalHalf2_two, evalHalf2_two, evalHalf2_two] at hv1
      rw [show 2 * i - 2 * j = 2 * (i - j) by omega,
          show 2 * i + 2 * j = 2 * (i + j) by omega,
          evalHalf2_two, evalHalf2_two, evalHalf2_two, evalHalf2_two] at hv2
      rw [show 2 * i + 1 - (2 * j + 1) = 2 * (i - j) by omega,
          show 2 * i + 1 + (2 * j + 1) = 2 * (i + j + 1) by omega,
          evalHalf2_two_succ, evalHalf2_two_succ, evalHalf2_two, evalHalf2_two] at hv3
      rw [show i - j - 1 + 1 = i - j by omega] at hPm
      apply hcomb (dv - du) ((H : Int) - du - dv) (2 * du) _ _ _ _
        (by omega) (by omega) (by omega) (by omega) hv1 hv2 hv3
      rw [hFu, hFv, hPm, hPp]
      have hFu' : (((i + 1 : Nat) : Int) * (H : Int) - (u : Int)) = (H : Int) - du := by
        push_cast; simp only [du, Int.add_mul, Int.one_mul]; omega
      have hFv' : (((j + 1 : Nat) : Int) * (H : Int) - (v : Int)) = (H : Int) - dv := by
        push_cast; simp only [dv, Int.add_mul, Int.one_mul]; omega
      have hPm1 : (((i - j : Nat) : Int) * (H : Int) - ((u - v : Nat) : Int)) = dv - du := by
        have e1 : ((u - v : Nat) : Int) = (u : Int) - (v : Int) := by omega
        have e2 : ((i - j : Nat) : Int) = (i : Int) - (j : Int) := by omega
        rw [e1, e2]; simp only [du, dv, Int.sub_mul]; omega
      have hPm2 : (((u - v : Nat) : Int) - ((i - j - 1 : Nat) : Int) * (H : Int)) = (H : Int) + du - dv := by
        have e1 : ((u - v : Nat) : Int) = (u : Int) - (v : Int) := by omega
        have e2 : ((i - j - 1 : Nat) : Int) = (i : Int) - (j : Int) - 1 := by omega
        rw [e1, e2]; simp only [du, dv, Int.sub_mul, Int.one_mul]; omega
      have hPp1 : (((i + j + 1 : Nat) : Int) * (H : Int) - ((u + v : Nat) : Int)) = (H : Int) - (du + dv) := by
        push_cast; simp only [du, dv, Int.add_mul, Int.one_mul]; omega
      have hPp2 : (((u + v : Nat) : Int) - ((i + j : Nat) : Int) * (H : Int)) = du + dv := by
        push_cast; simp only [du, dv, Int.add_mul]; omega
      rw [hFu', hFv', hPm1, hPm2, hPp1, hPp2]
      exact tri_left_id (H : Int) du dv _ _ _ _ _ _ _ _
    · -- Triangle 3 (Top): `du < dv`, `H < du + dv`, vertices `(2i+2, 2j+2)`, `(2i, 2j+2)`, `(2i+1, 2j+1)`
      have hij_lt2 : i + j + 1 ≤ maxK - 1 := by
        have hlt_int : (((i + j + 1) * H : Nat) : Int) < (u : Int) + (v : Int) := by
          push_cast; simp only [du, dv] at h2; simp only [Int.add_mul, Int.one_mul]; omega
        have hlt_nat : (i + j + 1) * H < u + v := by exact_mod_cast hlt_int
        have : (i + j + 1) * H < maxK * H := Nat.lt_of_lt_of_le hlt_nat hsum
        have hlt : i + j + 1 < maxK := by
          refine Classical.byContradiction fun hge => ?_
          have := Nat.mul_le_mul_right H (show maxK ≤ i + j + 1 by omega); omega
        omega
      have hsum_lo : (i + j + 1) * H ≤ u + v := by
        have h : (((i + j + 1) * H : Nat) : Int) ≤ (u : Int) + (v : Int) := by
          push_cast; simp only [du, dv] at h2; simp only [Int.add_mul, Int.one_mul]; omega
        exact_mod_cast h
      have hsum_hi : u + v ≤ (i + j + 2) * H := by
        have : (u : Int) + (v : Int) ≤ ((i : Int) + (j : Int) + 2) * (H : Int) := by
          simp only [du, dv] at hduH hdvH; simp only [Int.add_mul]; omega
        have e : (((i + j + 2) * H : Nat) : Int) = ((i : Int) + (j : Int) + 2) * (H : Int) := by push_cast; rfl
        omega
      have hPp := evalH_on_interval curve (by omega) H hH (i + j + 1) (u + v) (by omega) hsum_lo hsum_hi
      have hv1 := hV (2 * i + 2) (2 * j + 2) (by omega) (by omega) (by omega) (by omega)
      have hv2 := hV (2 * i) (2 * j + 2) (by omega) (by omega) (by omega) (by omega)
      have hv3 := hV (2 * i + 1) (2 * j + 1) (by omega) (by omega) (by omega) (by omega)
      rw [show 2 * i + 2 = 2 * (i + 1) by omega, show 2 * j + 2 = 2 * (j + 1) by omega,
          show 2 * (i + 1) - 2 * (j + 1) = 2 * (i - j) by omega,
          show 2 * (i + 1) + 2 * (j + 1) = 2 * (i + j + 2) by omega,
          evalHalf2_two, evalHalf2_two, evalHalf2_two, evalHalf2_two] at hv1
      rw [show 2 * j + 2 = 2 * (j + 1) by omega,
          show 2 * i - 2 * (j + 1) = 2 * (i - j - 1) by omega,
          show 2 * i + 2 * (j + 1) = 2 * (i + j + 1) by omega,
          evalHalf2_two, evalHalf2_two, evalHalf2_two, evalHalf2_two] at hv2
      rw [show 2 * i + 1 - (2 * j + 1) = 2 * (i - j) by omega,
          show 2 * i + 1 + (2 * j + 1) = 2 * (i + j + 1) by omega,
          evalHalf2_two_succ, evalHalf2_two_succ, evalHalf2_two, evalHalf2_two] at hv3
      rw [show i - j - 1 + 1 = i - j by omega] at hPm
      apply hcomb (du + dv - (H : Int)) (dv - du) (2 * ((H : Int) - dv)) _ _ _ _
        (by omega) (by omega) (by omega) (by omega) hv1 hv2 hv3
      rw [hFu, hFv, hPm, hPp]
      have hFu' : (((i + 1 : Nat) : Int) * (H : Int) - (u : Int)) = (H : Int) - du := by
        push_cast; simp only [du, Int.add_mul, Int.one_mul]; omega
      have hFv' : (((j + 1 : Nat) : Int) * (H : Int) - (v : Int)) = (H : Int) - dv := by
        push_cast; simp only [dv, Int.add_mul, Int.one_mul]; omega
      have hPm1 : (((i - j : Nat) : Int) * (H : Int) - ((u - v : Nat) : Int)) = dv - du := by
        have e1 : ((u - v : Nat) : Int) = (u : Int) - (v : Int) := by omega
        have e2 : ((i - j : Nat) : Int) = (i : Int) - (j : Int) := by omega
        rw [e1, e2]; simp only [du, dv, Int.sub_mul]; omega
      have hPm2 : (((u - v : Nat) : Int) - ((i - j - 1 : Nat) : Int) * (H : Int)) = (H : Int) + du - dv := by
        have e1 : ((u - v : Nat) : Int) = (u : Int) - (v : Int) := by omega
        have e2 : ((i - j - 1 : Nat) : Int) = (i : Int) - (j : Int) - 1 := by omega
        rw [e1, e2]; simp only [du, dv, Int.sub_mul, Int.one_mul]; omega
      have hPp1 : (((i + j + 1 + 1 : Nat) : Int) * (H : Int) - ((u + v : Nat) : Int)) = 2 * (H : Int) - (du + dv) := by
        push_cast; simp only [du, dv, Int.add_mul, Int.one_mul]; omega
      have hPp2 : (((u + v : Nat) : Int) - ((i + j + 1 : Nat) : Int) * (H : Int)) = du + dv - (H : Int) := by
        push_cast; simp only [du, dv, Int.add_mul, Int.one_mul]; omega
      rw [hFu', hFv', hPm1, hPm2, hPp1, hPp2]
      exact tri_top_id (H : Int) du dv _ _ _ _ _ _ _ _

theorem kong_pointwise_short (H u v : Nat) (hH : 1 ≤ H) (hvu : v ≤ u)
    (hu40 : u ≤ 40 * H) (hsum : u + v ≤ 17 * H) :
    TARGET24 * (H : Int) ≤
      evalH ROW24 H u + evalH ROW24 H v + evalH SHORT24 H (u - v) + evalH SHORT24 H (u + v) :=
  kong_pointwise SHORT24 17 (by decide) (by omega) verts_short_ok H u v hH hvu hu40 hsum

theorem kong_pointwise_long (H u v : Nat) (hH : 1 ≤ H) (hvu : v ≤ u)
    (hu40 : u ≤ 40 * H) (hsum : u + v ≤ 64 * H) :
    TARGET24 * (H : Int) ≤
      evalH ROW24 H u + evalH ROW24 H v + evalH LONG24 H (u - v) + evalH LONG24 H (u + v) :=
  kong_pointwise LONG24 64 (by decide) (by omega) verts_long_ok H u v hH hvu hu40 hsum

/-! ## Nonnegativity of `evalH` for our three curves -/

private theorem all_nonneg_ROW24 : ROW24.all (fun z => decide (0 ≤ z)) = true := by decide
private theorem all_nonneg_SHORT24 : SHORT24.all (fun z => decide (0 ≤ z)) = true := by decide
private theorem all_nonneg_LONG24 : LONG24.all (fun z => decide (0 ≤ z)) = true := by decide

theorem evalH_nonneg (vals : List Int) (h2 : 2 ≤ vals.length)
    (hnn : vals.all (fun z => decide (0 ≤ z)) = true)
    (H num : Nat) (hH : 1 ≤ H) (hbnd : num ≤ (vals.length - 1) * H) :
    0 ≤ evalH vals H num := by
  have hget : ∀ idx, 0 ≤ getI vals idx := by
    intro idx
    unfold getI
    rw [List.getD_eq_getElem?_getD]
    by_cases h : idx < vals.length
    · rw [List.getElem?_eq_getElem h]; simp only [Option.getD_some]
      exact of_decide_eq_true (List.all_eq_true.mp hnn _ (List.getElem_mem h))
    · rw [List.getElem?_eq_none (by omega)]; simp only [Option.getD_none]; omega
  unfold evalH
  let i := min (num / H) (vals.length - 2)
  have hi1 : i * H ≤ num := Nat.le_trans (Nat.mul_le_mul_right H (Nat.min_le_left _ _)) (Nat.div_mul_le_self num H)
  have hi2 : num ≤ (i + 1) * H := by
    by_cases h : num / H ≤ vals.length - 2
    · have : i = num / H := Nat.min_eq_left h
      rw [this]; exact Nat.le_of_lt (lt_div_succ_mul num H hH)
    · have : i = vals.length - 2 := Nat.min_eq_right (by omega)
      rw [this, show vals.length - 2 + 1 = vals.length - 1 by omega]; exact hbnd
  have hr0 : 0 ≤ (num : Int) - (i : Int) * (H : Int) := by
    have h : ((i * H : Nat) : Int) ≤ (num : Int) := by exact_mod_cast hi1
    push_cast at h; omega
  have hrH : 0 ≤ (H : Int) - ((num : Int) - (i : Int) * (H : Int)) := by
    have h : (num : Int) ≤ (((i + 1) * H : Nat) : Int) := by exact_mod_cast hi2
    push_cast at h; rw [Int.add_mul, Int.one_mul] at h; omega
  exact Int.add_nonneg (Int.mul_nonneg hrH (hget i)) (Int.mul_nonneg hr0 (hget (i + 1)))

/-! ## Exact O(knots) summation of `evalH` over arithmetic progressions -/

/-- Twice the exact sum of `evalH vals H (base + step * j)` over `j ∈ [0, cnt)` lying in knot interval `i`. -/
def intervalSum2 (vals : List Int) (H base step cnt i : Nat) : Int :=
  let N := vals.length - 1
  let lo := i * H
  let hi := if i == N - 1 then (i + 1) * H else (i + 1) * H - 1
  if base > hi || cnt == 0 then 0
  else
    let j0 := if base ≥ lo then 0 else (lo - base + step - 1) / step
    let j1 := min (cnt - 1) ((hi - base) / step)
    if j0 ≤ j1 then
      let m : Int := (j1 - j0 + 1 : Nat)
      let r0 : Int := ((base + step * j0 : Nat) : Int) - (i : Int) * (H : Int)
      let r1 : Int := ((base + step * j1 : Nat) : Int) - (i : Int) * (H : Int)
      let v0 := ((H : Int) - r0) * getI vals i + r0 * getI vals (i + 1)
      let v1 := ((H : Int) - r1) * getI vals i + r1 * getI vals (i + 1)
      m * (v0 + v1)
    else 0

/-- Twice the exact sum `2 · ∑_{j=0}^{cnt-1} evalH vals H (base + step * j)`, computed in O(knots). -/
def fastApSum2 (vals : List Int) (H base step cnt : Nat) : Int :=
  sumInt ((List.range (vals.length - 1)).map (intervalSum2 vals H base step cnt))

private theorem sumInt_all_zero_mw {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ a ∈ l, f a = 0) : sumInt (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, sumInt, hf a (List.mem_cons_self ..),
      ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)), Int.add_zero]

private theorem sumInt_single_mw {α : Type} [DecidableEq α] (l : List α) (f : α → Int) (a : α)
    (hnd : l.Nodup) (ha : a ∈ l) (hzero : ∀ b ∈ l, b ≠ a → f b = 0) :
    sumInt (l.map f) = f a := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, sumInt]
    by_cases hxa : x = a
    · subst hxa
      have hrest : sumInt (xs.map f) = 0 :=
        sumInt_all_zero_mw xs f fun b hb => hzero b (List.mem_cons_of_mem _ hb) (fun h => hnd.1 (h ▸ hb))
      rw [hrest, Int.add_zero]
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      have hx0 : f x = 0 := hzero x (List.mem_cons_self ..) hxa
      rw [hx0, Int.zero_add, ih hnd.2 ha' (fun b hb hba => hzero b (List.mem_cons_of_mem _ hb) hba)]

private theorem interval_step_id (H r0 d s v0 v1 : Int) :
    (d + 1 + 1) * (((H - r0) * v0 + r0 * v1) + ((H - (r0 + d * s + s)) * v0 + (r0 + d * s + s) * v1)) -
    (d + 1) * (((H - r0) * v0 + r0 * v1) + ((H - (r0 + d * s)) * v0 + (r0 + d * s) * v1)) =
    2 * ((H - (r0 + d * s + s)) * v0 + (r0 + d * s + s) * v1) := by grind

theorem fastApSum2_eq (vals : List Int) (h2 : 2 ≤ vals.length) (H base step : Nat)
    (hH : 1 ≤ H) (hstep : 1 ≤ step) :
    ∀ cnt : Nat, (cnt = 0 ∨ base + step * (cnt - 1) ≤ (vals.length - 1) * H) →
      2 * sumInt ((List.range cnt).map (fun j => evalH vals H (base + step * j))) =
        fastApSum2 vals H base step cnt := by
  intro cnt
  induction cnt with
  | zero =>
    intro _
    simp only [List.range_zero, List.map_nil, sumInt, Int.mul_zero, fastApSum2]
    symm; apply sumInt_all_zero_mw
    intro i _; unfold intervalSum2; simp
  | succ cnt ih =>
    intro hbnd
    have hbnd_top : base + step * cnt ≤ (vals.length - 1) * H := by
      rcases hbnd with h | h; omega; simpa using h
    have hbnd_prev : cnt = 0 ∨ base + step * (cnt - 1) ≤ (vals.length - 1) * H := by
      cases cnt with
      | zero => exact Or.inl rfl
      | succ c =>
        right
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left step (by omega)) base) hbnd_top
    rw [List.range_succ, List.map_append, List.map_singleton, sumInt_append, sumInt, sumInt,
      Int.add_zero, Int.mul_add, ih hbnd_prev]
    -- The new point `x = base + step * cnt` falls in unique interval `iStar = min (x / H) (N - 1)`
    let N := vals.length - 1
    let x := base + step * cnt
    let iStar := min (x / H) (N - 1)
    have hiStar_lt : iStar < N := by
      have : iStar ≤ N - 1 := Nat.min_le_right _ _
      omega
    have hx_lo : iStar * H ≤ x :=
      Nat.le_trans (Nat.mul_le_mul_right H (Nat.min_le_left _ _)) (Nat.div_mul_le_self x H)
    have hx_hi : x ≤ (if iStar == N - 1 then (iStar + 1) * H else (iStar + 1) * H - 1) := by
      by_cases htop : iStar = N - 1
      · simp only [htop, beq_self_eq_true, ↓reduceIte, show N - 1 + 1 = N by omega]
        exact hbnd_top
      · have hne : (iStar == N - 1) = false := by simp [htop]
        rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt : x / H < N - 1 := by
          refine Classical.byContradiction fun hge => htop (Nat.min_eq_right (by omega))
        have hiEq : iStar = x / H := Nat.min_eq_left (by omega)
        rw [hiEq]
        have := lt_div_succ_mul x H hH
        omega
    -- Show `fastApSum2 (cnt + 1) - fastApSum2 cnt = 2 * evalH vals H x` by comparing termwise!
    have hdiff : fastApSum2 vals H base step (cnt + 1) - fastApSum2 vals H base step cnt =
        sumInt ((List.range N).map (fun i =>
          intervalSum2 vals H base step (cnt + 1) i - intervalSum2 vals H base step cnt i)) := by
      unfold fastApSum2
      have hsub : ∀ (l : List Nat) (f g : Nat → Int),
          sumInt (l.map f) - sumInt (l.map g) = sumInt (l.map (fun i => f i - g i)) := by
        intro l f g; induction l with
        | nil => rfl
        | cons a as ihl => simp only [List.map_cons, sumInt]; omega
      exact hsub _ _ _
    have hsingle : sumInt ((List.range N).map (fun i =>
        intervalSum2 vals H base step (cnt + 1) i - intervalSum2 vals H base step cnt i)) =
        2 * evalH vals H x := by
      rw [sumInt_single_mw _ _ iStar List.nodup_range (List.mem_range.mpr hiStar_lt)]
      · -- At `i = iStar`: `j1` advances to `cnt`!
        have hhi_ge : base ≤ (if iStar == N - 1 then (iStar + 1) * H else (iStar + 1) * H - 1) :=
          Nat.le_trans (Nat.le_add_right base _) hx_hi
        have hdiv_ge : cnt ≤ ((if iStar == N - 1 then (iStar + 1) * H else (iStar + 1) * H - 1) - base) / step := by
          exact (Nat.le_div_iff_mul_le hstep).mpr (by rw [Nat.mul_comm]; omega)
        let j0 := if base ≥ iStar * H then 0 else (iStar * H - base + step - 1) / step
        have hj0_le : j0 ≤ cnt := by
          simp only [j0]
          by_cases hbg : base ≥ iStar * H
          · simp [hbg]
          · simp only [hbg, ↓reduceIte]
            exact (Nat.div_le_iff_le_mul_add_pred hstep).mpr (by omega)
        have hval : evalH vals H x =
            ((H : Int) - ((x : Int) - (iStar : Int) * (H : Int))) * getI vals iStar +
            ((x : Int) - (iStar : Int) * (H : Int)) * getI vals (iStar + 1) := by
          have hhi' : x ≤ (iStar + 1) * H := by
            by_cases htop : iStar = N - 1
            · rw [htop] at hx_hi ⊢; simp only [beq_self_eq_true, ↓reduceIte] at hx_hi; exact hx_hi
            · have hne : (iStar == N - 1) = false := by simp [htop]
              rw [hne] at hx_hi; simp only [Bool.false_eq_true, ↓reduceIte] at hx_hi; omega
          have h := evalH_on_interval vals h2 H hH iStar x (by omega) hx_lo hhi'
          rw [h]; push_cast
          have : ((iStar : Int) + 1) * (H : Int) - (x : Int) = (H : Int) - ((x : Int) - (iStar : Int) * (H : Int)) := by
            rw [Int.add_mul, Int.one_mul]; omega
          rw [this]
        -- Compute `intervalSum2 ... (cnt + 1) iStar - intervalSum2 ... cnt iStar`
        unfold intervalSum2; dsimp only
        have hnb : (decide (base > if iStar == vals.length - 1 - 1 then (iStar + 1) * H else (iStar + 1) * H - 1)) = false := by
          simp only [N] at hhi_ge
          rw [decide_eq_false_iff_not]; omega
        rw [hnb]
        have hmin1 : min (cnt + 1 - 1) (((if iStar == vals.length - 1 - 1 then (iStar + 1) * H else (iStar + 1) * H - 1) - base) / step) = cnt := by
          rw [Nat.add_sub_cancel]; exact Nat.min_eq_left hdiv_ge
        by_cases hcnt0 : cnt = 0
        · subst hcnt0
          have hj0_0 : (if base ≥ iStar * H then 0 else (iStar * H - base + step - 1) / step) = 0 := by omega
          simp only [Bool.false_or, beq_self_eq_true, ↓reduceIte, show (1 == 0) = false from rfl,
            Bool.false_eq_true, Int.sub_zero]
          rw [hmin1, hj0_0]
          simp only [Nat.le_refl, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
          rw [hval]; simp only [x, Nat.mul_zero, Nat.add_zero]
          have : ((0 - 0 + 1 : Nat) : Int) * ((((H : Int) - ((base : Int) - (iStar : Int) * (H : Int))) * getI vals iStar +
              ((base : Int) - (iStar : Int) * (H : Int)) * getI vals (iStar + 1)) +
            (((H : Int) - ((base : Int) - (iStar : Int) * (H : Int))) * getI vals iStar +
              ((base : Int) - (iStar : Int) * (H : Int)) * getI vals (iStar + 1))) =
            2 * (((H : Int) - ((base : Int) - (iStar : Int) * (H : Int))) * getI vals iStar +
              ((base : Int) - (iStar : Int) * (H : Int)) * getI vals (iStar + 1)) := by omega
          exact this
        · have hcne : (cnt == 0) = false := by simp [hcnt0]
          have hmin0 : min (cnt - 1) (((if iStar == vals.length - 1 - 1 then (iStar + 1) * H else (iStar + 1) * H - 1) - base) / step) = cnt - 1 :=
            Nat.min_eq_left (by omega)
          simp only [Bool.false_or, hcne, show (cnt + 1 == 0) = false by simp, Bool.false_eq_true, ↓reduceIte]
          rw [hmin1, hmin0]
          have hj0_le' : (if base ≥ iStar * H then 0 else (iStar * H - base + step - 1) / step) ≤ cnt := hj0_le
          simp only [hj0_le', ↓reduceIte]
          by_cases hj0_eq : (if base ≥ iStar * H then 0 else (iStar * H - base + step - 1) / step) = cnt
          · rw [hj0_eq]
            have hnot : ¬ (cnt ≤ cnt - 1) := by omega
            simp only [hnot, ↓reduceIte, Int.sub_zero, Nat.sub_self]
            rw [hval]; simp only [x]; omega
          · have hle_prev : (if base ≥ iStar * H then 0 else (iStar * H - base + step - 1) / step) ≤ cnt - 1 := by omega
            simp only [hle_prev, ↓reduceIte]
            rw [hval]; simp only [x]
            have em : ((cnt - j0 + 1 : Nat) : Int) = ((cnt - 1 - j0 + 1 : Nat) : Int) + 1 := by omega
            have e1 : ((base + step * cnt : Nat) : Int) =
                ((base + step * (cnt - 1) : Nat) : Int) + (step : Int) := by
              have : base + step * cnt = base + step * (cnt - 1) + step := by
                cases cnt with
                | zero => omega
                | succ c => rw [Nat.mul_succ, Nat.add_sub_cancel]; omega
              omega
            have e2 : ((base + step * (cnt - 1) : Nat) : Int) =
                ((base + step * j0 : Nat) : Int) + ((cnt - 1 - j0 : Nat) : Int) * (step : Int) := by
              have : base + step * (cnt - 1) = base + step * j0 + (cnt - 1 - j0) * step := by
                rw [Nat.add_assoc, Nat.mul_comm (cnt - 1 - j0) step, ← Nat.mul_add, Nat.add_sub_cancel' hle_prev]
              omega
            have e3 : ((cnt - 1 - j0 + 1 : Nat) : Int) = ((cnt - 1 - j0 : Nat) : Int) + 1 := by omega
            change ((cnt - j0 + 1 : Nat) : Int) * _ - ((cnt - 1 - j0 + 1 : Nat) : Int) * _ = _
            rw [em, e1, e2, e3]
            let r0 : Int := ((base + step * j0 : Nat) : Int) - (iStar : Int) * (H : Int)
            let d : Int := ((cnt - 1 - j0 : Nat) : Int)
            have hstep' := interval_step_id (H : Int) r0 d (step : Int) (getI vals iStar) (getI vals (iStar + 1))
            have ha : ((base + step * j0 : Nat) : Int) + d * (step : Int) + (step : Int) - (iStar : Int) * (H : Int) =
                r0 + d * (step : Int) + (step : Int) := by simp only [r0]; omega
            have hb : ((base + step * j0 : Nat) : Int) + d * (step : Int) - (iStar : Int) * (H : Int) =
                r0 + d * (step : Int) := by simp only [r0]; omega
            rw [ha, hb]; exact hstep'
      · -- At `i ≠ iStar`, `intervalSum2` is unchanged between `cnt` and `cnt + 1`!
        intro i hi hne
        rw [List.mem_range] at hi
        let hi_i := if i == vals.length - 1 - 1 then (i + 1) * H else (i + 1) * H - 1
        unfold intervalSum2; dsimp only
        by_cases hgt : base > hi_i
        · have hgtt : decide (base > hi_i) = true := decide_eq_true hgt
          simp only [hi_i] at hgtt
          simp only [hgtt, Bool.true_or, ↓reduceIte, Int.sub_self]
        · have hgtf : decide (base > hi_i) = false := decide_eq_false hgt
          simp only [hi_i] at hgtf
          rw [hgtf]
          by_cases hlt : i < iStar
          · -- `hi_i < iStar * H ≤ x = base + step * cnt`, so `(hi_i - base) / step < cnt`!
            have hhi_lt : hi_i < x := by
              have hneN : (i == vals.length - 1 - 1) = false := by simp; omega
              simp only [hi_i, hneN, Bool.false_eq_true, ↓reduceIte]
              have h1 : (i + 1) * H ≤ iStar * H := Nat.mul_le_mul_right H (by omega)
              have h2 : 1 ≤ (i + 1) * H := Nat.mul_pos (Nat.succ_pos i) hH
              omega
            have hdiv_lt : (hi_i - base) / step < cnt := by
              exact (Nat.div_lt_iff_lt_mul hstep).mpr (by rw [Nat.mul_comm]; omega)
            have hcnt_pos : cnt ≠ 0 := by
              have := Nat.zero_le ((hi_i - base) / step); omega
            have hcne : (cnt == 0) = false := by simp [hcnt_pos]
            simp only [Bool.false_or, hcne, show (cnt + 1 == 0) = false by simp, Bool.false_eq_true, ↓reduceIte]
            have hm1 : min (cnt + 1 - 1) ((hi_i - base) / step) = (hi_i - base) / step :=
              Nat.min_eq_right (by omega)
            have hm0 : min (cnt - 1) ((hi_i - base) / step) = (hi_i - base) / step :=
              Nat.min_eq_right (by omega)
            simp only [hi_i] at hm1 hm0
            rw [hm1, hm0]; omega
          · -- `iStar < i`, so `x < i * H`, hence `j0 > cnt` (and `cnt = 0` or `j0 > cnt - 1`)!
            have hx_lt : x < i * H := by
              have hneN : (iStar == N - 1) = false := by simp; omega
              rw [hneN] at hx_hi; simp only [Bool.false_eq_true, ↓reduceIte] at hx_hi
              have h1 : (iStar + 1) * H ≤ i * H := Nat.mul_le_mul_right H (by omega)
              have h2 : 1 ≤ (iStar + 1) * H := Nat.mul_pos (Nat.succ_pos iStar) hH
              omega
            have hbg : ¬ (base ≥ i * H) := by omega
            have hj0_gt : cnt < (i * H - base + step - 1) / step := by
              exact (Nat.lt_div_iff_mul_lt hstep).mpr (by rw [Nat.mul_comm]; omega)
            have hnot1 : ¬ ((if base ≥ i * H then 0 else (i * H - base + step - 1) / step) ≤
                min (cnt + 1 - 1) ((hi_i - base) / step)) := by simp [hbg]; omega
            have hnot0 : ¬ ((if base ≥ i * H then 0 else (i * H - base + step - 1) / step) ≤
                min (cnt - 1) ((hi_i - base) / step)) := by simp [hbg]; omega
            simp only [hi_i] at hnot1 hnot0
            by_cases hcnt0 : cnt = 0
            · subst hcnt0
              simp only [Bool.false_or, beq_self_eq_true, ↓reduceIte, show (1 == 0) = false from rfl,
                Bool.false_eq_true, Int.sub_zero, hnot1]
            · have hcne : (cnt == 0) = false := by simp [hcnt0]
              simp only [Bool.false_or, hcne, show (cnt + 1 == 0) = false by simp, Bool.false_eq_true, ↓reduceIte,
                hnot1, hnot0]; omega
    have hgoal : fastApSum2 vals H base step (cnt + 1) =
        fastApSum2 vals H base step cnt + 2 * evalH vals H x := by omega
    rw [hgoal]

/-- Twice the exact sum `2 · ∑_{j=0}^{cnt-1} evalH vals H (40 * Int.natAbs (lo + step * j))`,
computed in O(knots) by splitting negative and nonnegative terms. -/
def fastSymApSum2 (vals : List Int) (H : Nat) (lo : Int) (step cnt : Nat) : Int :=
  if cnt == 0 then 0
  else if 0 ≤ lo then
    fastApSum2 vals H (40 * lo.toNat) (40 * step) cnt
  else
    let negCnt := min cnt (((-lo - 1) / (step : Int)).toNat + 1)
    let posCnt := cnt - negCnt
    let negBase := (-(lo + (step : Int) * ((negCnt - 1 : Nat) : Int))).toNat
    let posBase := (lo + (step : Int) * (negCnt : Int)).toNat
    fastApSum2 vals H (40 * negBase) (40 * step) negCnt +
    fastApSum2 vals H (40 * posBase) (40 * step) posCnt

private theorem sumInt_rev (l : List Int) : sumInt l.reverse = sumInt l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, sumInt_append, ih]
    simp only [sumInt, Int.add_zero]; omega

theorem fastSymApSum2_eq (vals : List Int) (h2 : 2 ≤ vals.length) (H : Nat) (lo : Int)
    (step cnt : Nat) (hH : 1 ≤ H) (hstep : 1 ≤ step)
    (hbnd : ∀ j < cnt, 40 * Int.natAbs (lo + (step : Int) * (j : Int)) ≤ (vals.length - 1) * H) :
    2 * sumInt ((List.range cnt).map (fun j : Nat => evalH vals H (40 * Int.natAbs (lo + (step : Int) * (j : Int))))) =
      fastSymApSum2 vals H lo step cnt := by
  unfold fastSymApSum2
  by_cases hc0 : cnt = 0
  · subst hc0; simp only [List.range_zero, List.map_nil, sumInt, Int.mul_zero, beq_self_eq_true, ↓reduceIte]
  · have hcf : (cnt == 0) = false := by simp [hc0]
    rw [hcf]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlo : 0 ≤ lo
    · simp only [hlo, ↓reduceIte]
      have hmap : (List.range cnt).map (fun j : Nat => evalH vals H (40 * Int.natAbs (lo + (step : Int) * (j : Int)))) =
          (List.range cnt).map (fun j : Nat => evalH vals H (40 * lo.toNat + 40 * step * j)) := by
        apply List.map_congr_left; intro j _
        congr 1; rw [Nat.mul_assoc]; omega
      rw [hmap]
      exact fastApSum2_eq vals h2 H (40 * lo.toNat) (40 * step) hH (by omega) cnt
        (Or.inr (by
          have h := hbnd (cnt - 1) (by omega)
          rw [Nat.mul_assoc]; omega))
    · simp only [hlo, ↓reduceIte]
      let negCnt := min cnt (((-lo - 1) / (step : Int)).toNat + 1)
      let posCnt := cnt - negCnt
      have hneg_pos : 1 ≤ negCnt := by simp only [negCnt]; omega
      have hneg_le : negCnt ≤ cnt := Nat.min_le_left _ _
      -- Split `range cnt` into `[0..negCnt)` and `[negCnt..cnt)`
      have hsplit : List.range cnt =
          List.range negCnt ++ (List.range posCnt).map (fun j => negCnt + j) := by
        have hrec : ∀ a b, List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j) := by
          intro a b; induction b with
          | zero => simp
          | succ b ihb =>
            rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, List.range_succ,
              List.map_append, List.map_singleton, ← List.append_assoc, ihb]
        rw [show cnt = negCnt + posCnt by omega, hrec]
      rw [hsplit, List.map_append, sumInt_append, Int.mul_add]
      -- First half: all `j < negCnt` have `lo + step * j < 0`
      have hneg_sign : ∀ j < negCnt, lo + (step : Int) * (j : Int) < 0 := by
        intro j hj
        have hq0 : 0 ≤ (-lo - 1) / (step : Int) := Int.ediv_nonneg (by omega) (by omega)
        have hj1 : j ≤ ((-lo - 1) / (step : Int)).toNat := by simp only [negCnt] at hj; omega
        have hj2 : (j : Int) ≤ (-lo - 1) / (step : Int) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hj2 (show (0 : Int) ≤ (step : Int) by omega)
        have hdm : (step : Int) * ((-lo - 1) / (step : Int)) ≤ -lo - 1 := by
          have := Int.mul_ediv_add_emod (-lo - 1) (step : Int)
          have hrem : 0 ≤ (-lo - 1) % (step : Int) := Int.emod_nonneg _ (by omega)
          omega
        omega
      let negBase := (-(lo + (step : Int) * ((negCnt - 1 : Nat) : Int))).toNat
      have hpart1 : 2 * sumInt ((List.range negCnt).map (fun j : Nat =>
            evalH vals H (40 * Int.natAbs (lo + (step : Int) * (j : Int))))) =
          fastApSum2 vals H (40 * negBase) (40 * step) negCnt := by
        -- Reverse `range negCnt`: index `j' = negCnt - 1 - j` increases `|lo + step * j|` from `negBase`!
        have hrev : (List.range negCnt).reverse = (List.range negCnt).map (fun j' => negCnt - 1 - j') := by
          apply List.ext_getElem (by simp)
          intro k h1 h2
          simp [List.getElem_reverse]
        rw [← sumInt_rev, ← List.map_reverse, hrev, List.map_map]
        have hmap1 : (List.range negCnt).map ((fun j : Nat => evalH vals H (40 * Int.natAbs (lo + (step : Int) * (j : Int)))) ∘
              (fun j' : Nat => negCnt - 1 - j')) =
            (List.range negCnt).map (fun j' : Nat => evalH vals H (40 * negBase + 40 * step * j')) := by
          apply List.map_congr_left; intro j' hj'
          rw [List.mem_range] at hj'
          have hns := hneg_sign (negCnt - 1 - j') (by omega)
          have hns0 := hneg_sign (negCnt - 1) (by omega)
          simp only [Function.comp_def, negBase]
          congr 1
          have h1 : Int.natAbs (lo + (step : Int) * ((negCnt - 1 - j' : Nat) : Int)) =
              (-(lo + (step : Int) * ((negCnt - 1 : Nat) : Int))).toNat + step * j' := by
            have e : ((negCnt - 1 - j' : Nat) : Int) = ((negCnt - 1 : Nat) : Int) - (j' : Int) := by omega
            rw [e] at hns ⊢
            have : (step : Int) * (((negCnt - 1 : Nat) : Int) - (j' : Int)) =
                (step : Int) * ((negCnt - 1 : Nat) : Int) - (step : Int) * (j' : Int) := Int.mul_sub ..
            omega
          rw [h1, Nat.mul_assoc]; omega
        rw [hmap1]
        exact fastApSum2_eq vals h2 H (40 * negBase) (40 * step) hH (by omega) negCnt
          (Or.inr (by
            have h0 := hbnd 0 (by omega)
            have hns0 := hneg_sign (negCnt - 1) (by omega)
            have h0' : 40 * negBase + 40 * step * (negCnt - 1) = 40 * Int.natAbs (lo + (step : Int) * (0 : Int)) := by
              simp only [negBase]; rw [Nat.mul_assoc]; omega
            omega))
      -- Second half: all `j < posCnt` have `lo + step * (negCnt + j) ≥ 0`
      let posBase := (lo + (step : Int) * (negCnt : Int)).toNat
      have hpart2 : 2 * sumInt (((List.range posCnt).map (fun j => negCnt + j)).map (fun j : Nat =>
            evalH vals H (40 * Int.natAbs (lo + (step : Int) * (j : Int))))) =
          fastApSum2 vals H (40 * posBase) (40 * step) posCnt := by
        by_cases hp0 : posCnt = 0
        · rw [hp0]; simp only [List.range_zero, List.map_nil, sumInt, Int.mul_zero]
          simpa [sumInt] using fastApSum2_eq vals h2 H (40 * posBase) (40 * step) hH (by omega) 0 (Or.inl rfl)
        · have hneg_eq : negCnt = ((-lo - 1) / (step : Int)).toNat + 1 := by simp only [negCnt] at hp0 ⊢; omega
          have hpos0 : 0 ≤ lo + (step : Int) * (negCnt : Int) := by
            have hq0 : 0 ≤ (-lo - 1) / (step : Int) := Int.ediv_nonneg (by omega) (by omega)
            have hd := Int.mul_ediv_add_emod (-lo - 1) (step : Int)
            have hrem : (-lo - 1) % (step : Int) < (step : Int) := Int.emod_lt_of_pos _ (by omega)
            have hnc : (negCnt : Int) = (-lo - 1) / (step : Int) + 1 := by omega
            rw [hnc, Int.mul_add, Int.mul_one]; omega
          rw [List.map_map]
          have hmap2 : (List.range posCnt).map ((fun j : Nat => evalH vals H (40 * Int.natAbs (lo + (step : Int) * (j : Int)))) ∘
                (fun j : Nat => negCnt + j)) =
              (List.range posCnt).map (fun j : Nat => evalH vals H (40 * posBase + 40 * step * j)) := by
            apply List.map_congr_left; intro j _
            simp only [Function.comp_def, posBase]
            congr 1
            have : Int.natAbs (lo + (step : Int) * ((negCnt + j : Nat) : Int)) =
                (lo + (step : Int) * (negCnt : Int)).toNat + step * j := by
              have : (step : Int) * ((negCnt + j : Nat) : Int) =
                  (step : Int) * (negCnt : Int) + (step : Int) * (j : Int) := by push_cast; exact Int.mul_add ..
              omega
            rw [this, Nat.mul_assoc]; omega
          rw [hmap2]
          exact fastApSum2_eq vals h2 H (40 * posBase) (40 * step) hH (by omega) posCnt
            (Or.inr (by
              have hlast := hbnd (cnt - 1) (by omega)
              have e : 40 * posBase + 40 * step * (posCnt - 1) =
                  40 * Int.natAbs (lo + (step : Int) * ((cnt - 1 : Nat) : Int)) := by
                simp only [posBase]
                have : (step : Int) * ((cnt - 1 : Nat) : Int) =
                    (step : Int) * (negCnt : Int) + (step : Int) * ((posCnt - 1 : Nat) : Int) := by
                  have : cnt - 1 = negCnt + (posCnt - 1) := by omega
                  rw [this]; push_cast; exact Int.mul_add ..
                rw [Nat.mul_assoc]; omega
              omega))
      rw [hpart1, hpart2]

/-! ## Lower bound on the exceptional queen weight `E_r` -/

/-- Exact lower bound check for `E_r`: verifies `E_bound ≤ F(|x-c|) + F(|y-c|) + P_r(|t|)`
for every `t ∈ groupDiffs r` whose intersection `x = (a_r - t)/2, y = (a_r + t)/2` lies in `[2-k, k]`.
For `E_bound = 0`, this is trivial by nonnegativity (`O(1)` time for all large `k`!). -/
def checkExtraBound (k r : Nat) (c : Int) (H : Nat) (curve : List Int)
    (a_r : Int) (ebound : Int) : Bool :=
  if ebound ≤ 0 then true
  else
    (groupDiffs r).all fun t =>
      let x := (a_r - t) / 2
      let y := (a_r + t) / 2
      if (2 - (k : Int) ≤ x && x ≤ (k : Int)) && (2 - (k : Int) ≤ y && y ≤ (k : Int)) then
        decide (ebound ≤ evalH ROW24 H (40 * Int.natAbs (x - c)) +
          evalH ROW24 H (40 * Int.natAbs (y - c)) + evalH curve H (40 * Int.natAbs t))
      else true

/-! ## Main line-weight exclusion theorem (`eq:weight`) -/

private theorem sumInt_perm_mw {l₁ l₂ : List Int} (hp : l₁.Perm l₂) : sumInt l₁ = sumInt l₂ := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [sumInt, ih]
  | swap a b l => simp [sumInt]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def kongOkScale (k e : Nat) (c : Int) (H : Nat) : Bool :=
  let r1 := k - e
  let r2 := k + e
  decide (1 ≤ H) &&
  decide (-(H : Int) ≤ (2 - (k : Int)) - c) &&
  decide ((k : Int) - c ≤ (H : Int)) &&
  decide (40 * ((r1 : Int) - 2) ≤ 17 * (H : Int)) &&
  decide (-(17 * (H : Int)) ≤ 40 * ((4 - (r1 : Int)) - 2 * c)) &&
  decide (40 * (((r1 : Int) - 4) - 2 * c) ≤ 17 * (H : Int)) &&
  decide (40 * ((r2 : Int) - 2) ≤ 64 * (H : Int)) &&
  decide (-(64 * (H : Int)) ≤ 40 * ((4 - (r2 : Int)) - 2 * c)) &&
  decide (40 * (((r2 : Int) - 4) - 2 * c) ≤ 64 * (H : Int))

def kongOkExtra (k e d : Nat) (c : Int) (H : Nat) (e1 e2 : Int) : Bool :=
  let r1 := k - e
  let r2 := k + e
  let a1 := extraSum k d r1
  let a2 := extraSum k d r2
  decide (0 ≤ e1) && decide (0 ≤ e2) &&
  checkExtraBound k r1 c H SHORT24 a1 e1 &&
  checkExtraBound k r2 c H LONG24 a2 e2

def kongAvail2 (k e : Nat) (c : Int) (H : Nat) : Int :=
  let r1 := k - e
  let r2 := k + e
  2 * fastSymApSum2 ROW24 H ((2 - (k : Int)) - c) 2 k +
  fastSymApSum2 SHORT24 H (2 - (r1 : Int)) 4 (r1 / 2) +
  fastSymApSum2 SHORT24 H ((4 - (r1 : Int)) - 2 * c) 4 (r1 / 2 - 1) +
  fastSymApSum2 LONG24 H (2 - (r2 : Int)) 4 (r2 / 2) +
  fastSymApSum2 LONG24 H ((4 - (r2 : Int)) - 2 * c) 4 (r2 / 2 - 1)

def kongReq2 (k : Nat) (H : Nat) (e1 e2 : Int) : Int :=
  2 * (((k - 2 : Nat) : Int) * TARGET24 * (H : Int) + e1 + e2)

/-- Given `(k, e, d)` with scale `H ≥ 1`, shift `c`, and exceptional lower bounds `e1, e2 ≥ 0`:
if the bounds hold for the four families and `2 * avail < 2 * ((k - 2) * TARGET24 * H + e1 + e2)`,
then NO `Q` can satisfy `WeakleyProfile k e d Q`. -/
def kongCheckProfile (k e d : Nat) (c : Int) (H : Nat) (e1 e2 : Int) : Bool :=
  kongOkScale k e c H && kongOkExtra k e d c H e1 e2 &&
  decide (kongAvail2 k e c H < kongReq2 k H e1 e2)

private theorem abs_pair_cases (a b : Int) :
    (max a.natAbs b.natAbs - min a.natAbs b.natAbs = (b - a).natAbs ∧
     max a.natAbs b.natAbs + min a.natAbs b.natAbs = (a + b).natAbs) ∨
    (max a.natAbs b.natAbs - min a.natAbs b.natAbs = (a + b).natAbs ∧
     max a.natAbs b.natAbs + min a.natAbs b.natAbs = (b - a).natAbs) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩

private def slotWR (H : Nat) (c : Int) (x : Int) : Int :=
  evalH ROW24 H (40 * Int.natAbs (x - c))

private def slotWT (H r1 : Nat) (t : Int) : Int :=
  if t % 4 == ((2 - (r1 : Int)) % 4) then evalH SHORT24 H (40 * Int.natAbs t)
  else evalH LONG24 H (40 * Int.natAbs t)

private def slotWS (H r1 : Nat) (c : Int) (s : Int) : Int :=
  if s % 4 == ((r1 : Int) % 4) then evalH SHORT24 H (40 * Int.natAbs (s - 2 * c))
  else evalH LONG24 H (40 * Int.natAbs (s - 2 * c))

private theorem row24_len : ROW24.length = 41 := by decide
private theorem short24_len : SHORT24.length = 18 := by decide
private theorem long24_len : LONG24.length = 65 := by decide

private theorem mem_groupDiffs_info (r : Nat) (hr : r % 2 = 0) (H M : Nat)
    (hB : 40 * ((r : Int) - 2) ≤ (M : Int) * (H : Int)) (t : Int) (ht : t ∈ groupDiffs r) :
    t % 4 = (2 - (r : Int)) % 4 ∧ 40 * Int.natAbs t ≤ M * H := by
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ht
  rw [List.mem_range] at hit
  refine ⟨by omega, ?_⟩
  have h1 : 40 * Int.natAbs (2 - (r : Int) + 4 * (it : Int)) ≤ (M : Int) * (H : Int) := by
    have hlo : -((r : Int) - 2) ≤ 2 - (r : Int) + 4 * (it : Int) := by omega
    have hhi : 2 - (r : Int) + 4 * (it : Int) ≤ (r : Int) - 2 := by omega
    omega
  exact_mod_cast h1

private theorem mem_groupSums_info (r : Nat) (hr : r % 2 = 0) (c : Int) (H M : Nat)
    (hBlo : -((M : Int) * (H : Int)) ≤ 40 * ((4 - (r : Int)) - 2 * c))
    (hBhi : 40 * (((r : Int) - 4) - 2 * c) ≤ (M : Int) * (H : Int))
    (s : Int) (hs : s ∈ groupSums r) :
    s % 4 = (r : Int) % 4 ∧ 40 * Int.natAbs (s - 2 * c) ≤ M * H := by
  obtain ⟨is, his, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_range] at his
  refine ⟨by omega, ?_⟩
  have h1 : 40 * Int.natAbs (4 - (r : Int) + 4 * (is : Int) - 2 * c) ≤ (M : Int) * (H : Int) := by
    have hlo : (4 - (r : Int)) - 2 * c ≤ 4 - (r : Int) + 4 * (is : Int) - 2 * c := by omega
    have hhi : 4 - (r : Int) + 4 * (is : Int) - 2 * c ≤ ((r : Int) - 4) - 2 * c := by omega
    omega
  exact_mod_cast h1

private theorem kong_reg_queen_lb (k e : Nat) (c : Int) (H : Nat)
    (hk_odd : k % 2 = 1) (he_odd : e % 2 = 1) (he_hi : e ≤ k)
    (hH1 : 1 ≤ H)
    (hXlo : -(H : Int) ≤ (2 - (k : Int)) - c) (hXhi : (k : Int) - c ≤ (H : Int))
    (hT1hi : 40 * (((k - e : Nat) : Int) - 2) ≤ 17 * (H : Int))
    (hS1lo : -(17 * (H : Int)) ≤ 40 * ((4 - ((k - e : Nat) : Int)) - 2 * c))
    (hS1hi : 40 * ((((k - e : Nat) : Int) - 4) - 2 * c) ≤ 17 * (H : Int))
    (hT2hi : 40 * (((k + e : Nat) : Int) - 2) ≤ 64 * (H : Int))
    (hS2lo : -(64 * (H : Int)) ≤ 40 * ((4 - ((k + e : Nat) : Int)) - 2 * c))
    (hS2hi : 40 * ((((k + e : Nat) : Int) - 4) - 2 * c) ≤ 64 * (H : Int))
    (q : Int × Int)
    (hxlo : 2 - (k : Int) ≤ q.1) (hxhi : q.1 ≤ (k : Int))
    (hylo : 2 - (k : Int) ≤ q.2) (hyhi : q.2 ≤ (k : Int))
    (ht_or : q.2 - q.1 ∈ groupDiffs (k - e) ∨ q.2 - q.1 ∈ groupDiffs (k + e))
    (hs_or : q.1 + q.2 ∈ groupSums (k - e) ∨ q.1 + q.2 ∈ groupSums (k + e))
    (hts_ne : (q.1 + q.2) % 4 ≠ (q.2 - q.1) % 4) :
    TARGET24 * (H : Int) ≤
      slotWR H c q.1 + slotWR H c q.2 + slotWT H (k - e) (q.2 - q.1) + slotWS H (k - e) c (q.1 + q.2) := by
  let r1 := k - e
  let r2 := k + e
  have hr1_ev : r1 % 2 = 0 := by omega
  have hr2_ev : r2 % 2 = 0 := by omega
  have hr_mod : (r1 : Int) % 4 ≠ (r2 : Int) % 4 := by omega
  let ax := Int.natAbs (q.1 - c)
  let ay := Int.natAbs (q.2 - c)
  let u := 40 * max ax ay
  let v := 40 * min ax ay
  have huv_le : v ≤ u := Nat.mul_le_mul_left 40 (by omega)
  have hu40 : u ≤ 40 * H := by
    have : ax ≤ H := by simp only [ax]; omega
    have : ay ≤ H := by simp only [ay]; omega
    simp only [u]; omega
  have hdiag_pair : (u - v = 40 * Int.natAbs (q.2 - q.1) ∧ u + v = 40 * Int.natAbs (q.1 + q.2 - 2 * c)) ∨
      (u - v = 40 * Int.natAbs (q.1 + q.2 - 2 * c) ∧ u + v = 40 * Int.natAbs (q.2 - q.1)) := by
    simp only [u, v, ax, ay]
    rw [← Nat.mul_sub_left_distrib, ← Nat.mul_add]
    have hcase := abs_pair_cases (q.1 - c) (q.2 - c)
    rw [show (q.2 - c) - (q.1 - c) = q.2 - q.1 by omega,
        show (q.1 - c) + (q.2 - c) = q.1 + q.2 - 2 * c by omega] at hcase
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
  have hR_pair : slotWR H c q.1 + slotWR H c q.2 = evalH ROW24 H u + evalH ROW24 H v := by
    simp only [slotWR, u, v, ax, ay]
    by_cases h : Int.natAbs (q.1 - c) ≤ Int.natAbs (q.2 - c)
    · rw [Nat.max_eq_right h, Nat.min_eq_left h, Int.add_comm]
    · rw [Nat.max_eq_left (by omega), Nat.min_eq_right (by omega)]
  rcases ht_or with ht1 | ht2 <;> rcases hs_or with hs1 | hs2
  · obtain ⟨htm, htb⟩ := mem_groupDiffs_info r1 hr1_ev H 17 hT1hi _ ht1
    obtain ⟨hsm, hsb⟩ := mem_groupSums_info r1 hr1_ev c H 17 hS1lo hS1hi _ hs1
    have hwt : slotWT H r1 (q.2 - q.1) = evalH SHORT24 H (40 * Int.natAbs (q.2 - q.1)) := by
      have ht' : ((q.2 - q.1) % 4 == (2 - (r1 : Int)) % 4) = true := beq_iff_eq.mpr htm
      simp only [slotWT, ht', ↓reduceIte]
    have hws : slotWS H r1 c (q.1 + q.2) = evalH SHORT24 H (40 * Int.natAbs (q.1 + q.2 - 2 * c)) := by
      have hs' : ((q.1 + q.2) % 4 == (r1 : Int) % 4) = true := beq_iff_eq.mpr hsm
      simp only [slotWS, hs', ↓reduceIte]
    rw [hR_pair, hwt, hws]
    rcases hdiag_pair with ⟨hp1', hp2'⟩ | ⟨hp1', hp2'⟩
    · have hkp := kong_pointwise_short H u v hH1 huv_le hu40 (by rw [hp2']; exact hsb)
      rw [hp1', hp2'] at hkp; exact hkp
    · have hkp := kong_pointwise_short H u v hH1 huv_le hu40 (by rw [hp2']; exact htb)
      rw [hp1', hp2'] at hkp
      have hcomm : ∀ a b c d : Int, a + b + c + d = a + b + d + c := fun a b c d => by omega
      rw [hcomm] at hkp; exact hkp
  · obtain ⟨htm, _⟩ := mem_groupDiffs_info r1 hr1_ev H 17 hT1hi _ ht1
    obtain ⟨hsm, _⟩ := mem_groupSums_info r2 hr2_ev c H 64 hS2lo hS2hi _ hs2
    exfalso; clear hR_pair hdiag_pair huv_le hu40 u v ax ay; omega
  · obtain ⟨htm, _⟩ := mem_groupDiffs_info r2 hr2_ev H 64 hT2hi _ ht2
    obtain ⟨hsm, _⟩ := mem_groupSums_info r1 hr1_ev c H 17 hS1lo hS1hi _ hs1
    exfalso; clear hR_pair hdiag_pair huv_le hu40 u v ax ay; omega
  · obtain ⟨htm, htb⟩ := mem_groupDiffs_info r2 hr2_ev H 64 hT2hi _ ht2
    obtain ⟨hsm, hsb⟩ := mem_groupSums_info r2 hr2_ev c H 64 hS2lo hS2hi _ hs2
    have hwt : slotWT H r1 (q.2 - q.1) = evalH LONG24 H (40 * Int.natAbs (q.2 - q.1)) := by
      have hf : ((q.2 - q.1) % 4 == (2 - (r1 : Int)) % 4) = false := by
        rw [beq_eq_false_iff_ne]; clear hR_pair hdiag_pair huv_le hu40 u v ax ay; omega
      simp only [slotWT, hf, Bool.false_eq_true, ↓reduceIte]
    have hws : slotWS H r1 c (q.1 + q.2) = evalH LONG24 H (40 * Int.natAbs (q.1 + q.2 - 2 * c)) := by
      have hf : ((q.1 + q.2) % 4 == (r1 : Int) % 4) = false := by
        rw [beq_eq_false_iff_ne]; clear hR_pair hdiag_pair huv_le hu40 u v ax ay; omega
      simp only [slotWS, hf, Bool.false_eq_true, ↓reduceIte]
    rw [hR_pair, hwt, hws]
    rcases hdiag_pair with ⟨hp1', hp2'⟩ | ⟨hp1', hp2'⟩
    · have hkp := kong_pointwise_long H u v hH1 huv_le hu40 (by rw [hp2']; exact hsb)
      rw [hp1', hp2'] at hkp; exact hkp
    · have hkp := kong_pointwise_long H u v hH1 huv_le hu40 (by rw [hp2']; exact htb)
      rw [hp1', hp2'] at hkp
      have hcomm : ∀ a b c d : Int, a + b + c + d = a + b + d + c := fun a b c d => by omega
      rw [hcomm] at hkp; exact hkp

/-- Split `Q` into two designated exceptional queens (supplying `a1` and `a2`) and the remaining
`k - 2` regular queens (`a1` and `a2` have opposite residues mod 4, so they are always distinct). -/
theorem kong_weight_excludes (k e d : Nat) (c : Int) (H : Nat) (e1 e2 : Int)
    (hchk : kongCheckProfile k e d c H e1 e2 = true)
    (Q : List (Int × Int)) (hP : WeakleyProfile k e d Q) : False := by
  unfold kongCheckProfile at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hSc, hEx⟩, hlt⟩
  unfold kongOkScale at hSc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSc
  rcases hSc with ⟨⟨⟨⟨⟨⟨⟨⟨hH1, hXlo⟩, hXhi⟩, hT1hi⟩, hS1lo⟩, hS1hi⟩, hT2hi⟩, hS2lo⟩, hS2hi⟩
  -- Keep `hEx` and `hlt` out of local context until needed so `omega` never inspects `ROW24/SHORT24/LONG24`!
  revert hEx hlt
  let r1 := k - e
  let r2 := k + e
  let a1 := extraSum k d r1
  let a2 := extraSum k d r2
  have hr1_ev : r1 % 2 = 0 := by have := hP.hk_odd; have := hP.he_odd; have := hP.he_hi; omega
  have hr2_ev : r2 % 2 = 0 := by have := hP.hk_odd; have := hP.he_odd; omega
  have hr_mod : (r1 : Int) % 4 ≠ (r2 : Int) % 4 := by
    have := hP.he_odd; have := hP.he_hi; omega
  have ha1_mod : a1 % 4 = (r1 : Int) % 4 := by
    unfold a1 extraSum
    by_cases h : ((k : Int) - (d : Int)) % 4 = (r1 : Int) % 4
    · simp [h]
    · have hf : (((k : Int) - (d : Int)) % 4 == (r1 : Int) % 4) = false := by simp [h]
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      have := hP.hk_odd; have := hP.hd_odd; omega
  have ha2_mod : a2 % 4 = (r2 : Int) % 4 := by
    unfold a2 extraSum
    by_cases h : ((k : Int) - (d : Int)) % 4 = (r2 : Int) % 4
    · simp [h]
    · have hf : (((k : Int) - (d : Int)) % 4 == (r2 : Int) % 4) = false := by simp [h]
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      have := hP.hk_odd; have := hP.hd_odd; omega
  have ha12_ne : a1 ≠ a2 := fun h => hr_mod (ha1_mod.symm.trans (h ▸ ha2_mod))
  -- Define slot weight functions (zero on the two exceptional sum slots!)
  let wR := slotWR H c
  let wT := slotWT H r1
  let wS := slotWS H r1 c
  -- Pick one queen `q1 ∈ Q` with `q1.1 + q1.2 = a1`, and one `q2 ∈ Q` with `q2.1 + q2.2 = a2`
  have hmem_a1 : a1 ∈ Q.map (fun q => q.1 + q.2) :=
    hP.permS.mem_iff.mpr (by simp [a1, r1])
  have hmem_a2 : a2 ∈ Q.map (fun q => q.1 + q.2) :=
    hP.permS.mem_iff.mpr (by simp [a2, r2])
  obtain ⟨q1, hq1, hq1s⟩ := List.mem_map.mp hmem_a1
  obtain ⟨q2, hq2, hq2s⟩ := List.mem_map.mp hmem_a2
  have hq12_ne : q1 ≠ q2 := fun h => ha12_ne (hq1s.symm.trans (h ▸ hq2s))
  -- Peel `q1` and `q2` off `Q`: `Q.Perm (q1 :: q2 :: Qrest)`
  let Q1 := Q.erase q1
  have hp1 : Q.Perm (q1 :: Q1) := List.perm_cons_erase hq1
  have hq2_1 : q2 ∈ Q1 := by
    have := hp1.mem_iff.mp hq2; rw [List.mem_cons] at this
    exact this.resolve_left hq12_ne.symm
  let Qrest := Q1.erase q2
  have hp2 : Q.Perm (q1 :: q2 :: Qrest) := hp1.trans (List.Perm.cons q1 (List.perm_cons_erase hq2_1))
  have hQrest_len : Qrest.length = k - 2 := by
    have := hp2.length_eq; rw [hP.card] at this; simp only [List.length_cons] at this; omega
  -- Every queen `q ∈ Q` has odd `x, y ∈ [2 - k, k]`, and its difference `t = y - x` is in `T_{r1}` iff `s = x + y ≡ r1 (mod 4)`!
  have hq_info : ∀ q ∈ Q,
      (2 - (k : Int) ≤ q.1 ∧ q.1 ≤ (k : Int) ∧ (q.1 - (2 - (k : Int))) % 2 = 0) ∧
      (2 - (k : Int) ≤ q.2 ∧ q.2 ≤ (k : Int) ∧ (q.2 - (2 - (k : Int))) % 2 = 0) ∧
      ((q.2 - q.1) ∈ groupDiffs r1 ∨ (q.2 - q.1) ∈ groupDiffs r2) ∧
      (q.1 + q.2) % 4 ≠ (q.2 - q.1) % 4 := by
    intro q hq
    have hx := hP.permX.mem_iff.mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hy := hP.permY.mem_iff.mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have ht := hP.permT.mem_iff.mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
    obtain ⟨ix, hix, hx_eq⟩ := List.mem_map.mp hx
    obtain ⟨iy, hiy, hy_eq⟩ := List.mem_map.mp hy
    rw [List.mem_range] at hix hiy
    have hko := hP.hk_odd
    refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
            List.mem_append.mp ht, by omega⟩
  -- For `q ∈ Qrest`, its sum `q.1 + q.2` belongs to `groupSums r1 ++ groupSums r2`!
  have hS_rest : (Qrest.map (fun q => q.1 + q.2)).Perm (groupSums r1 ++ groupSums r2) := by
    have hpS : (a1 :: a2 :: Qrest.map (fun q => q.1 + q.2)).Perm
        (groupSums r1 ++ [a1] ++ groupSums r2 ++ [a2]) := by
      have h1 := (hp2.map (fun q => q.1 + q.2)).symm.trans hP.permS
      simpa [hq1s, hq2s] using h1
    have hrearr : (groupSums r1 ++ [a1] ++ groupSums r2 ++ [a2]).Perm
        (a1 :: a2 :: (groupSums r1 ++ groupSums r2)) := by
      have p1 : (groupSums r1 ++ [a1]).Perm (a1 :: groupSums r1) :=
        List.perm_append_comm
      have p2 : (groupSums r1 ++ [a1] ++ groupSums r2 ++ [a2]).Perm
          (a2 :: (groupSums r1 ++ [a1] ++ groupSums r2)) :=
        List.perm_append_comm
      have p3 : (a2 :: (groupSums r1 ++ [a1] ++ groupSums r2)).Perm
          (a2 :: a1 :: (groupSums r1 ++ groupSums r2)) := by
        apply List.Perm.cons
        exact (List.Perm.append_right (groupSums r2) p1)
      exact (p2.trans p3).trans (List.Perm.swap _ _ _)
    exact List.Perm.cons_inv (List.Perm.cons_inv (hpS.trans hrearr))
  -- Lower bound on each regular queen `q ∈ Qrest`: `wR q.1 + wR q.2 + wT (q.2 - q.1) + wS (q.1 + q.2) ≥ TARGET24 * H`
  have hreg : ∀ q ∈ Qrest, TARGET24 * (H : Int) ≤ wR q.1 + wR q.2 + wT (q.2 - q.1) + wS (q.1 + q.2) := by
    intro q hq
    have hqQ : q ∈ Q := hp2.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
    obtain ⟨⟨hxlo, hxhi, _⟩, ⟨hylo, hyhi, _⟩, ht_or, hts_ne⟩ := hq_info q hqQ
    have hs_mem := hS_rest.mem_iff.mp (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact kong_reg_queen_lb k e c H hP.hk_odd hP.he_odd hP.he_hi hH1
      hXlo hXhi hT1hi hS1lo hS1hi hT2hi hS2lo hS2hi q hxlo hxhi hylo hyhi
      ht_or (List.mem_append.mp hs_mem) hts_ne
  -- Lower bound on the two exceptional queens `q1` (sum `a1`) and `q2` (sum `a2`)
  intro hlt hEx
  unfold kongOkExtra at hEx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hEx
  rcases hEx with ⟨⟨⟨_he1_0, _he2_0⟩, hex1⟩, hex2⟩
  revert hlt
  have hq1_lb : e1 ≤ wR q1.1 + wR q1.2 + wT (q1.2 - q1.1) := by
    obtain ⟨⟨hxlo, hxhi, _⟩, ⟨hylo, hyhi, _⟩, ht_or, hts_ne⟩ := hq_info q1 hq1
    have ht1 : q1.2 - q1.1 ∈ groupDiffs r1 := by
      rcases ht_or with h | h
      · exact h
      · obtain ⟨it, _, heq⟩ := List.mem_map.mp h
        omega
    have hwt1 : wT (q1.2 - q1.1) = evalH SHORT24 H (40 * Int.natAbs (q1.2 - q1.1)) := by
      obtain ⟨it, _, heq⟩ := List.mem_map.mp ht1
      simp only [wT, slotWT]; rw [show ((q1.2 - q1.1) % 4 == (2 - (r1 : Int)) % 4) = true by simp; omega]; rfl
    rw [hwt1]
    unfold checkExtraBound at hex1
    by_cases he0 : e1 ≤ 0
    · have h1 := evalH_nonneg ROW24 (by rw [row24_len]; omega) all_nonneg_ROW24 H (40 * Int.natAbs (q1.1 - c)) hH1 (by rw [row24_len]; omega)
      have h2 := evalH_nonneg ROW24 (by rw [row24_len]; omega) all_nonneg_ROW24 H (40 * Int.natAbs (q1.2 - c)) hH1 (by rw [row24_len]; omega)
      have h3 := evalH_nonneg SHORT24 (by rw [short24_len]; omega) all_nonneg_SHORT24 H (40 * Int.natAbs (q1.2 - q1.1)) hH1 (by
        rw [short24_len]; exact (mem_groupDiffs_info r1 hr1_ev H 17 hT1hi _ ht1).2)
      simp only [wR, slotWR]; omega
    · simp only [he0, ↓reduceIte] at hex1
      have hm := List.all_eq_true.mp hex1 (q1.2 - q1.1) ht1
      have ex : (a1 - (q1.2 - q1.1)) / 2 = q1.1 := by omega
      have ey : (a1 + (q1.2 - q1.1)) / 2 = q1.2 := by omega
      rw [ex, ey] at hm
      have hb : ((decide (2 - (k : Int) ≤ q1.1) && decide (q1.1 ≤ (k : Int))) &&
                 (decide (2 - (k : Int) ≤ q1.2) && decide (q1.2 ≤ (k : Int)))) = true := by
        simp [hxlo, hxhi, hylo, hyhi]
      rw [hb] at hm
      exact of_decide_eq_true hm
  have hq2_lb : e2 ≤ wR q2.1 + wR q2.2 + wT (q2.2 - q2.1) := by
    obtain ⟨⟨hxlo, hxhi, _⟩, ⟨hylo, hyhi, _⟩, ht_or, hts_ne⟩ := hq_info q2 hq2
    have ht2 : q2.2 - q2.1 ∈ groupDiffs r2 := by
      rcases ht_or with h | h
      · obtain ⟨it, _, heq⟩ := List.mem_map.mp h
        omega
      · exact h
    have hwt2 : wT (q2.2 - q2.1) = evalH LONG24 H (40 * Int.natAbs (q2.2 - q2.1)) := by
      obtain ⟨it, _, heq⟩ := List.mem_map.mp ht2
      simp only [wT, slotWT]; rw [show ((q2.2 - q2.1) % 4 == (2 - (r1 : Int)) % 4) = false by simp; omega]; rfl
    rw [hwt2]
    unfold checkExtraBound at hex2
    by_cases he0 : e2 ≤ 0
    · have h1 := evalH_nonneg ROW24 (by rw [row24_len]; omega) all_nonneg_ROW24 H (40 * Int.natAbs (q2.1 - c)) hH1 (by rw [row24_len]; omega)
      have h2 := evalH_nonneg ROW24 (by rw [row24_len]; omega) all_nonneg_ROW24 H (40 * Int.natAbs (q2.2 - c)) hH1 (by rw [row24_len]; omega)
      have h3 := evalH_nonneg LONG24 (by rw [long24_len]; omega) all_nonneg_LONG24 H (40 * Int.natAbs (q2.2 - q2.1)) hH1 (by
        rw [long24_len]; exact (mem_groupDiffs_info r2 hr2_ev H 64 hT2hi _ ht2).2)
      simp only [wR, slotWR]; omega
    · simp only [he0, ↓reduceIte] at hex2
      have hm := List.all_eq_true.mp hex2 (q2.2 - q2.1) ht2
      have ex : (a2 - (q2.2 - q2.1)) / 2 = q2.1 := by omega
      have ey : (a2 + (q2.2 - q2.1)) / 2 = q2.2 := by omega
      rw [ex, ey] at hm
      have hb : ((decide (2 - (k : Int) ≤ q2.1) && decide (q2.1 ≤ (k : Int))) &&
                 (decide (2 - (k : Int) ≤ q2.2) && decide (q2.2 ≤ (k : Int)))) = true := by
        simp [hxlo, hxhi, hylo, hyhi]
      rw [hb] at hm
      exact of_decide_eq_true hm
  -- Sum over all `k` queens: lower bound vs total available weight!
  have hsum_reg : ((k - 2 : Nat) : Int) * (TARGET24 * (H : Int)) ≤
      sumInt (Qrest.map (fun q => wR q.1 + wR q.2 + wT (q.2 - q.1) + wS (q.1 + q.2))) := by
    have haux : ∀ (L : List (Int × Int)) (B : Int) (f : Int × Int → Int),
        (∀ q ∈ L, B ≤ f q) → (L.length : Int) * B ≤ sumInt (L.map f) := by
      intro L B f hB
      induction L with
      | nil => simp [sumInt]
      | cons q qs ih =>
        simp only [List.length_cons, List.map_cons, sumInt]
        have h1 := hB q (List.mem_cons_self ..)
        have h2 := ih (fun q' hq' => hB q' (List.mem_cons_of_mem _ hq'))
        push_cast; rw [Int.add_mul, Int.one_mul]; omega
    rw [← hQrest_len]
    exact haux Qrest (TARGET24 * (H : Int)) _ hreg
  -- Rearrange sum of queen weights into sum over the four prescribed line lists!
  have hsplit_sum :
      sumInt (Qrest.map (fun q => wR q.1 + wR q.2 + wT (q.2 - q.1) + wS (q.1 + q.2))) +
      (wR q1.1 + wR q1.2 + wT (q1.2 - q1.1)) + (wR q2.1 + wR q2.2 + wT (q2.2 - q2.1)) =
      sumInt (Q.map (fun q => wR q.1)) + sumInt (Q.map (fun q => wR q.2)) +
      sumInt (Q.map (fun q => wT (q.2 - q.1))) + sumInt (Qrest.map (fun q => wS (q.1 + q.2))) := by
    have hlin4 : ∀ (L : List (Int × Int)),
        sumInt (L.map (fun q => wR q.1 + wR q.2 + wT (q.2 - q.1) + wS (q.1 + q.2))) =
        sumInt (L.map (fun q => wR q.1)) + sumInt (L.map (fun q => wR q.2)) +
        sumInt (L.map (fun q => wT (q.2 - q.1))) + sumInt (L.map (fun q => wS (q.1 + q.2))) := by
      intro L; induction L with
      | nil => rfl
      | cons q qs ih => simp only [List.map_cons, sumInt]; omega
    rw [hlin4 Qrest,
      sumInt_perm_mw (hp2.map (fun q => wR q.1)),
      sumInt_perm_mw (hp2.map (fun q => wR q.2)),
      sumInt_perm_mw (hp2.map (fun q => wT (q.2 - q.1)))]
    simp only [List.map_cons, sumInt]; omega
  -- Evaluate the four line sums via `fastSymApSum2_eq`!
  have hSumX : 2 * sumInt (Q.map (fun q => wR q.1)) = fastSymApSum2 ROW24 H ((2 - (k : Int)) - c) 2 k := by
    have hp : (Q.map (fun q => wR q.1)).Perm ((shiftedCoords k).map wR) := by
      have := hP.permX.map wR; simpa [List.map_map, Function.comp_def] using this
    rw [sumInt_perm_mw hp]
    unfold shiftedCoords
    rw [List.map_map]
    have hm : (List.range k).map (wR ∘ (fun i : Nat => 2 - (k : Int) + 2 * (i : Int))) =
        (List.range k).map (fun i : Nat => evalH ROW24 H (40 * Int.natAbs ((2 - (k : Int) - c) + 2 * (i : Int)))) := by
      apply List.map_congr_left; intro i _; simp only [Function.comp_def, wR, slotWR]; congr 2; omega
    rw [hm]
    exact fastSymApSum2_eq ROW24 (by rw [row24_len]; omega) H ((2 - (k : Int)) - c) 2 k hH1 (by omega)
      (fun j hj => by rw [row24_len]; omega)
  have hSumY : 2 * sumInt (Q.map (fun q => wR q.2)) = fastSymApSum2 ROW24 H ((2 - (k : Int)) - c) 2 k := by
    have hp : (Q.map (fun q => wR q.2)).Perm ((shiftedCoords k).map wR) := by
      have := hP.permY.map wR; simpa [List.map_map, Function.comp_def] using this
    rw [sumInt_perm_mw hp]
    unfold shiftedCoords
    rw [List.map_map]
    have hm : (List.range k).map (wR ∘ (fun i : Nat => 2 - (k : Int) + 2 * (i : Int))) =
        (List.range k).map (fun i : Nat => evalH ROW24 H (40 * Int.natAbs ((2 - (k : Int) - c) + 2 * (i : Int)))) := by
      apply List.map_congr_left; intro i _; simp only [Function.comp_def, wR, slotWR]; congr 2; omega
    rw [hm]
    exact fastSymApSum2_eq ROW24 (by rw [row24_len]; omega) H ((2 - (k : Int)) - c) 2 k hH1 (by omega)
      (fun j hj => by rw [row24_len]; omega)
  have hSumT : 2 * sumInt (Q.map (fun q => wT (q.2 - q.1))) =
      fastSymApSum2 SHORT24 H (2 - (r1 : Int)) 4 (r1 / 2) +
      fastSymApSum2 LONG24 H (2 - (r2 : Int)) 4 (r2 / 2) := by
    have hp : (Q.map (fun q => wT (q.2 - q.1))).Perm ((groupDiffs r1 ++ groupDiffs r2).map wT) := by
      have := hP.permT.map wT; simpa [List.map_map, Function.comp_def] using this
    rw [sumInt_perm_mw hp, List.map_append, sumInt_append, Int.mul_add]
    congr 1
    · unfold groupDiffs; rw [List.map_map]
      have hm : (List.range (r1 / 2)).map (wT ∘ (fun i : Nat => 2 - (r1 : Int) + 4 * (i : Int))) =
          (List.range (r1 / 2)).map (fun i : Nat => evalH SHORT24 H (40 * Int.natAbs ((2 - (r1 : Int)) + 4 * (i : Int)))) := by
        apply List.map_congr_left; intro i _; simp only [Function.comp_def, wT, slotWT]
        have h : ((2 - (r1 : Int) + 4 * (i : Int)) % 4 == (2 - (r1 : Int)) % 4) = true := by
          rw [beq_iff_eq]; omega
        simp only [h, ↓reduceIte]
      rw [hm]
      exact fastSymApSum2_eq SHORT24 (by rw [short24_len]; omega) H (2 - (r1 : Int)) 4 (r1 / 2) hH1 (by omega)
        (fun j hj => by rw [short24_len]; omega)
    · unfold groupDiffs; rw [List.map_map]
      have hm : (List.range (r2 / 2)).map (wT ∘ (fun i : Nat => 2 - (r2 : Int) + 4 * (i : Int))) =
          (List.range (r2 / 2)).map (fun i : Nat => evalH LONG24 H (40 * Int.natAbs ((2 - (r2 : Int)) + 4 * (i : Int)))) := by
        apply List.map_congr_left; intro i _; simp only [Function.comp_def, wT, slotWT]
        have h : ((2 - (r2 : Int) + 4 * (i : Int)) % 4 == (2 - (r1 : Int)) % 4) = false := by
          rw [beq_eq_false_iff_ne]; omega
        simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [hm]
      exact fastSymApSum2_eq LONG24 (by rw [long24_len]; omega) H (2 - (r2 : Int)) 4 (r2 / 2) hH1 (by omega)
        (fun j hj => by rw [long24_len]; omega)
  have hSumS : 2 * sumInt (Qrest.map (fun q => wS (q.1 + q.2))) =
      fastSymApSum2 SHORT24 H ((4 - (r1 : Int)) - 2 * c) 4 (r1 / 2 - 1) +
      fastSymApSum2 LONG24 H ((4 - (r2 : Int)) - 2 * c) 4 (r2 / 2 - 1) := by
    have hp : (Qrest.map (fun q => wS (q.1 + q.2))).Perm ((groupSums r1 ++ groupSums r2).map wS) := by
      have := hS_rest.map wS; simpa [List.map_map, Function.comp_def] using this
    rw [sumInt_perm_mw hp, List.map_append, sumInt_append, Int.mul_add]
    congr 1
    · unfold groupSums; rw [List.map_map]
      have hm : (List.range (r1 / 2 - 1)).map (wS ∘ (fun i : Nat => 4 - (r1 : Int) + 4 * (i : Int))) =
          (List.range (r1 / 2 - 1)).map (fun i : Nat =>
            evalH SHORT24 H (40 * Int.natAbs (((4 - (r1 : Int)) - 2 * c) + 4 * (i : Int)))) := by
        apply List.map_congr_left; intro i _; simp only [Function.comp_def, wS, slotWS]
        have h : ((4 - (r1 : Int) + 4 * (i : Int)) % 4 == (r1 : Int) % 4) = true := by
          rw [beq_iff_eq]; omega
        simp only [h, ↓reduceIte]
        congr 2; omega
      rw [hm]
      exact fastSymApSum2_eq SHORT24 (by rw [short24_len]; omega) H ((4 - (r1 : Int)) - 2 * c) 4 (r1 / 2 - 1) hH1 (by omega)
        (fun j hj => by rw [short24_len]; omega)
    · unfold groupSums; rw [List.map_map]
      have hm : (List.range (r2 / 2 - 1)).map (wS ∘ (fun i : Nat => 4 - (r2 : Int) + 4 * (i : Int))) =
          (List.range (r2 / 2 - 1)).map (fun i : Nat =>
            evalH LONG24 H (40 * Int.natAbs (((4 - (r2 : Int)) - 2 * c) + 4 * (i : Int)))) := by
        apply List.map_congr_left; intro i _; simp only [Function.comp_def, wS, slotWS]
        have h : ((4 - (r2 : Int) + 4 * (i : Int)) % 4 == (r1 : Int) % 4) = false := by
          rw [beq_eq_false_iff_ne]; omega
        simp only [h, Bool.false_eq_true, ↓reduceIte]
        congr 2; omega
      rw [hm]
      exact fastSymApSum2_eq LONG24 (by rw [long24_len]; omega) H ((4 - (r2 : Int)) - 2 * c) 4 (r2 / 2 - 1) hH1 (by omega)
        (fun j hj => by rw [long24_len]; omega)
  -- Final contradiction: `req2 ≤ avail2 < req2`!
  have hsum_reg' : ((k - 2 : Nat) : Int) * TARGET24 * (H : Int) ≤
      sumInt (Qrest.map (fun q => wR q.1 + wR q.2 + wT (q.2 - q.1) + wS (q.1 + q.2))) := by
    rw [Int.mul_assoc]; exact hsum_reg
  have htotal0 : 2 * (((k - 2 : Nat) : Int) * TARGET24 * (H : Int) + e1 + e2) ≤
      2 * sumInt (Q.map (fun q => wR q.1)) + 2 * sumInt (Q.map (fun q => wR q.2)) +
      2 * sumInt (Q.map (fun q => wT (q.2 - q.1))) + 2 * sumInt (Qrest.map (fun q => wS (q.1 + q.2))) := by
    clear hSumX hSumY hSumT hSumS
    omega
  rw [hSumX, hSumY, hSumT, hSumS] at htotal0
  have htotal : kongReq2 k H e1 e2 ≤ kongAvail2 k e c H := by
    unfold kongReq2 kongAvail2
    change 2 * (((k - 2 : Nat) : Int) * TARGET24 * (H : Int) + e1 + e2) ≤
      2 * fastSymApSum2 ROW24 H ((2 - (k : Int)) - c) 2 k +
      fastSymApSum2 SHORT24 H (2 - (r1 : Int)) 4 (r1 / 2) +
      fastSymApSum2 SHORT24 H ((4 - (r1 : Int)) - 2 * c) 4 (r1 / 2 - 1) +
      fastSymApSum2 LONG24 H (2 - (r2 : Int)) 4 (r2 / 2) +
      fastSymApSum2 LONG24 H ((4 - (r2 : Int)) - 2 * c) 4 (r2 / 2 - 1)
    have hrearr : ∀ A B C D E : Int, A + A + (B + D) + (C + E) = 2 * A + B + C + D + E := fun _ _ _ _ _ => by omega
    rw [← hrearr]; exact htotal0
  intro hlt
  exact Int.not_le.mpr hlt htotal

end HalfBound.MonoWeight
