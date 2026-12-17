/-
  Low-degree moment identities for diagonal grid coverage:
    * `square_moments_odd`  : Lemma `hb:square-moments`, part (1) (odd `g × g` square)
    * `square_moments_even` : Lemma `hb:square-moments`, part (2) (even `g × g` square)
    * `rect_zero_cov`       : zero covariance on an `(m + 1) × (m - 1)` grid covered by `m`
                              queens (`m ≥ 3` odd) whose column mean matches `X`
                              (Section `hb:balanced-colours:two-moment-identities`)

  Extends `HalfBound.GridMean` by one more power of the Vandermonde Lagrange weights
  and the degree-`(2g - 2)` expansion of the diagonal polynomial.
  Pure Lean 4 core: no Mathlib, no `sorry`, no `native_decide`.
-/
import HalfBound.GridMean

namespace HalfBound.Moments

open QueenDom.BoardCore QueenDom.GridNullstellensatz HalfBound.GridMean

/-! ## Coordinate power sums and integer diagonal polynomial -/

def sumSq (L : List Int) : Int := sumInt (L.map (fun z => z * z))
def sumFst (Q : List (Int × Int)) : Int := sumInt (Q.map Prod.fst)
def sumSnd (Q : List (Int × Int)) : Int := sumInt (Q.map Prod.snd)
def sumSqFst (Q : List (Int × Int)) : Int := sumInt (Q.map (fun q => q.1 * q.1))
def sumSqSnd (Q : List (Int × Int)) : Int := sumInt (Q.map (fun q => q.2 * q.2))
def sumProd (Q : List (Int × Int)) : Int := sumInt (Q.map (fun q => q.1 * q.2))

/-- Integer-coordinate diagonal polynomial `∏_{(u,v)∈Q} ((a - u)² - (b - v)²)`. -/
def diagPolyI (Q : List (Int × Int)) (a b : Int) : Int :=
  prodInt (Q.map (fun q => (a - q.1) ^ 2 - (b - q.2) ^ 2))

theorem cover_diagPolyI_zero (X Y : List Int) (Q : List (Int × Int))
    (hcov : ∀ x ∈ X, ∀ y ∈ Y, ∃ q ∈ Q, q.2 - q.1 = y - x ∨ q.1 + q.2 = x + y)
    (x y : Int) (hx : x ∈ X) (hy : y ∈ Y) : diagPolyI Q x y = 0 := by
  obtain ⟨q, hq, hd⟩ := hcov x hx y hy
  apply prodInt_zero_of_mem
  refine List.mem_map.mpr ⟨q, hq, ?_⟩
  rcases hd with h | h
  · have : x - q.1 = y - q.2 := by omega
    rw [this]; omega
  · have : x - q.1 = -(y - q.2) := by omega
    rw [this]; grind

/-! ## Two powers beyond the Lagrange weights -/

/-- If `pairs` kills `a^k` for `k < M`, then on `a^j · ∏_{z∈L}(a - z)` with
`j + |L| ≤ M + 2` only the top three powers survive (multiplied by 2 to stay in `Int`). -/
theorem wSum_mul_prod2 (pairs : List (Int × Int)) (M : Nat)
    (hkill : ∀ k < M, wSum pairs (fun a => a ^ k) = 0) :
    ∀ (L : List Int) (j : Nat), j + L.length ≤ M + 2 →
      2 * wSum pairs (fun a => a ^ j * prodInt (L.map (fun z => a - z))) =
        2 * wSum pairs (fun a => a ^ (j + L.length)) -
          2 * sumInt L * wSum pairs (fun a => a ^ (j + L.length - 1)) +
          ((sumInt L) ^ 2 - sumSq L) * wSum pairs (fun a => a ^ (j + L.length - 2)) := by
  intro L
  induction L with
  | nil => intro j _; simp [prodInt, sumInt, sumSq]
  | cons z L ih =>
    intro j hj
    simp only [List.length_cons] at hj
    have h1 := ih (j + 1) (by omega)
    have h2 := wSum_mul_prod pairs M hkill L j (by omega)
    have hf : (fun a : Int => a ^ j * prodInt ((z :: L).map (fun z => a - z))) =
        (fun a => a ^ (j + 1) * prodInt (L.map (fun z => a - z)) +
          (-z) * (a ^ j * prodInt (L.map (fun z => a - z)))) := by
      funext a
      simp only [List.map_cons, prodInt, Int.pow_succ]
      grind
    rw [hf, wSum_add, wSum_const_mul]
    have hmul : 2 * (wSum pairs (fun a => a ^ (j + 1) * prodInt (L.map (fun z => a - z))) +
        (-z) * wSum pairs (fun a => a ^ j * prodInt (L.map (fun z => a - z)))) =
        2 * wSum pairs (fun a => a ^ (j + 1) * prodInt (L.map (fun z => a - z))) +
        (-2 * z) * wSum pairs (fun a => a ^ j * prodInt (L.map (fun z => a - z))) := by grind
    rw [hmul, h1, h2]
    cases L with
    | nil =>
      simp only [List.length_cons, List.length_nil, Nat.add_zero, Nat.add_sub_cancel,
        sumInt, sumSq, List.map_cons, List.map_nil, Int.pow_succ]
      grind
    | cons y ys =>
      simp only [List.length_cons] at hj ⊢
      have e1 : j + 1 + (ys.length + 1) = j + (ys.length + 1 + 1) := by omega
      have e3 : j + (ys.length + 1) = j + (ys.length + 1 + 1) - 1 := by omega
      have e4 : j + (ys.length + 1) - 1 = j + (ys.length + 1 + 1) - 2 := by omega
      rw [e1, e4, e3]
      simp only [sumInt, sumSq, List.map_cons]
      grind

/-- Lagrange weights on `L` with two evaluated powers beyond the top:
`2 · wSum (a^(|L|+1)) = ((ΣL)² + Σ(z²)) · vandermonde L`. -/
theorem exists_lagrange_weights'' (L : List Int) (hne : L ≠ []) (hnd : L.Nodup) :
    ∃ pairs : List (Int × Int),
      (∀ p ∈ pairs, p.1 ∈ L) ∧
      (∀ k < L.length - 1, wSum pairs (fun a => a ^ k) = 0) ∧
      wSum pairs (fun a => a ^ (L.length - 1)) = vandermonde L ∧
      wSum pairs (fun a => a ^ L.length) = sumInt L * vandermonde L ∧
      2 * wSum pairs (fun a => a ^ (L.length + 1)) =
        ((sumInt L) ^ 2 + sumSq L) * vandermonde L := by
  obtain ⟨pairs, hmem, hlt, htop, hnext⟩ := exists_lagrange_weights' L hne hnd
  refine ⟨pairs, hmem, hlt, htop, hnext, ?_⟩
  have hlen : 1 ≤ L.length := by cases L with | nil => exact absurd rfl hne | cons _ _ => simp
  have h := wSum_mul_prod2 pairs (L.length - 1) hlt L 1 (by omega)
  have hzero : wSum pairs (fun a => a ^ 1 * prodInt (L.map (fun z => a - z))) = 0 := by
    apply wSum_zero
    intro p hp
    have : prodInt (L.map (fun z => p.1 - z)) = 0 :=
      prodInt_zero_of_mem (List.mem_map.mpr ⟨p.1, hmem p hp, by omega⟩)
    rw [this, Int.mul_zero]
  rw [hzero, show 1 + L.length = L.length + 1 by omega,
    show L.length + 1 - 1 = L.length by omega,
    show L.length + 1 - 2 = L.length - 1 by omega, hnext, htop] at h
  grind

/-! ## Top three homogeneous parts of `diagPolyI` -/

theorem wSum2_diagPolyI_monomial (pA pB : List (Int × Int)) (da db : Nat)
    (hA : ∀ k < da, wSum pA (fun a => a ^ k) = 0)
    (hB : ∀ k < db, wSum pB (fun b => b ^ k) = 0) :
    ∀ Q : List (Int × Int),
      (∀ i j, i + j + 2 * Q.length < da + db →
        wSum2 pA pB (fun a b => diagPolyI Q a b * (a ^ i * b ^ j)) = 0) ∧
      (∀ i j, i + j + 2 * Q.length = da + db →
        wSum2 pA pB (fun a b => diagPolyI Q a b * (a ^ i * b ^ j)) = T pA pB Q.length i j) := by
  intro Q
  induction Q with
  | nil =>
    constructor
    · intro i j hij
      simp only [List.length_nil] at hij
      have hf : (fun a b => diagPolyI [] a b * (a ^ i * b ^ j)) = (fun a b => a ^ i * b ^ j) := by
        funext a b; simp [diagPolyI, prodInt]
      rw [hf, wSum2_sep]
      by_cases hi : i < da
      · rw [hA i hi, Int.zero_mul]
      · rw [hB j (by omega), Int.mul_zero]
    · intro i j _
      unfold T; congr 1; funext a b; simp [diagPolyI, prodInt]
  | cons q qs ih =>
    obtain ⟨hlt, htop⟩ := ih
    have hdecomp : ∀ i j,
        wSum2 pA pB (fun a b => diagPolyI (q :: qs) a b * (a ^ i * b ^ j)) =
          wSum2 pA pB (fun a b => diagPolyI qs a b * (a ^ (i + 2) * b ^ j)) +
          (-1) * wSum2 pA pB (fun a b => diagPolyI qs a b * (a ^ i * b ^ (j + 2))) +
          (-2 * q.1) * wSum2 pA pB (fun a b => diagPolyI qs a b * (a ^ (i + 1) * b ^ j)) +
          (2 * q.2) * wSum2 pA pB (fun a b => diagPolyI qs a b * (a ^ i * b ^ (j + 1))) +
          (q.1 ^ 2 - q.2 ^ 2) * wSum2 pA pB (fun a b => diagPolyI qs a b * (a ^ i * b ^ j)) := by
      intro i j
      have hf : (fun a b => diagPolyI (q :: qs) a b * (a ^ i * b ^ j)) =
          (fun a b =>
            diagPolyI qs a b * (a ^ (i + 2) * b ^ j) +
            (-1) * (diagPolyI qs a b * (a ^ i * b ^ (j + 2))) +
            (-2 * q.1) * (diagPolyI qs a b * (a ^ (i + 1) * b ^ j)) +
            (2 * q.2) * (diagPolyI qs a b * (a ^ i * b ^ (j + 1))) +
            (q.1 ^ 2 - q.2 ^ 2) * (diagPolyI qs a b * (a ^ i * b ^ j))) := by
        funext a b; simp only [diagPolyI, List.map_cons, prodInt, Int.pow_succ]; grind
      rw [hf, wSum2_add, wSum2_add, wSum2_add, wSum2_add,
        wSum2_const_mul, wSum2_const_mul, wSum2_const_mul, wSum2_const_mul]
    constructor
    · intro i j hij
      simp only [List.length_cons] at hij
      rw [hdecomp, hlt (i + 2) j (by omega), hlt i (j + 2) (by omega),
        hlt (i + 1) j (by omega), hlt i (j + 1) (by omega), hlt i j (by omega)]; simp
    · intro i j hij
      simp only [List.length_cons] at hij ⊢
      rw [hdecomp, htop (i + 2) j (by omega), htop i (j + 2) (by omega),
        hlt (i + 1) j (by omega), hlt i (j + 1) (by omega), hlt i j (by omega)]
      simp only [Int.mul_zero, Int.add_zero]
      exact T_step pA pB qs.length i j

theorem wSum2_diagPolyI_second (pA pB : List (Int × Int)) (da db : Nat)
    (hA : ∀ k < da, wSum pA (fun a => a ^ k) = 0)
    (hB : ∀ k < db, wSum pB (fun b => b ^ k) = 0) :
    ∀ (Q : List (Int × Int)) (i j : Nat), i + j + 2 * Q.length = da + db + 1 →
      wSum2 pA pB (fun a b => diagPolyI Q a b * (a ^ i * b ^ j)) =
        T pA pB Q.length i j + (-2 * sumFst Q) * T pA pB (Q.length - 1) (i + 1) j +
          (2 * sumSnd Q) * T pA pB (Q.length - 1) i (j + 1) := by
  intro Q
  induction Q with
  | nil =>
    intro i j _
    have hf : (fun a b => diagPolyI [] a b * (a ^ i * b ^ j)) =
        (fun a b => (a ^ 2 - b ^ 2) ^ 0 * (a ^ i * b ^ j)) := by
      funext a b; simp [diagPolyI, prodInt]
    rw [hf]; simp [T, sumFst, sumSnd, sumInt]
  | cons q qs ih =>
    intro i j hij
    simp only [List.length_cons] at hij
    obtain ⟨hlt, htop⟩ := wSum2_diagPolyI_monomial pA pB da db hA hB qs
    have hf : (fun a b => diagPolyI (q :: qs) a b * (a ^ i * b ^ j)) =
        (fun a b =>
          diagPolyI qs a b * (a ^ (i + 2) * b ^ j) +
          (-1) * (diagPolyI qs a b * (a ^ i * b ^ (j + 2))) +
          (-2 * q.1) * (diagPolyI qs a b * (a ^ (i + 1) * b ^ j)) +
          (2 * q.2) * (diagPolyI qs a b * (a ^ i * b ^ (j + 1))) +
          (q.1 ^ 2 - q.2 ^ 2) * (diagPolyI qs a b * (a ^ i * b ^ j))) := by
      funext a b; simp only [diagPolyI, List.map_cons, prodInt, Int.pow_succ]; grind
    rw [hf, wSum2_add, wSum2_add, wSum2_add, wSum2_add,
      wSum2_const_mul, wSum2_const_mul, wSum2_const_mul, wSum2_const_mul,
      ih (i + 2) j (by omega), ih i (j + 2) (by omega),
      htop (i + 1) j (by omega), htop i (j + 1) (by omega), hlt i j (by omega)]
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hs1 := T_step pA pB qs.length i j
    have hsU : sumFst (q :: qs) = q.1 + sumFst qs := rfl
    have hsV : sumSnd (q :: qs) = q.2 + sumSnd qs := rfl
    rw [hsU, hsV]
    have hcorr :
        (-2 * sumFst qs) * T pA pB (qs.length - 1) (i + 2 + 1) j +
          (-1) * ((-2 * sumFst qs) * T pA pB (qs.length - 1) (i + 1) (j + 2)) =
          (-2 * sumFst qs) * T pA pB qs.length (i + 1) j ∧
        (2 * sumSnd qs) * T pA pB (qs.length - 1) (i + 2) (j + 1) +
          (-1) * ((2 * sumSnd qs) * T pA pB (qs.length - 1) i (j + 2 + 1)) =
          (2 * sumSnd qs) * T pA pB qs.length i (j + 1) := by
      cases qs with
      | nil => simp [sumFst, sumSnd, sumInt]
      | cons r rs =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        have t1 := T_step pA pB rs.length (i + 1) j
        have t2 := T_step pA pB rs.length i (j + 1)
        rw [show i + 2 + 1 = i + 1 + 2 by omega, show j + 2 + 1 = j + 1 + 2 by omega]
        constructor
        · rw [← t1]; grind
        · rw [← t2]; grind
    grind

theorem wSum2_diagPolyI_third (pA pB : List (Int × Int)) (da db : Nat)
    (hA : ∀ k < da, wSum pA (fun a => a ^ k) = 0)
    (hB : ∀ k < db, wSum pB (fun b => b ^ k) = 0) :
    ∀ (Q : List (Int × Int)) (i j : Nat), i + j + 2 * Q.length = da + db + 2 →
      wSum2 pA pB (fun a b => diagPolyI Q a b * (a ^ i * b ^ j)) =
        T pA pB Q.length i j +
        (-2 * sumFst Q) * T pA pB (Q.length - 1) (i + 1) j +
        (2 * sumSnd Q) * T pA pB (Q.length - 1) i (j + 1) +
        (sumSqFst Q - sumSqSnd Q) * T pA pB (Q.length - 1) i j +
        (2 * (sumFst Q ^ 2 - sumSqFst Q)) * T pA pB (Q.length - 2) (i + 2) j +
        (-4 * (sumFst Q * sumSnd Q - sumProd Q)) * T pA pB (Q.length - 2) (i + 1) (j + 1) +
        (2 * (sumSnd Q ^ 2 - sumSqSnd Q)) * T pA pB (Q.length - 2) i (j + 2) := by
  intro Q
  induction Q with
  | nil =>
    intro i j _
    have hf : (fun a b => diagPolyI [] a b * (a ^ i * b ^ j)) =
        (fun a b => (a ^ 2 - b ^ 2) ^ 0 * (a ^ i * b ^ j)) := by
      funext a b; simp [diagPolyI, prodInt]
    rw [hf]; simp [T, sumFst, sumSnd, sumSqFst, sumSqSnd, sumProd, sumInt]
  | cons q qs ih =>
    intro i j hij
    simp only [List.length_cons] at hij
    obtain ⟨_, htop⟩ := wSum2_diagPolyI_monomial pA pB da db hA hB qs
    have hsec := wSum2_diagPolyI_second pA pB da db hA hB qs
    have hf : (fun a b => diagPolyI (q :: qs) a b * (a ^ i * b ^ j)) =
        (fun a b =>
          diagPolyI qs a b * (a ^ (i + 2) * b ^ j) +
          (-1) * (diagPolyI qs a b * (a ^ i * b ^ (j + 2))) +
          (-2 * q.1) * (diagPolyI qs a b * (a ^ (i + 1) * b ^ j)) +
          (2 * q.2) * (diagPolyI qs a b * (a ^ i * b ^ (j + 1))) +
          (q.1 ^ 2 - q.2 ^ 2) * (diagPolyI qs a b * (a ^ i * b ^ j))) := by
      funext a b; simp only [diagPolyI, List.map_cons, prodInt, Int.pow_succ]; grind
    rw [hf, wSum2_add, wSum2_add, wSum2_add, wSum2_add,
      wSum2_const_mul, wSum2_const_mul, wSum2_const_mul, wSum2_const_mul,
      ih (i + 2) j (by omega), ih i (j + 2) (by omega),
      hsec (i + 1) j (by omega), hsec i (j + 1) (by omega), htop i j (by omega)]
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hT0 := T_step pA pB qs.length i j
    have hU : sumFst (q :: qs) = q.1 + sumFst qs := rfl
    have hV : sumSnd (q :: qs) = q.2 + sumSnd qs := rfl
    have hK : sumSqFst (q :: qs) = q.1 * q.1 + sumSqFst qs := rfl
    have hM : sumSqSnd (q :: qs) = q.2 * q.2 + sumSqSnd qs := rfl
    have hJ : sumProd (q :: qs) = q.1 * q.2 + sumProd qs := rfl
    have hq1 : q.1 ^ 2 = q.1 * q.1 := by simp [Int.pow_succ]
    have hq2 : q.2 ^ 2 = q.2 * q.2 := by simp [Int.pow_succ]
    cases qs with
    | nil =>
      simp only [List.length_nil, sumFst, sumSnd, sumSqFst, sumSqSnd, sumProd, sumInt,
        List.map_cons, List.map_nil] at *
      grind
    | cons r rs =>
      simp only [List.length_cons, Nat.add_sub_cancel] at *
      have t1 := T_step pA pB rs.length (i + 1) j
      have t2 := T_step pA pB rs.length i (j + 1)
      have t3 := T_step pA pB rs.length i j
      have e1 : i + 2 + 1 = i + 1 + 2 := by omega
      have e2 : j + 2 + 1 = j + 1 + 2 := by omega
      rw [e1, e2]
      cases rs with
      | nil =>
        -- `qs = [r]`, so all quadratic-pair coefficients for `qs` vanish!
        have hz1 : sumFst [r] ^ 2 - sumSqFst [r] = 0 := by
          simp [sumFst, sumSqFst, sumInt, Int.pow_succ]
        have hz2 : sumFst [r] * sumSnd [r] - sumProd [r] = 0 := by
          simp [sumFst, sumSnd, sumProd, sumInt]
        have hz3 : sumSnd [r] ^ 2 - sumSqSnd [r] = 0 := by
          simp [sumSnd, sumSqSnd, sumInt, Int.pow_succ]
        rw [hz1, hz2, hz3, hU, hV, hK, hM, hJ]
        simp only [List.length_nil, Nat.zero_add, sumFst, sumSnd, sumSqFst, sumSqSnd, sumProd,
          sumInt, List.map_cons, List.map_nil] at hT0 t1 t2 t3 ⊢
        have e3 : i + 1 + 1 = i + 2 := by omega
        have e4 : j + 1 + 1 = j + 2 := by omega
        rw [e3, e4]
        clear hf ih htop hsec hA hB hij hz1 hz2 hz3 hU hV hK hM hJ
        grind
      | cons r' rs' =>
        simp only [List.length_cons] at *
        have s1 := T_step pA pB rs'.length (i + 2) j
        have s2 := T_step pA pB rs'.length (i + 1) (j + 1)
        have s3 := T_step pA pB rs'.length i (j + 2)
        have es : rs'.length + 1 + 1 - 2 = rs'.length := by omega
        have es' : rs'.length + 1 + 1 + 1 - 2 = rs'.length + 1 := by omega
        rw [es, es', hU, hV, hK, hM, hJ]
        have e3 : i + 1 + 1 = i + 2 := by omega
        have e4 : j + 1 + 1 = j + 2 := by omega
        rw [e3, e4]
        clear hf ih htop hsec hA hB hij hU hV hK hM hJ
        grind

/-! ## Helper binomial relations -/

private theorem chooseNat_mid_sym (s : Nat) :
    chooseNat (2 * s + 1) s = chooseNat (2 * s + 1) (s + 1) := by
  have hsym : ∀ n k, k ≤ n → chooseNat n k = chooseNat n (n - k) := by
    intro n
    induction n with
    | zero => intro k hk; obtain rfl : k = 0 := by omega
              rfl
    | succ n ih =>
      intro k hk
      cases k with
      | zero =>
        rw [Nat.sub_zero]
        have hdiag : ∀ m, chooseNat m m = 1 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            show chooseNat m m + chooseNat m (m + 1) = 1
            rw [ihm, chooseNat_eq_zero_of_lt (by omega)]
        rw [hdiag]; rfl
      | succ k =>
        by_cases hkn : k + 1 = n + 1
        · obtain rfl : k = n := by omega
          rw [Nat.sub_self]
          have hdiag : ∀ m, chooseNat m m = 1 := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm =>
              show chooseNat m m + chooseNat m (m + 1) = 1
              rw [ihm, chooseNat_eq_zero_of_lt (by omega)]
          rw [hdiag]; rfl
        · have e1 : chooseNat (n + 1) (k + 1) = chooseNat n k + chooseNat n (k + 1) := rfl
          have e2 : chooseNat (n + 1) (n + 1 - (k + 1)) =
              chooseNat n (n - (k + 1)) + chooseNat n (n - k) := by
            have hsub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
            rw [hsub]
            show chooseNat n (n - (k + 1)) + chooseNat n (n - (k + 1) + 1) = _
            rw [show n - (k + 1) + 1 = n - k by omega]
          rw [e1, e2, ih k (by omega), ih (k + 1) (by omega), Nat.add_comm]
  have := hsym (2 * s + 1) s (by omega)
  rw [show 2 * s + 1 - s = s + 1 by omega] at this
  exact this

private theorem chooseNat_double_mid (s : Nat) (hs : 1 ≤ s) :
    chooseNat (2 * s) s = 2 * chooseNat (2 * s - 1) (s - 1) := by
  have h := chooseNat_succ_mul (2 * s - 1) (s - 1)
  rw [show 2 * s - 1 + 1 = 2 * s by omega, show s - 1 + 1 = s by omega] at h
  have : chooseNat (2 * s) s * s = (2 * chooseNat (2 * s - 1) (s - 1)) * s := by grind
  exact Nat.eq_of_mul_eq_mul_right hs this

private theorem chooseNat_mid_pred (s : Nat) (hs : 1 ≤ s) :
    chooseNat (2 * s - 1) s = chooseNat (2 * s - 1) (s - 1) := by
  have h := chooseNat_double_mid s hs
  have e : chooseNat (2 * s) s = chooseNat (2 * s - 1) (s - 1) + chooseNat (2 * s - 1) s := by
    cases s with
    | zero => omega
    | succ m =>
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, Nat.add_sub_cancel, Nat.add_sub_cancel]; rfl
  omega

private theorem chooseNat_even_step (s : Nat) (hs : 1 ≤ s) :
    chooseNat (2 * s - 2) (s - 1) * (2 * s - 1) = chooseNat (2 * s - 1) (s - 1) * s := by
  have h := chooseNat_succ_mul (2 * s - 2) (s - 1)
  rw [show 2 * s - 2 + 1 = 2 * s - 1 by omega, show s - 1 + 1 = s by omega,
    chooseNat_mid_pred s hs] at h
  exact h.symm

/-! ## Lemma `hb:square-moments`, part (1): odd square grid -/

/-- The ring identity behind the last step of `square_moments_odd`, over abstract integers
(`C, D, E` the three central binomials, `σ = (-1)^s`, `P` the Vandermonde product). -/
private theorem square_moments_odd_alg (t C D E m1 m2 σ P a b U V SX SY SF SS W : Int)
    (hch1 : E * m1 = C * m2) (hch2 : C = 2 * D) (hsval : m2 + 1 = 2 * m1)
    (hTg : 2 * t = E * σ * ((a ^ 2 + SX - (b ^ 2 + SY)) * P))
    (hmul : 2 * m1 * 0 = 2 * m1 *
      (t + -2 * U * (C * σ * (a * P)) + 2 * V * (C * σ * (b * P)) + (SF - SS) * (C * σ * P) +
        2 * (U ^ 2 - SF) * (D * σ * P) + -4 * W * 0 + 2 * (V ^ 2 - SS) * -(D * σ * P))) :
    C * (σ * P) * ((m2 + 1) * (U - a) ^ 2 + m2 * SX - a ^ 2 -
      ((m2 + 1) * (V - b) ^ 2 + m2 * SY - b ^ 2)) = 0 := by
  grind

/-- **Low-degree odd square-grid identity** (Lemma `hb:square-moments`, part 1):
if `g ≥ 1` is odd and `g` points `Q` cover `X × Y` (`|X| = |Y| = g`) diagonally, then
`(g + 1)(U - a)² + g · Σ(x²) - a² = (g + 1)(V - b)² + g · Σ(y²) - b²`. -/
theorem square_moments_odd (X Y : List Int) (Q : List (Int × Int))
    (hX_nd : X.Nodup) (hY_nd : Y.Nodup)
    (hXY : X.length = Y.length) (hXQ : X.length = Q.length)
    (hodd : X.length % 2 = 1)
    (hcov : ∀ x ∈ X, ∀ y ∈ Y, ∃ q ∈ Q, q.2 - q.1 = y - x ∨ q.1 + q.2 = x + y) :
    let g : Int := X.length
    let a := sumInt X; let b := sumInt Y
    let U := sumFst Q; let V := sumSnd Q
    (g + 1) * (U - a) ^ 2 + g * sumSq X - a ^ 2 =
      (g + 1) * (V - b) ^ 2 + g * sumSq Y - b ^ 2 := by
  intro g a b U V
  obtain ⟨s, hXl⟩ : ∃ s, X.length = 2 * s + 1 := ⟨X.length / 2, by omega⟩
  have hYl : Y.length = 2 * s + 1 := by omega
  have hQl : Q.length = 2 * s + 1 := by omega
  have hX_ne : X ≠ [] := by intro h; rw [h] at hXl; simp at hXl
  have hY_ne : Y ≠ [] := by intro h; rw [h] at hYl; simp at hYl
  obtain ⟨pX, hpX_mem, hpX_lt, hpX_top, hpX_next, hpX_sq⟩ := exists_lagrange_weights'' X hX_ne hX_nd
  obtain ⟨pY, hpY_mem, hpY_lt, hpY_top, hpY_next, hpY_sq⟩ := exists_lagrange_weights'' Y hY_ne hY_nd
  rw [hXl, show 2 * s + 1 - 1 = 2 * s by omega] at hpX_lt hpX_top
  rw [hXl] at hpX_next hpX_sq
  rw [hYl, show 2 * s + 1 - 1 = 2 * s by omega] at hpY_lt hpY_top
  rw [hYl] at hpY_next hpY_sq
  have hzero : wSum2 pX pY (fun x y => diagPolyI Q x y * (x ^ 0 * y ^ 0)) = 0 := by
    apply wSum2_zero
    intro p hp r hr
    rw [cover_diagPolyI_zero X Y Q hcov p.1 r.1 (hpX_mem p hp) (hpY_mem r hr), Int.zero_mul]
  have hthird := wSum2_diagPolyI_third pX pY (2 * s) (2 * s) hpX_lt hpY_lt Q 0 0 (by omega)
  rw [hzero, hQl] at hthird
  have hVX : vandermonde X ≠ 0 := vandermonde_ne_zero hX_nd
  have hVY : vandermonde Y ≠ 0 := vandermonde_ne_zero hY_nd
  have hVne : (-1 : Int) ^ s * (vandermonde X * vandermonde Y) ≠ 0 :=
    Int.mul_ne_zero (neg_one_pow_ne_zero s) (Int.mul_ne_zero hVX hVY)
  -- Evaluate the `T` terms
  have hTg : 2 * T pX pY (2 * s + 1) 0 0 =
      (chooseNat (2 * s + 1) s : Int) * (-1 : Int) ^ s *
        ((a ^ 2 + sumSq X - (b ^ 2 + sumSq Y)) * (vandermonde X * vandermonde Y)) := by
    rw [T_expand]
    -- Split `range (2*s + 2)` keeping only `t = s` and `t = s + 1`
    have htwo : ∀ (l : List Nat) (f : Nat → Int), l.Nodup → s ∈ l → (s + 1) ∈ l →
        (∀ t ∈ l, t ≠ s → t ≠ s + 1 → f t = 0) →
        sumInt (l.map f) = f s + f (s + 1) := by
      intro l f hnd hs1 hs2 hother
      induction l with
      | nil => cases hs1
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        rw [List.mem_cons] at hs1 hs2
        simp only [List.map_cons, sumInt]
        rcases hs1 with rfl | hs1
        · rcases hs2 with h | hs2
          · omega
          · rw [sumInt_single xs f (s + 1) hnd.2 hs2 (fun t ht hne =>
              hother t (List.mem_cons_of_mem _ ht) (fun h => hnd.1 (h ▸ ht)) hne)]
        · rcases hs2 with rfl | hs2
          · rw [sumInt_single xs f s hnd.2 hs1 (fun t ht hne =>
              hother t (List.mem_cons_of_mem _ ht) hne (fun h => hnd.1 (h ▸ ht)))]
            omega
          · have hxs : x ≠ s := fun h => hnd.1 (h ▸ hs1)
            have hxs1 : x ≠ s + 1 := fun h => hnd.1 (h ▸ hs2)
            rw [hother x (List.mem_cons_self ..) hxs hxs1, Int.zero_add,
              ih hnd.2 hs1 hs2 (fun t ht => hother t (List.mem_cons_of_mem _ ht))]
    rw [htwo _ _ List.nodup_range (List.mem_range.mpr (by omega)) (List.mem_range.mpr (by omega))]
    · simp only [Nat.add_zero]
      have e1 : 2 * s + 1 - s = s + 1 := by omega
      have e2 : 2 * s + 1 - (s + 1) = s := by omega
      have e3 : 2 * (s + 1) = 2 * s + 1 + 1 := by omega
      rw [e1, e2, e3, hpX_top, hpY_top, chooseNat_mid_sym s, Int.pow_succ]
      have hx2 : 2 * wSum pX (fun a => a ^ (2 * s + 1 + 1)) = (a ^ 2 + sumSq X) * vandermonde X := hpX_sq
      have hy2 : 2 * wSum pY (fun b => b ^ (2 * s + 1 + 1)) = (b ^ 2 + sumSq Y) * vandermonde Y := hpY_sq
      grind
    · intro t ht h1 h2
      rw [List.mem_range] at ht
      by_cases hlt : t < s
      · rw [hpX_lt _ (by omega)]; simp
      · rw [hpY_lt _ (by omega)]; simp
  have hT10 : T pX pY (2 * s) 1 0 =
      (chooseNat (2 * s) s : Int) * (-1 : Int) ^ s * (a * (vandermonde X * vandermonde Y)) := by
    rw [T_expand, sumInt_single _ _ s List.nodup_range (List.mem_range.mpr (by omega))]
    · rw [show 2 * s - s = s by omega, show 2 * s + 0 = 2 * s by omega, hpX_next, hpY_top]; grind
    · intro t ht hne
      rw [List.mem_range] at ht
      by_cases hlt : t < s
      · rw [hpX_lt _ (by omega)]; simp
      · rw [hpY_lt _ (by omega)]; simp
  have hT01 : T pX pY (2 * s) 0 1 =
      (chooseNat (2 * s) s : Int) * (-1 : Int) ^ s * (b * (vandermonde X * vandermonde Y)) := by
    rw [T_expand, sumInt_single _ _ s List.nodup_range (List.mem_range.mpr (by omega))]
    · rw [show 2 * s - s = s by omega, show 2 * s + 0 = 2 * s by omega, hpX_top, hpY_next]; grind
    · intro t ht hne
      rw [List.mem_range] at ht
      by_cases hlt : t < s
      · rw [hpX_lt _ (by omega)]; simp
      · rw [hpY_lt _ (by omega)]; simp
  have hT00 : T pX pY (2 * s) 0 0 =
      (chooseNat (2 * s) s : Int) * (-1 : Int) ^ s * (vandermonde X * vandermonde Y) := by
    rw [T_expand, sumInt_single _ _ s List.nodup_range (List.mem_range.mpr (by omega))]
    · rw [show 2 * s - s = s by omega, show 2 * s + 0 = 2 * s by omega, hpX_top, hpY_top]
    · intro t ht hne
      rw [List.mem_range] at ht
      by_cases hlt : t < s
      · rw [hpX_lt _ (by omega)]; simp
      · rw [hpY_lt _ (by omega)]; simp
  cases s with
  | zero =>
    cases Q with
    | nil => simp at hQl
    | cons q qs =>
      cases qs with
      | cons _ _ => simp at hQl
      | nil =>
        have hz1 : U ^ 2 - sumSqFst [q] = 0 := by
          simp [U, sumFst, sumSqFst, sumInt, Int.pow_succ]
        have hz2 : U * V - sumProd [q] = 0 := by
          simp [U, V, sumFst, sumSnd, sumProd, sumInt]
        have hz3 : V ^ 2 - sumSqSnd [q] = 0 := by
          simp [V, sumSnd, sumSqSnd, sumInt, Int.pow_succ]
        simp only [Nat.mul_zero, Nat.zero_add] at hthird hTg hT10 hT01 hT00
        have hz1' : sumFst [q] ^ 2 - sumSqFst [q] = 0 := hz1
        have hz2' : sumFst [q] * sumSnd [q] - sumProd [q] = 0 := hz2
        have hz3' : sumSnd [q] ^ 2 - sumSqSnd [q] = 0 := hz3
        rw [hz1', hz2', hz3', show (1 : Nat) - 1 = 0 from rfl, hT10, hT01, hT00] at hthird
        have hmul := congrArg (fun z => 2 * z) hthird
        have hfact : (2 * (U - a) ^ 2 + sumSq X - a ^ 2 - (2 * (V - b) ^ 2 + sumSq Y - b ^ 2)) *
            ((-1 : Int) ^ 0 * (vandermonde X * vandermonde Y)) = 0 := by
          change (2 * (sumFst [q] - a) ^ 2 + sumSq X - a ^ 2 -
            (2 * (sumSnd [q] - b) ^ 2 + sumSq Y - b ^ 2)) * _ = 0
          have hc0 : (chooseNat 0 0 : Int) = 1 := rfl
          have hc1 : (chooseNat 1 0 : Int) = 1 := rfl
          rw [hc1] at hTg; rw [hc0] at hmul
          have hK0 : sumSqFst [q] = sumFst [q] ^ 2 := by omega
          have hM0 : sumSqSnd [q] = sumSnd [q] ^ 2 := by omega
          clear hpX_mem hpX_lt hpX_top hpX_next hpX_sq hpY_mem hpY_lt hpY_top hpY_next hpY_sq
            hT10 hT01 hT00 hzero hcov hX_nd hY_nd hX_ne hY_ne hVX hVY hVne hthird hz1 hz2 hz3
          grind
        rcases Int.mul_eq_zero.mp hfact with h | h
        · have hg1 : g = 1 := by simp only [g, hXl]; rfl
          rw [hg1]; grind
        · exact absurd h hVne
  | succ s' =>
    let s := s' + 1
    have hT20 : T pX pY (2 * s - 1) 2 0 =
        (chooseNat (2 * s - 1) (s - 1) : Int) * (-1 : Int) ^ s * (vandermonde X * vandermonde Y) := by
      rw [T_expand, sumInt_single _ _ (s - 1) List.nodup_range (List.mem_range.mpr (by omega))]
      · rw [show 2 * s - 1 - (s - 1) = s by omega, show 2 * (s - 1) + 2 = 2 * s by omega,
          show 2 * s + 0 = 2 * s by omega, hpX_top, hpY_top]
      · intro t ht hne
        rw [List.mem_range] at ht
        by_cases hlt : t < s - 1
        · rw [hpX_lt _ (by omega)]; simp
        · rw [hpY_lt _ (by omega)]; simp
    have hT11 : T pX pY (2 * s - 1) 1 1 = 0 := by
      rw [T_expand]
      apply sumInt_all_zero
      intro t ht; rw [List.mem_range] at ht
      by_cases hlt : t < s
      · rw [hpX_lt _ (by omega)]; simp
      · rw [hpY_lt _ (by omega)]; simp
    have hT02 : T pX pY (2 * s - 1) 0 2 =
        -((chooseNat (2 * s - 1) (s - 1) : Int) * (-1 : Int) ^ s * (vandermonde X * vandermonde Y)) := by
      rw [T_expand, sumInt_single _ _ s List.nodup_range (List.mem_range.mpr (by omega))]
      · rw [show 2 * s - 1 - s = s - 1 by omega, show 2 * (s - 1) + 2 = 2 * s by omega,
          show 2 * s + 0 = 2 * s by omega, hpX_top, hpY_top, chooseNat_mid_pred s (by omega)]
        have hsign : (-1 : Int) ^ s = -((-1 : Int) ^ (s - 1)) := by
          simp only [s, Nat.add_sub_cancel, Int.pow_succ]; omega
        grind
      · intro t ht hne
        rw [List.mem_range] at ht
        by_cases hlt : t < s
        · rw [hpX_lt _ (by omega)]; simp
        · rw [hpY_lt _ (by omega)]; simp
    have hch1 : (chooseNat (2 * s + 1) s : Int) * ((s + 1 : Nat) : Int) =
        (chooseNat (2 * s) s : Int) * ((2 * s + 1 : Nat) : Int) := by
      have h := chooseNat_succ_mul (2 * s) s
      rw [← chooseNat_mid_sym s] at h
      exact_mod_cast h
    have hch2 : (chooseNat (2 * s) s : Int) = 2 * (chooseNat (2 * s - 1) (s - 1) : Int) := by
      exact_mod_cast chooseNat_double_mid s (by omega)
    have hchpos : (chooseNat (2 * s) s : Int) ≠ 0 := by
      have := chooseNat_pos (show s ≤ 2 * s by omega); omega
    have hsub1 : 2 * s + 1 - 1 = 2 * s := by omega
    have hsub2 : 2 * s + 1 - 2 = 2 * s - 1 := by omega
    change 0 = T pX pY (2 * s + 1) 0 0 +
        (-2 * U) * T pX pY (2 * s + 1 - 1) (0 + 1) 0 +
        (2 * V) * T pX pY (2 * s + 1 - 1) 0 (0 + 1) +
        (sumSqFst Q - sumSqSnd Q) * T pX pY (2 * s + 1 - 1) 0 0 +
        (2 * (U ^ 2 - sumSqFst Q)) * T pX pY (2 * s + 1 - 2) (0 + 2) 0 +
        (-4 * (U * V - sumProd Q)) * T pX pY (2 * s + 1 - 2) (0 + 1) (0 + 1) +
        (2 * (V ^ 2 - sumSqSnd Q)) * T pX pY (2 * s + 1 - 2) 0 (0 + 2) at hthird
    rw [hsub1, hsub2, hT10, hT01, hT00, hT20, hT11, hT02] at hthird
    have hmul := congrArg (fun z => (2 * ((s + 1 : Nat) : Int)) * z) hthird
    have hfact : ((chooseNat (2 * s) s : Int) * ((-1 : Int) ^ s * (vandermonde X * vandermonde Y))) *
        (((g + 1) * (U - a) ^ 2 + g * sumSq X - a ^ 2) -
         ((g + 1) * (V - b) ^ 2 + g * sumSq Y - b ^ 2)) = 0 := by
      have hgval : g = ((2 * s + 1 : Nat) : Int) := by simp only [g, s, hXl]
      have hsval : g + 1 = 2 * ((s + 1 : Nat) : Int) := by omega
      rw [hgval] at hsval ⊢
      exact square_moments_odd_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hch1 hch2 hsval hTg hmul
    rcases Int.mul_eq_zero.mp hfact with h | h
    · exact absurd h (Int.mul_ne_zero hchpos hVne)
    · omega

/-! ## Lemma `hb:square-moments`, part (2): even square grid -/

/-- **Low-degree even square-grid identity** (Lemma `hb:square-moments`, part 2):
if `g ≥ 2` is even and `g` points `Q` cover `X × Y` (`|X| = |Y| = g`) diagonally, then
`g · J - U · V = (g - 1) · (a - U) · (b - V)`. -/
theorem square_moments_even (X Y : List Int) (Q : List (Int × Int))
    (hX_nd : X.Nodup) (hY_nd : Y.Nodup)
    (hXY : X.length = Y.length) (hXQ : X.length = Q.length)
    (heven : X.length % 2 = 0) (hpos : 2 ≤ X.length)
    (hcov : ∀ x ∈ X, ∀ y ∈ Y, ∃ q ∈ Q, q.2 - q.1 = y - x ∨ q.1 + q.2 = x + y) :
    let g : Int := X.length
    let a := sumInt X; let b := sumInt Y
    let U := sumFst Q; let V := sumSnd Q; let J := sumProd Q
    g * J - U * V = (g - 1) * (a - U) * (b - V) := by
  intro g a b U V J
  let s := X.length / 2
  have hs1 : 1 ≤ s := by omega
  have hXl : X.length = 2 * s := by omega
  have hYl : Y.length = 2 * s := by omega
  have hQl : Q.length = 2 * s := by omega
  have hX_ne : X ≠ [] := by intro h; rw [h] at hXl; simp at hXl; omega
  have hY_ne : Y ≠ [] := by intro h; rw [h] at hYl; simp at hYl; omega
  obtain ⟨pX, hpX_mem, hpX_lt, hpX_top, hpX_next⟩ := exists_lagrange_weights' X hX_ne hX_nd
  obtain ⟨pY, hpY_mem, hpY_lt, hpY_top, hpY_next⟩ := exists_lagrange_weights' Y hY_ne hY_nd
  rw [hXl] at hpX_lt hpX_top hpX_next
  rw [hYl] at hpY_lt hpY_top hpY_next
  have hzero : wSum2 pX pY (fun x y => diagPolyI Q x y * (x ^ 0 * y ^ 0)) = 0 := by
    apply wSum2_zero
    intro p hp r hr
    rw [cover_diagPolyI_zero X Y Q hcov p.1 r.1 (hpX_mem p hp) (hpY_mem r hr), Int.zero_mul]
  have hthird := wSum2_diagPolyI_third pX pY (2 * s - 1) (2 * s - 1) hpX_lt hpY_lt Q 0 0 (by omega)
  rw [hzero, hQl] at hthird
  have hVne : (-1 : Int) ^ s * (vandermonde X * vandermonde Y) ≠ 0 :=
    Int.mul_ne_zero (neg_one_pow_ne_zero s)
      (Int.mul_ne_zero (vandermonde_ne_zero hX_nd) (vandermonde_ne_zero hY_nd))
  have hT2s : T pX pY (2 * s) 0 0 =
      (chooseNat (2 * s) s : Int) * (-1 : Int) ^ s * (a * b * (vandermonde X * vandermonde Y)) := by
    rw [T_expand, sumInt_single _ _ s List.nodup_range (List.mem_range.mpr (by omega))]
    · rw [show 2 * s - s = s by omega, show 2 * s + 0 = 2 * s by omega, hpX_next, hpY_next]; grind
    · intro t ht hne; rw [List.mem_range] at ht
      by_cases hlt : t < s
      · rw [hpX_lt _ (by omega)]; simp
      · rw [hpY_lt _ (by omega)]; simp
  have hT10 : T pX pY (2 * s - 1) 1 0 =
      (chooseNat (2 * s - 1) (s - 1) : Int) * (-1 : Int) ^ s * (b * (vandermonde X * vandermonde Y)) := by
    rw [T_expand, sumInt_single _ _ (s - 1) List.nodup_range (List.mem_range.mpr (by omega))]
    · rw [show 2 * s - 1 - (s - 1) = s by omega, show 2 * (s - 1) + 1 = 2 * s - 1 by omega,
        show 2 * s + 0 = 2 * s by omega, hpX_top, hpY_next]; grind
    · intro t ht hne; rw [List.mem_range] at ht
      by_cases hlt : t < s - 1
      · rw [hpX_lt _ (by omega)]; simp
      · rw [hpY_lt _ (by omega)]; simp
  have hT01 : T pX pY (2 * s - 1) 0 1 =
      -((chooseNat (2 * s - 1) (s - 1) : Int) * (-1 : Int) ^ s * (a * (vandermonde X * vandermonde Y))) := by
    rw [T_expand, sumInt_single _ _ s List.nodup_range (List.mem_range.mpr (by omega))]
    · rw [show 2 * s - 1 - s = s - 1 by omega, show 2 * s + 0 = 2 * s by omega,
        show 2 * (s - 1) + 1 = 2 * s - 1 by omega, hpX_next, hpY_top, chooseNat_mid_pred s hs1]
      have hsign : (-1 : Int) ^ s = -((-1 : Int) ^ (s - 1)) := by
        cases h : s with | zero => omega | succ m => simp [Int.pow_succ]
      grind
    · intro t ht hne; rw [List.mem_range] at ht
      by_cases hlt : t < s
      · rw [hpX_lt _ (by omega)]; simp
      · rw [hpY_lt _ (by omega)]; simp
  have hT00 : T pX pY (2 * s - 1) 0 0 = 0 := by
    rw [T_expand]; apply sumInt_all_zero; intro t ht; rw [List.mem_range] at ht
    by_cases hlt : t < s
    · rw [hpX_lt _ (by omega)]; simp
    · rw [hpY_lt _ (by omega)]; simp
  have hT20 : T pX pY (2 * s - 2) 2 0 = 0 := by
    rw [T_expand]; apply sumInt_all_zero; intro t ht; rw [List.mem_range] at ht
    by_cases hlt : t < s - 1
    · rw [hpX_lt _ (by omega)]; simp
    · rw [hpY_lt _ (by omega)]; simp
  have hT02 : T pX pY (2 * s - 2) 0 2 = 0 := by
    rw [T_expand]; apply sumInt_all_zero; intro t ht; rw [List.mem_range] at ht
    by_cases hlt : t < s
    · rw [hpX_lt _ (by omega)]; simp
    · rw [hpY_lt _ (by omega)]; simp
  have hT11 : T pX pY (2 * s - 2) 1 1 =
      -((chooseNat (2 * s - 2) (s - 1) : Int) * (-1 : Int) ^ s * (vandermonde X * vandermonde Y)) := by
    rw [T_expand, sumInt_single _ _ (s - 1) List.nodup_range (List.mem_range.mpr (by omega))]
    · rw [show 2 * s - 2 - (s - 1) = s - 1 by omega, show 2 * (s - 1) + 1 = 2 * s - 1 by omega,
        hpX_top, hpY_top]
      have hsign : (-1 : Int) ^ s = -((-1 : Int) ^ (s - 1)) := by
        cases h : s with | zero => omega | succ m => simp [Int.pow_succ]
      grind
    · intro t ht hne; rw [List.mem_range] at ht
      by_cases hlt : t < s - 1
      · rw [hpX_lt _ (by omega)]; simp
      · rw [hpY_lt _ (by omega)]; simp
  change 0 = T pX pY (2 * s) 0 0 +
      (-2 * U) * T pX pY (2 * s - 1) 1 0 +
      (2 * V) * T pX pY (2 * s - 1) 0 1 +
      (sumSqFst Q - sumSqSnd Q) * T pX pY (2 * s - 1) 0 0 +
      (2 * (U ^ 2 - sumSqFst Q)) * T pX pY (2 * s - 2) 2 0 +
      (-4 * (U * V - J)) * T pX pY (2 * s - 2) 1 1 +
      (2 * (V ^ 2 - sumSqSnd Q)) * T pX pY (2 * s - 2) 0 2 at hthird
  rw [hT2s, hT10, hT01, hT00, hT20, hT11, hT02] at hthird
  have hch1 : (chooseNat (2 * s) s : Int) = 2 * (chooseNat (2 * s - 1) (s - 1) : Int) := by
    exact_mod_cast chooseNat_double_mid s hs1
  have hch2 : (chooseNat (2 * s - 2) (s - 1) : Int) * ((2 * s - 1 : Nat) : Int) =
      (chooseNat (2 * s - 1) (s - 1) : Int) * (s : Int) := by
    exact_mod_cast chooseNat_even_step s hs1
  have hchpos : (chooseNat (2 * s - 1) (s - 1) : Int) ≠ 0 := by
    have := chooseNat_pos (show s - 1 ≤ 2 * s - 1 by omega); omega
  have hmul := congrArg (fun z => ((2 * s - 1 : Nat) : Int) * z) hthird
  have hfact : (2 * (chooseNat (2 * s - 1) (s - 1) : Int) *
      ((-1 : Int) ^ s * (vandermonde X * vandermonde Y))) *
      ((g - 1) * (a - U) * (b - V) - (g * J - U * V)) = 0 := by
    have hgval : g = 2 * (s : Int) := by simp only [g, s]; omega
    have hg1 : ((2 * s - 1 : Nat) : Int) = g - 1 := by omega
    rw [hg1] at hch2 hmul
    clear hpX_mem hpX_lt hpX_top hpX_next hpY_mem hpY_lt hpY_top hpY_next
      hT2s hT10 hT01 hT00 hT20 hT02 hT11 hzero hcov hX_nd hY_nd hX_ne hY_ne hVne hchpos hthird
    grind
  rcases Int.mul_eq_zero.mp hfact with h | h
  · exact absurd h (Int.mul_ne_zero (Int.mul_ne_zero (by omega) hchpos) hVne)
  · omega

/-! ## Zero covariance on an `(m + 1) × (m - 1)` grid (`m ≥ 3` odd) -/

/-- **Rectangular zero-covariance identity** (Section `hb:balanced-colours:two-moment-identities`):
if `m ≥ 3` is odd, `|X| = m + 1`, `|Y| = m - 1`, `|Q| = m` covers `X × Y` diagonally,
and `m · ΣX = (m + 1) · U`, then `m · J = U · V`. -/
theorem rect_zero_cov (X Y : List Int) (Q : List (Int × Int)) (m : Nat)
    (hm_odd : m % 2 = 1) (hm3 : 3 ≤ m)
    (hX_nd : X.Nodup) (hY_nd : Y.Nodup)
    (hXl : X.length = m + 1) (hYl : Y.length = m - 1) (hQl : Q.length = m)
    (hmean : (m : Int) * sumInt X = ((m + 1 : Nat) : Int) * sumFst Q)
    (hcov : ∀ x ∈ X, ∀ y ∈ Y, ∃ q ∈ Q, q.2 - q.1 = y - x ∨ q.1 + q.2 = x + y) :
    (m : Int) * sumProd Q = sumFst Q * sumSnd Q := by
  let s := m / 2
  have hs1 : 1 ≤ s := by omega
  have hm : m = 2 * s + 1 := by omega
  have hX2 : X.length = 2 * s + 2 := by omega
  have hY2 : Y.length = 2 * s := by omega
  have hQ2 : Q.length = 2 * s + 1 := by omega
  have hX_ne : X ≠ [] := by intro h; rw [h] at hX2; simp at hX2
  have hY_ne : Y ≠ [] := by intro h; rw [h] at hY2; simp at hY2; omega
  obtain ⟨pX, hpX_mem, hpX_lt, hpX_top, hpX_next⟩ := exists_lagrange_weights' X hX_ne hX_nd
  obtain ⟨pY, hpY_mem, hpY_lt, hpY_top, hpY_next⟩ := exists_lagrange_weights' Y hY_ne hY_nd
  rw [hX2, show 2 * s + 2 - 1 = 2 * s + 1 by omega] at hpX_lt hpX_top
  rw [hX2] at hpX_next
  rw [hY2] at hpY_lt hpY_top hpY_next
  have hzero : wSum2 pX pY (fun x y => diagPolyI Q x y * (x ^ 0 * y ^ 0)) = 0 := by
    apply wSum2_zero
    intro p hp r hr
    rw [cover_diagPolyI_zero X Y Q hcov p.1 r.1 (hpX_mem p hp) (hpY_mem r hr), Int.zero_mul]
  have hthird := wSum2_diagPolyI_third pX pY (2 * s + 1) (2 * s - 1) hpX_lt hpY_lt Q 0 0 (by omega)
  rw [hzero, hQ2] at hthird
  have hVne : (-1 : Int) ^ s * (vandermonde X * vandermonde Y) ≠ 0 :=
    Int.mul_ne_zero (neg_one_pow_ne_zero s)
      (Int.mul_ne_zero (vandermonde_ne_zero hX_nd) (vandermonde_ne_zero hY_nd))
  let a := sumInt X; let b := sumInt Y
  let U := sumFst Q; let V := sumSnd Q; let J := sumProd Q
  have hT_top : T pX pY (2 * s + 1) 0 0 =
      (chooseNat (2 * s + 1) (s + 1) : Int) * (-1 : Int) ^ s * (a * b * (vandermonde X * vandermonde Y)) := by
    rw [T_expand, sumInt_single _ _ (s + 1) List.nodup_range (List.mem_range.mpr (by omega))]
    · rw [show 2 * s + 1 - (s + 1) = s by omega, show 2 * (s + 1) + 0 = 2 * s + 2 by omega,
        show 2 * s + 0 = 2 * s by omega, hpX_next, hpY_next]; grind
    · intro t ht hne; rw [List.mem_range] at ht
      by_cases hlt : t < s + 1
      · rw [hpX_lt _ (by omega)]; simp
      · rw [hpY_lt _ (by omega)]; simp
  have hT10 : T pX pY (2 * s) 1 0 =
      (chooseNat (2 * s) s : Int) * (-1 : Int) ^ s * (b * (vandermonde X * vandermonde Y)) := by
    rw [T_expand, sumInt_single _ _ s List.nodup_range (List.mem_range.mpr (by omega))]
    · rw [show 2 * s - s = s by omega, show 2 * s + 0 = 2 * s by omega, hpX_top, hpY_next]; grind
    · intro t ht hne; rw [List.mem_range] at ht
      by_cases hlt : t < s
      · rw [hpX_lt _ (by omega)]; simp
      · rw [hpY_lt _ (by omega)]; simp
  have hT01 : T pX pY (2 * s) 0 1 =
      -((chooseNat (2 * s) (s + 1) : Int) * (-1 : Int) ^ s * (a * (vandermonde X * vandermonde Y))) := by
    rw [T_expand, sumInt_single _ _ (s + 1) List.nodup_range (List.mem_range.mpr (by omega))]
    · rw [show 2 * s - (s + 1) = s - 1 by omega, show 2 * (s + 1) + 0 = 2 * s + 2 by omega,
        show 2 * (s - 1) + 1 = 2 * s - 1 by omega, hpX_next, hpY_top]
      have hsign : (-1 : Int) ^ s = -((-1 : Int) ^ (s - 1)) := by
        cases h : s with | zero => omega | succ k => simp [Int.pow_succ]
      grind
    · intro t ht hne; rw [List.mem_range] at ht
      by_cases hlt : t < s + 1
      · rw [hpX_lt _ (by omega)]; simp
      · rw [hpY_lt _ (by omega)]; simp
  have hT00 : T pX pY (2 * s) 0 0 = 0 := by
    rw [T_expand]; apply sumInt_all_zero; intro t ht; rw [List.mem_range] at ht
    by_cases hlt : t < s + 1
    · rw [hpX_lt _ (by omega)]; simp
    · rw [hpY_lt _ (by omega)]; simp
  have hT20 : T pX pY (2 * s - 1) 2 0 = 0 := by
    rw [T_expand]; apply sumInt_all_zero; intro t ht; rw [List.mem_range] at ht
    by_cases hlt : t < s
    · rw [hpX_lt _ (by omega)]; simp
    · rw [hpY_lt _ (by omega)]; simp
  have hT02 : T pX pY (2 * s - 1) 0 2 = 0 := by
    rw [T_expand]; apply sumInt_all_zero; intro t ht; rw [List.mem_range] at ht
    by_cases hlt : t < s + 1
    · rw [hpX_lt _ (by omega)]; simp
    · rw [hpY_lt _ (by omega)]; simp
  have hT11 : T pX pY (2 * s - 1) 1 1 =
      -((chooseNat (2 * s - 1) s : Int) * (-1 : Int) ^ s * (vandermonde X * vandermonde Y)) := by
    rw [T_expand, sumInt_single _ _ s List.nodup_range (List.mem_range.mpr (by omega))]
    · rw [show 2 * s - 1 - s = s - 1 by omega, show 2 * (s - 1) + 1 = 2 * s - 1 by omega,
        hpX_top, hpY_top]
      have hsign : (-1 : Int) ^ s = -((-1 : Int) ^ (s - 1)) := by
        cases h : s with | zero => omega | succ k => simp [Int.pow_succ]
      grind
    · intro t ht hne; rw [List.mem_range] at ht
      by_cases hlt : t < s
      · rw [hpX_lt _ (by omega)]; simp
      · rw [hpY_lt _ (by omega)]; simp
  -- Binomial ratios:
  have hch1 : (chooseNat (2 * s + 1) (s + 1) : Int) * ((s + 1 : Nat) : Int) =
      (chooseNat (2 * s) s : Int) * (m : Int) := by
    have h : chooseNat (2 * s + 1) (s + 1) * (s + 1) = chooseNat (2 * s) s * m := by
      rw [hm]; exact chooseNat_succ_mul (2 * s) s
    exact_mod_cast h
  have hch2 : (chooseNat (2 * s) (s + 1) : Int) * ((s + 1 : Nat) : Int) =
      (chooseNat (2 * s) s : Int) * (s : Int) := by
    have h1 := chooseNat_succ_mul (2 * s - 1) s
    have h2 := chooseNat_double_mid s hs1
    have h3 : chooseNat (2 * s) (s + 1) * (s + 1) = chooseNat (2 * s - 1) s * (2 * s) := by
      rw [show 2 * s - 1 + 1 = 2 * s by omega] at h1; exact h1
    rw [chooseNat_mid_pred s hs1] at h3
    have : chooseNat (2 * s) (s + 1) * (s + 1) = chooseNat (2 * s) s * s := by grind
    exact_mod_cast this
  have hch3 : 2 * (chooseNat (2 * s - 1) s : Int) = (chooseNat (2 * s) s : Int) := by
    have h := chooseNat_double_mid s hs1
    rw [← chooseNat_mid_pred s hs1] at h; exact_mod_cast h.symm
  have hchpos : (chooseNat (2 * s) s : Int) ≠ 0 := by
    have := chooseNat_pos (show s ≤ 2 * s by omega); omega
  change 0 = T pX pY (2 * s + 1) 0 0 +
      (-2 * U) * T pX pY (2 * s + 1 - 1) 1 0 +
      (2 * V) * T pX pY (2 * s + 1 - 1) 0 1 +
      (sumSqFst Q - sumSqSnd Q) * T pX pY (2 * s + 1 - 1) 0 0 +
      (2 * (U ^ 2 - sumSqFst Q)) * T pX pY (2 * s + 1 - 2) 2 0 +
      (-4 * (U * V - J)) * T pX pY (2 * s + 1 - 2) 1 1 +
      (2 * (V ^ 2 - sumSqSnd Q)) * T pX pY (2 * s + 1 - 2) 0 2 at hthird
  rw [show 2 * s + 1 - 1 = 2 * s by omega, show 2 * s + 1 - 2 = 2 * s - 1 by omega,
    hT_top, hT10, hT01, hT00, hT20, hT11, hT02] at hthird
  have hmul := congrArg (fun z => ((m : Int) * ((s + 1 : Nat) : Int)) * z) hthird
  have hfact : (((m + 1 : Nat) : Int) * (chooseNat (2 * s) s : Int) *
      ((-1 : Int) ^ s * (vandermonde X * vandermonde Y))) *
      (U * V - (m : Int) * J) = 0 := by
    have hm1 : ((m + 1 : Nat) : Int) = 2 * ((s + 1 : Nat) : Int) := by omega
    have hms : (m : Int) = 2 * (s : Int) + 1 := by omega
    have hmean' : (m : Int) * a = ((m + 1 : Nat) : Int) * U := hmean
    clear hpX_mem hpX_lt hpX_top hpX_next hpY_mem hpY_lt hpY_top hpY_next
      hT_top hT10 hT01 hT00 hT20 hT02 hT11 hzero hcov hX_nd hY_nd hX_ne hY_ne hVne hchpos hthird
    grind
  rcases Int.mul_eq_zero.mp hfact with h | h
  · exact absurd h (Int.mul_ne_zero (Int.mul_ne_zero (by omega) hchpos) hVne)
  · show (m : Int) * J = U * V; omega

end HalfBound.Moments
