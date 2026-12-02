/-
  Section `hb:binomial-toolbox` of "Dominating n × n chessboards with n/2 queens"
  (paper/queen-domination-half-bound.tex):

    * `binomial_duality`        : Eq. `eq:binomial-duality`
    * `perimeter_tight_coeff`   : Lemma `hb:binomial-duality` (polynomial coefficient test)
    * `perimeter_tight_eq`, `perimeter_tight_diff1`, `perimeter_tight_diff2`,
      `perimeter_tight_diff3`   : Lemma `hb:binomial-duality`, parts (1)-(4)
    * `binomial_op_b`, `binomial_op_c`, `binomial_op_c_shift`,
      `bCoeff_no_consec_zeros`  : Lemma `hb:binomial-recurrence`, part (1)
    * `binomial_sym_rec`, `binomial_sym_no_skip_zeros` : part (2)
    * `binomial_indep_shift`, `binomial_indep`         : part (3)

  Pure Lean 4 core: no Mathlib, no `sorry`, no `native_decide`.
-/
import HalfBound.GridMean

namespace HalfBound.Binomial

open QueenDom.BoardCore QueenDom.GridNullstellensatz HalfBound.GridMean

/-! ## Coefficient `[u^k] (1 - u)^d (1 + u)^s` -/

/-- Coefficient of `u^k` in `(1 + u)^s`. -/
def bCoeffPos : Nat → Int → Int
  | 0, k => if k == 0 then 1 else 0
  | s + 1, k => bCoeffPos s k + bCoeffPos s (k - 1)

/-- Coefficient of `u^k` in `(1 - u)^d (1 + u)^s`. -/
def bCoeff : Nat → Nat → Int → Int
  | 0, s, k => bCoeffPos s k
  | d + 1, s, k => bCoeff d s k - bCoeff d s (k - 1)

theorem bCoeff_succ_left (d s : Nat) (k : Int) :
    bCoeff (d + 1) s k = bCoeff d s k - bCoeff d s (k - 1) := rfl

theorem bCoeff_succ_right (d s : Nat) (k : Int) :
    bCoeff d (s + 1) k = bCoeff d s k + bCoeff d s (k - 1) := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    simp only [bCoeff_succ_left, ih]
    omega

theorem bCoeff_neg (d s : Nat) {k : Int} (hk : k < 0) : bCoeff d s k = 0 := by
  induction d generalizing s k with
  | zero =>
    induction s generalizing k with
    | zero => simp [bCoeff, bCoeffPos]; omega
    | succ s ihs =>
      rw [bCoeff_succ_right, ihs (by omega), ihs (by omega)]; rfl
  | succ d ih =>
    rw [bCoeff_succ_left, ih s (by omega), ih s (by omega)]; rfl

theorem bCoeff_gt (d s : Nat) {k : Int} (hk : (d : Int) + (s : Int) < k) : bCoeff d s k = 0 := by
  induction d generalizing s k with
  | zero =>
    induction s generalizing k with
    | zero => simp [bCoeff, bCoeffPos]; omega
    | succ s ihs =>
      rw [bCoeff_succ_right, ihs (by omega), ihs (by omega)]; rfl
  | succ d ih =>
    rw [bCoeff_succ_left, ih s (by omega), ih s (by omega)]; rfl

theorem bCoeff_zero (d s : Nat) : bCoeff d s 0 = 1 := by
  induction d with
  | zero =>
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [bCoeff_succ_right, ih, bCoeff_neg 0 s (k := (0 : Int) - 1) (by omega)]; omega
  | succ d ih =>
    rw [bCoeff_succ_left, ih, bCoeff_neg d s (k := (0 : Int) - 1) (by omega)]; omega

theorem bCoeff_top (d s : Nat) : bCoeff d s (d + s : Nat) = (-1 : Int) ^ d := by
  induction d with
  | zero =>
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [bCoeff_succ_right, bCoeff_gt 0 s (k := ((0 + (s + 1) : Nat) : Int)) (by omega)]
      have : ((0 + (s + 1) : Nat) : Int) - 1 = ((0 + s : Nat) : Int) := by omega
      rw [this, ih]; simp
  | succ d ih =>
    rw [bCoeff_succ_left, bCoeff_gt d s (k := (((d + 1) + s : Nat) : Int)) (by omega)]
    have : (((d + 1) + s : Nat) : Int) - 1 = ((d + s : Nat) : Int) := by omega
    rw [this, ih, Int.pow_succ]; omega

theorem bCoeff_zero_left (s k : Nat) : bCoeff 0 s k = (chooseNat s k : Int) := by
  induction s generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [bCoeff, bCoeffPos, chooseNat]; omega
  | succ s ih =>
    rw [bCoeff_succ_right]
    cases k with
    | zero =>
      rw [ih 0, bCoeff_neg 0 s (k := ((0 : Nat) : Int) - 1) (by omega)]; simp [chooseNat]
    | succ k =>
      have : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      rw [this, ih (k + 1), ih k]
      simp [chooseNat]; omega

theorem bCoeff_swap (d s k : Nat) :
    bCoeff s d k = (-1 : Int) ^ k * bCoeff d s k := by
  induction d generalizing s k with
  | zero =>
    induction s generalizing k with
    | zero =>
      cases k with
      | zero => rfl
      | succ k => simp [bCoeff, bCoeffPos, show (k : Int) + 1 ≠ 0 by omega]
    | succ s ihs =>
      rw [bCoeff_succ_left, bCoeff_succ_right]
      cases k with
      | zero =>
        rw [ihs 0, bCoeff_neg s 0 (k := ((0 : Nat) : Int) - 1) (by omega),
          bCoeff_neg 0 s (k := ((0 : Nat) : Int) - 1) (by omega)]; simp
      | succ k =>
        have : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
        rw [this, ihs (k + 1), ihs k, Int.pow_succ]; grind
  | succ d ih =>
    rw [bCoeff_succ_right, bCoeff_succ_left]
    cases k with
    | zero =>
      rw [ih s 0, bCoeff_neg s d (k := ((0 : Nat) : Int) - 1) (by omega),
        bCoeff_neg d s (k := ((0 : Nat) : Int) - 1) (by omega)]; simp
    | succ k =>
      have : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      rw [this, ih s (k + 1), ih s k, Int.pow_succ]; grind

theorem bCoeff_rev (d s : Nat) (k : Int) :
    bCoeff d s ((d : Int) + (s : Int) - k) = (-1 : Int) ^ d * bCoeff d s k := by
  induction d generalizing s k with
  | zero =>
    induction s generalizing k with
    | zero =>
      simp only [bCoeff, bCoeffPos, Int.pow_zero, Int.one_mul]
      by_cases hk : k = 0
      · subst hk; rfl
      · have h1 : (((0 : Nat) : Int) + ((0 : Nat) : Int) - k == 0) = false := by simp; omega
        have h2 : (k == 0) = false := by simp [hk]
        rw [h1, h2]
    | succ s ihs =>
      rw [bCoeff_succ_right, bCoeff_succ_right]
      have e1 : ((0 : Nat) : Int) + ((s + 1 : Nat) : Int) - k = ((0 : Nat) : Int) + (s : Int) - (k - 1) := by omega
      have e2 : ((0 : Nat) : Int) + ((s + 1 : Nat) : Int) - k - 1 = ((0 : Nat) : Int) + (s : Int) - k := by omega
      rw [e2, e1, ihs (k - 1), ihs k]; simp; omega
  | succ d ih =>
    rw [bCoeff_succ_left, bCoeff_succ_left]
    have e1 : ((d + 1 : Nat) : Int) + (s : Int) - k = (d : Int) + (s : Int) - (k - 1) := by omega
    have e2 : ((d + 1 : Nat) : Int) + (s : Int) - k - 1 = (d : Int) + (s : Int) - k := by omega
    rw [e2, e1, ih s (k - 1), ih s k, Int.pow_succ]; grind

/-- `(1 - u)^p (1 + u)^p = (1 - u^2)^p`. -/
theorem bCoeff_diag_step (p : Nat) (k : Int) :
    bCoeff (p + 1) (p + 1) k = bCoeff p p k - bCoeff p p (k - 2) := by
  rw [bCoeff_succ_left, bCoeff_succ_right, bCoeff_succ_right]
  have : k - 1 - 1 = k - 2 := by omega
  rw [this]; omega

theorem bCoeff_diag_even (p j : Nat) :
    bCoeff p p (2 * j : Nat) = (-1 : Int) ^ j * (chooseNat p j : Int) := by
  induction p generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp [bCoeff, bCoeffPos, chooseNat]; omega
  | succ p ih =>
    rw [bCoeff_diag_step]
    cases j with
    | zero =>
      rw [ih 0, bCoeff_neg p p (k := ((2 * 0 : Nat) : Int) - 2) (by omega)]; simp [chooseNat]
    | succ j =>
      have : ((2 * (j + 1) : Nat) : Int) - 2 = ((2 * j : Nat) : Int) := by omega
      rw [this, ih (j + 1), ih j, Int.pow_succ]
      simp [chooseNat]; grind

theorem bCoeff_diag_odd (p j : Nat) :
    bCoeff p p (2 * j + 1 : Nat) = 0 := by
  induction p generalizing j with
  | zero => simp [bCoeff, bCoeffPos]; omega
  | succ p ih =>
    rw [bCoeff_diag_step]
    cases j with
    | zero =>
      rw [ih 0, bCoeff_neg p p (k := ((2 * 0 + 1 : Nat) : Int) - 2) (by omega)]; rfl
    | succ j =>
      have : ((2 * (j + 1) + 1 : Nat) : Int) - 2 = ((2 * j + 1 : Nat) : Int) := by omega
      rw [this, ih (j + 1), ih j]; rfl

theorem bCoeff_diag (p : Nat) (k : Nat) :
    bCoeff p p k = if k % 2 = 0 then (-1 : Int) ^ (k / 2) * (chooseNat p (k / 2) : Int) else 0 := by
  by_cases h : k % 2 = 0
  · simp only [h, ↓reduceIte]
    have hk : k = 2 * (k / 2) := by omega
    conv => lhs; rw [hk]
    exact bCoeff_diag_even p (k / 2)
  · simp only [h, ↓reduceIte]
    have hk : k = 2 * (k / 2) + 1 := by omega
    conv => lhs; rw [hk]
    exact bCoeff_diag_odd p (k / 2)

private theorem neg_one_pow_pred {n : Nat} (hn : 1 ≤ n) :
    (-1 : Int) ^ n = -((-1 : Int) ^ (n - 1)) := by
  cases n with
  | zero => omega
  | succ m => simp [Int.pow_succ]

private theorem neg_one_pow_sq (n : Nat) : (-1 : Int) ^ n * (-1 : Int) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ]; grind

/-! ## Binomial duality (Eq. `eq:binomial-duality`) -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => simp [fact]
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem chooseNat_mul_fact (n k : Nat) (hk : k ≤ n) :
    chooseNat n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero => simp [chooseNat, fact]
    | succ k =>
      by_cases hkn : k + 1 = n + 1
      · have : k = n := by omega
        subst this
        have hdiag : ∀ m, chooseNat m m = 1 := by
          intro m; induction m with
          | zero => rfl
          | succ m ihm =>
            show chooseNat m m + chooseNat m (m + 1) = 1
            rw [ihm, chooseNat_eq_zero_of_lt (by omega)]
        rw [hdiag (k + 1), Nat.sub_self]; simp [fact]
      · have e1 : chooseNat (n + 1) (k + 1) = chooseNat n k + chooseNat n (k + 1) := rfl
        have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        have ef1 : fact (k + 1) = (k + 1) * fact k := rfl
        have ef2 : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
          have : n - k = (n - (k + 1)) + 1 := by omega
          rw [this]; rfl
        have ef3 : fact (n + 1) = (n + 1) * fact n := rfl
        rw [e1, Nat.add_mul, ef1, show n + 1 - (k + 1) = n - k by omega]
        have t1 : chooseNat n k * ((k + 1) * fact k * fact (n - k)) = (k + 1) * fact n := by
          rw [← h1]; grind
        have t2 : chooseNat n (k + 1) * ((k + 1) * fact k * fact (n - k)) = (n - k) * fact n := by
          rw [ef2, ← h2]; grind
        rw [t1, t2, ef3, ← Nat.add_mul]
        congr 1; omega

/-- Multinomial symmetry `C(N, d) C(d, i) C(N - d, c - i) = C(N, c) C(c, i) C(N - c, d - i)`
for `i ≤ d ≤ N` and `i ≤ c ≤ N`. -/
theorem chooseNat_quad_sym (N d c i : Nat) (hd : d ≤ N) (hc : c ≤ N) (hid : i ≤ d) (hic : i ≤ c) :
    chooseNat N d * chooseNat d i * chooseNat (N - d) (c - i) =
    chooseNat N c * chooseNat c i * chooseNat (N - c) (d - i) := by
  by_cases hcid : c - i ≤ N - d
  · have hdic : d - i ≤ N - c := by omega
    have eSub : N - d - (c - i) = N - c - (d - i) := by omega
    let P := fact i * fact (d - i) * fact (c - i) * fact (N - d - (c - i))
    have hP : 0 < P :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)) (fact_pos _)
    have hL : chooseNat N d * chooseNat d i * chooseNat (N - d) (c - i) * P = fact N := by
      have f1 := chooseNat_mul_fact N d hd
      have f2 := chooseNat_mul_fact d i hid
      have f3 := chooseNat_mul_fact (N - d) (c - i) hcid
      calc chooseNat N d * chooseNat d i * chooseNat (N - d) (c - i) * P
          = chooseNat N d * ((chooseNat d i * (fact i * fact (d - i))) *
              (chooseNat (N - d) (c - i) * (fact (c - i) * fact (N - d - (c - i))))) := by
              simp only [P]; grind
        _ = chooseNat N d * (fact d * fact (N - d)) := by rw [f2, f3]
        _ = fact N := f1
    have hR : chooseNat N c * chooseNat c i * chooseNat (N - c) (d - i) * P = fact N := by
      have f1 := chooseNat_mul_fact N c hc
      have f2 := chooseNat_mul_fact c i hic
      have f3 := chooseNat_mul_fact (N - c) (d - i) hdic
      calc chooseNat N c * chooseNat c i * chooseNat (N - c) (d - i) * P
          = chooseNat N c * ((chooseNat c i * (fact i * fact (c - i))) *
              (chooseNat (N - c) (d - i) * (fact (d - i) * fact (N - c - (d - i))))) := by
              simp only [P, eSub]; grind
        _ = chooseNat N c * (fact c * fact (N - c)) := by rw [f2, f3]
        _ = fact N := f1
    exact Nat.eq_of_mul_eq_mul_right hP (hL.trans hR.symm)
  · rw [chooseNat_eq_zero_of_lt (show N - d < c - i by omega),
        chooseNat_eq_zero_of_lt (show N - c < d - i by omega)]; simp

theorem bCoeff_eq_sum (d s k : Nat) :
    bCoeff d s k = sumInt ((List.range (k + 1)).map (fun i =>
      (-1 : Int) ^ i * (chooseNat d i : Int) * (chooseNat s (k - i) : Int))) := by
  induction d generalizing k with
  | zero =>
    rw [bCoeff_zero_left]
    rw [sumInt_single _ _ 0 List.nodup_range (List.mem_range.mpr (by omega))]
    · simp [chooseNat]
    · intro i _ hne
      cases i with
      | zero => exact absurd rfl hne
      | succ i => simp [chooseNat]
  | succ d ih =>
    rw [bCoeff_succ_left]
    cases k with
    | zero =>
      rw [ih 0, bCoeff_neg d s (k := ((0 : Nat) : Int) - 1) (by omega)]
      simp [List.range_succ, sumInt, chooseNat]
    | succ k =>
      have e1 : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      rw [e1, ih (k + 1), ih k]
      have hsplit : ∀ (m : Nat) (f : Nat → Int),
          sumInt ((List.range (m + 1)).map f) = f 0 + sumInt ((List.range m).map (fun i => f (i + 1))) := by
        intro m f
        induction m with
        | zero => simp [List.range_succ, sumInt]
        | succ m ihm =>
          rw [List.range_succ, List.map_append, List.map_singleton, sumInt_append, sumInt, sumInt,
            Int.add_zero, ihm, List.range_succ, List.map_append, List.map_singleton, sumInt_append,
            sumInt, sumInt, Int.add_zero]
          omega
      rw [hsplit (k + 1), hsplit (k + 1)]
      have h0 : (-1 : Int) ^ 0 * (chooseNat (d + 1) 0 : Int) * (chooseNat s (k + 1 - 0) : Int) =
          (-1 : Int) ^ 0 * (chooseNat d 0 : Int) * (chooseNat s (k + 1 - 0) : Int) := by
        simp [chooseNat]
      rw [h0]
      have hdiff : sumInt ((List.range (k + 1)).map (fun i =>
            (-1 : Int) ^ (i + 1) * (chooseNat (d + 1) (i + 1) : Int) * (chooseNat s (k + 1 - (i + 1)) : Int))) =
          sumInt ((List.range (k + 1)).map (fun i =>
            (-1 : Int) ^ (i + 1) * (chooseNat d (i + 1) : Int) * (chooseNat s (k + 1 - (i + 1)) : Int))) -
          sumInt ((List.range (k + 1)).map (fun i =>
            (-1 : Int) ^ i * (chooseNat d i : Int) * (chooseNat s (k - i) : Int))) := by
        have hsub : ∀ (l : List Nat) (f g : Nat → Int),
            sumInt (l.map (fun i => f i - g i)) = sumInt (l.map f) - sumInt (l.map g) := by
          intro l f g
          induction l with
          | nil => rfl
          | cons x xs ihx => simp only [List.map_cons, sumInt]; omega
        rw [← hsub]
        apply congrArg sumInt; apply List.map_congr_left; intro i _
        have : chooseNat (d + 1) (i + 1) = chooseNat d i + chooseNat d (i + 1) := rfl
        rw [this, show k + 1 - (i + 1) = k - i by omega, Int.pow_succ]
        push_cast; grind
      rw [hdiff]; omega

/-- **Binomial duality** (Eq. `eq:binomial-duality`):
`C(N, d) · [u^c](1-u)^d(1+u)^(N-d) = C(N, c) · [u^d](1-u)^c(1+u)^(N-c)`. -/
theorem binomial_duality (N d c : Nat) (hd : d ≤ N) (hc : c ≤ N) :
    (chooseNat N d : Int) * bCoeff d (N - d) c =
    (chooseNat N c : Int) * bCoeff c (N - c) d := by
  rw [bCoeff_eq_sum d (N - d) c, bCoeff_eq_sum c (N - c) d]
  rw [← sumInt_map_mul_left, ← sumInt_map_mul_left]
  let m := min c d
  have htrim : ∀ (M : Nat) (f : Nat → Int), m ≤ M → (∀ i, m < i → i ≤ M → f i = 0) →
      sumInt ((List.range (M + 1)).map f) = sumInt ((List.range (m + 1)).map f) := by
    intro M f hm hf
    have hrec : ∀ t, t ≤ M - m →
        sumInt ((List.range (m + 1 + t)).map f) = sumInt ((List.range (m + 1)).map f) := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t iht =>
        rw [show m + 1 + (t + 1) = (m + 1 + t) + 1 by omega, List.range_succ, List.map_append,
          List.map_singleton, sumInt_append, sumInt, sumInt, hf _ (by omega) (by omega),
          Int.add_zero, Int.add_zero, iht (by omega)]
    rw [show M + 1 = m + 1 + (M - m) by omega, hrec (M - m) (Nat.le_refl _)]
  rw [htrim c _ (Nat.min_le_left c d) (fun i hi hiM => by
        have hdi : chooseNat d i = 0 := chooseNat_eq_zero_of_lt (by omega)
        simp [hdi]),
      htrim d _ (Nat.min_le_right c d) (fun i hi hiM => by
        have hci : chooseNat c i = 0 := chooseNat_eq_zero_of_lt (by omega)
        simp [hci])]
  apply congrArg sumInt; apply List.map_congr_left; intro i hi
  rw [List.mem_range] at hi
  have hsym := chooseNat_quad_sym N d c i hd hc (by omega) (by omega)
  have hsymI : (chooseNat N d : Int) * (chooseNat d i : Int) * (chooseNat (N - d) (c - i) : Int) =
      (chooseNat N c : Int) * (chooseNat c i : Int) * (chooseNat (N - c) (d - i) : Int) := by
    exact_mod_cast hsym
  grind

/-! ## Perimeter-tight coefficient test (Lemma `hb:binomial-duality`) -/

/-- Line-label diagonal polynomial `∏_{t∈D}(y - x - t) · ∏_{u∈S}(y + x - u)`. -/
def diagLinePoly (D S : List Int) (x y : Int) : Int :=
  prodInt (D.map (fun t => y - x - t)) * prodInt (S.map (fun u => y + x - u))

private theorem sumInt_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumInt (l.map (fun a => f a * c)) = sumInt (l.map f) * c := by
  rw [Int.mul_comm, ← sumInt_map_mul_left]
  apply congrArg sumInt; apply List.map_congr_left; intro a _; exact Int.mul_comm _ _

theorem binomial_poly_expand (d s : Nat) (x y : Int) :
    (y - x) ^ d * (y + x) ^ s =
      sumInt ((List.range (d + s + 1)).map (fun k : Nat =>
        bCoeff d s (k : Int) * (x ^ k * y ^ (d + s - k)))) := by
  have hshift : ∀ m (f : Nat → Int), f 0 = 0 →
      sumInt ((List.range (m + 1)).map f) = sumInt ((List.range m).map (fun k => f (k + 1))) := by
    intro m f hf0
    induction m with
    | zero => simp [List.range_succ, sumInt, hf0]
    | succ m ihm =>
      rw [List.range_succ, List.map_append, List.map_singleton, sumInt_append, sumInt, sumInt,
        Int.add_zero, ihm, List.range_succ, List.map_append, List.map_singleton, sumInt_append,
        sumInt, sumInt, Int.add_zero]
  induction d generalizing s with
  | zero =>
    induction s with
    | zero => simp [List.range_succ, sumInt, bCoeff, bCoeffPos]
    | succ s ih =>
      rw [Int.pow_zero, Int.one_mul, Int.pow_succ, ← Int.one_mul ((y + x) ^ s),
        show (1 : Int) * (y + x) ^ s = (y - x) ^ 0 * (y + x) ^ s by simp, ih,
        Int.mul_add, ← sumInt_mul_right, ← sumInt_mul_right]
      have h1 : sumInt ((List.range (0 + s + 1)).map (fun k : Nat =>
          bCoeff 0 s (k : Int) * (x ^ k * y ^ (0 + s - k)) * y)) =
          sumInt ((List.range (0 + (s + 1) + 1)).map (fun k : Nat =>
            bCoeff 0 s (k : Int) * (x ^ k * y ^ (0 + (s + 1) - k)))) := by
        symm
        rw [show 0 + (s + 1) + 1 = (0 + s + 1) + 1 by omega, List.range_succ, List.map_append,
          List.map_singleton, sumInt_append, sumInt, sumInt,
          bCoeff_gt 0 s (k := ((0 + s + 1 : Nat) : Int)) (by omega)]
        simp only [Int.zero_mul, Int.add_zero]
        apply congrArg sumInt; apply List.map_congr_left; intro k hk
        rw [List.mem_range] at hk
        rw [show 0 + (s + 1) - k = (0 + s - k) + 1 by omega, Int.pow_succ]; grind
      have h2 : sumInt ((List.range (0 + s + 1)).map (fun k : Nat =>
          bCoeff 0 s (k : Int) * (x ^ k * y ^ (0 + s - k)) * x)) =
          sumInt ((List.range (0 + (s + 1) + 1)).map (fun k : Nat =>
            bCoeff 0 s ((k : Int) - 1) * (x ^ k * y ^ (0 + (s + 1) - k)))) := by
        symm
        rw [show 0 + (s + 1) + 1 = (0 + s + 1) + 1 by omega,
          hshift (0 + s + 1) _ (by rw [bCoeff_neg 0 s (k := ((0 : Nat) : Int) - 1) (by omega)]; simp)]
        apply congrArg sumInt; apply List.map_congr_left; intro k _
        rw [show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega,
          show 0 + (s + 1) - (k + 1) = 0 + s - k by omega, Int.pow_succ]; grind
      rw [h1, h2, ← sumInt_map_add]
      apply congrArg sumInt; apply List.map_congr_left; intro k _
      rw [bCoeff_succ_right]; grind
  | succ d ih =>
    rw [Int.pow_succ, Int.mul_right_comm, ih s]
    have hsub : (y - x) = y + (-x) := by omega
    rw [hsub, Int.mul_add, ← sumInt_mul_right, ← sumInt_mul_right]
    have h1 : sumInt ((List.range (d + s + 1)).map (fun k : Nat =>
        bCoeff d s (k : Int) * (x ^ k * y ^ (d + s - k)) * y)) =
        sumInt ((List.range (d + 1 + s + 1)).map (fun k : Nat =>
          bCoeff d s (k : Int) * (x ^ k * y ^ (d + 1 + s - k)))) := by
      symm
      rw [show d + 1 + s + 1 = (d + s + 1) + 1 by omega, List.range_succ, List.map_append,
        List.map_singleton, sumInt_append, sumInt, sumInt,
        bCoeff_gt d s (k := ((d + s + 1 : Nat) : Int)) (by omega)]
      simp only [Int.zero_mul, Int.add_zero]
      apply congrArg sumInt; apply List.map_congr_left; intro k hk
      rw [List.mem_range] at hk
      rw [show d + 1 + s - k = (d + s - k) + 1 by omega, Int.pow_succ]; grind
    have h2 : sumInt ((List.range (d + s + 1)).map (fun k : Nat =>
        bCoeff d s (k : Int) * (x ^ k * y ^ (d + s - k)) * (-x))) =
        sumInt ((List.range (d + 1 + s + 1)).map (fun k : Nat =>
          (-bCoeff d s ((k : Int) - 1)) * (x ^ k * y ^ (d + 1 + s - k)))) := by
      symm
      rw [show d + 1 + s + 1 = (d + s + 1) + 1 by omega,
        hshift (d + s + 1) _ (by rw [bCoeff_neg d s (k := ((0 : Nat) : Int) - 1) (by omega)]; simp)]
      apply congrArg sumInt; apply List.map_congr_left; intro k _
      rw [show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega,
        show d + 1 + s - (k + 1) = d + s - k by omega, Int.pow_succ]; grind
    rw [h1, h2, ← sumInt_map_add]
    apply congrArg sumInt; apply List.map_congr_left; intro k _
    rw [bCoeff_succ_left]; grind

theorem wSum2_diagLinePoly_top (pA pB : List (Int × Int)) (da db : Nat)
    (hA : ∀ k < da, wSum pA (fun a => a ^ k) = 0)
    (hB : ∀ k < db, wSum pB (fun b => b ^ k) = 0) :
    ∀ (D S : List Int),
      (∀ i j, i + j + D.length + S.length < da + db →
        wSum2 pA pB (fun a b => diagLinePoly D S a b * (a ^ i * b ^ j)) = 0) ∧
      (∀ i j, i + j + D.length + S.length = da + db →
        wSum2 pA pB (fun a b => diagLinePoly D S a b * (a ^ i * b ^ j)) =
          wSum2 pA pB (fun a b => (b - a) ^ D.length * (b + a) ^ S.length * (a ^ i * b ^ j))) := by
  intro D
  induction D with
  | nil =>
    intro S
    induction S with
    | nil =>
      constructor
      · intro i j hij
        simp only [List.length_nil] at hij
        have hf : (fun a b => diagLinePoly [] [] a b * (a ^ i * b ^ j)) =
            (fun a b => a ^ i * b ^ j) := by funext a b; simp [diagLinePoly, prodInt]
        rw [hf, wSum2_sep]
        by_cases hi : i < da
        · rw [hA i hi, Int.zero_mul]
        · rw [hB j (by omega), Int.mul_zero]
      · intro i j _
        congr 1; funext a b; simp [diagLinePoly, prodInt]
    | cons u us ih =>
      obtain ⟨hlt, htop⟩ := ih
      simp only [List.length_nil] at hlt htop
      have hdecomp : ∀ i j,
          wSum2 pA pB (fun a b => diagLinePoly [] (u :: us) a b * (a ^ i * b ^ j)) =
            wSum2 pA pB (fun a b => diagLinePoly [] us a b * (a ^ i * b ^ (j + 1))) +
            wSum2 pA pB (fun a b => diagLinePoly [] us a b * (a ^ (i + 1) * b ^ j)) +
            (-u) * wSum2 pA pB (fun a b => diagLinePoly [] us a b * (a ^ i * b ^ j)) := by
        intro i j
        have hf : (fun a b => diagLinePoly [] (u :: us) a b * (a ^ i * b ^ j)) =
            (fun a b =>
              diagLinePoly [] us a b * (a ^ i * b ^ (j + 1)) +
              diagLinePoly [] us a b * (a ^ (i + 1) * b ^ j) +
              (-u) * (diagLinePoly [] us a b * (a ^ i * b ^ j))) := by
          funext a b; simp only [diagLinePoly, List.map_cons, prodInt, Int.pow_succ]; grind
        rw [hf, wSum2_add, wSum2_add, wSum2_const_mul]
      constructor
      · intro i j hij
        simp only [List.length_nil, List.length_cons] at hij
        rw [hdecomp, hlt i (j + 1) (by omega), hlt (i + 1) j (by omega), hlt i j (by omega)]; simp
      · intro i j hij
        simp only [List.length_nil, List.length_cons] at hij ⊢
        rw [hdecomp, htop i (j + 1) (by omega), htop (i + 1) j (by omega), hlt i j (by omega),
          Int.mul_zero, Int.add_zero, ← wSum2_add]
        congr 1; funext a b; simp only [Int.pow_succ]; grind
  | cons t ts ih =>
    intro S
    obtain ⟨hlt, htop⟩ := ih S
    have hdecomp : ∀ i j,
        wSum2 pA pB (fun a b => diagLinePoly (t :: ts) S a b * (a ^ i * b ^ j)) =
          wSum2 pA pB (fun a b => diagLinePoly ts S a b * (a ^ i * b ^ (j + 1))) +
          (-1) * wSum2 pA pB (fun a b => diagLinePoly ts S a b * (a ^ (i + 1) * b ^ j)) +
          (-t) * wSum2 pA pB (fun a b => diagLinePoly ts S a b * (a ^ i * b ^ j)) := by
      intro i j
      have hf : (fun a b => diagLinePoly (t :: ts) S a b * (a ^ i * b ^ j)) =
          (fun a b =>
            diagLinePoly ts S a b * (a ^ i * b ^ (j + 1)) +
            (-1) * (diagLinePoly ts S a b * (a ^ (i + 1) * b ^ j)) +
            (-t) * (diagLinePoly ts S a b * (a ^ i * b ^ j))) := by
        funext a b; simp only [diagLinePoly, List.map_cons, prodInt, Int.pow_succ]; grind
      rw [hf, wSum2_add, wSum2_add, wSum2_const_mul, wSum2_const_mul]
    constructor
    · intro i j hij
      simp only [List.length_cons] at hij
      rw [hdecomp, hlt i (j + 1) (by omega), hlt (i + 1) j (by omega), hlt i j (by omega)]; simp
    · intro i j hij
      simp only [List.length_cons] at hij ⊢
      rw [hdecomp, htop i (j + 1) (by omega), htop (i + 1) j (by omega), hlt i j (by omega),
        Int.mul_zero, Int.add_zero, ← wSum2_const_mul, ← wSum2_add]
      congr 1; funext a b; simp only [Int.pow_succ]; grind

/-- **Perimeter-tight coefficient test** (Lemma `hb:binomial-duality`):
if `C × R` (`|C| = c ≥ 2`, `|R| = r ≥ 2`) is covered diagonally by `D` and `S` with
`|D| + |S| = c + r - 2`, then `[u^(c-1)](1 - u)^|D| (1 + u)^|S| = 0`. -/
theorem perimeter_tight_coeff (C R D S : List Int)
    (hC_nd : C.Nodup) (hR_nd : R.Nodup) (hc : 2 ≤ C.length) (hr : 2 ≤ R.length)
    (htight : D.length + S.length = C.length + R.length - 2)
    (hcov : ∀ x ∈ C, ∀ y ∈ R, (∃ t ∈ D, y - x = t) ∨ (∃ u ∈ S, y + x = u)) :
    bCoeff D.length S.length (C.length - 1 : Nat) = 0 := by
  have hC_ne : C ≠ [] := by cases C <;> simp at hc ⊢
  have hR_ne : R ≠ [] := by cases R <;> simp at hr ⊢
  obtain ⟨pC, hpC_mem, hpC_lt, hpC_top⟩ := exists_lagrange_weights C hC_ne hC_nd
  obtain ⟨pR, hpR_mem, hpR_lt, hpR_top⟩ := exists_lagrange_weights R hR_ne hR_nd
  have hzero : wSum2 pC pR (fun x y => diagLinePoly D S x y * (x ^ 0 * y ^ 0)) = 0 := by
    apply wSum2_zero
    intro p hp r hr'
    have hd := hcov p.1 (hpC_mem p hp) r.1 (hpR_mem r hr')
    unfold diagLinePoly
    rcases hd with ⟨t, ht, htx⟩ | ⟨u, hu, hux⟩
    · have : prodInt (D.map (fun t => r.1 - p.1 - t)) = 0 :=
        prodInt_zero_of_mem (List.mem_map.mpr ⟨t, ht, by omega⟩)
      rw [this]; simp
    · have : prodInt (S.map (fun u => r.1 + p.1 - u)) = 0 :=
        prodInt_zero_of_mem (List.mem_map.mpr ⟨u, hu, by omega⟩)
      rw [this]; simp
  have htop := (wSum2_diagLinePoly_top pC pR (C.length - 1) (R.length - 1) hpC_lt hpR_lt D S).2
    0 0 (by omega)
  rw [hzero] at htop
  have hlin : ∀ (l : List Nat) (g : Nat → Int → Int → Int),
      wSum2 pC pR (fun a b => sumInt (l.map (fun k => g k a b))) =
        sumInt (l.map (fun k => wSum2 pC pR (fun a b => g k a b))) := by
    intro l g
    induction l with
    | nil => exact wSum2_zero pC pR (fun _ _ => 0) (fun _ _ _ _ => rfl)
    | cons k ks ih => simp only [List.map_cons, sumInt]; rw [wSum2_add, ih]
  have hexp : wSum2 pC pR (fun a b => (b - a) ^ D.length * (b + a) ^ S.length * (a ^ 0 * b ^ 0)) =
      bCoeff D.length S.length (C.length - 1 : Nat) * (vandermonde C * vandermonde R) := by
    have hf : (fun a b => (b - a) ^ D.length * (b + a) ^ S.length * (a ^ 0 * b ^ 0)) =
        (fun a b => sumInt ((List.range (D.length + S.length + 1)).map
          (fun k : Nat => bCoeff D.length S.length (k : Int) * (a ^ k * b ^ (D.length + S.length - k))))) := by
      funext a b
      simp only [Int.pow_zero, Int.mul_one]
      exact binomial_poly_expand D.length S.length a b
    rw [hf, hlin]
    rw [sumInt_single _ _ (C.length - 1) List.nodup_range (List.mem_range.mpr (by omega))]
    · rw [wSum2_const_mul, wSum2_sep, hpC_top,
        show D.length + S.length - (C.length - 1) = R.length - 1 by omega, hpR_top]
    · intro k hk hne
      rw [List.mem_range] at hk
      rw [wSum2_const_mul, wSum2_sep]
      by_cases hlt : k < C.length - 1
      · rw [hpC_lt k hlt]; simp
      · rw [hpR_lt _ (by omega)]; simp
  rw [hexp] at htop
  have hV : vandermonde C * vandermonde R ≠ 0 :=
    Int.mul_ne_zero (vandermonde_ne_zero hC_nd) (vandermonde_ne_zero hR_nd)
  rcases Int.mul_eq_zero.mp htop.symm with h | h
  · exact h
  · exact absurd h hV

/-- Dual form of the perimeter-tight coefficient test: `[u^d](1-u)^(c-1)(1+u)^(r-1) = 0`. -/
theorem perimeter_tight_dual (c r d s : Nat) (hc : 2 ≤ c) (hr : 2 ≤ r)
    (htight : d + s = c + r - 2) (hzero : bCoeff d s (c - 1 : Nat) = 0) :
    bCoeff (c - 1) (r - 1) d = 0 := by
  have hdual := binomial_duality (c + r - 2) d (c - 1) (by omega) (by omega)
  rw [show c + r - 2 - d = s by omega, show c + r - 2 - (c - 1) = r - 1 by omega,
    hzero, Int.mul_zero] at hdual
  have hpos : (chooseNat (c + r - 2) (c - 1) : Int) ≠ 0 := by
    have := chooseNat_pos (show c - 1 ≤ c + r - 2 by omega); omega
  rcases Int.mul_eq_zero.mp hdual.symm with h | h
  · exact absurd h hpos
  · exact h

private theorem bCoeff_min_zero (c r d : Nat) (hzero : bCoeff c r d = 0) :
    bCoeff (min c r) (max c r) d = 0 := by
  by_cases h : c ≤ r
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]; exact hzero
  · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega), bCoeff_swap, hzero, Int.mul_zero]

/-- `j · C(p, j) = (p + 1 - j) · C(p, j - 1)` for `1 ≤ j ≤ p + 1`. -/
private theorem chooseNat_ratio (p j : Nat) (hj1 : 1 ≤ j) (hjp : j ≤ p + 1) :
    chooseNat p j * j = chooseNat p (j - 1) * (p + 1 - j) := by
  by_cases hle : j ≤ p
  · have f1 := chooseNat_mul_fact p j hle
    have f2 := chooseNat_mul_fact p (j - 1) (by omega)
    have ef1 : fact j = j * fact (j - 1) := by
      cases j with | zero => omega | succ j' => rfl
    have ef2 : fact (p - (j - 1)) = (p + 1 - j) * fact (p - j) := by
      rw [show p - (j - 1) = (p - j) + 1 by omega]
      simp only [fact]
      congr 1; omega
    have hP : 0 < fact (j - 1) * fact (p - j) := Nat.mul_pos (fact_pos _) (fact_pos _)
    apply Nat.eq_of_mul_eq_mul_right hP
    calc chooseNat p j * j * (fact (j - 1) * fact (p - j))
        = chooseNat p j * (fact j * fact (p - j)) := by rw [ef1]; grind
      _ = fact p := f1
      _ = chooseNat p (j - 1) * (fact (j - 1) * fact (p - (j - 1))) := f2.symm
      _ = chooseNat p (j - 1) * (p + 1 - j) * (fact (j - 1) * fact (p - j)) := by rw [ef2]; grind
  · have : j = p + 1 := by omega
    subst this
    rw [chooseNat_eq_zero_of_lt (by omega), Nat.sub_self]; simp

/-- Lemma `hb:binomial-duality`, part (1): if `c = r`, then `d` is odd. -/
theorem perimeter_tight_eq (c d s : Nat) (hc : 2 ≤ c)
    (htight : d + s = c + c - 2) (hzero : bCoeff d s (c - 1 : Nat) = 0) :
    d % 2 = 1 := by
  have hd0 := perimeter_tight_dual c c d s hc hc htight hzero
  rw [bCoeff_diag] at hd0
  by_cases hev : d % 2 = 0
  · simp only [hev, ↓reduceIte] at hd0
    have hpos : (chooseNat (c - 1) (d / 2) : Int) ≠ 0 := by
      have := chooseNat_pos (show d / 2 ≤ c - 1 by omega); omega
    exact absurd hd0 (Int.mul_ne_zero (neg_one_pow_ne_zero _) hpos)
  · omega

/-- Lemma `hb:binomial-duality`, part (2): if `|c - r| = 1`, no perimeter-tight cover exists. -/
theorem perimeter_tight_diff1 (c r d s : Nat) (hc : 2 ≤ c) (hr : 2 ≤ r)
    (htight : d + s = c + r - 2) (hdiff : c = r + 1 ∨ r = c + 1)
    (hzero : bCoeff d s (c - 1 : Nat) = 0) : False := by
  have hd0 := bCoeff_min_zero (c - 1) (r - 1) d (perimeter_tight_dual c r d s hc hr htight hzero)
  let p := min (c - 1) (r - 1)
  have hmax : max (c - 1) (r - 1) = p + 1 := by omega
  change bCoeff p (max (c - 1) (r - 1)) d = 0 at hd0
  rw [hmax, bCoeff_succ_right] at hd0
  by_cases hev : d % 2 = 0
  · have h1 : bCoeff p p ((d : Int) - 1) = 0 := by
      cases d with
      | zero => exact bCoeff_neg p p (by omega)
      | succ d =>
        rw [show ((d + 1 : Nat) : Int) - 1 = (d : Int) by omega, bCoeff_diag]
        simp [show d % 2 ≠ 0 by omega]
    rw [h1, Int.add_zero, bCoeff_diag] at hd0
    simp only [hev, ↓reduceIte] at hd0
    have hpos : (chooseNat p (d / 2) : Int) ≠ 0 := by
      have := chooseNat_pos (show d / 2 ≤ p by omega); omega
    exact Int.mul_ne_zero (neg_one_pow_ne_zero _) hpos hd0
  · rw [bCoeff_diag] at hd0
    simp only [hev, ↓reduceIte, Int.zero_add] at hd0
    have hsub : (d : Int) - 1 = ((d - 1 : Nat) : Int) := by omega
    rw [hsub, bCoeff_diag] at hd0
    simp only [show (d - 1) % 2 = 0 by omega, ↓reduceIte] at hd0
    have hpos : (chooseNat p ((d - 1) / 2) : Int) ≠ 0 := by
      have := chooseNat_pos (show (d - 1) / 2 ≤ p by omega); omega
    exact Int.mul_ne_zero (neg_one_pow_ne_zero _) hpos hd0

/-- Lemma `hb:binomial-duality`, part (3): if `|c - r| = 2`, then `d = s` and `d` is even. -/
theorem perimeter_tight_diff2 (c r d s : Nat) (hc : 2 ≤ c) (hr : 2 ≤ r)
    (htight : d + s = c + r - 2) (hdiff : c = r + 2 ∨ r = c + 2)
    (hzero : bCoeff d s (c - 1 : Nat) = 0) : d = s ∧ d % 2 = 0 := by
  have hd0 := bCoeff_min_zero (c - 1) (r - 1) d (perimeter_tight_dual c r d s hc hr htight hzero)
  let p := min (c - 1) (r - 1)
  have hmax : max (c - 1) (r - 1) = p + 2 := by omega
  change bCoeff p (max (c - 1) (r - 1)) d = 0 at hd0
  rw [hmax, bCoeff_succ_right, bCoeff_succ_right, bCoeff_succ_right] at hd0
  have he2 : (d : Int) - 1 - 1 = (d : Int) - 2 := by omega
  rw [he2] at hd0
  by_cases hev : d % 2 = 0
  · have hodd : bCoeff p p ((d : Int) - 1) = 0 := by
      cases d with
      | zero => exact bCoeff_neg p p (by omega)
      | succ d =>
        rw [show ((d + 1 : Nat) : Int) - 1 = (d : Int) by omega, bCoeff_diag]
        simp [show d % 2 ≠ 0 by omega]
    rw [hodd] at hd0
    cases d with
    | zero =>
      rw [bCoeff_neg p p (k := ((0 : Nat) : Int) - 2) (by omega),
        show ((0 : Nat) : Int) = 0 from rfl, bCoeff_zero] at hd0; omega
    | succ d' =>
      let j := (d' + 1) / 2
      have hdj : d' + 1 = 2 * j := by omega
      have hsub2 : ((d' + 1 : Nat) : Int) - 2 = ((2 * (j - 1) : Nat) : Int) := by omega
      rw [hsub2, hdj, bCoeff_diag_even p j, bCoeff_diag_even p (j - 1),
        neg_one_pow_pred (by omega)] at hd0
      have hceq : (chooseNat p j : Int) = (chooseNat p (j - 1) : Int) := by
        have h' : (-1 : Int) ^ (j - 1) * ((chooseNat p (j - 1) : Int) - (chooseNat p j : Int)) = 0 := by
          grind
        rcases Int.mul_eq_zero.mp h' with h | h
        · exact absurd h (neg_one_pow_ne_zero _)
        · omega
      have hcnat : chooseNat p j = chooseNat p (j - 1) := by omega
      have hrat := chooseNat_ratio p j (by omega) (by omega)
      rw [hcnat] at hrat
      have hpos : 0 < chooseNat p (j - 1) := chooseNat_pos (by omega)
      have hjEq : j = p + 1 - j := Nat.eq_of_mul_eq_mul_left hpos hrat
      omega
  · have h0 : bCoeff p p d = 0 := by rw [bCoeff_diag]; simp [hev]
    have h2 : bCoeff p p ((d : Int) - 2) = 0 := by
      by_cases hd2 : d < 2
      · exact bCoeff_neg p p (by omega)
      · rw [show (d : Int) - 2 = ((d - 2 : Nat) : Int) by omega, bCoeff_diag]
        simp [show (d - 2) % 2 ≠ 0 by omega]
    rw [h0, h2] at hd0
    rw [show (d : Int) - 1 = ((d - 1 : Nat) : Int) by omega, bCoeff_diag] at hd0
    simp only [show (d - 1) % 2 = 0 by omega, ↓reduceIte] at hd0
    have hpos : (chooseNat p ((d - 1) / 2) : Int) ≠ 0 := by
      have := chooseNat_pos (show (d - 1) / 2 ≤ p by omega); omega
    have hne : (-1 : Int) ^ ((d - 1) / 2) * (chooseNat p ((d - 1) / 2) : Int) ≠ 0 :=
      Int.mul_ne_zero (neg_one_pow_ne_zero _) hpos
    omega

/-- Lemma `hb:binomial-duality`, part (4): if `|c - r| = 3` and `p = min c r - 1` is even,
no perimeter-tight cover exists. -/
theorem perimeter_tight_diff3 (c r d s : Nat) (hc : 2 ≤ c) (hr : 2 ≤ r)
    (htight : d + s = c + r - 2) (hdiff : c = r + 3 ∨ r = c + 3)
    (hpeven : (min c r - 1) % 2 = 0)
    (hzero : bCoeff d s (c - 1 : Nat) = 0) : False := by
  have hd0 := bCoeff_min_zero (c - 1) (r - 1) d (perimeter_tight_dual c r d s hc hr htight hzero)
  let p := min (c - 1) (r - 1)
  have hp_ev : p % 2 = 0 := by omega
  have hmax : max (c - 1) (r - 1) = p + 3 := by omega
  change bCoeff p (max (c - 1) (r - 1)) d = 0 at hd0
  rw [hmax, bCoeff_succ_right, bCoeff_succ_right, bCoeff_succ_right,
    bCoeff_succ_right, bCoeff_succ_right, bCoeff_succ_right, bCoeff_succ_right] at hd0
  have e2 : (d : Int) - 1 - 1 = (d : Int) - 2 := by omega
  have e3 : (d : Int) - 1 - 1 - 1 = (d : Int) - 3 := by omega
  rw [e3, e2] at hd0
  by_cases hev : d % 2 = 0
  · have h1 : bCoeff p p ((d : Int) - 1) = 0 := by
      cases d with
      | zero => exact bCoeff_neg p p (by omega)
      | succ d =>
        rw [show ((d + 1 : Nat) : Int) - 1 = (d : Int) by omega, bCoeff_diag]
        simp [show d % 2 ≠ 0 by omega]
    have h3 : bCoeff p p ((d : Int) - 3) = 0 := by
      by_cases hd3 : d < 3
      · exact bCoeff_neg p p (by omega)
      · rw [show (d : Int) - 3 = ((d - 3 : Nat) : Int) by omega, bCoeff_diag]
        simp [show (d - 3) % 2 ≠ 0 by omega]
    rw [h1, h3] at hd0
    cases d with
    | zero =>
      rw [bCoeff_neg p p (k := ((0 : Nat) : Int) - 2) (by omega),
        show ((0 : Nat) : Int) = 0 from rfl, bCoeff_zero] at hd0; omega
    | succ d' =>
      let j := (d' + 1) / 2
      have hdj : d' + 1 = 2 * j := by omega
      have hsub2 : ((d' + 1 : Nat) : Int) - 2 = ((2 * (j - 1) : Nat) : Int) := by omega
      rw [hsub2, hdj, bCoeff_diag_even p j, bCoeff_diag_even p (j - 1),
        neg_one_pow_pred (by omega)] at hd0
      have hceq : (chooseNat p j : Int) = 3 * (chooseNat p (j - 1) : Int) := by
        have h' : (-1 : Int) ^ (j - 1) * (3 * (chooseNat p (j - 1) : Int) - (chooseNat p j : Int)) = 0 := by
          grind
        rcases Int.mul_eq_zero.mp h' with h | h
        · exact absurd h (neg_one_pow_ne_zero _)
        · omega
      have hcnat : chooseNat p j = 3 * chooseNat p (j - 1) := by omega
      have hrat := chooseNat_ratio p j (by omega) (by omega)
      rw [hcnat] at hrat
      have hpos : 0 < chooseNat p (j - 1) := chooseNat_pos (by omega)
      have : 3 * j = p + 1 - j := Nat.eq_of_mul_eq_mul_left hpos (by grind)
      omega
  · have h0 : bCoeff p p d = 0 := by rw [bCoeff_diag]; simp [hev]
    have h2 : bCoeff p p ((d : Int) - 2) = 0 := by
      by_cases hd2 : d < 2
      · exact bCoeff_neg p p (by omega)
      · rw [show (d : Int) - 2 = ((d - 2 : Nat) : Int) by omega, bCoeff_diag]
        simp [show (d - 2) % 2 ≠ 0 by omega]
    rw [h0, h2] at hd0
    by_cases hd1 : d = 1
    · subst hd1
      rw [bCoeff_neg p p (k := ((1 : Nat) : Int) - 3) (by omega),
        show ((1 : Nat) : Int) - 1 = 0 by omega, bCoeff_zero] at hd0
      omega
    · let j := (d - 1) / 2
      have hsub1 : (d : Int) - 1 = ((2 * j : Nat) : Int) := by omega
      have hsub3 : (d : Int) - 3 = ((2 * (j - 1) : Nat) : Int) := by omega
      rw [hsub1, hsub3, bCoeff_diag_even p j, bCoeff_diag_even p (j - 1),
        neg_one_pow_pred (by omega)] at hd0
      have hceq : 3 * (chooseNat p j : Int) = (chooseNat p (j - 1) : Int) := by
        have h' : (-1 : Int) ^ (j - 1) * ((chooseNat p (j - 1) : Int) - 3 * (chooseNat p j : Int)) = 0 := by
          grind
        rcases Int.mul_eq_zero.mp h' with h | h
        · exact absurd h (neg_one_pow_ne_zero _)
        · omega
      have hcnat : 3 * chooseNat p j = chooseNat p (j - 1) := by omega
      have hrat := chooseNat_ratio p j (by omega) (by omega)
      have hpos : 0 < chooseNat p (j - 1) := chooseNat_pos (by omega)
      have : j = 3 * (p + 1 - j) := by
        apply Nat.eq_of_mul_eq_mul_left hpos
        calc chooseNat p (j - 1) * j
            = 3 * (chooseNat p j * j) := by rw [← hcnat, Nat.mul_assoc]
          _ = 3 * (chooseNat p (j - 1) * (p + 1 - j)) := by rw [hrat]
          _ = chooseNat p (j - 1) * (3 * (p + 1 - j)) := by grind
      omega

/-! ## Binomial recurrence and linear independence (Lemma `hb:binomial-recurrence`) -/

/-- Fundamental 3-term recurrence for `bCoeff a b j = [z^j](1 - z)^a (1 + z)^b`:
`(j + 1) b_{j+1} + (a + b - j + 1) b_{j-1} = (b - a) b_j`. -/
theorem bCoeff_recurrence (a b : Nat) (j : Int) :
    (j + 1) * bCoeff a b (j + 1) + ((a : Int) + (b : Int) - j + 1) * bCoeff a b (j - 1) =
    ((b : Int) - (a : Int)) * bCoeff a b j := by
  induction a generalizing b j with
  | zero =>
    induction b generalizing j with
    | zero =>
      simp only [bCoeff, bCoeffPos]
      by_cases h0 : j = 0
      · subst h0; simp
      · by_cases h1 : j = 1
        · subst h1; simp
        · by_cases hm1 : j = -1
          · subst hm1; simp
          · have c1 : (j + 1 == 0) = false := by simp; omega
            have c2 : (j - 1 == 0) = false := by simp; omega
            have c3 : (j == 0) = false := by simp [h0]
            simp [c1, c2, c3]
    | succ b ihb =>
      rw [bCoeff_succ_right, bCoeff_succ_right, bCoeff_succ_right]
      have h1 := ihb j
      have h2 := ihb (j - 1)
      have e1 : j + 1 - 1 = j := by omega
      have e2 : j - 1 + 1 = j := by omega
      rw [e1] at *
      rw [e2] at h2
      push_cast at *
      grind
  | succ a iha =>
    rw [bCoeff_succ_left, bCoeff_succ_left, bCoeff_succ_left]
    have h1 := iha b j
    have h2 := iha b (j - 1)
    have e1 : j + 1 - 1 = j := by omega
    have e2 : j - 1 + 1 = j := by omega
    rw [e1] at *
    rw [e2] at h2
    push_cast at *
    grind

/-- The recurrence operator `ℒ(u)_j = (j+1) u_{j+1} + (N - j + 1) u_{j-1} - (s - d - r) u_j`,
where `N = d + s - r`. -/
def linOp (d s r : Nat) (u : Int → Int) (j : Int) : Int :=
  (j + 1) * u (j + 1) + (((d + s - r : Nat) : Int) - j + 1) * u (j - 1) -
    ((s : Int) - (d : Int) - (r : Int)) * u j

/-- Lemma `hb:binomial-recurrence`, part (1a): `ℒ(b)_j = 0`. -/
theorem binomial_op_b (d s r : Nat) (hr : r ≤ s) (j : Int) :
    linOp d s r (bCoeff d (s - r)) j = 0 := by
  unfold linOp
  have h := bCoeff_recurrence d (s - r) j
  have e1 : (d : Int) + ((s - r : Nat) : Int) = ((d + s - r : Nat) : Int) := by omega
  have e2 : ((s - r : Nat) : Int) - (d : Int) = (s : Int) - (d : Int) - (r : Int) := by omega
  rw [e1, e2] at h
  omega

/-- Lemma `hb:binomial-recurrence`, part (1b): `ℒ(c)_j = r · e_j`. -/
theorem binomial_op_c (d s r : Nat) (hr : r ≤ s) (j : Int) :
    linOp d s r (bCoeff d s) j = (r : Int) * bCoeff (d + 1) s j := by
  unfold linOp
  rw [bCoeff_succ_left]
  have h := bCoeff_recurrence d s j
  have e1 : ((d + s - r : Nat) : Int) = (d : Int) + (s : Int) - (r : Int) := by omega
  rw [e1]; grind

/-- Lemma `hb:binomial-recurrence`, part (1c): `ℒ(c_{·+r})_j = -r · e_{j+r+1}`. -/
theorem binomial_op_c_shift (d s r : Nat) (hr : r ≤ s) (j : Int) :
    linOp d s r (fun k => bCoeff d s (k + (r : Int))) j =
      -(r : Int) * bCoeff (d + 1) s (j + (r : Int) + 1) := by
  unfold linOp
  dsimp only
  rw [bCoeff_succ_left]
  have h := bCoeff_recurrence d s (j + (r : Int))
  have e1 : j + 1 + (r : Int) = j + (r : Int) + 1 := by omega
  have e2 : j - 1 + (r : Int) = j + (r : Int) - 1 := by omega
  have e3 : j + (r : Int) + 1 - 1 = j + (r : Int) := by omega
  have e4 : ((d + s - r : Nat) : Int) = (d : Int) + (s : Int) - (r : Int) := by omega
  rw [e1, e2, e3, e4]; grind

/-- Lemma `hb:binomial-recurrence`, part (1d): `(b_j)` has no two consecutive zeros in `[0, N]`. -/
theorem bCoeff_no_consec_zeros (a b : Nat) :
    ∀ j : Nat, j + 1 ≤ a + b → ¬ (bCoeff a b j = 0 ∧ bCoeff a b (j + 1 : Nat) = 0) := by
  intro j
  induction j with
  | zero =>
    intro _ ⟨h0, _⟩
    rw [show ((0 : Nat) : Int) = 0 from rfl, bCoeff_zero] at h0
    omega
  | succ j ih =>
    intro hj ⟨h1, h2⟩
    apply ih (by omega)
    refine ⟨?_, h1⟩
    have hrec := bCoeff_recurrence a b ((j + 1 : Nat) : Int)
    have e1 : ((j + 1 : Nat) : Int) + 1 = ((j + 2 : Nat) : Int) := by omega
    have e2 : ((j + 1 : Nat) : Int) - 1 = (j : Int) := by omega
    rw [e1, e2, h1, h2] at hrec
    have hpos : ((a : Int) + (b : Int) - ((j + 1 : Nat) : Int) + 1) ≠ 0 := by omega
    have h0 : ((a : Int) + (b : Int) - ((j + 1 : Nat) : Int) + 1) * bCoeff a b j = 0 := by grind
    rcases Int.mul_eq_zero.mp h0 with h | h
    · exact absurd h hpos
    · exact h

/-- Lemma `hb:binomial-recurrence`, part (2a): symmetric recurrence for `f_j = [z^j](1-z)^(g-r)(1+z)^g`. -/
theorem binomial_sym_rec (g r : Nat) (hr : r ≤ g) (j : Int) :
    (r : Int) * bCoeff (g - r) g j =
      (j + 1) * bCoeff (g - r) g (j + 1) +
        (((2 * g - r : Nat) : Int) - j + 1) * bCoeff (g - r) g (j - 1) := by
  have h := bCoeff_recurrence (g - r) g j
  have e1 : ((g - r : Nat) : Int) + (g : Int) = ((2 * g - r : Nat) : Int) := by omega
  have e2 : (g : Int) - ((g - r : Nat) : Int) = (r : Int) := by omega
  rw [e1, e2] at h
  exact h.symm

/-- `f_{N-1} = (-1)^(g-r) * r` for `N = 2g - r`. -/
theorem binomial_sym_penult (g r : Nat) (hr1 : 1 ≤ r) (hrg : r ≤ g) :
    bCoeff (g - r) g ((2 * g - r - 1 : Nat) : Int) = (-1 : Int) ^ (g - r) * (r : Int) := by
  have h := binomial_sym_rec g r hrg ((2 * g - r : Nat) : Int)
  rw [bCoeff_gt (g - r) g (k := ((2 * g - r : Nat) : Int) + 1) (by omega),
    Int.mul_zero, Int.zero_add] at h
  have e1 : (((2 * g - r : Nat) : Int) - ((2 * g - r : Nat) : Int) + 1) = 1 := by omega
  have e2 : ((2 * g - r : Nat) : Int) - 1 = ((2 * g - r - 1 : Nat) : Int) := by omega
  have e3 : ((2 * g - r : Nat) : Int) = (((g - r) + g : Nat) : Int) := by omega
  rw [e1, e2, Int.one_mul, e3, bCoeff_top] at h
  grind

/-- Lemma `hb:binomial-recurrence`, part (2b): `(f_j, f_{j+2}) ≠ (0, 0)` for `0 ≤ j ≤ N - 1`. -/
theorem binomial_sym_no_skip_zeros (g r j : Nat) (hr1 : 1 ≤ r) (hrg : r ≤ g)
    (hj : j ≤ 2 * g - r - 1) :
    bCoeff (g - r) g j ≠ 0 ∨ bCoeff (g - r) g (j + 2 : Nat) ≠ 0 := by
  by_cases hlast : j = 2 * g - r - 1
  · left
    rw [hlast, binomial_sym_penult g r hr1 hrg]
    exact Int.mul_ne_zero (neg_one_pow_ne_zero _) (by omega)
  · refine Classical.byContradiction fun hboth => ?_
    have h0 : bCoeff (g - r) g j = 0 :=
      Classical.byContradiction fun hne => hboth (Or.inl hne)
    have h2 : bCoeff (g - r) g (j + 2 : Nat) = 0 :=
      Classical.byContradiction fun hne => hboth (Or.inr hne)
    have hrec := binomial_sym_rec g r hrg ((j + 1 : Nat) : Int)
    rw [show ((j + 1 : Nat) : Int) + 1 = ((j + 2 : Nat) : Int) by omega,
      show ((j + 1 : Nat) : Int) - 1 = (j : Int) by omega, h0, h2] at hrec
    have h1 : bCoeff (g - r) g (j + 1 : Nat) = 0 := by
      have : (r : Int) * bCoeff (g - r) g (j + 1 : Nat) = 0 := by omega
      rcases Int.mul_eq_zero.mp this with h | h
      · omega
      · exact h
    exact bCoeff_no_consec_zeros (g - r) g j (by omega) ⟨h0, h1⟩

/-- Iterated recurrence for `f_j = bCoeff (g - r) g j`. -/
private theorem binomial_sym_rec2 (g r : Nat) (hr : r ≤ g) (j : Int) :
    (r : Int) * (r : Int) * bCoeff (g - r) g j =
      (j + 1) * (j + 2) * bCoeff (g - r) g (j + 2) +
      ((j + 1) * (((2 * g - r : Nat) : Int) - j) + j * (((2 * g - r : Nat) : Int) - j + 1)) *
        bCoeff (g - r) g j +
      (((2 * g - r : Nat) : Int) - j + 1) * (((2 * g - r : Nat) : Int) - j + 2) *
        bCoeff (g - r) g (j - 2) := by
  have h0 := binomial_sym_rec g r hr j
  have hp := binomial_sym_rec g r hr (j + 1)
  have hm := binomial_sym_rec g r hr (j - 1)
  have e1 : j + 1 + 1 = j + 2 := by omega
  have e2 : j + 1 - 1 = j := by omega
  have e3 : j - 1 + 1 = j := by omega
  have e4 : j - 1 - 1 = j - 2 := by omega
  rw [e1, e2] at hp
  rw [e3, e4] at hm
  let N : Int := ((2 * g - r : Nat) : Int)
  change (r : Int) * (r : Int) * bCoeff (g - r) g j =
    (j + 1) * (j + 2) * bCoeff (g - r) g (j + 2) +
    ((j + 1) * (N - j) + j * (N - j + 1)) * bCoeff (g - r) g j +
    (N - j + 1) * (N - j + 2) * bCoeff (g - r) g (j - 2)
  calc (r : Int) * (r : Int) * bCoeff (g - r) g j
      = (r : Int) * ((r : Int) * bCoeff (g - r) g j) := by grind
    _ = (r : Int) * ((j + 1) * bCoeff (g - r) g (j + 1) + (N - j + 1) * bCoeff (g - r) g (j - 1)) := by
        rw [h0]
    _ = (j + 1) * ((r : Int) * bCoeff (g - r) g (j + 1)) +
        (N - j + 1) * ((r : Int) * bCoeff (g - r) g (j - 1)) := by grind
    _ = (j + 1) * ((j + 2) * bCoeff (g - r) g (j + 2) + (N - (j + 1) + 1) * bCoeff (g - r) g j) +
        (N - j + 1) * (j * bCoeff (g - r) g j + (N - (j - 1) + 1) * bCoeff (g - r) g (j - 2)) := by
        rw [hp, hm]
    _ = (j + 1) * (j + 2) * bCoeff (g - r) g (j + 2) +
        ((j + 1) * (N - j) + j * (N - j + 1)) * bCoeff (g - r) g j +
        (N - j + 1) * (N - j + 2) * bCoeff (g - r) g (j - 2) := by grind

/-- Ratio identities for `v_k = bCoeff g g (k + r)` when `k + r` is even. -/
private theorem bCoeff_diag_ratios (g r j : Nat) (_hr : r ≤ g)
    (hj2 : 2 ≤ j) (hjN : j + 2 ≤ 2 * g - r) (hev : (j + r) % 2 = 0) :
    ((j : Int) + (r : Int) + 2) * bCoeff g g ((j + 2 + r : Nat) : Int) =
      -(((2 * g - r : Nat) : Int) - (j : Int)) * bCoeff g g ((j + r : Nat) : Int) ∧
    (((2 * g - r : Nat) : Int) - (j : Int) + 2) * bCoeff g g ((j - 2 + r : Nat) : Int) =
      -((j : Int) + (r : Int)) * bCoeff g g ((j + r : Nat) : Int) := by
  let t := (j + r) / 2
  have h2t : j + r = 2 * t := by omega
  have h2tp : j + 2 + r = 2 * (t + 1) := by omega
  have h2tm : j - 2 + r = 2 * (t - 1) := by omega
  rw [h2t, h2tp, h2tm, bCoeff_diag_even g t, bCoeff_diag_even g (t + 1), bCoeff_diag_even g (t - 1)]
  constructor
  · have hrat := chooseNat_ratio g (t + 1) (by omega) (by omega)
    have hratI : (chooseNat g (t + 1) : Int) * ((t + 1 : Nat) : Int) =
        (chooseNat g t : Int) * ((g - t : Nat) : Int) := by
      have : g + 1 - (t + 1) = g - t := by omega
      rw [this] at hrat; exact_mod_cast hrat
    have e1 : (j : Int) + (r : Int) + 2 = 2 * ((t + 1 : Nat) : Int) := by omega
    have e2 : ((2 * g - r : Nat) : Int) - (j : Int) = 2 * ((g - t : Nat) : Int) := by omega
    rw [e1, e2, Int.pow_succ]; grind
  · have hrat := chooseNat_ratio g t (by omega) (by omega)
    have hratI : (chooseNat g t : Int) * (t : Int) =
        (chooseNat g (t - 1) : Int) * ((g + 1 - t : Nat) : Int) := by exact_mod_cast hrat
    have e1 : ((2 * g - r : Nat) : Int) - (j : Int) + 2 = 2 * ((g + 1 - t : Nat) : Int) := by omega
    have e2 : (j : Int) + (r : Int) = 2 * (t : Int) := by omega
    rw [e1, e2, neg_one_pow_pred (n := t) (by omega)]; grind

/-- Lemma `hb:binomial-recurrence`, part (3a): for `1 ≤ r ≤ g`, `N = 2g - r`,
`2 ≤ j ≤ N - 2`, and `j + r` even, `(f_k)` and `(c_{k+r})` are linearly independent
on `{j - 2, j, j + 2}`. -/
theorem binomial_indep_shift (g r j : Nat) (hr1 : 1 ≤ r) (hrg : r ≤ g)
    (hj2 : 2 ≤ j) (hjN : j + 2 ≤ 2 * g - r) (hev : (j + r) % 2 = 0)
    (α β : Int)
    (hm : α * bCoeff (g - r) g (j - 2 : Nat) + β * bCoeff g g (j - 2 + r : Nat) = 0)
    (h0 : α * bCoeff (g - r) g j + β * bCoeff g g (j + r : Nat) = 0)
    (hp : α * bCoeff (g - r) g (j + 2 : Nat) + β * bCoeff g g (j + 2 + r : Nat) = 0) :
    α = 0 ∧ β = 0 := by
  have hv0_ne : bCoeff g g ((j + r : Nat) : Int) ≠ 0 := by
    rw [show j + r = 2 * ((j + r) / 2) by omega, bCoeff_diag_even]
    have hpos : (chooseNat g ((j + r) / 2) : Int) ≠ 0 := by
      have := chooseNat_pos (show (j + r) / 2 ≤ g by omega); omega
    exact Int.mul_ne_zero (neg_one_pow_ne_zero _) hpos
  by_cases hα : α = 0
  · subst hα; simp only [Int.zero_mul, Int.zero_add] at h0
    rcases Int.mul_eq_zero.mp h0 with h | h
    · exact ⟨rfl, h⟩
    · exact absurd h hv0_ne
  · by_cases hβ : β = 0
    · subst hβ; simp only [Int.zero_mul, Int.add_zero] at hm h0
      have hfm : bCoeff (g - r) g ((j - 2 : Nat) : Int) = 0 :=
        (Int.mul_eq_zero.mp hm).resolve_left hα
      have hf0 : bCoeff (g - r) g (j : Int) = 0 :=
        (Int.mul_eq_zero.mp h0).resolve_left hα
      have hskip := binomial_sym_no_skip_zeros g r (j - 2) hr1 hrg (by omega)
      rw [show j - 2 + 2 = j by omega] at hskip
      rcases hskip with h | h
      · exact absurd hfm h
      · exact absurd hf0 h
    · have hrec2 := binomial_sym_rec2 g r hrg (j : Int)
      have e1 : (j : Int) + 2 = ((j + 2 : Nat) : Int) := by omega
      have e2 : (j : Int) - 2 = ((j - 2 : Nat) : Int) := by omega
      rw [e1, e2] at hrec2
      let NI : Int := ((2 * g - r : Nat) : Int)
      have hvrec : (r : Int) * (r : Int) * bCoeff g g ((j + r : Nat) : Int) =
          ((j : Int) + 1) * ((j : Int) + 2) * bCoeff g g ((j + 2 + r : Nat) : Int) +
          (((j : Int) + 1) * (NI - (j : Int)) + (j : Int) * (NI - (j : Int) + 1)) *
            bCoeff g g ((j + r : Nat) : Int) +
          (NI - (j : Int) + 1) * (NI - (j : Int) + 2) * bCoeff g g ((j - 2 + r : Nat) : Int) := by
        have h' : (-β) * ((r : Int) * (r : Int) * bCoeff g g ((j + r : Nat) : Int) -
            (((j : Int) + 1) * ((j : Int) + 2) * bCoeff g g ((j + 2 + r : Nat) : Int) +
             (((j : Int) + 1) * (NI - (j : Int)) + (j : Int) * (NI - (j : Int) + 1)) *
               bCoeff g g ((j + r : Nat) : Int) +
             (NI - (j : Int) + 1) * (NI - (j : Int) + 2) * bCoeff g g ((j - 2 + r : Nat) : Int))) = 0 := by
          have ha0 : α * bCoeff (g - r) g (j : Int) = -β * bCoeff g g ((j + r : Nat) : Int) := by grind
          have hap : α * bCoeff (g - r) g ((j + 2 : Nat) : Int) =
              -β * bCoeff g g ((j + 2 + r : Nat) : Int) := by grind
          have ham : α * bCoeff (g - r) g ((j - 2 : Nat) : Int) =
              -β * bCoeff g g ((j - 2 + r : Nat) : Int) := by grind
          have hmul := congrArg (fun x => α * x) hrec2
          have e1' : ((j + 2 : Nat) : Int) = (j : Int) + 2 := by omega
          rw [e1'] at hmul
          simp only [NI]
          grind
        rcases Int.mul_eq_zero.mp h' with h | h
        · exact absurd (show β = 0 by omega) hβ
        · omega
      obtain ⟨hrp, hrm⟩ := bCoeff_diag_ratios g r j hrg hj2 hjN hev
      have hclear : bCoeff g g ((j + r : Nat) : Int) *
          ((r : Int) * (r : Int) * ((j : Int) + (r : Int) + 2) -
          (r : Int) * (((j : Int) + 1) * (NI - (j : Int)) -
            (NI - (j : Int) + 1) * ((j : Int) + (r : Int) + 2))) = 0 := by
        have hmul := congrArg (fun x => ((j : Int) + (r : Int) + 2) * x) hvrec
        have hrp' : ((j : Int) + (r : Int) + 2) * bCoeff g g ((j + 2 + r : Nat) : Int) =
            -(NI - (j : Int)) * bCoeff g g ((j + r : Nat) : Int) := hrp
        have hrm' : (NI - (j : Int) + 2) * bCoeff g g ((j - 2 + r : Nat) : Int) =
            -((j : Int) + (r : Int)) * bCoeff g g ((j + r : Nat) : Int) := hrm
        generalize bCoeff g g ((j + r : Nat) : Int) = V0 at hmul hrp' hrm' ⊢
        generalize bCoeff g g ((j + 2 + r : Nat) : Int) = Vp at hmul hrp'
        generalize bCoeff g g ((j - 2 + r : Nat) : Int) = Vm at hmul hrm'
        have h1 : ((j : Int) + (r : Int) + 2) * (((j : Int) + 1) * ((j : Int) + 2) * Vp) =
            ((j : Int) + 1) * ((j : Int) + 2) * (-(NI - (j : Int)) * V0) := by
          rw [← hrp']; grind
        have h2 : ((j : Int) + (r : Int) + 2) * ((NI - (j : Int) + 1) * (NI - (j : Int) + 2) * Vm) =
            ((j : Int) + (r : Int) + 2) * (NI - (j : Int) + 1) * (-((j : Int) + (r : Int)) * V0) := by
          rw [← hrm']; grind
        have hstep : ((j : Int) + (r : Int) + 2) * ((r : Int) * (r : Int) * V0) =
            ((j : Int) + 1) * ((j : Int) + 2) * (-(NI - (j : Int)) * V0) +
            ((j : Int) + (r : Int) + 2) * (((j : Int) + 1) * (NI - (j : Int)) +
              (j : Int) * (NI - (j : Int) + 1)) * V0 +
            ((j : Int) + (r : Int) + 2) * (NI - (j : Int) + 1) * (-((j : Int) + (r : Int)) * V0) := by
          rw [hmul, Int.mul_add, Int.mul_add, h1, h2]; grind
        clear hm h0 hp hv0_ne hα hβ hrec2 hrp hrm hvrec hrp' hrm' h1 h2 hmul hr1 hrg hj2 hjN hev e1 e2
        generalize (j : Int) = J at hstep ⊢
        generalize (r : Int) = R at hstep ⊢
        generalize NI = M at hstep ⊢
        grind
      rcases Int.mul_eq_zero.mp hclear with h | h
      · exact absurd h hv0_ne
      · have hpos : 0 < (r : Int) * (r : Int) * ((j : Int) + (r : Int) + 2) :=
          Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
        have hneg : ((j : Int) + 1) * (NI - (j : Int)) <
            (NI - (j : Int) + 1) * ((j : Int) + (r : Int) + 2) := by
          have h1 : ((j : Int) + 1) * (NI - (j : Int)) <
              ((j : Int) + (r : Int) + 2) * (NI - (j : Int)) :=
            Int.mul_lt_mul_of_pos_right (by omega) (by simp only [NI]; omega)
          have h2 : ((j : Int) + (r : Int) + 2) * (NI - (j : Int)) <
              (NI - (j : Int) + 1) * ((j : Int) + (r : Int) + 2) := by
            have : ((j : Int) + (r : Int) + 2) * (NI - (j : Int)) +
                ((j : Int) + (r : Int) + 2) =
                (NI - (j : Int) + 1) * ((j : Int) + (r : Int) + 2) := by grind
            omega
          omega
        have hrhs_neg : (r : Int) * (((j : Int) + 1) * (NI - (j : Int)) -
            (NI - (j : Int) + 1) * ((j : Int) + (r : Int) + 2)) < 0 := by
          have hlt := Int.mul_lt_mul_of_pos_left
            (show ((j : Int) + 1) * (NI - (j : Int)) -
              (NI - (j : Int) + 1) * ((j : Int) + (r : Int) + 2) < 0 by omega)
            (show (0 : Int) < (r : Int) by omega)
          rw [Int.mul_zero] at hlt
          exact hlt
        omega

/-- Lemma `hb:binomial-recurrence`, part (3b): by reversal `k ↦ N - k`, when `j ∈ [2, N-2]`
is even, `(f_k)` and `(c_k)` are linearly independent on `{j - 2, j, j + 2}`. -/
theorem binomial_indep (g r j : Nat) (hr1 : 1 ≤ r) (hrg : r ≤ g)
    (hj2 : 2 ≤ j) (hjN : j + 2 ≤ 2 * g - r) (hev : j % 2 = 0)
    (α β : Int)
    (hm : α * bCoeff (g - r) g (j - 2 : Nat) + β * bCoeff g g (j - 2 : Nat) = 0)
    (h0 : α * bCoeff (g - r) g j + β * bCoeff g g j = 0)
    (hp : α * bCoeff (g - r) g (j + 2 : Nat) + β * bCoeff g g (j + 2 : Nat) = 0) :
    α = 0 ∧ β = 0 := by
  let N := 2 * g - r
  let j' := N - j
  have hrev_f : ∀ k : Nat, k ≤ N →
      bCoeff (g - r) g ((N - k : Nat) : Int) = (-1 : Int) ^ (g - r) * bCoeff (g - r) g k := by
    intro k hk
    have := bCoeff_rev (g - r) g (k : Int)
    rw [show ((g - r : Nat) : Int) + (g : Int) - (k : Int) = ((N - k : Nat) : Int) by omega] at this
    exact this
  have hrev_c : ∀ k : Nat, k ≤ N →
      bCoeff g g ((N - k + r : Nat) : Int) = (-1 : Int) ^ g * bCoeff g g k := by
    intro k hk
    have := bCoeff_rev g g (k : Int)
    rw [show (g : Int) + (g : Int) - (k : Int) = ((N - k + r : Nat) : Int) by omega] at this
    exact this
  have hsq1 := neg_one_pow_sq (g - r)
  have hsq2 := neg_one_pow_sq g
  have hsub := binomial_indep_shift g r j' hr1 hrg (by omega) (by omega) (by omega)
    (α * (-1 : Int) ^ (g - r)) (β * (-1 : Int) ^ g)
    (by
      rw [show j' - 2 = N - (j + 2) by omega, hrev_f (j + 2) (by omega), hrev_c (j + 2) (by omega)]
      grind)
    (by
      rw [show j' = N - j by omega, hrev_f j (by omega), hrev_c j (by omega)]
      grind)
    (by
      rw [show j' + 2 = N - (j - 2) by omega, hrev_f (j - 2) (by omega), hrev_c (j - 2) (by omega)]
      grind)
  exact ⟨(Int.mul_eq_zero.mp hsub.1).resolve_right (neg_one_pow_ne_zero _),
         (Int.mul_eq_zero.mp hsub.2).resolve_right (neg_one_pow_ne_zero _)⟩

end HalfBound.Binomial
