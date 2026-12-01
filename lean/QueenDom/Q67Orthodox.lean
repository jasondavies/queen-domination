/-
  Formal Lean 4 proof (pure Lean 4 core, zero external dependencies, zero sorry,
  zero native_decide) of the Q_67 EE orthodox exclusion step:

    No injective map b : Fin 34 → Fin 34 realizes either of the two surviving
    diagonal-multiset pairs (q67D0, q67S0) or (q67S0, q67D0) returned by the
    Q_67 diagonal-moment enumerators.

  Proof method (exact 576 < 578 sum-of-maxima contradiction):
    1. Exact reflection b'(a) = 33 - b(a) swaps d(a,b) = a - b and
       s(a,b) = a + b - 33, reducing the mirror pair (q67S0, q67D0) to (q67D0, q67S0).
    2. For every permutation b of Fin 34,
         ∑ a, max |d(a, b a)| |s(a, b a)| = ∑ a, |2a - 33| = 578.
    3. Partition Fin 34 into I₁ (6 odd-difference indices) and I₂ (28 even-difference
       indices). Because d + s = 2a - 33 is odd, I₁ carries the 6 even sums and I₂
       carries the 28 odd sums.
    4. On I₂: using max u v ≤ 14 + (u - 14) + (v - 14),
         ∑_{I₂} max |d| |s| ≤ 28·14 + 84 + 78 = 554.
    5. On I₁: X = {2a - 33 : a ∈ I₁} and Y = {2b(a) - 33 : a ∈ I₁} are 6-element
       Nodup lists of odd integers with ∑_{X} x² + ∑_{Y} y² = 2(70 + 40) = 220.
       With f(z) = z² - 8|z|, every 6-element Nodup odd list satisfies ∑ f ≥ -74,
       with equality only if ∑ z² ∈ {70, 118, 166}. Since no two elements of
       {70, 118, 166} sum to 220, 220 - 16·∑_{I₁} max |d| |s| > -148, so
       ∑_{I₁} max |d| |s| ≤ 22.
    6. Hence 578 ≤ 22 + 554 = 576, contradiction.
-/

namespace QueenDom.Q67Orthodox

def q67D0 : List Int :=
  [-26, -24, -22, -20, -18, -16, -14, -12, -10, -8, -6, -5, -4, -3, -2, -1,
    0, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26]

def q67S0 : List Int :=
  [-25, -23, -21, -19, -17, -17, -15, -13, -11, -9, -7, -5, -4, -3, -2, -1,
    0, 0, 1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 17, 17, 19, 21, 23, 25]

def q67D1 : List Int := [-5, -3, -1, 1, 3, 5]
def q67S1 : List Int := [-4, -2, 0, 0, 2, 4]
def q67D2 : List Int :=
  [-26, -24, -22, -20, -18, -16, -14, -12, -10, -8, -6, -4, -2, 0,
    0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26]
def q67S2 : List Int :=
  [-25, -23, -21, -19, -17, -17, -15, -13, -11, -9, -7, -5, -3, -1,
    1, 3, 5, 7, 9, 11, 13, 15, 17, 17, 19, 21, 23, 25]

def dVal (a b : Fin 34) : Int := (a.val : Int) - (b.val : Int)
def sVal (a b : Fin 34) : Int := (a.val : Int) + (b.val : Int) - 33
def offVal (a : Fin 34) : Int := 2 * (a.val : Int) - 33

def diffList (b : Fin 34 → Fin 34) : List Int :=
  (List.finRange 34).map (fun a => dVal a (b a))

def sumList (b : Fin 34 → Fin 34) : List Int :=
  (List.finRange 34).map (fun a => sVal a (b a))

def isOddInt (z : Int) : Bool := z % 2 != 0
def isEvenInt (z : Int) : Bool := z % 2 == 0
def isMidOdd (z : Int) : Bool := z == -5 || z == -3 || z == 3 || z == 5

def fQuad (z : Int) : Int := z * z - 8 * (z.natAbs : Int)

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

private theorem sumNat_append (l₁ l₂ : List Nat) :
    sumNat (l₁ ++ l₂) = sumNat l₁ + sumNat l₂ := by
  induction l₁ with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_assoc]

private theorem sumInt_append (l₁ l₂ : List Int) :
    sumInt (l₁ ++ l₂) = sumInt l₁ + sumInt l₂ := by
  induction l₁ with
  | nil => simp [sumInt]
  | cons x xs ih => simp [sumInt, ih, Int.add_assoc]

private theorem sumNat_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) :
    sumNat l₁ = sumNat l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumNat, ih]
  | swap x y l => simp [sumNat]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem sumInt_perm {l₁ l₂ : List Int} (h : l₁.Perm l₂) :
    sumInt l₁ = sumInt l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumInt, ih]
  | swap x y l => simp [sumInt]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem sumNat_map_add {α : Type} (l : List α) (g h : α → Nat) :
    sumNat (l.map (fun x => g x + h x)) = sumNat (l.map g) + sumNat (l.map h) := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih]; omega

private theorem sumNat_map_mul_const {α : Type} (l : List α) (c : Nat) (g : α → Nat) :
    sumNat (l.map (fun x => c * g x)) = c * sumNat (l.map g) := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.mul_add]

private theorem sumNat_map_const {α : Type} (l : List α) (c : Nat) :
    sumNat (l.map (fun _ => c)) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_mul]; omega

private theorem sumNat_map_le {α : Type} (l : List α) (g h : α → Nat)
    (hle : ∀ x ∈ l, g x ≤ h x) :
    sumNat (l.map g) ≤ sumNat (l.map h) := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [List.map_cons, sumNat]
    have hx := hle x (by simp)
    have hxs := ih (fun y hy => hle y (by simp [hy]))
    omega

private theorem sumInt_map_add {α : Type} (l : List α) (g h : α → Int) :
    sumInt (l.map (fun x => g x + h x)) = sumInt (l.map g) + sumInt (l.map h) := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih => simp [sumInt, ih]; omega

private theorem sumInt_map_sub {α : Type} (l : List α) (g h : α → Int) :
    sumInt (l.map (fun x => g x - h x)) = sumInt (l.map g) - sumInt (l.map h) := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih => simp [sumInt, ih]; omega

private theorem sumInt_map_mul_const {α : Type} (l : List α) (c : Int) (g : α → Int) :
    sumInt (l.map (fun x => c * g x)) = c * sumInt (l.map g) := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih => simp [sumInt, ih, Int.mul_add]

private theorem sumInt_map_ofNat {α : Type} (l : List α) (g : α → Nat) :
    sumInt (l.map (fun x => (g x : Int))) = (sumNat (l.map g) : Int) := by
  induction l with
  | nil => simp [sumInt, sumNat]
  | cons x xs ih => simp [sumInt, sumNat, ih]

private theorem perm_filter_partition {α : Type} (p : α → Bool) (l : List α) :
    l.Perm (l.filter p ++ l.filter (fun x => !p x)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons x ih).trans List.perm_middle.symm
    · simp only [List.filter_cons, hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact List.Perm.cons x ih

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
    have hx_not_xs : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_l₂ : x ∈ l₂ := hsub x (by simp)
    have hsub_er : ∀ y ∈ xs, y ∈ l₂.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hx_not_xs (h ▸ hy)
      exact (List.mem_erase_of_ne hne).2 (hsub y (by simp [hy]))
    have ih := nodup_length_le_of_subset hnd_xs hsub_er
    have her : (l₂.erase x).length = l₂.length - 1 := List.length_erase_of_mem hx_l₂
    have hpos : 0 < l₂.length := List.length_pos_of_mem hx_l₂
    simp only [List.length_cons]
    omega

private theorem perm_of_nodup_subset_eq_len {α : Type} [DecidableEq α]
    {l₁ l₂ : List α} (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) (hlen : l₁.length = l₂.length) :
    l₁.Perm l₂ := by
  exact (List.perm_ext_iff_of_nodup hnd₁ hnd₂).2 fun x => by
    constructor
    · exact hsub x
    · intro hx₂
      by_cases hx₁ : x ∈ l₁
      · exact hx₁
      · exfalso
        have hsub' : ∀ y ∈ l₁, y ∈ l₂.erase x := by
          intro y hy
          have hne : y ≠ x := fun h => hx₁ (h ▸ hy)
          exact (List.mem_erase_of_ne hne).2 (hsub y hy)
        have hle := nodup_length_le_of_subset hnd₁ hsub'
        have her := List.length_erase_of_mem hx₂
        have hpos := List.length_pos_of_mem hx₂
        omega

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : Function.Injective f)
    {l : List α} (h : l.Nodup) : (l.map f).Nodup :=
  h.map f (fun _ _ hne heq => hne (hf heq))

private theorem perm_finRange_of_inj {n : Nat} (b : Fin n → Fin n) (hb : Function.Injective b) :
    ((List.finRange n).map b).Perm (List.finRange n) :=
  perm_of_nodup_subset_eq_len
    (nodup_map_of_inj hb (List.nodup_finRange n))
    (List.nodup_finRange n)
    (fun _ _ => List.mem_finRange _)
    (by simp)

-- Key pointwise arithmetic identities
private theorem abs_pair_eq_two_max (a b : Fin 34) :
    (offVal a).natAbs + (offVal b).natAbs =
      2 * max (dVal a b).natAbs (sVal a b).natAbs := by
  unfold offVal dVal sVal
  omega

private theorem sq_pair_eq_two_sq (a b : Fin 34) :
    offVal a * offVal a + offVal b * offVal b =
      2 * (dVal a b * dVal a b + sVal a b * sVal a b) := by
  unfold offVal dVal sVal
  grind

private theorem odd_d_iff_even_s (a b : Fin 34) :
    isOddInt (dVal a b) = isEvenInt (sVal a b) := by
  unfold isOddInt isEvenInt dVal sVal
  cases h : ((a.val : Int) - (b.val : Int)) % 2 == 0 <;>
    cases h2 : ((a.val : Int) + (b.val : Int) - 33) % 2 == 0 <;>
    simp_all <;> omega

private theorem max_le_thresh14 (u v : Nat) :
    max u v ≤ 14 + (u - 14) + (v - 14) := by
  omega

private theorem fQuad_ge_neg7_of_odd_not_mid (z : Int) (hodd : z % 2 ≠ 0)
    (hnot : isMidOdd z = false) :
    fQuad z ≥ -7 := by
  unfold isMidOdd at hnot
  unfold fQuad
  have hne : z ≠ -5 ∧ z ≠ -3 ∧ z ≠ 3 ∧ z ≠ 5 := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    exact ⟨hnot.1.1.1, hnot.1.1.2, hnot.1.2, hnot.2⟩
  have hza : z.natAbs ≠ 3 ∧ z.natAbs ≠ 5 := by omega
  have hodd_nat : z.natAbs % 2 = 1 := by omega
  have hsq : z * z = (z.natAbs : Int) * (z.natAbs : Int) := by
    cases Int.natAbs_eq z with
    | inl h => conv => lhs; rw [h]
    | inr h =>
      conv => lhs; rw [h]
      simp [Int.neg_mul, Int.mul_neg]
  rw [hsq]
  have hn : z.natAbs = 1 ∨ z.natAbs = 7 ∨ z.natAbs ≥ 9 := by omega
  rcases hn with h1 | h7 | h9
  · rw [h1]; decide
  · rw [h7]; decide
  · have hge : (z.natAbs : Int) ≥ 9 := by omega
    have hmul : (z.natAbs : Int) * (z.natAbs : Int) ≥ 9 * (z.natAbs : Int) :=
      Int.mul_le_mul_of_nonneg_right hge (by omega)
    omega

private theorem fQuad_eq_neg7_cases (z : Int) (hodd : z % 2 ≠ 0)
    (hnot : isMidOdd z = false) (heq : fQuad z = -7) :
    z = -7 ∨ z = -1 ∨ z = 1 ∨ z = 7 := by
  unfold isMidOdd at hnot
  unfold fQuad at heq
  have hne : z ≠ -5 ∧ z ≠ -3 ∧ z ≠ 3 ∧ z ≠ 5 := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    exact ⟨hnot.1.1.1, hnot.1.1.2, hnot.1.2, hnot.2⟩
  have hsq : z * z = (z.natAbs : Int) * (z.natAbs : Int) := by
    cases Int.natAbs_eq z with
    | inl h => conv => lhs; rw [h]
    | inr h =>
      conv => lhs; rw [h]
      simp [Int.neg_mul, Int.mul_neg]
  rw [hsq] at heq
  have hn : z.natAbs = 1 ∨ z.natAbs = 7 ∨ z.natAbs ≥ 9 := by omega
  rcases hn with h1 | h7 | h9
  · omega
  · omega
  · have hge : (z.natAbs : Int) ≥ 9 := by omega
    have hmul : (z.natAbs : Int) * (z.natAbs : Int) ≥ 9 * (z.natAbs : Int) :=
      Int.mul_le_mul_of_nonneg_right hge (by omega)
    omega

private theorem fQuad_eq_neg15_of_mid (z : Int) (hmid : isMidOdd z = true) :
    fQuad z = -15 := by
  unfold isMidOdd at hmid
  simp only [Bool.or_eq_true, beq_iff_eq] at hmid
  rcases hmid with ((rfl | rfl) | rfl) | rfl <;> decide

private theorem sum_fQuad_nonmid_ge (L : List Int)
    (hodd : ∀ z ∈ L, z % 2 ≠ 0) (hnot : ∀ z ∈ L, isMidOdd z = false) :
    sumInt (L.map fQuad) ≥ -7 * (L.length : Int) := by
  induction L with
  | nil => simp [sumInt]
  | cons z zs ih =>
    simp only [List.map_cons, sumInt, List.length_cons]
    have hz := fQuad_ge_neg7_of_odd_not_mid z (hodd z (by simp)) (hnot z (by simp))
    have hzs := ih (fun w hw => hodd w (by simp [hw])) (fun w hw => hnot w (by simp [hw]))
    omega

private theorem sum_fQuad_mid_eq (L : List Int) (hmid : ∀ z ∈ L, isMidOdd z = true) :
    sumInt (L.map fQuad) = -15 * (L.length : Int) := by
  induction L with
  | nil => simp [sumInt]
  | cons z zs ih =>
    simp only [List.map_cons, sumInt, List.length_cons]
    have hz := fQuad_eq_neg15_of_mid z (hmid z (by simp))
    have hzs := ih (fun w hw => hmid w (by simp [hw]))
    omega

private theorem nonmid_two_sq_cases (L : List Int) (hnd : L.Nodup) (hlen : L.length = 2)
    (hodd : ∀ z ∈ L, z % 2 ≠ 0) (hnot : ∀ z ∈ L, isMidOdd z = false)
    (heq : sumInt (L.map fQuad) = -14) :
    sumInt (L.map (fun z => z * z)) = 2 ∨
    sumInt (L.map (fun z => z * z)) = 50 ∨
    sumInt (L.map (fun z => z * z)) = 98 := by
  match L, hlen with
  | [u, v], _ =>
    have hu_ge := fQuad_ge_neg7_of_odd_not_mid u (hodd u (by simp)) (hnot u (by simp))
    have hv_ge := fQuad_ge_neg7_of_odd_not_mid v (hodd v (by simp)) (hnot v (by simp))
    simp only [List.map_cons, List.map_nil, sumInt] at heq ⊢
    have hu_eq : fQuad u = -7 := by omega
    have hv_eq : fQuad v = -7 := by omega
    have hu_c := fQuad_eq_neg7_cases u (hodd u (by simp)) (hnot u (by simp)) hu_eq
    have hv_c := fQuad_eq_neg7_cases v (hodd v (by simp)) (hnot v (by simp)) hv_eq
    rcases hu_c with rfl | rfl | rfl | rfl <;>
      rcases hv_c with rfl | rfl | rfl | rfl <;> decide

-- Core lemma on any 6-element Nodup list of odd integers:
-- ∑ fQuad ≥ -74, and equality implies ∑ z² ∈ {70, 118, 166}.
private theorem odd6_fQuad_bound (L : List Int) (hnd : L.Nodup) (hlen : L.length = 6)
    (hodd : ∀ z ∈ L, z % 2 ≠ 0) :
    sumInt (L.map fQuad) ≥ -74 ∧
    (sumInt (L.map fQuad) = -74 →
      sumInt (L.map (fun z => z * z)) = 70 ∨
      sumInt (L.map (fun z => z * z)) = 118 ∨
      sumInt (L.map (fun z => z * z)) = 166) := by
  let Lm := L.filter isMidOdd
  let Lr := L.filter (fun z => !isMidOdd z)
  have hperm : L.Perm (Lm ++ Lr) := perm_filter_partition isMidOdd L
  have hlen_sum : Lm.length + Lr.length = 6 := by
    have := hperm.length_eq
    rw [List.length_append] at this
    omega
  have hnd_m : Lm.Nodup := hnd.filter isMidOdd
  have hnd_r : Lr.Nodup := hnd.filter (fun z => !isMidOdd z)
  have hsub_m : ∀ z ∈ Lm, z ∈ ([-5, -3, 3, 5] : List Int) := by
    intro z hz
    have hmem := (List.mem_filter.mp hz).2
    unfold isMidOdd at hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at hmem
    rcases hmem with ((rfl | rfl) | rfl) | rfl <;> simp
  have hlen_m_le : Lm.length ≤ 4 :=
    nodup_length_le_of_subset hnd_m hsub_m
  have hsum_f : sumInt (L.map fQuad) = sumInt (Lm.map fQuad) + sumInt (Lr.map fQuad) := by
    rw [sumInt_perm (hperm.map fQuad), List.map_append, sumInt_append]
  have hsum_m : sumInt (Lm.map fQuad) = -15 * (Lm.length : Int) :=
    sum_fQuad_mid_eq Lm (fun z hz => (List.mem_filter.mp hz).2)
  have hsum_r : sumInt (Lr.map fQuad) ≥ -7 * (Lr.length : Int) :=
    sum_fQuad_nonmid_ge Lr
      (fun z hz => hodd z (List.mem_filter.mp hz).1)
      (fun z hz => by
        have := (List.mem_filter.mp hz).2
        simp at this
        exact this)
  constructor
  · omega
  · intro heq
    have hlen_m_eq : Lm.length = 4 := by omega
    have hlen_r_eq : Lr.length = 2 := by omega
    have hsum_r_eq : sumInt (Lr.map fQuad) = -14 := by omega
    have hperm_m : Lm.Perm ([-5, -3, 3, 5] : List Int) :=
      perm_of_nodup_subset_eq_len hnd_m (by decide) hsub_m (by simpa using hlen_m_eq)
    have hsq_m : sumInt (Lm.map (fun z => z * z)) = 68 := by
      rw [sumInt_perm (hperm_m.map (fun z => z * z))]
      decide
    have hsq_r := nonmid_two_sq_cases Lr hnd_r hlen_r_eq
      (fun z hz => hodd z (List.mem_filter.mp hz).1)
      (fun z hz => by
        have := (List.mem_filter.mp hz).2
        simp at this
        exact this)
      hsum_r_eq
    have hsq_tot : sumInt (L.map (fun z => z * z)) =
        sumInt (Lm.map (fun z => z * z)) + sumInt (Lr.map (fun z => z * z)) := by
      rw [sumInt_perm (hperm.map (fun z => z * z)), List.map_append, sumInt_append]
    omega

-- Concrete finite evaluations on the fixed constant lists (pure kernel rfl / decide)
private theorem eval_total_off :
    sumNat ((List.finRange 34).map (fun a => (offVal a).natAbs)) = 578 := by decide

private theorem eval_d0_filter_odd : q67D0.filter isOddInt = q67D1 := by decide
private theorem eval_d0_filter_even : q67D0.filter (fun z => !isOddInt z) = q67D2 := by decide
private theorem eval_s0_filter_even : q67S0.filter isEvenInt = q67S1 := by decide
private theorem eval_s0_filter_odd : q67S0.filter (fun z => !isEvenInt z) = q67S2 := by decide

private theorem eval_d2_excess :
    sumNat (q67D2.map (fun d => d.natAbs - 14)) = 84 := by decide

private theorem eval_s2_excess :
    sumNat (q67S2.map (fun s => s.natAbs - 14)) = 78 := by decide

private theorem eval_d1_sq : sumInt (q67D1.map (fun d => d * d)) = 70 := by decide
private theorem eval_s1_sq : sumInt (q67S1.map (fun s => s * s)) = 40 := by decide

-- Main refutation for the canonical candidate (q67D0, q67S0)
theorem no_q67_ee_primary (b : Fin 34 → Fin 34) (hb : Function.Injective b)
    (hD : (diffList b).Perm q67D0) (hS : (sumList b).Perm q67S0) : False := by
  -- Step 1: Total sum of max(|d|, |s|) over Fin 34 equals 578
  have hperm_b : ((List.finRange 34).map b).Perm (List.finRange 34) :=
    perm_finRange_of_inj b hb
  have hsum_b_off :
      sumNat ((List.finRange 34).map (fun a => (offVal (b a)).natAbs)) = 578 := by
    have hmap : (List.finRange 34).map (fun a => (offVal (b a)).natAbs) =
        ((List.finRange 34).map b).map (fun a => (offVal a).natAbs) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, sumNat_perm (hperm_b.map (fun a => (offVal a).natAbs)), eval_total_off]
  have htot_2 :
      2 * sumNat ((List.finRange 34).map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) =
        578 + 578 := by
    rw [← sumNat_map_mul_const]
    have heq : (List.finRange 34).map (fun a => 2 * max (dVal a (b a)).natAbs (sVal a (b a)).natAbs) =
        (List.finRange 34).map (fun a => (offVal a).natAbs + (offVal (b a)).natAbs) := by
      apply List.map_congr_left
      intro a _
      exact (abs_pair_eq_two_max a (b a)).symm
    rw [heq, sumNat_map_add, eval_total_off, hsum_b_off]
  have htot :
      sumNat ((List.finRange 34).map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) = 578 := by
    omega

  -- Step 2: Partition Fin 34 into I₁ (odd d, even s) and I₂ (even d, odd s)
  let pOdd : Fin 34 → Bool := fun a => isOddInt (dVal a (b a))
  let I₁ := (List.finRange 34).filter pOdd
  let I₂ := (List.finRange 34).filter (fun a => !pOdd a)
  have hpart : (List.finRange 34).Perm (I₁ ++ I₂) := perm_filter_partition pOdd (List.finRange 34)

  have hI₁_d : (I₁.map (fun a => dVal a (b a))).Perm q67D1 := by
    have h1 : I₁.map (fun a => dVal a (b a)) = (diffList b).filter isOddInt := by
      simp [I₁, diffList, pOdd, List.filter_map, Function.comp_def]
    rw [h1, ← eval_d0_filter_odd]
    exact hD.filter isOddInt

  have hI₂_d : (I₂.map (fun a => dVal a (b a))).Perm q67D2 := by
    have h1 : I₂.map (fun a => dVal a (b a)) = (diffList b).filter (fun z => !isOddInt z) := by
      simp [I₂, diffList, pOdd, List.filter_map, Function.comp_def]
    rw [h1, ← eval_d0_filter_even]
    exact hD.filter (fun z => !isOddInt z)

  have hpOdd_eq_s : pOdd = (fun a => isEvenInt (sVal a (b a))) := by
    funext a
    exact odd_d_iff_even_s a (b a)

  have hI₁_s : (I₁.map (fun a => sVal a (b a))).Perm q67S1 := by
    have h1 : I₁.map (fun a => sVal a (b a)) = (sumList b).filter isEvenInt := by
      simp [I₁, sumList, hpOdd_eq_s, List.filter_map, Function.comp_def]
    rw [h1, ← eval_s0_filter_even]
    exact hS.filter isEvenInt

  have hI₂_s : (I₂.map (fun a => sVal a (b a))).Perm q67S2 := by
    have h1 : I₂.map (fun a => sVal a (b a)) = (sumList b).filter (fun z => !isEvenInt z) := by
      simp [I₂, sumList, hpOdd_eq_s, List.filter_map, Function.comp_def]
    rw [h1, ← eval_s0_filter_odd]
    exact hS.filter (fun z => !isEvenInt z)

  have hI₁_len : I₁.length = 6 := by
    have := hI₁_d.length_eq
    simpa [q67D1] using this

  have hI₂_len : I₂.length = 28 := by
    have := hI₂_d.length_eq
    simpa [q67D2] using this

  -- Step 3: Upper bound ∑_{I₂} max(|d|, |s|) ≤ 554
  have hI₂_bound :
      sumNat (I₂.map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) ≤ 554 := by
    have hle := sumNat_map_le I₂
      (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)
      (fun a => 14 + ((dVal a (b a)).natAbs - 14) + ((sVal a (b a)).natAbs - 14))
      (fun a _ => max_le_thresh14 (dVal a (b a)).natAbs (sVal a (b a)).natAbs)
    rw [sumNat_map_add, sumNat_map_add, sumNat_map_const, hI₂_len] at hle
    have hd2 : sumNat (I₂.map (fun a => (dVal a (b a)).natAbs - 14)) = 84 := by
      have hm : I₂.map (fun a => (dVal a (b a)).natAbs - 14) =
          (I₂.map (fun a => dVal a (b a))).map (fun d => d.natAbs - 14) := by
        simp [List.map_map, Function.comp_def]
      rw [hm, sumNat_perm (hI₂_d.map (fun d => d.natAbs - 14)), eval_d2_excess]
    have hs2 : sumNat (I₂.map (fun a => (sVal a (b a)).natAbs - 14)) = 78 := by
      have hm : I₂.map (fun a => (sVal a (b a)).natAbs - 14) =
          (I₂.map (fun a => sVal a (b a))).map (fun s => s.natAbs - 14) := by
        simp [List.map_map, Function.comp_def]
      rw [hm, sumNat_perm (hI₂_s.map (fun s => s.natAbs - 14)), eval_s2_excess]
    omega

  -- Step 4: Upper bound ∑_{I₁} max(|d|, |s|) ≤ 22 via fQuad on X and Y
  let X := I₁.map offVal
  let Y := I₁.map (fun a => offVal (b a))
  have hoff_inj : Function.Injective offVal := by
    intro u v huv
    unfold offVal at huv
    exact Fin.ext (by omega)
  have hnd_I₁ : I₁.Nodup := (List.nodup_finRange 34).filter pOdd
  have hnd_X : X.Nodup := nodup_map_of_inj hoff_inj hnd_I₁
  have hnd_Y : Y.Nodup := nodup_map_of_inj (hoff_inj.comp hb) hnd_I₁
  have hlen_X : X.length = 6 := by simp [X, hI₁_len]
  have hlen_Y : Y.length = 6 := by simp [Y, hI₁_len]
  have hodd_X : ∀ z ∈ X, z % 2 ≠ 0 := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨a, _, rfl⟩
    unfold offVal; omega
  have hodd_Y : ∀ z ∈ Y, z % 2 ≠ 0 := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨a, _, rfl⟩
    unfold offVal; omega

  have hXY_sq : sumInt (X.map (fun z => z * z)) + sumInt (Y.map (fun z => z * z)) = 220 := by
    have hmX : X.map (fun z => z * z) = I₁.map (fun a => offVal a * offVal a) := by
      simp [X, List.map_map, Function.comp_def]
    have hmY : Y.map (fun z => z * z) = I₁.map (fun a => offVal (b a) * offVal (b a)) := by
      simp [Y, List.map_map, Function.comp_def]
    rw [hmX, hmY, ← sumInt_map_add]
    have hcongr : I₁.map (fun a => offVal a * offVal a + offVal (b a) * offVal (b a)) =
        I₁.map (fun a => 2 * (dVal a (b a) * dVal a (b a) + sVal a (b a) * sVal a (b a))) := by
      apply List.map_congr_left
      intro a _
      exact sq_pair_eq_two_sq a (b a)
    rw [hcongr, sumInt_map_mul_const, sumInt_map_add]
    have hd1 : sumInt (I₁.map (fun a => dVal a (b a) * dVal a (b a))) = 70 := by
      have hm : I₁.map (fun a => dVal a (b a) * dVal a (b a)) =
          (I₁.map (fun a => dVal a (b a))).map (fun d => d * d) := by
        simp [List.map_map, Function.comp_def]
      rw [hm, sumInt_perm (hI₁_d.map (fun d => d * d)), eval_d1_sq]
    have hs1 : sumInt (I₁.map (fun a => sVal a (b a) * sVal a (b a))) = 40 := by
      have hm : I₁.map (fun a => sVal a (b a) * sVal a (b a)) =
          (I₁.map (fun a => sVal a (b a))).map (fun s => s * s) := by
        simp [List.map_map, Function.comp_def]
      rw [hm, sumInt_perm (hI₁_s.map (fun s => s * s)), eval_s1_sq]
    omega

  have hXY_abs :
      sumInt (X.map (fun z => (z.natAbs : Int))) + sumInt (Y.map (fun z => (z.natAbs : Int))) =
        2 * (sumNat (I₁.map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) : Int) := by
    have hmX : X.map (fun z => (z.natAbs : Int)) = I₁.map (fun a => ((offVal a).natAbs : Int)) := by
      simp [X, List.map_map, Function.comp_def]
    have hmY : Y.map (fun z => (z.natAbs : Int)) = I₁.map (fun a => ((offVal (b a)).natAbs : Int)) := by
      simp [Y, List.map_map, Function.comp_def]
    rw [hmX, hmY, sumInt_map_ofNat, sumInt_map_ofNat]
    have hnat :
        sumNat (I₁.map (fun a => (offVal a).natAbs)) +
          sumNat (I₁.map (fun a => (offVal (b a)).natAbs)) =
        2 * sumNat (I₁.map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) := by
      rw [← sumNat_map_add, ← sumNat_map_mul_const]
      apply congrArg sumNat
      apply List.map_congr_left
      intro a _
      exact abs_pair_eq_two_max a (b a)
    have hcast :
        (sumNat (I₁.map (fun a => (offVal a).natAbs)) : Int) +
          (sumNat (I₁.map (fun a => (offVal (b a)).natAbs)) : Int) =
        2 * (sumNat (I₁.map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) : Int) := by
      omega
    exact hcast

  have hXY_f :
      sumInt (X.map fQuad) + sumInt (Y.map fQuad) =
        220 - 16 * (sumNat (I₁.map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) : Int) := by
    have hfX : sumInt (X.map fQuad) =
        sumInt (X.map (fun z => z * z)) - 8 * sumInt (X.map (fun z => (z.natAbs : Int))) := by
      unfold fQuad
      rw [sumInt_map_sub, sumInt_map_mul_const]
    have hfY : sumInt (Y.map fQuad) =
        sumInt (Y.map (fun z => z * z)) - 8 * sumInt (Y.map (fun z => (z.natAbs : Int))) := by
      unfold fQuad
      rw [sumInt_map_sub, sumInt_map_mul_const]
    rw [hfX, hfY]
    generalize sumInt (X.map (fun z => z * z)) = sx at hXY_sq ⊢
    generalize sumInt (Y.map (fun z => z * z)) = sy at hXY_sq ⊢
    generalize sumInt (X.map (fun z => (z.natAbs : Int))) = ax at hXY_abs ⊢
    generalize sumInt (Y.map (fun z => (z.natAbs : Int))) = ay at hXY_abs ⊢
    generalize (sumNat (I₁.map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) : Int) = m at hXY_abs ⊢
    omega

  have ⟨hX_ge, hX_eq⟩ := odd6_fQuad_bound X hnd_X hlen_X hodd_X
  have ⟨hY_ge, hY_eq⟩ := odd6_fQuad_bound Y hnd_Y hlen_Y hodd_Y

  have hI₁_bound :
      sumNat (I₁.map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) ≤ 22 := by
    if hle : sumNat (I₁.map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) ≤ 22 then
      exact hle
    else
      exfalso
      have hXf_eq : sumInt (X.map fQuad) = -74 := by
        generalize sumInt (X.map fQuad) = fx at hX_ge hXY_f ⊢
        generalize sumInt (Y.map fQuad) = fy at hY_ge hXY_f
        generalize sumNat (I₁.map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) = m at hle hXY_f
        omega
      have hYf_eq : sumInt (Y.map fQuad) = -74 := by
        generalize sumInt (X.map fQuad) = fx at hX_ge hXY_f hXf_eq
        generalize sumInt (Y.map fQuad) = fy at hY_ge hXY_f ⊢
        generalize sumNat (I₁.map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) = m at hle hXY_f
        omega
      have hXsq := hX_eq hXf_eq
      have hYsq := hY_eq hYf_eq
      generalize sumInt (X.map (fun z => z * z)) = sx at hXsq hXY_sq
      generalize sumInt (Y.map (fun z => z * z)) = sy at hYsq hXY_sq
      omega

  -- Step 5: Combine 578 = ∑_{I₁} + ∑_{I₂} ≤ 22 + 554 = 576
  have hsplit :
      sumNat ((List.finRange 34).map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) =
        sumNat (I₁.map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) +
        sumNat (I₂.map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)) := by
    rw [sumNat_perm (hpart.map (fun a => max (dVal a (b a)).natAbs (sVal a (b a)).natAbs)),
      List.map_append, sumNat_append]
  omega

-- Mirror reflection b'(a) = 33 - b(a) swaps diffList and sumList identically
theorem no_q67_ee_candidate (b : Fin 34 → Fin 34) (hb : Function.Injective b) :
    ¬ ((diffList b).Perm q67D0 ∧ (sumList b).Perm q67S0) ∧
    ¬ ((diffList b).Perm q67S0 ∧ (sumList b).Perm q67D0) := by
  constructor
  · intro ⟨hD, hS⟩
    exact no_q67_ee_primary b hb hD hS
  · intro ⟨hD, hS⟩
    let b' : Fin 34 → Fin 34 := fun a => ⟨33 - (b a).val, by omega⟩
    have hb' : Function.Injective b' := by
      intro u v huv
      have hval : 33 - (b u).val = 33 - (b v).val := congrArg Fin.val huv
      have hu := (b u).isLt
      have hv := (b v).isLt
      exact hb (Fin.ext (by omega))
    have hD' : diffList b' = sumList b := by
      unfold diffList sumList
      apply List.map_congr_left
      intro a _
      have ha := (b a).isLt
      simp only [b', dVal, sVal]
      omega
    have hS' : sumList b' = diffList b := by
      unfold diffList sumList
      apply List.map_congr_left
      intro a _
      have ha := (b a).isLt
      simp only [b', dVal, sVal]
      omega
    rw [← hS'] at hD
    rw [← hD'] at hS
    exact no_q67_ee_primary b' hb' hS hD

#print axioms no_q67_ee_candidate

end QueenDom.Q67Orthodox
