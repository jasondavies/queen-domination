/-
  The grid lemma of "Dominating n × n chessboards with n/2 queens"
  (Lemma `hb:grid-bound`, paper/queen-domination-half-bound.tex).

  Pure Lean 4 core: no Mathlib, no `sorry`, no `native_decide`.

  * `grid_ceil_bound`:  if the diagonals of `g` points cover `A × B`, then
                        `⌈|A|/2⌉ + ⌈|B|/2⌉ ≤ g + 1`.
  * `grid_mean`:        at equality with `|A| = 2a`, the mean of `A` equals the
                        mean first coordinate of the `g` points:
                        `g · ΣA = 2a · Σ u_s`.

  Builds on `QueenDom.GridNullstellensatz` (integer Lagrange weights and the
  top-degree evaluation of the diagonal polynomial); this file adds the next
  power of the weights and the second-highest degree of the polynomial.
-/
import QueenDom.GridNullstellensatz

namespace HalfBound.GridMean

open QueenDom.BoardCore QueenDom.GridNullstellensatz

/-! ### Small algebra -/

theorem sumInt_zero_of_all {l : List Int} (h : ∀ z ∈ l, z = 0) : sumInt l = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [sumInt]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    rfl

/-- A sum over a duplicate-free index list with a single nonzero term. -/
theorem sumInt_single (l : List Nat) (f : Nat → Int) (r : Nat) (hnd : l.Nodup) (hr : r ∈ l)
    (hother : ∀ j ∈ l, j ≠ r → f j = 0) : sumInt (l.map f) = f r := by
  induction l with
  | nil => cases hr
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons] at hr
    simp only [List.map_cons, sumInt]
    rcases hr with hxr | hr
    · subst hxr
      have : sumInt (xs.map f) = 0 := by
        apply sumInt_zero_of_all
        intro z hz
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
        exact hother j (List.mem_cons_of_mem _ hj) (fun h => hnd.1 (h ▸ hj))
      omega
    · have hx : x ≠ r := fun h => hnd.1 (h ▸ hr)
      rw [hother x (List.mem_cons_self ..) hx, Int.zero_add]
      exact ih hnd.2 hr (fun j hj => hother j (List.mem_cons_of_mem x hj))

theorem sumInt_all_zero (l : List Nat) (f : Nat → Int) (h : ∀ j ∈ l, f j = 0) :
    sumInt (l.map f) = 0 := by
  apply sumInt_zero_of_all
  intro z hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
  exact h j hj

theorem prodInt_zero_of_mem {L : List Int} (h0 : (0 : Int) ∈ L) : prodInt L = 0 := by
  induction L with
  | nil => cases h0
  | cons x xs ih =>
    rw [List.mem_cons] at h0
    rcases h0 with rfl | h
    · simp [prodInt]
    · simp [prodInt, ih h]

theorem chooseNat_one (n : Nat) : chooseNat n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show chooseNat n 0 + chooseNat n 1 = n + 1
    rw [ih]; cases n <;> simp [chooseNat] <;> omega

/-- `(k+1) · C(n+1, k+1) = (n+1) · C(n, k)`. -/
theorem chooseNat_succ_mul (n k : Nat) :
    chooseNat (n + 1) (k + 1) * (k + 1) = chooseNat n k * (n + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [chooseNat]
  | succ n ih =>
    cases k with
    | zero => (simp [chooseNat_one, chooseNat]) <;> omega
    | succ k =>
      have e1 : chooseNat (n + 2) (k + 2) = chooseNat (n + 1) (k + 1) + chooseNat (n + 1) (k + 2) := rfl
      have e2 : chooseNat (n + 1) (k + 1) = chooseNat n k + chooseNat n (k + 1) := rfl
      have i1 := ih k
      have i2 := ih (k + 1)
      rw [e1]
      rw [e2] at i1 ⊢
      rw [Nat.add_mul, Nat.add_mul] at *
      grind

theorem neg_one_pow_ne_zero (t : Nat) : (-1 : Int) ^ t ≠ 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih (by omega)

/-! ### One power beyond the Lagrange weights -/

/-- If the weights kill `a^k` for `k < M`, then on `a^j · ∏_{z∈L}(a - z)` with
`j + |L| ≤ M + 1` only the two top powers survive. -/
theorem wSum_mul_prod (pairs : List (Int × Int)) (M : Nat)
    (hkill : ∀ k < M, wSum pairs (fun a => a ^ k) = 0) :
    ∀ (L : List Int) (j : Nat), j + L.length ≤ M + 1 →
      wSum pairs (fun a => a ^ j * prodInt (L.map (fun z => a - z))) =
        wSum pairs (fun a => a ^ (j + L.length)) -
          sumInt L * wSum pairs (fun a => a ^ (j + L.length - 1)) := by
  intro L
  induction L with
  | nil => intro j _; simp [prodInt, sumInt]
  | cons z L ih =>
    intro j hj
    simp only [List.length_cons] at hj
    have h1 := ih (j + 1) (by omega)
    have h2 := ih j (by omega)
    have hf : (fun a : Int => a ^ j * prodInt ((z :: L).map (fun z => a - z))) =
        (fun a => a ^ (j + 1) * prodInt (L.map (fun z => a - z)) +
          (-z) * (a ^ j * prodInt (L.map (fun z => a - z)))) := by
      funext a
      simp only [List.map_cons, prodInt, Int.pow_succ]
      grind
    rw [hf, wSum_add, wSum_const_mul, h1, h2]
    have hz : sumInt L * wSum pairs (fun a => a ^ (j + L.length - 1)) = 0 := by
      cases L with
      | nil => simp [sumInt]
      | cons y ys =>
        simp only [List.length_cons] at hj ⊢
        rw [hkill _ (by omega), Int.mul_zero]
    simp only [List.length_cons, sumInt]
    have e3 : j + L.length = j + (L.length + 1) - 1 := by omega
    rw [← e3, hz]
    grind

/-- Lagrange weights on `L` with one more evaluated power:
`a^|L| ↦ (ΣL) · vandermonde L`. -/
theorem exists_lagrange_weights' (L : List Int) (hne : L ≠ []) (hnd : L.Nodup) :
    ∃ pairs : List (Int × Int),
      (∀ p ∈ pairs, p.1 ∈ L) ∧
      (∀ k < L.length - 1, wSum pairs (fun a => a ^ k) = 0) ∧
      wSum pairs (fun a => a ^ (L.length - 1)) = vandermonde L ∧
      wSum pairs (fun a => a ^ L.length) = sumInt L * vandermonde L := by
  obtain ⟨pairs, hmem, hlt, htop⟩ := exists_lagrange_weights L hne hnd
  refine ⟨pairs, hmem, hlt, htop, ?_⟩
  have hlen : 0 < L.length := by cases L with | nil => exact absurd rfl hne | cons _ _ => simp
  have h := wSum_mul_prod pairs (L.length - 1) hlt L 0 (by omega)
  have hzero : wSum pairs (fun a => a ^ 0 * prodInt (L.map (fun z => a - z))) = 0 := by
    apply wSum_zero
    intro p hp
    have : prodInt (L.map (fun z => p.1 - z)) = 0 :=
      prodInt_zero_of_mem (List.mem_map.mpr ⟨p.1, hmem p hp, by omega⟩)
    rw [this, Int.mul_zero]
  rw [hzero, Nat.zero_add, htop] at h
  omega

/-! ### Second-highest degree of the diagonal polynomial -/

/-- `T n i j = wSum2 ((a² - b²)^n a^i b^j)`. -/
def T (pA pB : List (Int × Int)) (n i j : Nat) : Int :=
  wSum2 pA pB (fun a b => (a ^ 2 - b ^ 2) ^ n * (a ^ i * b ^ j))

theorem T_step (pA pB : List (Int × Int)) (n i j : Nat) :
    T pA pB n (i + 2) j + (-1) * T pA pB n i (j + 2) = T pA pB (n + 1) i j := by
  unfold T
  rw [← wSum2_const_mul, ← wSum2_add]
  congr 1
  funext a b
  simp only [Int.pow_succ]
  grind

def sumU (Q : List Coord) : Int := sumInt (Q.map (fun q => (q.1 : Int)))
def sumV (Q : List Coord) : Int := sumInt (Q.map (fun q => (q.2 : Int)))

theorem wSum2_diagPoly_second (pA pB : List (Int × Int)) (da db : Nat)
    (hA : ∀ k < da, wSum pA (fun a => a ^ k) = 0)
    (hB : ∀ k < db, wSum pB (fun b => b ^ k) = 0) :
    ∀ (Q : List Coord) (i j : Nat), i + j + 2 * Q.length = da + db + 1 →
      wSum2 pA pB (fun a b => diagPoly Q a b * (a ^ i * b ^ j)) =
        T pA pB Q.length i j + (-2 * sumU Q) * T pA pB (Q.length - 1) (i + 1) j +
          (2 * sumV Q) * T pA pB (Q.length - 1) i (j + 1) := by
  intro Q
  induction Q with
  | nil =>
    intro i j hij
    simp only [List.length_nil] at hij
    have hf : (fun a b => diagPoly [] a b * (a ^ i * b ^ j)) =
        (fun a b => (a ^ 2 - b ^ 2) ^ 0 * (a ^ i * b ^ j)) := by
      funext a b; simp [diagPoly, prodInt]
    rw [hf]
    simp [T, sumU, sumV, sumInt]
  | cons q qs ih =>
    intro i j hij
    simp only [List.length_cons] at hij
    have ⟨hlt, htop0⟩ := wSum2_diagPoly_monomial pA pB da db hA hB qs
    have htop : ∀ i j, i + j + 2 * qs.length = da + db →
        wSum2 pA pB (fun a b => diagPoly qs a b * (a ^ i * b ^ j)) = T pA pB qs.length i j :=
      htop0
    let u : Int := q.1
    let v : Int := q.2
    have hf : (fun a b => diagPoly (q :: qs) a b * (a ^ i * b ^ j)) =
        (fun a b =>
          diagPoly qs a b * (a ^ (i + 2) * b ^ j) +
          (-1) * (diagPoly qs a b * (a ^ i * b ^ (j + 2))) +
          (-2 * u) * (diagPoly qs a b * (a ^ (i + 1) * b ^ j)) +
          (2 * v) * (diagPoly qs a b * (a ^ i * b ^ (j + 1))) +
          (u ^ 2 - v ^ 2) * (diagPoly qs a b * (a ^ i * b ^ j))) := by
      funext a b
      simp only [diagPoly, List.map_cons, prodInt, Int.pow_succ, u, v]
      grind
    rw [hf, wSum2_add, wSum2_add, wSum2_add, wSum2_add,
      wSum2_const_mul, wSum2_const_mul, wSum2_const_mul, wSum2_const_mul,
      ih (i + 2) j (by omega), ih i (j + 2) (by omega),
      htop (i + 1) j (by omega), htop i (j + 1) (by omega), hlt i j (by omega)]
    simp only [List.length_cons, Nat.add_sub_cancel]
    have hs1 := T_step pA pB qs.length i j
    have hsU : sumU (q :: qs) = u + sumU qs := by simp [sumU, sumInt, u]
    have hsV : sumV (q :: qs) = v + sumV qs := by simp [sumV, sumInt, v]
    rw [hsU, hsV]
    -- the lower-order corrections telescope by `T_step` (or vanish for `qs = []`)
    have hcorr :
        (-2 * sumU qs) * T pA pB (qs.length - 1) (i + 2 + 1) j +
          (-1) * ((-2 * sumU qs) * T pA pB (qs.length - 1) (i + 1) (j + 2)) =
          (-2 * sumU qs) * T pA pB qs.length (i + 1) j ∧
        (2 * sumV qs) * T pA pB (qs.length - 1) (i + 2) (j + 1) +
          (-1) * ((2 * sumV qs) * T pA pB (qs.length - 1) i (j + 2 + 1)) =
          (2 * sumV qs) * T pA pB qs.length i (j + 1) := by
      cases qs with
      | nil => simp [sumU, sumV, sumInt]
      | cons r rs =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        have t1 := T_step pA pB rs.length (i + 1) j
        have t2 := T_step pA pB rs.length i (j + 1)
        have e1 : i + 2 + 1 = i + 1 + 2 := by omega
        have e2 : j + 2 + 1 = j + 1 + 2 := by omega
        rw [e1, e2]
        constructor
        · rw [← t1]; grind
        · rw [← t2]; grind
    grind

/-- `T n i j` as a sum of products of one-variable weighted sums. -/
theorem T_expand (pA pB : List (Int × Int)) (n i j : Nat) :
    T pA pB n i j = sumInt ((List.range (n + 1)).map (fun t =>
      ((chooseNat n t : Int) * (-1 : Int) ^ (n - t)) *
        (wSum pA (fun a => a ^ (2 * t + i)) * wSum pB (fun b => b ^ (2 * (n - t) + j))))) := by
  have hexp : ∀ a b : Int, (a ^ 2 - b ^ 2) ^ n * (a ^ i * b ^ j) =
      sumInt ((List.range (n + 1)).map (fun t =>
        ((chooseNat n t : Int) * (-1 : Int) ^ (n - t)) * (a ^ (2 * t + i) * b ^ (2 * (n - t) + j)))) := by
    intro a b
    have hsub : a ^ 2 - b ^ 2 = a ^ 2 + (-(b ^ 2)) := by omega
    rw [hsub, int_add_pow_eq_binomSum]
    unfold binomSum
    rw [Int.mul_comm, ← sumInt_map_mul_left]
    apply congrArg sumInt; apply List.map_congr_left; intro t _
    have hpa : (a ^ 2) ^ t = a ^ (2 * t) := by rw [← Int.pow_mul]
    have hpb : (-(b ^ 2)) ^ (n - t) = (-1 : Int) ^ (n - t) * b ^ (2 * (n - t)) := by
      rw [show -(b ^ 2) = (-1 : Int) * b ^ 2 by omega, Int.mul_pow, ← Int.pow_mul]
    rw [hpa, hpb, Int.pow_add, Int.pow_add]
    grind
  have hlin : ∀ (l : List Nat) (g : Nat → Int → Int → Int),
      wSum2 pA pB (fun a b => sumInt (l.map (fun t => g t a b))) =
        sumInt (l.map (fun t => wSum2 pA pB (fun a b => g t a b))) := by
    intro l g
    induction l with
    | nil => exact wSum2_zero pA pB (fun _ _ => 0) (fun _ _ _ _ => rfl)
    | cons t ts ih => simp only [List.map_cons, sumInt]; rw [wSum2_add, ih]
  unfold T
  have hf : (fun a b => (a ^ 2 - b ^ 2) ^ n * (a ^ i * b ^ j)) =
      (fun a b => sumInt ((List.range (n + 1)).map (fun t =>
        ((chooseNat n t : Int) * (-1 : Int) ^ (n - t)) * (a ^ (2 * t + i) * b ^ (2 * (n - t) + j))))) := by
    funext a b; exact hexp a b
  rw [hf, hlin]
  apply congrArg sumInt; apply List.map_congr_left; intro t _
  rw [wSum2_const_mul, wSum2_sep]

/-! ### The grid lemma -/

theorem cover_diagPoly_zero (A B : List Nat) (Q : List Coord)
    (hcov : ∀ x ∈ A, ∀ y ∈ B, ∃ q ∈ Q, diagT q = diagT (x, y) ∨ diagS q = diagS (x, y))
    (x y : Nat) (hx : x ∈ A) (hy : y ∈ B) : diagPoly Q x y = 0 := by
  obtain ⟨q, hq, hd⟩ := hcov x hx y hy
  apply prodInt_zero_of_mem
  refine List.mem_map.mpr ⟨q, hq, ?_⟩
  unfold diagT diagS at hd
  rcases hd with h | h
  · have : (x : Int) - q.1 = (y : Int) - q.2 := by simp at h; omega
    rw [this]; omega
  · have : (x : Int) - q.1 = -((y : Int) - q.2) := by simp at h; omega
    rw [this]; grind

/-- **Grid bound** (Lemma `hb:grid-bound`): `⌈|A|/2⌉ + ⌈|B|/2⌉ ≤ |Q| + 1`. -/
theorem grid_ceil_bound (A B : List Nat) (Q : List Coord)
    (hA_ne : A ≠ []) (hB_ne : B ≠ []) (hA_nd : A.Nodup) (hB_nd : B.Nodup)
    (hcov : ∀ x ∈ A, ∀ y ∈ B, ∃ q ∈ Q, diagT q = diagT (x, y) ∨ diagS q = diagS (x, y)) :
    (A.length + 1) / 2 + (B.length + 1) / 2 ≤ Q.length + 1 := by
  have h1 := grid_diag_cover_le A B Q hA_ne hB_ne hA_nd hB_nd hcov
  by_cases h2 : A.length + B.length = 2 * Q.length + 2
  · have := grid_diag_cover_eq_even A B Q hA_ne hB_ne hA_nd hB_nd hcov h2
    omega
  · omega

/-- **Grid equality** (Lemma `hb:grid-bound`, second part): if `|A| = 2a`,
`⌈|B|/2⌉ = b` and `|Q| = a + b - 1`, then `|Q| · ΣA = 2a · Σ_{q∈Q} q.1`. -/
theorem grid_mean (A B : List Nat) (Q : List Coord) (a b : Nat)
    (hA_nd : A.Nodup) (hB_nd : B.Nodup) (hAlen : A.length = 2 * a) (ha : 1 ≤ a)
    (hBlen : (B.length + 1) / 2 = b) (hb : 1 ≤ b) (hQ : Q.length + 1 = a + b)
    (hcov : ∀ x ∈ A, ∀ y ∈ B, ∃ q ∈ Q, diagT q = diagT (x, y) ∨ diagS q = diagS (x, y)) :
    (Q.length : Int) * sumInt (A.map (fun x : Nat => (x : Int))) = 2 * a * sumU Q := by
  let B' := B.take (2 * b - 1)
  have hB'len : B'.length = 2 * b - 1 := by simp [B']; omega
  have hB'nd : B'.Nodup := hB_nd.sublist (List.take_sublist _ _)
  have hcov' : ∀ x ∈ A, ∀ y ∈ B', ∃ q ∈ Q, diagT q = diagT (x, y) ∨ diagS q = diagS (x, y) :=
    fun x hx y hy => hcov x hx y (List.mem_of_mem_take hy)
  let AI : List Int := A.map (fun x : Nat => (x : Int))
  let BI : List Int := B'.map (fun y : Nat => (y : Int))
  have hAI_nd : AI.Nodup := nodup_map_of_inj hA_nd (fun _ _ _ _ h => by omega)
  have hBI_nd : BI.Nodup := nodup_map_of_inj hB'nd (fun _ _ _ _ h => by omega)
  have hAI_ne : AI ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_map, hAlen, List.length_nil] at this; omega
  have hBI_ne : BI ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_map, hB'len, List.length_nil] at this; omega
  obtain ⟨pA, hpA_mem, hpA_lt, hpA_top, hpA_next⟩ := exists_lagrange_weights' AI hAI_ne hAI_nd
  obtain ⟨pB, hpB_mem, hpB_lt, hpB_top, -⟩ := exists_lagrange_weights' BI hBI_ne hBI_nd
  have hAIl : AI.length = 2 * a := by simp [AI, hAlen]
  have hBIl : BI.length = 2 * b - 1 := by simp [BI, hB'len]
  rw [hAIl] at hpA_lt hpA_top hpA_next
  rw [hBIl] at hpB_lt hpB_top
  -- the polynomial vanishes on the grid
  have hzero : wSum2 pA pB (fun x y => diagPoly Q x y * (x ^ 0 * y ^ 0)) = 0 := by
    apply wSum2_zero
    intro p hp r hr
    obtain ⟨x, hx, hpx⟩ := List.mem_map.mp (hpA_mem p hp)
    obtain ⟨y, hy, hry⟩ := List.mem_map.mp (hpB_mem r hr)
    rw [← hpx, ← hry, cover_diagPoly_zero A B' Q hcov' x y hx hy, Int.zero_mul]
  have hsecond := wSum2_diagPoly_second pA pB (2 * a - 1) (2 * b - 1 - 1) hpA_lt hpB_lt Q 0 0
    (by omega)
  rw [hzero] at hsecond
  obtain ⟨g, hg⟩ : ∃ g, Q.length = g := ⟨_, rfl⟩
  rw [hg] at hsecond hQ
  -- evaluate the three `T` terms
  have hT0 : T pA pB g 0 0 =
      ((chooseNat g a : Int) * (-1 : Int) ^ (g - a)) *
        (sumInt AI * vandermonde AI * vandermonde BI) := by
    rw [T_expand, sumInt_single _ _ a List.nodup_range (List.mem_range.mpr (by omega))]
    · have e1 : 2 * a + 0 = 2 * a := by omega
      have e2 : 2 * (g - a) + 0 = 2 * b - 1 - 1 := by omega
      rw [e1, e2, hpA_next, hpB_top]
    · intro t ht hne
      rw [List.mem_range] at ht
      by_cases hta : t < a
      · rw [hpA_lt _ (by omega)]; simp
      · rw [hpB_lt _ (by omega)]; simp
  have hT1 : T pA pB (g - 1) 1 0 =
      ((chooseNat (g - 1) (a - 1) : Int) * (-1 : Int) ^ (g - a)) *
        (vandermonde AI * vandermonde BI) := by
    rw [T_expand, sumInt_single _ _ (a - 1) List.nodup_range (List.mem_range.mpr (by omega))]
    · have e1 : 2 * (a - 1) + 1 = 2 * a - 1 := by omega
      have e2 : 2 * (g - 1 - (a - 1)) + 0 = 2 * b - 1 - 1 := by omega
      have e3 : g - 1 - (a - 1) = g - a := by omega
      rw [e1, e2, e3, hpA_top, hpB_top]
    · intro t ht hne
      rw [List.mem_range] at ht
      by_cases hta : t < a - 1
      · rw [hpA_lt _ (by omega)]; simp
      · rw [hpB_lt _ (by omega)]; simp
  have hT2 : T pA pB (g - 1) 0 1 = 0 := by
    rw [T_expand]
    apply sumInt_all_zero
    intro t ht
    rw [List.mem_range] at ht
    by_cases hta : t < a
    · rw [hpA_lt _ (by omega)]; simp
    · rw [hpB_lt _ (by omega)]; simp
  rw [hT0, hT1, hT2] at hsecond
  -- `C(g,a)·ΣA = 2·C(g-1,a-1)·U` after cancelling the nonzero factor
  have hV : (-1 : Int) ^ (g - a) * (vandermonde AI * vandermonde BI) ≠ 0 :=
    Int.mul_ne_zero (neg_one_pow_ne_zero _)
      (Int.mul_ne_zero (vandermonde_ne_zero hAI_nd) (vandermonde_ne_zero hBI_nd))
  have hc : (chooseNat g a : Int) * sumInt AI = 2 * (chooseNat (g - 1) (a - 1) : Int) * sumU Q := by
    have h' : ((chooseNat g a : Int) * sumInt AI - 2 * (chooseNat (g - 1) (a - 1) : Int) * sumU Q) *
        ((-1 : Int) ^ (g - a) * (vandermonde AI * vandermonde BI)) = 0 := by
      grind
    rcases Int.mul_eq_zero.mp h' with h | h
    · omega
    · exact absurd h hV
  -- `a · C(g,a) = g · C(g-1,a-1)`
  have hch : chooseNat g a * a = chooseNat (g - 1) (a - 1) * g := by
    have := chooseNat_succ_mul (g - 1) (a - 1)
    rw [show g - 1 + 1 = g by omega, show a - 1 + 1 = a by omega] at this
    exact this
  have hpos : (0 : Int) < chooseNat (g - 1) (a - 1) := by
    have := chooseNat_pos (show a - 1 ≤ g - 1 by omega); omega
  have hchI : (chooseNat g a : Int) * a = (chooseNat (g - 1) (a - 1) : Int) * g := by
    exact_mod_cast hch
  have key : (chooseNat (g - 1) (a - 1) : Int) * ((g : Int) * sumInt AI - 2 * a * sumU Q) = 0 := by
    have : (chooseNat g a : Int) * a * sumInt AI = 2 * (chooseNat (g - 1) (a - 1) : Int) * sumU Q * a := by
      rw [Int.mul_assoc, Int.mul_comm (a : Int), ← Int.mul_assoc, hc]
    rw [hchI] at this
    grind
  rcases Int.mul_eq_zero.mp key with h | h
  · omega
  · rw [hg]
    show (g : Int) * sumInt AI = 2 * a * sumU Q
    omega

end HalfBound.GridMean
