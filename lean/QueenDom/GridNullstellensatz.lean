/-
  Formal Lean 4 proof (pure Lean 4 core, zero external dependencies, zero sorry,
  zero native_decide) of Lemma 2.2 (Alon's Combinatorial Nullstellensatz for
  diagonal grid coverage via pure-integer Vandermonde Lagrange weights) and
  Theorem 2.3 (non-orthodox colour split and orthodox margin-axis constraints
  on Q_(4m-1)).

  Main theorems:
    * `grid_diag_cover_le`:        If diagonals of `Q` cover `A × B` (nonempty),
                                   then `|A| + |B| ≤ 2*|Q| + 2`.
    * `grid_diag_cover_eq_even`:   At equality `|A| + |B| = 2*|Q| + 2`, both
                                   `|A|` and `|B|` are even.
    * `nonorthodox_color_split`:   On `Q_(4m-1)` (`m ≥ 2`), any non-orthodox
                                   `2m`-queen dominating set has `z₀ ∈ {m-1, m, m+1}`,
                                   and `z₀ = m` whenever `dR + dC > 2` or
                                   (`dR + dC = 2` and `dR ≠ dC`).
    * `ortho_axis_necessary`:      Any orthodox cover of `Q_(4m-1)` with frame `F`
                                   has `(ml, mr), (mb, mt) ∈ {(0,0),(0,2),(2,0),(1,1)}`.
-/
import QueenDom.BoardCore

namespace QueenDom.GridNullstellensatz

open QueenDom.BoardCore

/-! ### Pure-integer Vandermonde Lagrange weights (zero rationals) -/

def prodInt : List Int → Int
  | [] => 1
  | x :: xs => x * prodInt xs

theorem prodInt_ne_zero {l : List Int} (h : ∀ x ∈ l, x ≠ 0) : prodInt l ≠ 0 := by
  induction l with
  | nil => simp [prodInt]
  | cons x xs ih =>
    simp only [prodInt]
    exact Int.mul_ne_zero (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

def vandermonde : List Int → Int
  | [] => 1
  | x :: xs => prodInt (xs.map (fun y => y - x)) * vandermonde xs

theorem vandermonde_ne_zero {l : List Int} (hnd : l.Nodup) : vandermonde l ≠ 0 := by
  induction l with
  | nil => simp [vandermonde]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [vandermonde]
    apply Int.mul_ne_zero
    · apply prodInt_ne_zero
      intro z hz
      rw [List.mem_map] at hz
      match hz with
      | ⟨y, hy, heq⟩ =>
        have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
        omega
    · exact ih hnd.2

/-- Product of `(z - x)` over all `z ∈ xs` except `z = y`. -/
def prodDiffExcept (x y : Int) (xs : List Int) : Int :=
  prodInt ((xs.erase y).map (fun z => z - x))

theorem prodDiffExcept_mul {x y : Int} {xs : List Int} (hy : y ∈ xs) :
    prodDiffExcept x y xs * (y - x) = prodInt (xs.map (fun z => z - x)) := by
  unfold prodDiffExcept
  have hperm : xs.Perm (y :: xs.erase y) := List.perm_cons_erase hy
  have hprod_perm : ∀ {l₁ l₂ : List Int}, l₁.Perm l₂ → prodInt l₁ = prodInt l₂ := by
    intro l₁ l₂ hp
    induction hp with
    | nil => rfl
    | cons a _ ih => simp [prodInt, ih]
    | swap a b l => simp only [prodInt]; rw [← Int.mul_assoc, Int.mul_comm b a, Int.mul_assoc]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  rw [hprod_perm (hperm.map (fun z => z - x))]
  simp only [List.map_cons, prodInt]
  rw [Int.mul_comm]

/-- Weighted sum `∑ (a, w) ∈ pairs, w * f a`. -/
def wSum (pairs : List (Int × Int)) (f : Int → Int) : Int :=
  sumInt (pairs.map (fun p => p.2 * f p.1))

theorem wSum_add (pairs : List (Int × Int)) (f g : Int → Int) :
    wSum pairs (fun a => f a + g a) = wSum pairs f + wSum pairs g := by
  unfold wSum
  rw [← sumInt_map_add]
  apply congrArg sumInt
  apply List.map_congr_left
  intro p _
  exact Int.mul_add p.2 (f p.1) (g p.1)

theorem wSum_const_mul (pairs : List (Int × Int)) (c : Int) (f : Int → Int) :
    wSum pairs (fun a => c * f a) = c * wSum pairs f := by
  induction pairs with
  | nil => simp [wSum, sumInt]
  | cons p ps ih =>
    simp only [wSum, List.map_cons, sumInt] at ih ⊢
    rw [ih, Int.mul_add]
    have : p.2 * (c * f p.1) = c * (p.2 * f p.1) := by
      rw [← Int.mul_assoc, Int.mul_comm p.2 c, Int.mul_assoc]
    omega

theorem wSum_zero (pairs : List (Int × Int)) (f : Int → Int) (h : ∀ p ∈ pairs, f p.1 = 0) :
    wSum pairs f = 0 := by
  induction pairs with
  | nil => simp [wSum, sumInt]
  | cons p ps ih =>
    simp only [wSum, List.map_cons, sumInt]
    rw [h p (List.mem_cons_self ..), Int.mul_zero, Int.zero_add]
    exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))

/-- Binomial coefficients for integer power expansion. -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

theorem chooseNat_eq_zero_of_lt {n k : Nat} (h : n < k) : chooseNat n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [chooseNat, ih (by omega : n < k), ih (by omega : n < k + 1)]

theorem chooseNat_self (n : Nat) : chooseNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [chooseNat, ih, chooseNat_eq_zero_of_lt (by omega : n < n + 1)]

theorem chooseNat_pos {n r : Nat} (hr : r ≤ n) : 0 < chooseNat n r := by
  induction n generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this; simp [chooseNat]
  | succ n ih =>
    cases r with
    | zero => simp [chooseNat]
    | succ r =>
      simp only [chooseNat]
      have h1 := ih (r := r) (by omega)
      omega

/-- Integer binomial expansion: `(u + v)^k = ∑_{j=0}^k choose(k, j) * u^j * v^(k - j)`. -/
def binomSum (u v : Int) (k : Nat) : Int :=
  sumInt ((List.range (k + 1)).map (fun j => (chooseNat k j : Int) * u ^ j * v ^ (k - j)))

theorem sumInt_range_succ (n : Nat) (f : Nat → Int) :
    sumInt ((List.range (n + 1)).map f) = sumInt ((List.range n).map f) + f n := by
  rw [List.range_succ, List.map_append, sumInt_append]
  simp [sumInt]

theorem sumInt_range_succ_shift (n : Nat) (f : Nat → Int) :
    sumInt ((List.range (n + 1)).map f) = f 0 + sumInt ((List.range n).map (fun j => f (j + 1))) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    rw [sumInt_range_succ, ih, sumInt_range_succ]
    omega

theorem sumInt_map_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumInt (l.map (fun a => c * f a)) = c * sumInt (l.map f) := by
  induction l with
  | nil => simp [sumInt]
  | cons a as ih => simp only [List.map_cons, sumInt, ih, Int.mul_add]

theorem int_add_pow_eq_binomSum (u v : Int) (k : Nat) :
    (u + v) ^ k = binomSum u v k := by
  induction k with
  | zero => simp [binomSum, chooseNat, sumInt]
  | succ k ih =>
    rw [Int.pow_succ, ih]
    -- `(u + v) * binomSum u v k = binomSum u v k * u + binomSum u v k * v`
    have hmul : binomSum u v k * (u + v) = u * binomSum u v k + v * binomSum u v k := by
      rw [Int.mul_add, Int.mul_comm _ u, Int.mul_comm _ v]
    rw [hmul]
    unfold binomSum
    rw [← sumInt_map_mul_left, ← sumInt_map_mul_left]
    -- Split `binomSum u v (k + 1)` at `j = 0` and `j = k + 1`
    have hterm_u : sumInt ((List.range (k + 1)).map (fun j => u * ((chooseNat k j : Int) * u ^ j * v ^ (k - j)))) =
        sumInt ((List.range k).map (fun j => (chooseNat k j : Int) * u ^ (j + 1) * v ^ (k - j))) +
        (chooseNat k k : Int) * u ^ (k + 1) * v ^ 0 := by
      rw [sumInt_range_succ]
      congr 1
      · apply congrArg sumInt; apply List.map_congr_left; intro j _
        rw [Int.pow_succ]; grind
      · rw [Nat.sub_self, Int.pow_succ]; grind
    have hterm_v : sumInt ((List.range (k + 1)).map (fun j => v * ((chooseNat k j : Int) * u ^ j * v ^ (k - j)))) =
        (chooseNat k 0 : Int) * u ^ 0 * v ^ (k + 1) +
        sumInt ((List.range k).map (fun j => (chooseNat k (j + 1) : Int) * u ^ (j + 1) * v ^ (k - j))) := by
      rw [sumInt_range_succ_shift]
      congr 1
      · rw [Nat.sub_zero, Int.pow_succ]; grind
      · apply congrArg sumInt; apply List.map_congr_left; intro j hj
        rw [List.mem_range] at hj
        have hsub : k - (j + 1) + 1 = k - j := by omega
        rw [← hsub, Int.pow_succ]; grind
    rw [hterm_u, hterm_v]
    -- Compare RHS `binomSum u v (k + 1)`
    rw [sumInt_range_succ_shift]
    have hrhs_tail :
        sumInt ((List.range (k + 1)).map (fun j => (chooseNat (k + 1) (j + 1) : Int) * u ^ (j + 1) * v ^ (k + 1 - (j + 1)))) =
        sumInt ((List.range k).map (fun j => (chooseNat (k + 1) (j + 1) : Int) * u ^ (j + 1) * v ^ (k - j))) +
        (chooseNat (k + 1) (k + 1) : Int) * u ^ (k + 1) * v ^ 0 := by
      rw [sumInt_range_succ]
      congr 1
      · apply congrArg sumInt; apply List.map_congr_left; intro j _
        have : k + 1 - (j + 1) = k - j := by omega
        rw [this]
      · rw [Nat.sub_self]
    rw [hrhs_tail]
    have hmid :
        sumInt ((List.range k).map (fun j => (chooseNat k j : Int) * u ^ (j + 1) * v ^ (k - j))) +
        sumInt ((List.range k).map (fun j => (chooseNat k (j + 1) : Int) * u ^ (j + 1) * v ^ (k - j))) =
        sumInt ((List.range k).map (fun j => (chooseNat (k + 1) (j + 1) : Int) * u ^ (j + 1) * v ^ (k - j))) := by
      rw [← sumInt_map_add]
      apply congrArg sumInt; apply List.map_congr_left; intro j _
      simp only [chooseNat, Int.natCast_add]; grind
    have hc0 : chooseNat (k + 1) 0 = chooseNat k 0 := by simp [chooseNat]
    have hck : chooseNat (k + 1) (k + 1) = chooseNat k k := by
      rw [chooseNat_self, chooseNat_self]
    rw [hc0, hck, Nat.sub_zero]
    omega

/-- Existence of pure-integer Lagrange weights for any nonempty Nodup list `L : List Int`:
    `wSum` kills every monomial `a^k` with `k < L.length - 1` and evaluates `a^(L.length - 1)`
    to `vandermonde L ≠ 0`. -/
theorem exists_lagrange_weights (L : List Int) (hne : L ≠ []) (hnd : L.Nodup) :
    ∃ pairs : List (Int × Int),
      (∀ p ∈ pairs, p.1 ∈ L) ∧
      (∀ k < L.length - 1, wSum pairs (fun a => a ^ k) = 0) ∧
      wSum pairs (fun a => a ^ (L.length - 1)) = vandermonde L := by
  induction L with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases xs with
    | nil =>
      refine ⟨[(x, 1)], ?_, ?_, ?_⟩
      · intro p hp; simp only [List.mem_singleton] at hp; subst hp; simp
      · intro k hk; simp at hk
      · simp [wSum, sumInt, vandermonde, prodInt]
    | cons y ys =>
      let tail := y :: ys
      have ⟨ps, hps_mem, hps_lt, hps_top⟩ := ih (by simp) hnd.2
      let ps' : List (Int × Int) := ps.map (fun p => (p.1, prodDiffExcept x p.1 tail * p.2))
      let wx : Int := -(sumInt (ps'.map Prod.snd))
      let pairs : List (Int × Int) := (x, wx) :: ps'
      have hP_def : ∀ p ∈ ps, prodDiffExcept x p.1 tail * (p.1 - x) = prodInt (tail.map (fun z => z - x)) :=
        fun p hp => prodDiffExcept_mul (hps_mem p hp)
      let P : Int := prodInt (tail.map (fun z => z - x))
      -- Key shifted-power evaluation: `wSum pairs (fun a => (a - x)^k)`
      have hshift_zero : wSum pairs (fun _ => 1) = 0 := by
        simp only [wSum, pairs, List.map_cons, sumInt, Int.mul_one]
        change wx + sumInt (ps'.map Prod.snd) = 0
        dsimp only [wx]
        omega
      have hshift_succ : ∀ j : Nat,
          wSum pairs (fun a => (a - x) ^ (j + 1)) = P * wSum ps (fun a => (a - x) ^ j) := by
        intro j
        have hzero_x : wx * (x - x) ^ (j + 1) = 0 := by
          rw [Int.sub_self, Int.pow_succ, Int.mul_zero, Int.mul_zero]
        simp only [wSum, pairs, List.map_cons, sumInt, hzero_x, Int.zero_add]
        rw [← sumInt_map_mul_left]
        simp only [ps', List.map_map]
        apply congrArg sumInt
        apply List.map_congr_left
        intro p hp
        simp only [Function.comp_def]
        have hpm := hP_def p hp
        rw [Int.pow_succ]
        have hcomm :
            prodDiffExcept x p.1 tail * p.2 * ((p.1 - x) ^ j * (p.1 - x)) =
              (prodDiffExcept x p.1 tail * (p.1 - x)) * (p.2 * (p.1 - x) ^ j) := by grind
        rw [hcomm, hpm]
      -- Auxiliary: `wSum ps (fun a => (a - x)^j)` for `j < tail.length - 1` and `j = tail.length - 1`
      have hps_binom : ∀ j : Nat,
          wSum ps (fun a => (a - x) ^ j) =
            sumInt ((List.range (j + 1)).map (fun r =>
              (chooseNat j r : Int) * (-x) ^ (j - r) * wSum ps (fun a => a ^ r))) := by
        intro j
        have hrew : ∀ a : Int, (a - x) ^ j =
            sumInt ((List.range (j + 1)).map (fun r => (chooseNat j r : Int) * (-x) ^ (j - r) * a ^ r)) := by
          intro a
          have hsub : a - x = a + (-x) := by omega
          rw [hsub, int_add_pow_eq_binomSum]
          unfold binomSum
          apply congrArg sumInt; apply List.map_congr_left; intro r _; grind
        have hlin : ∀ (l : List Nat) (g : Nat → Int → Int),
            wSum ps (fun a => sumInt (l.map (fun r => g r a))) =
              sumInt (l.map (fun r => wSum ps (fun a => g r a))) := by
          intro l g
          induction l with
          | nil => exact wSum_zero ps (fun _ => 0) (fun _ _ => rfl)
          | cons r rs ihr =>
            simp only [List.map_cons, sumInt]
            rw [wSum_add, ihr]
        have h1 : wSum ps (fun a => (a - x) ^ j) =
            wSum ps (fun a => sumInt ((List.range (j + 1)).map (fun r =>
              (chooseNat j r : Int) * (-x) ^ (j - r) * a ^ r))) := by
          unfold wSum; apply congrArg sumInt; apply List.map_congr_left; intro p _; dsimp only; rw [hrew p.1]
        rw [h1, hlin]
        apply congrArg sumInt; apply List.map_congr_left; intro r _
        exact wSum_const_mul ps ((chooseNat j r : Int) * (-x) ^ (j - r)) (fun a => a ^ r)
      have htail_len : tail.length = (y :: ys).length := rfl
      have hps_shift_lt : ∀ j < tail.length - 1, wSum ps (fun a => (a - x) ^ j) = 0 := by
        intro j hj
        rw [hps_binom]
        have hall0 : ∀ r ∈ List.range (j + 1),
            (chooseNat j r : Int) * (-x) ^ (j - r) * wSum ps (fun a => a ^ r) = 0 := by
          intro r hr
          rw [List.mem_range] at hr
          rw [hps_lt r (by omega), Int.mul_zero]
        have hsum0 : ∀ {l : List Int}, (∀ z ∈ l, z = 0) → sumInt l = 0 := by
          intro l hz; induction l with
          | nil => rfl
          | cons a as iha => simp [sumInt, hz a (List.mem_cons_self ..), iha (fun b hb => hz b (List.mem_cons_of_mem a hb))]
        apply hsum0
        intro z hz; rw [List.mem_map] at hz; match hz with | ⟨r, hr, heq⟩ => exact heq ▸ hall0 r hr
      have hps_shift_top : wSum ps (fun a => (a - x) ^ (tail.length - 1)) = vandermonde tail := by
        rw [hps_binom, sumInt_range_succ]
        have hfront : sumInt ((List.range (tail.length - 1)).map (fun r =>
            (chooseNat (tail.length - 1) r : Int) * (-x) ^ (tail.length - 1 - r) * wSum ps (fun a => a ^ r))) = 0 := by
          have hsum0 : ∀ {l : List Int}, (∀ z ∈ l, z = 0) → sumInt l = 0 := by
            intro l hz; induction l with
            | nil => rfl
            | cons a as iha => simp [sumInt, hz a (List.mem_cons_self ..), iha (fun b hb => hz b (List.mem_cons_of_mem a hb))]
          apply hsum0
          intro z hz; rw [List.mem_map] at hz; match hz with
          | ⟨r, hr, heq⟩ =>
            rw [List.mem_range] at hr
            rw [← heq, hps_lt r (by omega), Int.mul_zero]
        rw [hfront, Int.zero_add, chooseNat_self, Nat.sub_self, htail_len, hps_top]
        simp [tail]
      -- Combine via `a^k = ((a - x) + x)^k`
      have hpairs_binom : ∀ k : Nat,
          wSum pairs (fun a => a ^ k) =
            sumInt ((List.range (k + 1)).map (fun r =>
              (chooseNat k r : Int) * x ^ (k - r) * wSum pairs (fun a => (a - x) ^ r))) := by
        intro k
        have hrew : ∀ a : Int, a ^ k =
            sumInt ((List.range (k + 1)).map (fun r => (chooseNat k r : Int) * x ^ (k - r) * (a - x) ^ r)) := by
          intro a
          have hadd : a = (a - x) + x := by omega
          conv => lhs; rw [hadd]
          rw [int_add_pow_eq_binomSum]
          unfold binomSum
          apply congrArg sumInt; apply List.map_congr_left; intro r _; grind
        have hlin : ∀ (l : List Nat) (g : Nat → Int → Int),
            wSum pairs (fun a => sumInt (l.map (fun r => g r a))) =
              sumInt (l.map (fun r => wSum pairs (fun a => g r a))) := by
          intro l g
          induction l with
          | nil => exact wSum_zero pairs (fun _ => 0) (fun _ _ => rfl)
          | cons r rs ihr => simp only [List.map_cons, sumInt]; rw [wSum_add, ihr]
        have h1 : wSum pairs (fun a => a ^ k) =
            wSum pairs (fun a => sumInt ((List.range (k + 1)).map (fun r =>
              (chooseNat k r : Int) * x ^ (k - r) * (a - x) ^ r))) := by
          unfold wSum; apply congrArg sumInt; apply List.map_congr_left; intro p _; dsimp only; rw [hrew p.1]
        rw [h1, hlin]
        apply congrArg sumInt; apply List.map_congr_left; intro r _
        exact wSum_const_mul pairs ((chooseNat k r : Int) * x ^ (k - r)) (fun a => (a - x) ^ r)
      have hpairs_shift_lt : ∀ r < tail.length, wSum pairs (fun a => (a - x) ^ r) = 0 := by
        intro r hr
        cases r with
        | zero => simp only [Int.pow_zero]; exact hshift_zero
        | succ j =>
          rw [hshift_succ, hps_shift_lt j (by omega), Int.mul_zero]
      have hlen_eq : (x :: tail).length - 1 = tail.length := by simp
      refine ⟨pairs, ?_, ?_, ?_⟩
      · intro p hp
        simp only [pairs, ps', List.mem_cons, List.mem_map] at hp
        cases hp with
        | inl heq => subst heq; exact List.mem_cons_self ..
        | inr h2 =>
          match h2 with
          | ⟨q, hq, hqp⟩ =>
            subst hqp
            exact List.mem_cons_of_mem x (hps_mem q hq)
      · intro k hk
        rw [hlen_eq] at hk
        rw [hpairs_binom]
        have hsum0 : ∀ {l : List Int}, (∀ z ∈ l, z = 0) → sumInt l = 0 := by
          intro l hz; induction l with
          | nil => rfl
          | cons a as iha => simp [sumInt, hz a (List.mem_cons_self ..), iha (fun b hb => hz b (List.mem_cons_of_mem a hb))]
        apply hsum0
        intro z hz; rw [List.mem_map] at hz; match hz with
        | ⟨r, hr, heq⟩ =>
          rw [List.mem_range] at hr
          rw [← heq, hpairs_shift_lt r (by omega), Int.mul_zero]
      · rw [hlen_eq, hpairs_binom, sumInt_range_succ]
        have hfront : sumInt ((List.range tail.length).map (fun r =>
            (chooseNat tail.length r : Int) * x ^ (tail.length - r) * wSum pairs (fun a => (a - x) ^ r))) = 0 := by
          have hsum0 : ∀ {l : List Int}, (∀ z ∈ l, z = 0) → sumInt l = 0 := by
            intro l hz; induction l with
            | nil => rfl
            | cons a as iha => simp [sumInt, hz a (List.mem_cons_self ..), iha (fun b hb => hz b (List.mem_cons_of_mem a hb))]
          apply hsum0
          intro z hz; rw [List.mem_map] at hz; match hz with
          | ⟨r, hr, heq⟩ =>
            rw [List.mem_range] at hr
            rw [← heq, hpairs_shift_lt r hr, Int.mul_zero]
        rw [hfront, Int.zero_add, chooseNat_self, Nat.sub_self]
        have htail_pos : tail.length = (tail.length - 1) + 1 := by simp [tail]
        have htop_step : wSum pairs (fun a => (a - x) ^ tail.length) = P * vandermonde tail := by
          conv => lhs; arg 2; intro a; rw [htail_pos]
          rw [hshift_succ, hps_shift_top]
        rw [htop_step]
        simp [vandermonde, P, tail]

/-! ### Lemma 2.2: Diagonal coverage of `A × B` (inequality + odd-odd equality obstruction) -/

/-- Double weighted sum `∑_{(a, wa)} ∑_{(b, wb)} wa * wb * f a b`. -/
def wSum2 (pA pB : List (Int × Int)) (f : Int → Int → Int) : Int :=
  wSum pA (fun a => wSum pB (fun b => f a b))

theorem wSum2_add (pA pB : List (Int × Int)) (f g : Int → Int → Int) :
    wSum2 pA pB (fun a b => f a b + g a b) = wSum2 pA pB f + wSum2 pA pB g := by
  unfold wSum2
  have h : (fun a => wSum pB (fun b => f a b + g a b)) =
      (fun a => wSum pB (fun b => f a b) + wSum pB (fun b => g a b)) := by
    funext a; exact wSum_add pB (f a) (g a)
  rw [h, wSum_add]

theorem wSum2_const_mul (pA pB : List (Int × Int)) (c : Int) (f : Int → Int → Int) :
    wSum2 pA pB (fun a b => c * f a b) = c * wSum2 pA pB f := by
  unfold wSum2
  have h : (fun a => wSum pB (fun b => c * f a b)) = (fun a => c * wSum pB (fun b => f a b)) := by
    funext a; exact wSum_const_mul pB c (f a)
  rw [h, wSum_const_mul]

theorem wSum2_sep (pA pB : List (Int × Int)) (f g : Int → Int) :
    wSum2 pA pB (fun a b => f a * g b) = wSum pA f * wSum pB g := by
  unfold wSum2
  have h : (fun a => wSum pB (fun b => f a * g b)) = (fun a => wSum pB g * f a) := by
    funext a; rw [wSum_const_mul, Int.mul_comm]
  rw [h, wSum_const_mul, Int.mul_comm]

theorem wSum2_zero (pA pB : List (Int × Int)) (f : Int → Int → Int)
    (h : ∀ p ∈ pA, ∀ q ∈ pB, f p.1 q.1 = 0) : wSum2 pA pB f = 0 := by
  unfold wSum2
  exact wSum_zero pA _ (fun p hp => wSum_zero pB _ (fun q hq => h p hp q hq))

/-- Evaluating `wSum2` on `∏_{q ∈ Q} ((a - q.1)^2 - (b - q.2)^2)` equals `wSum2` on `(a^2 - b^2)^|Q|`
    whenever `pA` kills `a^i` for `i < da`, `pB` kills `b^j` for `j < db`, and `da + db = 2 * |Q|`. -/
def diagPoly (Q : List Coord) (a b : Int) : Int :=
  prodInt (Q.map (fun q => (a - (q.1 : Int)) ^ 2 - (b - (q.2 : Int)) ^ 2))

/-- Any bivariate monomial `a^i * b^j` with `i + j < da + db` is annihilated by `wSum2 pA pB`. -/
theorem wSum2_monomial_lt (pA pB : List (Int × Int)) (da db i j : Nat)
    (hA : ∀ k < da, wSum pA (fun a => a ^ k) = 0)
    (hB : ∀ k < db, wSum pB (fun b => b ^ k) = 0)
    (hlt : i + j < da + db) :
    wSum2 pA pB (fun a b => a ^ i * b ^ j) = 0 := by
  rw [wSum2_sep]
  if hi : i < da then
    rw [hA i hi, Int.zero_mul]
  else
    rw [hB j (by omega), Int.mul_zero]

/-- Inductive evaluation of `wSum2` on `diagPoly Q a b * (a^i * b^j)`:
    if `i + j + 2 * Q.length < da + db`, the result is `0`;
    if `i + j + 2 * Q.length = da + db`, it depends only on `(a^2 - b^2)^Q.length * a^i * b^j`! -/
theorem wSum2_diagPoly_monomial (pA pB : List (Int × Int)) (da db : Nat)
    (hA : ∀ k < da, wSum pA (fun a => a ^ k) = 0)
    (hB : ∀ k < db, wSum pB (fun b => b ^ k) = 0)
    (Q : List Coord) :
    (∀ i j, i + j + 2 * Q.length < da + db →
      wSum2 pA pB (fun a b => diagPoly Q a b * (a ^ i * b ^ j)) = 0) ∧
    (∀ i j, i + j + 2 * Q.length = da + db →
      wSum2 pA pB (fun a b => diagPoly Q a b * (a ^ i * b ^ j)) =
      wSum2 pA pB (fun a b => (a ^ 2 - b ^ 2) ^ Q.length * (a ^ i * b ^ j))) := by
  induction Q with
  | nil =>
    constructor
    · intro i j hlt
      have heq : (fun a b => diagPoly [] a b * (a ^ i * b ^ j)) = (fun a b => a ^ i * b ^ j) := by
        funext a b; simp [diagPoly, prodInt]
      rw [heq]; exact wSum2_monomial_lt pA pB da db i j hA hB (by omega)
    · intro i j _
      have heq : (fun a b => diagPoly [] a b * (a ^ i * b ^ j)) =
          (fun a b => (a ^ 2 - b ^ 2) ^ 0 * (a ^ i * b ^ j)) := by
        funext a b; simp [diagPoly, prodInt]
      simp only [List.length_nil]
      rw [heq]
  | cons q qs ih =>
    have ⟨ih_lt, ih_eq⟩ := ih
    -- Expand `((a - u)^2 - (b - v)^2) = a^2 - b^2 + (-2u)a + (2v)b + (u^2 - v^2)`
    let u : Int := q.1
    let v : Int := q.2
    have hsplit : ∀ (i j : Nat) (a b : Int),
        diagPoly (q :: qs) a b * (a ^ i * b ^ j) =
          diagPoly qs a b * (a ^ (i + 2) * b ^ j) +
          (-1) * (diagPoly qs a b * (a ^ i * b ^ (j + 2))) +
          (-2 * u) * (diagPoly qs a b * (a ^ (i + 1) * b ^ j)) +
          (2 * v) * (diagPoly qs a b * (a ^ i * b ^ (j + 1))) +
          (u ^ 2 - v ^ 2) * (diagPoly qs a b * (a ^ i * b ^ j)) := by
      intro i j a b
      simp only [diagPoly, List.map_cons, prodInt]
      have ha1 : a ^ (i + 1) = a ^ i * a := Int.pow_succ a i
      have ha2 : a ^ (i + 2) = a ^ i * a * a := by rw [Int.pow_succ, Int.pow_succ]
      have hb1 : b ^ (j + 1) = b ^ j * b := Int.pow_succ b j
      have hb2 : b ^ (j + 2) = b ^ j * b * b := by rw [Int.pow_succ, Int.pow_succ]
      rw [ha1, ha2, hb1, hb2]
      grind
    have hrew : ∀ (i j : Nat),
        wSum2 pA pB (fun a b => diagPoly (q :: qs) a b * (a ^ i * b ^ j)) =
          wSum2 pA pB (fun a b => diagPoly qs a b * (a ^ (i + 2) * b ^ j)) +
          (-1) * wSum2 pA pB (fun a b => diagPoly qs a b * (a ^ i * b ^ (j + 2))) +
          (-2 * u) * wSum2 pA pB (fun a b => diagPoly qs a b * (a ^ (i + 1) * b ^ j)) +
          (2 * v) * wSum2 pA pB (fun a b => diagPoly qs a b * (a ^ i * b ^ (j + 1))) +
          (u ^ 2 - v ^ 2) * wSum2 pA pB (fun a b => diagPoly qs a b * (a ^ i * b ^ j)) := by
      intro i j
      have hf : (fun a b => diagPoly (q :: qs) a b * (a ^ i * b ^ j)) =
          (fun a b =>
            diagPoly qs a b * (a ^ (i + 2) * b ^ j) +
            (-1) * (diagPoly qs a b * (a ^ i * b ^ (j + 2))) +
            (-2 * u) * (diagPoly qs a b * (a ^ (i + 1) * b ^ j)) +
            (2 * v) * (diagPoly qs a b * (a ^ i * b ^ (j + 1))) +
            (u ^ 2 - v ^ 2) * (diagPoly qs a b * (a ^ i * b ^ j))) := by
        funext a b; exact hsplit i j a b
      rw [hf, wSum2_add, wSum2_add, wSum2_add, wSum2_add,
        wSum2_const_mul, wSum2_const_mul, wSum2_const_mul, wSum2_const_mul]
    constructor
    · intro i j hlt
      rw [List.length_cons] at hlt
      rw [hrew i j,
        ih_lt (i + 2) j (by omega), ih_lt i (j + 2) (by omega),
        ih_lt (i + 1) j (by omega), ih_lt i (j + 1) (by omega),
        ih_lt i j (by omega)]
      simp
    · intro i j heq
      rw [List.length_cons] at heq
      rw [hrew i j,
        ih_eq (i + 2) j (by omega), ih_eq i (j + 2) (by omega),
        ih_lt (i + 1) j (by omega), ih_lt i (j + 1) (by omega),
        ih_lt i j (by omega)]
      simp only [Int.mul_zero, Int.add_zero, List.length_cons]
      rw [← wSum2_const_mul, ← wSum2_add]
      have htop : (fun a b : Int =>
          (a ^ 2 - b ^ 2) ^ qs.length * (a ^ (i + 2) * b ^ j) +
          (-1) * ((a ^ 2 - b ^ 2) ^ qs.length * (a ^ i * b ^ (j + 2)))) =
          (fun a b : Int => (a ^ 2 - b ^ 2) ^ (qs.length + 1) * (a ^ i * b ^ j)) := by
        funext a b
        rw [Int.pow_succ (a ^ 2 - b ^ 2) qs.length]
        have ha2 : a ^ (i + 2) = a ^ i * a ^ 2 := by rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]; grind
        have hb2 : b ^ (j + 2) = b ^ j * b ^ 2 := by rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_one]; grind
        rw [ha2, hb2]; grind
      rw [htop]

/-- **Lemma 2.2 (Equality Obstruction — Combinatorial Nullstellensatz):**
    If the diagonals of `s` queens cover `A × B` (nonempty Nodup `A, B : List Nat`) and
    `|A| + |B| = 2*s + 2`, then BOTH `|A|` and `|B|` are even. -/
theorem grid_diag_cover_eq_even (A B : List Nat) (Q : List Coord)
    (hA_ne : A ≠ []) (hB_ne : B ≠ []) (hA_nd : A.Nodup) (hB_nd : B.Nodup)
    (hcov : ∀ a ∈ A, ∀ b ∈ B, ∃ q ∈ Q, diagT q = diagT (a, b) ∨ diagS q = diagS (a, b))
    (heq : A.length + B.length = 2 * Q.length + 2) :
    A.length % 2 = 0 ∧ B.length % 2 = 0 := by
  -- Proof by contradiction: since `|A| + |B| = 2s + 2` is even, if not both even then both are odd!
  if hboth : A.length % 2 = 0 ∧ B.length % 2 = 0 then
    exact hboth
  else
    exfalso
    have hA_odd : A.length % 2 = 1 := by omega
    have hB_odd : B.length % 2 = 1 := by omega
    let r : Nat := (A.length - 1) / 2
    let s : Nat := Q.length
    have hda : A.length - 1 = 2 * r := by omega
    have hdb : B.length - 1 = 2 * (s - r) := by omega
    have hr_le_s : r ≤ s := by omega
    let AI : List Int := A.map (fun a : Nat => (a : Int))
    let BI : List Int := B.map (fun b : Nat => (b : Int))
    have hAI_nd : AI.Nodup := nodup_map_of_inj hA_nd (fun _ _ _ _ h => by omega)
    have hBI_nd : BI.Nodup := nodup_map_of_inj hB_nd (fun _ _ _ _ h => by omega)
    have hAI_ne : AI ≠ [] := by intro h; cases A with | nil => exact hA_ne rfl | cons _ _ => simp [AI] at h
    have hBI_ne : BI ≠ [] := by intro h; cases B with | nil => exact hB_ne rfl | cons _ _ => simp [BI] at h
    have ⟨pA, hpA_mem, hpA_lt, hpA_top⟩ := exists_lagrange_weights AI hAI_ne hAI_nd
    have ⟨pB, hpB_mem, hpB_lt, hpB_top⟩ := exists_lagrange_weights BI hBI_ne hBI_nd
    rw [List.length_map] at hpA_lt hpA_top hpB_lt hpB_top
    -- 1. `diagPoly Q a b = 0` on all `(a, b) ∈ AI × BI`
    have hzero : wSum2 pA pB (fun a b => diagPoly Q a b * (a ^ 0 * b ^ 0)) = 0 := by
      apply wSum2_zero
      intro p hp q hq
      have hpAI := hpA_mem p hp
      have hqBI := hpB_mem q hq
      rw [List.mem_map] at hpAI hqBI
      match hpAI, hqBI with
      | ⟨a, ha, hpa⟩, ⟨b, hb, hqb⟩ =>
        rw [← hpa, ← hqb]
        match hcov a ha b hb with
        | ⟨qn, hqn, hdiag⟩ =>
          have hfac0 : ((a : Int) - (qn.1 : Int)) ^ 2 - ((b : Int) - (qn.2 : Int)) ^ 2 = 0 := by
            unfold diagT diagS at hdiag
            cases hdiag with
            | inl hT => have : (a : Int) - qn.1 = (b : Int) - qn.2 := by omega
                        rw [this]; omega
            | inr hS => have : (a : Int) - qn.1 = -((b : Int) - qn.2) := by omega
                        rw [this]; grind
          have hprod0 : ∀ (L : List Int), (0 : Int) ∈ L → prodInt L = 0 := by
            intro L h0; induction L with
            | nil => cases h0
            | cons x xs ihL =>
              rw [List.mem_cons] at h0
              cases h0 with
              | inl hx => subst hx; simp [prodInt]
              | inr hxs => simp [prodInt, ihL hxs]
          have hdp0 : diagPoly Q a b = 0 := by
            apply hprod0
            exact List.mem_map.mpr ⟨qn, hqn, hfac0⟩
          rw [hdp0, Int.zero_mul]
    -- 2. By `wSum2_diagPoly_monomial`, this equals `wSum2 pA pB (fun a b => (a^2 - b^2)^s)`
    have ⟨_, htop⟩ := wSum2_diagPoly_monomial pA pB (A.length - 1) (B.length - 1) hpA_lt hpB_lt Q
    have heval := htop 0 0 (by omega)
    rw [hzero] at heval
    -- 3. Expand `(a^2 - b^2)^s = ∑_{j=0}^s choose(s, j) * (a^2)^j * (-b^2)^(s-j)`
    have hexp : ∀ a b : Int, (a ^ 2 - b ^ 2) ^ s * (a ^ 0 * b ^ 0) =
        sumInt ((List.range (s + 1)).map (fun j =>
          ((chooseNat s j : Int) * (-1 : Int) ^ (s - j)) * (a ^ (2 * j) * b ^ (2 * (s - j))))) := by
      intro a b
      have hsub : a ^ 2 - b ^ 2 = a ^ 2 + (- (b ^ 2)) := by omega
      simp only [Int.pow_zero, Int.mul_one]
      rw [hsub, int_add_pow_eq_binomSum]
      unfold binomSum
      apply congrArg sumInt; apply List.map_congr_left; intro j _
      have hpa : (a ^ 2) ^ j = a ^ (2 * j) := by
        generalize j = t
        induction t with
        | zero => simp
        | succ t iht => rw [Int.pow_succ, iht, Nat.mul_succ, Int.pow_add]
      have hpb : (-(b ^ 2)) ^ (s - j) = (-1 : Int) ^ (s - j) * b ^ (2 * (s - j)) := by
        have h1 : -(b ^ 2) = (-1 : Int) * b ^ 2 := by omega
        rw [h1]
        generalize s - j = t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Int.pow_succ, iht, Int.pow_succ (-1), Nat.mul_succ, Int.pow_add]
          grind
      rw [hpa, hpb]; grind
    have hlin2 : ∀ (l : List Nat) (g : Nat → Int → Int → Int),
        wSum2 pA pB (fun a b => sumInt (l.map (fun j => g j a b))) =
          sumInt (l.map (fun j => wSum2 pA pB (fun a b => g j a b))) := by
      intro l g
      induction l with
      | nil => exact wSum2_zero pA pB (fun _ _ => 0) (fun _ _ _ _ => rfl)
      | cons j js ihj => simp only [List.map_cons, sumInt]; rw [wSum2_add, ihj]
    have hsum_eq :
        wSum2 pA pB (fun a b => (a ^ 2 - b ^ 2) ^ s * (a ^ 0 * b ^ 0)) =
          sumInt ((List.range (s + 1)).map (fun j =>
            ((chooseNat s j : Int) * (-1 : Int) ^ (s - j)) *
            (wSum pA (fun a => a ^ (2 * j)) * wSum pB (fun b => b ^ (2 * (s - j)))))) := by
      have hf : (fun a b => (a ^ 2 - b ^ 2) ^ s * (a ^ 0 * b ^ 0)) =
          (fun a b => sumInt ((List.range (s + 1)).map (fun j =>
            ((chooseNat s j : Int) * (-1 : Int) ^ (s - j)) * (a ^ (2 * j) * b ^ (2 * (s - j)))))) := by
        funext a b; exact hexp a b
      rw [hf, hlin2]
      apply congrArg sumInt; apply List.map_congr_left; intro j _
      rw [wSum2_const_mul, wSum2_sep]
    -- 4. Every term `j ≠ r` vanishes; only `j = r` survives with nonzero value!
    have honly_r :
        sumInt ((List.range (s + 1)).map (fun j =>
          ((chooseNat s j : Int) * (-1 : Int) ^ (s - j)) *
          (wSum pA (fun a => a ^ (2 * j)) * wSum pB (fun b => b ^ (2 * (s - j)))))) =
        ((chooseNat s r : Int) * (-1 : Int) ^ (s - r)) * (vandermonde AI * vandermonde BI) := by
      -- Prove generic single-nonzero-term sum lemma on Nodup lists
      have hsingle : ∀ (l : List Nat) (f : Nat → Int), l.Nodup → r ∈ l →
          (∀ j ∈ l, j ≠ r → f j = 0) → sumInt (l.map f) = f r := by
        intro l f hnd_l hr_in hother
        induction l with
        | nil => cases hr_in
        | cons x xs ihl =>
          rw [List.nodup_cons] at hnd_l
          rw [List.mem_cons] at hr_in
          simp only [List.map_cons, sumInt]
          cases hr_in with
          | inl hxr =>
            subst hxr
            have hrest0 : sumInt (xs.map f) = 0 := by
              have hsum0 : ∀ {m : List Int}, (∀ z ∈ m, z = 0) → sumInt m = 0 := by
                intro m hz; induction m with
                | nil => rfl
                | cons a as iha => simp [sumInt, hz a (List.mem_cons_self ..), iha (fun b hb => hz b (List.mem_cons_of_mem a hb))]
              apply hsum0; intro z hz; rw [List.mem_map] at hz; match hz with
              | ⟨j, hj, hfz⟩ =>
                have hjne : j ≠ r := fun h => hnd_l.1 (h ▸ hj)
                exact hfz ▸ hother j (List.mem_cons_of_mem r hj) hjne
            omega
          | inr hr_xs =>
            have hxne : x ≠ r := fun h => hnd_l.1 (h ▸ hr_xs)
            rw [hother x (List.mem_cons_self ..) hxne, Int.zero_add]
            exact ihl hnd_l.2 hr_xs (fun j hj => hother j (List.mem_cons_of_mem x hj))
      rw [hsingle (List.range (s + 1)) _ List.nodup_range (List.mem_range.mpr (by omega))]
      · rw [← hda, ← hdb, hpA_top, hpB_top]
      · intro j hj hjne
        rw [List.mem_range] at hj
        if hjlt : j < r then
          rw [hpA_lt (2 * j) (by omega), Int.zero_mul, Int.mul_zero]
        else
          rw [hpB_lt (2 * (s - j)) (by omega), Int.mul_zero, Int.mul_zero]
    rw [hsum_eq, honly_r] at heval
    -- 5. Contradiction: `choose(s, r) > 0`, `(-1)^(s-r) ≠ 0`, `vandermonde AI ≠ 0`, `vandermonde BI ≠ 0`!
    have hch_ne : (chooseNat s r : Int) ≠ 0 := by
      have := chooseNat_pos hr_le_s; omega
    have hsign_ne : (-1 : Int) ^ (s - r) ≠ 0 := by
      generalize s - r = t
      induction t with
      | zero => simp
      | succ t iht => rw [Int.pow_succ]; exact Int.mul_ne_zero iht (by omega)
    have hne : ((chooseNat s r : Int) * (-1 : Int) ^ (s - r)) * (vandermonde AI * vandermonde BI) ≠ 0 :=
      Int.mul_ne_zero (Int.mul_ne_zero hch_ne hsign_ne)
        (Int.mul_ne_zero (vandermonde_ne_zero hAI_nd) (vandermonde_ne_zero hBI_nd))
    exact hne heval.symm

/-- **Lemma 2.2 (Inequality):**
    If the diagonals of `Q` cover `A × B` (nonempty Nodup `A, B : List Nat`),
    then `|A| + |B| ≤ 2*|Q| + 2`. -/
theorem grid_diag_cover_le (A B : List Nat) (Q : List Coord)
    (hA_ne : A ≠ []) (hB_ne : B ≠ []) (hA_nd : A.Nodup) (hB_nd : B.Nodup)
    (hcov : ∀ a ∈ A, ∀ b ∈ B, ∃ q ∈ Q, diagT q = diagT (a, b) ∨ diagS q = diagS (a, b)) :
    A.length + B.length ≤ 2 * Q.length + 2 := by
  -- Helper: minimum and maximum of a nonempty Nat list
  have hex_minmax : ∀ (L : List Nat), L ≠ [] →
      ∃ lo hi : Nat, lo ∈ L ∧ hi ∈ L ∧ ∀ x ∈ L, lo ≤ x ∧ x ≤ hi := by
    intro L hne
    induction L with
    | nil => exact absurd rfl hne
    | cons x xs ih =>
      cases xs with
      | nil => exact ⟨x, x, List.mem_cons_self .., List.mem_cons_self .., fun y hy => by simp at hy; omega⟩
      | cons y ys =>
        have ⟨lo, hi, hlo, hhi, hbd⟩ := ih (by simp)
        refine ⟨min x lo, max x hi, ?_, ?_, ?_⟩
        · if h : x ≤ lo then
            rw [Nat.min_eq_left h]; exact List.mem_cons_self ..
          else
            rw [Nat.min_eq_right (by omega)]; exact List.mem_cons_of_mem x hlo
        · if h : hi ≤ x then
            rw [Nat.max_eq_left h]; exact List.mem_cons_self ..
          else
            rw [Nat.max_eq_right (by omega)]; exact List.mem_cons_of_mem x hhi
        · intro z hz
          rw [List.mem_cons] at hz
          cases hz with
          | inl hzx => subst hzx; omega
          | inr hzs => have := hbd z hzs; omega
  -- Case 1: `|A| = 1`
  if hA1 : A.length ≤ 1 then
    cases A with
    | nil => exact absurd rfl hA_ne
    | cons a₀ as =>
      have hB_le : B.length ≤ 2 * Q.length := by
        let hits := Q.map (fun q => ((a₀ : Int) + diagT q).toNat) ++
                    Q.map (fun q => (diagS q - (a₀ : Int)).toNat)
        have hsub : ∀ b ∈ B, b ∈ hits := by
          intro b hb
          match hcov a₀ (List.mem_cons_self ..) b hb with
          | ⟨q, hq, hdiag⟩ =>
            rw [List.mem_append]
            cases hdiag with
            | inl hT =>
              left; exact List.mem_map.mpr ⟨q, hq, by unfold diagT at hT ⊢; omega⟩
            | inr hS =>
              right; exact List.mem_map.mpr ⟨q, hq, by unfold diagS at hS ⊢; omega⟩
        have hle := nodup_length_le_of_subset hB_nd hsub
        simp only [hits, List.length_append, List.length_map] at hle
        omega
      omega
  else if hB1 : B.length ≤ 1 then
    cases B with
    | nil => exact absurd rfl hB_ne
    | cons b₀ bs =>
      have hA_le : A.length ≤ 2 * Q.length := by
        let hits := Q.map (fun q => ((b₀ : Int) - diagT q).toNat) ++
                    Q.map (fun q => (diagS q - (b₀ : Int)).toNat)
        have hsub : ∀ a ∈ A, a ∈ hits := by
          intro a ha
          match hcov a ha b₀ (List.mem_cons_self ..) with
          | ⟨q, hq, hdiag⟩ =>
            rw [List.mem_append]
            cases hdiag with
            | inl hT =>
              left; exact List.mem_map.mpr ⟨q, hq, by unfold diagT at hT ⊢; omega⟩
            | inr hS =>
              right; exact List.mem_map.mpr ⟨q, hq, by unfold diagS at hS ⊢; omega⟩
        have hle := nodup_length_le_of_subset hA_nd hsub
        simp only [hits, List.length_append, List.length_map] at hle
        omega
      omega
  else
    -- Case 2: `|A| ≥ 2` and `|B| ≥ 2`. Take boundary `Bd` of `A × B` (`2|A| + 2|B| - 4` points);
    -- each queen's T-diagonal hits `Bd` in ≤ 2 points and S-diagonal hits `Bd` in ≤ 2 points!
    have ⟨a₀, a₁, ha₀, ha₁, hAbd⟩ := hex_minmax A hA_ne
    have ⟨b₀, b₁, hb₀, hb₁, hBbd⟩ := hex_minmax B hB_ne
    have ha_lt : a₀ < a₁ := by
      if heq : a₀ = a₁ then
        exfalso
        have hsub : ∀ x ∈ A, x ∈ [a₀] := by
          intro x hx; have := hAbd x hx; simp only [List.mem_singleton]; omega
        have hle := nodup_length_le_of_subset hA_nd hsub
        simp at hle; omega
      else
        have := hAbd a₁ ha₁; omega
    have hb_lt : b₀ < b₁ := by
      if heq : b₀ = b₁ then
        exfalso
        have hsub : ∀ y ∈ B, y ∈ [b₀] := by
          intro y hy; have := hBbd y hy; simp only [List.mem_singleton]; omega
        have hle := nodup_length_le_of_subset hB_nd hsub
        simp at hle; omega
      else
        have := hBbd b₁ hb₁; omega
    let A_int := A.filter (fun x => decide (x ≠ a₀ ∧ x ≠ a₁))
    let Bd : List Coord :=
      B.map (fun y => (a₀, y)) ++ B.map (fun y => (a₁, y)) ++
      A_int.map (fun x => (x, b₀)) ++ A_int.map (fun x => (x, b₁))
    have hAint_len : A_int.length + 2 = A.length := by
      let A_end := A.filter (fun x => !(decide (x ≠ a₀ ∧ x ≠ a₁)))
      have hsp := length_filter_add_not A (fun x => decide (x ≠ a₀ ∧ x ≠ a₁))
      have hend_eq : A_end.length = 2 := by
        have hnd2 : ([a₀, a₁] : List Nat).Nodup := by simp [Nat.ne_of_lt ha_lt]
        apply nodup_filter_length_eq (hA_nd.filter _) hnd2
        intro x
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
          List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · intro ⟨_, hnot⟩
          by_cases h1 : x = a₀
          · exact Or.inl h1
          · by_cases h2 : x = a₁
            · exact Or.inr h2
            · exact absurd ⟨h1, h2⟩ hnot
        · intro h
          cases h with
          | inl h1 => subst h1; exact ⟨ha₀, fun h => h.1 rfl⟩
          | inr h2 => subst h2; exact ⟨ha₁, fun h => h.2 rfl⟩
      dsimp only [A_end, A_int] at hend_eq hsp ⊢
      omega
    have hBd_nd : Bd.Nodup := by
      have h1 : (B.map (fun y => (a₀, y))).Nodup := nodup_map_of_inj hB_nd (fun _ _ _ _ h => by injection h)
      have h2 : (B.map (fun y => (a₁, y))).Nodup := nodup_map_of_inj hB_nd (fun _ _ _ _ h => by injection h)
      have h3 : (A_int.map (fun x => (x, b₀))).Nodup := nodup_map_of_inj (hA_nd.filter _) (fun _ _ _ _ h => by injection h)
      have h4 : (A_int.map (fun x => (x, b₁))).Nodup := nodup_map_of_inj (hA_nd.filter _) (fun _ _ _ _ h => by injection h)
      unfold Bd
      rw [List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩
      · intro p hp q hq heq; subst heq
        rw [List.mem_map] at hp hq
        match hp, hq with
        | ⟨_, _, h1'⟩, ⟨_, _, h2'⟩ =>
          have := h1'.trans h2'.symm; injection this with hx _; omega
      · intro p hp q hq heq; subst heq
        rw [List.mem_append, List.mem_map, List.mem_map] at hp
        rw [List.mem_map] at hq
        match hq with
        | ⟨x, hx, hxq⟩ =>
          simp only [A_int, List.mem_filter, decide_eq_true_eq] at hx
          cases hp with
          | inl h => match h with | ⟨_, _, h1'⟩ => have := h1'.trans hxq.symm; injection this with hx' _; omega
          | inr h => match h with | ⟨_, _, h1'⟩ => have := h1'.trans hxq.symm; injection this with hx' _; omega
      · intro p hp q hq heq; subst heq
        rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map] at hp
        rw [List.mem_map] at hq
        match hq with
        | ⟨x, hx, hxq⟩ =>
          simp only [A_int, List.mem_filter, decide_eq_true_eq] at hx
          cases hp with
          | inl h => cases h with
            | inl h' => match h' with | ⟨_, _, h1'⟩ => have := h1'.trans hxq.symm; injection this with hx' _; omega
            | inr h' => match h' with | ⟨_, _, h1'⟩ => have := h1'.trans hxq.symm; injection this with hx' _; omega
          | inr h => match h with | ⟨_, _, h1'⟩ => have := h1'.trans hxq.symm; injection this with _ hy'; omega
    have hBd_len : Bd.length + 4 = 2 * A.length + 2 * B.length := by
      simp only [Bd, List.length_append, List.length_map]
      omega
    -- Every `p ∈ Bd` lies in `[a₀, a₁] × [b₀, b₁]` on its boundary and in `A × B`,
    -- so every `q ∈ Q` hits at most 4 points of `Bd` (2 on T-diag, 2 on S-diag)!
    have hBd_in : ∀ p ∈ Bd, p.1 ∈ A ∧ p.2 ∈ B ∧ a₀ ≤ p.1 ∧ p.1 ≤ a₁ ∧ b₀ ≤ p.2 ∧ p.2 ≤ b₁ ∧
        (p.1 = a₀ ∨ p.1 = a₁ ∨ p.2 = b₀ ∨ p.2 = b₁) := by
      intro p hp
      simp only [Bd, List.mem_append, List.mem_map] at hp
      cases hp with
      | inl h1 => cases h1 with
        | inl h2 => cases h2 with
          | inl h =>
            match h with
            | ⟨y, hy, heq⟩ => subst heq; have := hBbd y hy; exact ⟨ha₀, hy, by omega, by omega, this.1, this.2, Or.inl rfl⟩
          | inr h =>
            match h with
            | ⟨y, hy, heq⟩ => subst heq; have := hBbd y hy; exact ⟨ha₁, hy, by omega, by omega, this.1, this.2, Or.inr (Or.inl rfl)⟩
        | inr h =>
          match h with
          | ⟨x, hx, heq⟩ =>
            simp only [A_int, List.mem_filter] at hx
            subst heq; have := hAbd x hx.1; exact ⟨hx.1, hb₀, this.1, this.2, by omega, by omega, Or.inr (Or.inr (Or.inl rfl))⟩
      | inr h =>
        match h with
        | ⟨x, hx, heq⟩ =>
          simp only [A_int, List.mem_filter] at hx
          subst heq; have := hAbd x hx.1; exact ⟨hx.1, hb₁, this.1, this.2, by omega, by omega, Or.inr (Or.inr (Or.inr rfl))⟩
    -- Build explicit upper-bound list of ≤ 4 points hit by `q` on `Bd`
    let hit4 (q : Coord) : List Coord :=
      let t := diagT q
      let s := diagS q
      let xT1 : Int := max (a₀ : Int) ((b₀ : Int) - t)
      let xT2 : Int := min (a₁ : Int) ((b₁ : Int) - t)
      let xS1 : Int := max (a₀ : Int) (s - (b₁ : Int))
      let xS2 : Int := min (a₁ : Int) (s - (b₀ : Int))
      [(xT1.toNat, (xT1 + t).toNat), (xT2.toNat, (xT2 + t).toNat),
       (xS1.toNat, (s - xS1).toNat), (xS2.toNat, (s - xS2).toNat)]
    let allHits : List Coord := Q.flatMap hit4
    have hsub_Bd : ∀ p ∈ Bd, p ∈ allHits := by
      intro p hp
      have ⟨hpA, hpB, hx1, hx2, hy1, hy2, hside⟩ := hBd_in p hp
      match hcov p.1 hpA p.2 hpB with
      | ⟨q, hq, hdiag⟩ =>
        rw [List.mem_flatMap]
        refine ⟨q, hq, ?_⟩
        dsimp only [hit4]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        cases hdiag with
        | inl hT =>
          unfold diagT at hT
          have hc : (p.1 : Int) = max (a₀ : Int) ((b₀ : Int) - diagT q) ∨
                    (p.1 : Int) = min (a₁ : Int) ((b₁ : Int) - diagT q) := by
            unfold diagT
            cases hside with
            | inl ha => left; omega
            | inr h2 => cases h2 with
              | inl hb => right; omega
              | inr h3 => cases h3 with | inl hc' => left; omega | inr hd' => right; omega
          cases hc with
          | inl h1 => left; exact Prod.ext (by omega) (by unfold diagT at *; omega)
          | inr h2 => right; left; exact Prod.ext (by omega) (by unfold diagT at *; omega)
        | inr hS =>
          unfold diagS at hS
          have hc : (p.1 : Int) = max (a₀ : Int) (diagS q - (b₁ : Int)) ∨
                    (p.1 : Int) = min (a₁ : Int) (diagS q - (b₀ : Int)) := by
            unfold diagS
            cases hside with
            | inl ha => left; omega
            | inr h2 => cases h2 with
              | inl hb => right; omega
              | inr h3 => cases h3 with | inl hc' => right; omega | inr hd' => left; omega
          cases hc with
          | inl h1 => right; right; left; exact Prod.ext (by omega) (by unfold diagS at *; omega)
          | inr h2 => right; right; right; exact Prod.ext (by omega) (by unfold diagS at *; omega)
    have hlen_allHits : allHits.length = 4 * Q.length := by
      have hfm : ∀ L : List Coord, (L.flatMap hit4).length = 4 * L.length := by
        intro L; induction L with
        | nil => simp
        | cons q qs ihq =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have : (hit4 q).length = 4 := rfl
          omega
      exact hfm Q
    have hBd_le := nodup_length_le_of_subset hBd_nd hsub_Bd
    omega

/-! ### Theorem 2.3: Non-orthodox colour split and orthodox margin axes on `Q_(4m-1)` -/

def isOrthodox {n k : Nat} (D : DomSet n k) : Prop :=
  ((∀ y < n, y % 2 = 0 → occRow D y) ∨ (∀ y < n, y % 2 = 1 → occRow D y)) ∧
  ((∀ x < n, x % 2 = 0 → occCol D x) ∨ (∀ x < n, x % 2 = 1 → occCol D x))

def queensOfColor {n k : Nat} (D : DomSet n k) (p : Nat) : List Coord :=
  D.queens.filter (fun q => decide (sqColor q = p))

theorem queensOfColor_sum {n k : Nat} (D : DomSet n k) :
    (queensOfColor D 0).length + (queensOfColor D 1).length = k := by
  unfold queensOfColor
  have h1 : D.queens.filter (fun q => decide (sqColor q = 1)) =
      D.queens.filter (fun q => !(decide (sqColor q = 0))) :=
    List.filter_congr (fun q _ => decide_sqColor_eq_one q)
  rw [h1, length_filter_add_not, D.card]

/-- **Theorem 2.3 (Non-orthodox colour split on `Q_(4m-1)`):**
    For `m ≥ 2` and any non-orthodox `2m`-queen dominating set `D` of `Q_(4m-1)`:
      1. `m - 1 ≤ z₀ ∧ z₀ ≤ m + 1`, where `z₀ = |queensOfColor D 0|`.
      2. If `dR D + dC D > 2` OR (`dR D + dC D = 2` and `dR D ≠ dC D`), then `z₀ = m`. -/
theorem nonorthodox_color_split {m : Nat} (hm : 2 ≤ m)
    (D : DomSet (4 * m - 1) (2 * m)) (hno : ¬ isOrthodox D) :
    (m - 1 ≤ (queensOfColor D 0).length ∧ (queensOfColor D 0).length ≤ m + 1) ∧
    ((dR D + dC D > 2 ∨ (dR D + dC D = 2 ∧ dR D ≠ dC D)) → (queensOfColor D 0).length = m) := by
  let n := 4 * m - 1
  let k := 2 * m
  let C₀ := (emptyCols D).filter (fun x => decide (x % 2 = 0))
  let C₁ := (emptyCols D).filter (fun x => decide (x % 2 = 1))
  let R₀ := (emptyRows D).filter (fun y => decide (y % 2 = 0))
  let R₁ := (emptyRows D).filter (fun y => decide (y % 2 = 1))
  have hC_sum : C₀.length + C₁.length = (emptyCols D).length := by
    have h1 : C₁ = (emptyCols D).filter (fun x => !(decide (x % 2 = 0))) :=
      List.filter_congr (fun x _ => by by_cases h : x % 2 = 0 <;> simp [h] <;> omega)
    rw [h1]; exact length_filter_add_not _ _
  have hR_sum : R₀.length + R₁.length = (emptyRows D).length := by
    have h1 : R₁ = (emptyRows D).filter (fun y => !(decide (y % 2 = 0))) :=
      List.filter_congr (fun y _ => by by_cases h : y % 2 = 0 <;> simp [h] <;> omega)
    rw [h1]; exact length_filter_add_not _ _
  have heC : (emptyCols D).length = 2 * m - 1 + dC D := by
    have h1 := emptyCols_length D; have h2 := occCols_le_k D; unfold dC; omega
  have heR : (emptyRows D).length = 2 * m - 1 + dR D := by
    have h1 := emptyRows_length D; have h2 := occRows_le_k D; unfold dR; omega
  have hC_nd : (emptyCols D).Nodup := List.nodup_range.filter _
  have hR_nd : (emptyRows D).Nodup := List.nodup_range.filter _
  -- Diagonal coverage of monochromatic empty-line grids by `queensOfColor D p`
  have hcov_grid : ∀ (p : Nat) (A B : List Nat),
      (∀ a ∈ A, a ∈ emptyCols D) → (∀ b ∈ B, b ∈ emptyRows D) →
      (∀ a ∈ A, ∀ b ∈ B, (a + b) % 2 = p) →
      ∀ a ∈ A, ∀ b ∈ B, ∃ q ∈ queensOfColor D p, diagT q = diagT (a, b) ∨ diagS q = diagS (a, b) := by
    intro p A B hA hB hcol a ha b hb
    have ha' := hA a ha; have hb' := hB b hb
    simp only [emptyCols, emptyRows, List.mem_filter, List.mem_range, Bool.not_eq_true',
      decide_eq_false_iff_not] at ha' hb'
    have hcov := empty_intersection_diag_covered D ha'.1 hb'.1 ha'.2 hb'.2
    have hpc := hcol a ha b hb
    cases hcov with
    | inl hT =>
      match hT with
      | ⟨q, hq, hqt⟩ =>
        refine ⟨q, ?_, Or.inl hqt⟩
        simp only [queensOfColor, List.mem_filter, decide_eq_true_eq]
        refine ⟨hq, ?_⟩
        have h1 := intColor_diagT q; have h2 := intColor_diagT (a, b)
        unfold sqColor at h1 h2 ⊢; rw [hqt] at h1; omega
    | inr hS =>
      match hS with
      | ⟨q, hq, hqs⟩ =>
        refine ⟨q, ?_, Or.inr hqs⟩
        simp only [queensOfColor, List.mem_filter, decide_eq_true_eq]
        refine ⟨hq, ?_⟩
        have h1 := intColor_diagS q; have h2 := intColor_diagS (a, b)
        unfold sqColor at h1 h2 ⊢; rw [hqs] at h1; omega
  -- Helper: single-line coverage gives `|B| ≤ 2 * |queensOfColor D p|` (and symmetrically for `A`)
  have hline_col : ∀ (p x₀ : Nat) (B : List Nat),
      B.Nodup → x₀ ∈ emptyCols D → (∀ b ∈ B, b ∈ emptyRows D) → (∀ b ∈ B, (x₀ + b) % 2 = p) →
      B.length ≤ 2 * (queensOfColor D p).length := by
    intro p x₀ B hBnd hx₀ hB hcol
    let Q := queensOfColor D p
    let hits := Q.map (fun q => ((x₀ : Int) + diagT q).toNat) ++
                Q.map (fun q => (diagS q - (x₀ : Int)).toNat)
    have hsub : ∀ b ∈ B, b ∈ hits := by
      intro b hb
      match hcov_grid p [x₀] B (fun _ h => by simp at h; subst h; exact hx₀) hB
          (fun _ h b' hb' => by simp at h; subst h; exact hcol b' hb') x₀ (List.mem_cons_self ..) b hb with
      | ⟨q, hq, hdiag⟩ =>
        rw [List.mem_append]
        cases hdiag with
        | inl hT => left; exact List.mem_map.mpr ⟨q, hq, by unfold diagT at hT ⊢; omega⟩
        | inr hS => right; exact List.mem_map.mpr ⟨q, hq, by unfold diagS at hS ⊢; omega⟩
    have hle := nodup_length_le_of_subset hBnd hsub
    simp only [hits, List.length_append, List.length_map] at hle
    dsimp only [Q] at hle
    omega
  have hline_row : ∀ (p y₀ : Nat) (A : List Nat),
      A.Nodup → y₀ ∈ emptyRows D → (∀ a ∈ A, a ∈ emptyCols D) → (∀ a ∈ A, (a + y₀) % 2 = p) →
      A.length ≤ 2 * (queensOfColor D p).length := by
    intro p y₀ A hAnd hy₀ hA hcol
    let Q := queensOfColor D p
    let hits := Q.map (fun q => ((y₀ : Int) - diagT q).toNat) ++
                Q.map (fun q => (diagS q - (y₀ : Int)).toNat)
    have hsub : ∀ a ∈ A, a ∈ hits := by
      intro a ha
      match hcov_grid p A [y₀] hA (fun _ h => by simp at h; subst h; exact hy₀)
          (fun a' ha' _ h => by simp at h; subst h; exact hcol a' ha') a ha y₀ (List.mem_cons_self ..) with
      | ⟨q, hq, hdiag⟩ =>
        rw [List.mem_append]
        cases hdiag with
        | inl hT => left; exact List.mem_map.mpr ⟨q, hq, by unfold diagT at hT ⊢; omega⟩
        | inr hS => right; exact List.mem_map.mpr ⟨q, hq, by unfold diagS at hS ⊢; omega⟩
    have hle := nodup_length_le_of_subset hAnd hsub
    simp only [hits, List.length_append, List.length_map] at hle
    dsimp only [Q] at hle
    omega
  -- Equivalence: `R_p = [] ↔ ∀ y < n, y % 2 = p → occRow D y` (and similarly for `C_p`)
  have hR_nil : ∀ (p : Nat), ((emptyRows D).filter (fun y => decide (y % 2 = p)) = []) →
      ∀ y < 4 * m - 1, y % 2 = p → occRow D y := by
    intro p hnil y hy hmod
    rw [List.filter_eq_nil_iff] at hnil
    by_cases hocc : occRow D y
    · exact hocc
    · exfalso
      have hmem : y ∈ emptyRows D := by
        simp only [emptyRows, List.mem_filter, List.mem_range, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact ⟨hy, hocc⟩
      have hne := hnil y hmem
      simp [hmod] at hne
  have hC_nil : ∀ (p : Nat), ((emptyCols D).filter (fun x => decide (x % 2 = p)) = []) →
      ∀ x < 4 * m - 1, x % 2 = p → occCol D x := by
    intro p hnil x hx hmod
    rw [List.filter_eq_nil_iff] at hnil
    by_cases hocc : occCol D x
    · exact hocc
    · exfalso
      have hmem : x ∈ emptyCols D := by
        simp only [emptyCols, List.mem_filter, List.mem_range, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact ⟨hx, hocc⟩
      have hne := hnil x hmem
      simp [hmod] at hne
  have hz_sum := queensOfColor_sum D
  -- Helper for the one-parity-empty-on-an-axis case: forces `z₀ = m`!
  have hboth_ge_m_of_one_empty :
      (C₀ = [] ∨ C₁ = [] ∨ R₀ = [] ∨ R₁ = []) → (queensOfColor D 0).length = m := by
    intro hone
    have hCne_of_Rnil : (R₀ = [] ∨ R₁ = []) → C₀ ≠ [] ∧ C₁ ≠ [] := by
      intro hR
      constructor
      · intro hC0
        apply hno
        refine ⟨?_, Or.inl (hC_nil 0 hC0)⟩
        cases hR with
        | inl h => exact Or.inl (hR_nil 0 h)
        | inr h => exact Or.inr (hR_nil 1 h)
      · intro hC1
        apply hno
        refine ⟨?_, Or.inr (hC_nil 1 hC1)⟩
        cases hR with
        | inl h => exact Or.inl (hR_nil 0 h)
        | inr h => exact Or.inr (hR_nil 1 h)
    have hRne_of_Cnil : (C₀ = [] ∨ C₁ = []) → R₀ ≠ [] ∧ R₁ ≠ [] := by
      intro hC
      constructor
      · intro hR0
        apply hno
        refine ⟨Or.inl (hR_nil 0 hR0), ?_⟩
        cases hC with
        | inl h => exact Or.inl (hC_nil 0 h)
        | inr h => exact Or.inr (hC_nil 1 h)
      · intro hR1
        apply hno
        refine ⟨Or.inr (hR_nil 1 hR1), ?_⟩
        cases hC with
        | inl h => exact Or.inl (hC_nil 0 h)
        | inr h => exact Or.inr (hC_nil 1 h)
    -- Extract a witness from a nonempty list
    have hex_mem : ∀ {L : List Nat}, L ≠ [] → ∃ x, x ∈ L := by
      intro L h; cases L with | nil => exact absurd rfl h | cons x _ => exact ⟨x, List.mem_cons_self ..⟩
    cases hone with
    | inl hC0 =>
      have ⟨hR0ne, hR1ne⟩ := hRne_of_Cnil (Or.inl hC0)
      have ⟨y₀, hy₀⟩ := hex_mem hR0ne
      have ⟨y₁, hy₁⟩ := hex_mem hR1ne
      simp only [R₀, R₁, List.mem_filter, decide_eq_true_eq] at hy₀ hy₁
      have h1 := hline_row 1 y₀ C₁ (hC_nd.filter _) hy₀.1
        (fun a ha => (List.mem_filter.mp ha).1)
        (fun a ha => by simp only [C₁, List.mem_filter, decide_eq_true_eq] at ha; omega)
      have h0 := hline_row 0 y₁ C₁ (hC_nd.filter _) hy₁.1
        (fun a ha => (List.mem_filter.mp ha).1)
        (fun a ha => by simp only [C₁, List.mem_filter, decide_eq_true_eq] at ha; omega)
      have hC0len : C₀.length = 0 := by simp [hC0]
      omega
    | inr h2 => cases h2 with
      | inl hC1 =>
        have ⟨hR0ne, hR1ne⟩ := hRne_of_Cnil (Or.inr hC1)
        have ⟨y₀, hy₀⟩ := hex_mem hR0ne
        have ⟨y₁, hy₁⟩ := hex_mem hR1ne
        simp only [R₀, R₁, List.mem_filter, decide_eq_true_eq] at hy₀ hy₁
        have h0 := hline_row 0 y₀ C₀ (hC_nd.filter _) hy₀.1
          (fun a ha => (List.mem_filter.mp ha).1)
          (fun a ha => by simp only [C₀, List.mem_filter, decide_eq_true_eq] at ha; omega)
        have h1 := hline_row 1 y₁ C₀ (hC_nd.filter _) hy₁.1
          (fun a ha => (List.mem_filter.mp ha).1)
          (fun a ha => by simp only [C₀, List.mem_filter, decide_eq_true_eq] at ha; omega)
        have hC1len : C₁.length = 0 := by simp [hC1]
        omega
      | inr h3 => cases h3 with
        | inl hR0 =>
          have ⟨hC0ne, hC1ne⟩ := hCne_of_Rnil (Or.inl hR0)
          have ⟨x₀, hx₀⟩ := hex_mem hC0ne
          have ⟨x₁, hx₁⟩ := hex_mem hC1ne
          simp only [C₀, C₁, List.mem_filter, decide_eq_true_eq] at hx₀ hx₁
          have h1 := hline_col 1 x₀ R₁ (hR_nd.filter _) hx₀.1
            (fun b hb => (List.mem_filter.mp hb).1)
            (fun b hb => by simp only [R₁, List.mem_filter, decide_eq_true_eq] at hb; omega)
          have h0 := hline_col 0 x₁ R₁ (hR_nd.filter _) hx₁.1
            (fun b hb => (List.mem_filter.mp hb).1)
            (fun b hb => by simp only [R₁, List.mem_filter, decide_eq_true_eq] at hb; omega)
          have hR0len : R₀.length = 0 := by simp [hR0]
          omega
        | inr hR1 =>
          have ⟨hC0ne, hC1ne⟩ := hCne_of_Rnil (Or.inr hR1)
          have ⟨x₀, hx₀⟩ := hex_mem hC0ne
          have ⟨x₁, hx₁⟩ := hex_mem hC1ne
          simp only [C₀, C₁, List.mem_filter, decide_eq_true_eq] at hx₀ hx₁
          have h0 := hline_col 0 x₀ R₀ (hR_nd.filter _) hx₀.1
            (fun b hb => (List.mem_filter.mp hb).1)
            (fun b hb => by simp only [R₀, List.mem_filter, decide_eq_true_eq] at hb; omega)
          have h1 := hline_col 1 x₁ R₀ (hR_nd.filter _) hx₁.1
            (fun b hb => (List.mem_filter.mp hb).1)
            (fun b hb => by simp only [R₀, List.mem_filter, decide_eq_true_eq] at hb; omega)
          have hR1len : R₁.length = 0 := by simp [hR1]
          omega
  -- Now split on whether any of C₀, C₁, R₀, R₁ is empty vs all four nonempty!
  by_cases hone : C₀ = [] ∨ C₁ = [] ∨ R₀ = [] ∨ R₁ = []
  · have hzm := hboth_ge_m_of_one_empty hone
    exact ⟨by omega, fun _ => hzm⟩
  · have hC0ne : C₀ ≠ [] := fun h => hone (Or.inl h)
    have hC1ne : C₁ ≠ [] := fun h => hone (Or.inr (Or.inl h))
    have hR0ne : R₀ ≠ [] := fun h => hone (Or.inr (Or.inr (Or.inl h)))
    have hR1ne : R₁ ≠ [] := fun h => hone (Or.inr (Or.inr (Or.inr h)))
    have h00_cov := hcov_grid 0 C₀ R₀
      (fun a ha => (List.mem_filter.mp ha).1) (fun b hb => (List.mem_filter.mp hb).1)
      (fun a ha b hb => by simp only [C₀, R₀, List.mem_filter, decide_eq_true_eq] at ha hb; omega)
    have h11_cov := hcov_grid 0 C₁ R₁
      (fun a ha => (List.mem_filter.mp ha).1) (fun b hb => (List.mem_filter.mp hb).1)
      (fun a ha b hb => by simp only [C₁, R₁, List.mem_filter, decide_eq_true_eq] at ha hb; omega)
    have h01_cov := hcov_grid 1 C₀ R₁
      (fun a ha => (List.mem_filter.mp ha).1) (fun b hb => (List.mem_filter.mp hb).1)
      (fun a ha b hb => by simp only [C₀, R₁, List.mem_filter, decide_eq_true_eq] at ha hb; omega)
    have h10_cov := hcov_grid 1 C₁ R₀
      (fun a ha => (List.mem_filter.mp ha).1) (fun b hb => (List.mem_filter.mp hb).1)
      (fun a ha b hb => by simp only [C₁, R₀, List.mem_filter, decide_eq_true_eq] at ha hb; omega)
    have hle00 := grid_diag_cover_le C₀ R₀ (queensOfColor D 0) hC0ne hR0ne (hC_nd.filter _) (hR_nd.filter _) h00_cov
    have hle11 := grid_diag_cover_le C₁ R₁ (queensOfColor D 0) hC1ne hR1ne (hC_nd.filter _) (hR_nd.filter _) h11_cov
    have hle01 := grid_diag_cover_le C₀ R₁ (queensOfColor D 1) hC0ne hR1ne (hC_nd.filter _) (hR_nd.filter _) h01_cov
    have hle10 := grid_diag_cover_le C₁ R₀ (queensOfColor D 1) hC1ne hR0ne (hC_nd.filter _) (hR_nd.filter _) h10_cov
    constructor
    · omega
    · intro hcond
      cases hcond with
      | inl hgt2 => omega
      | inr hpair =>
        have ⟨heq2, hne⟩ := hpair
        -- If `z₀ < m`, then `z₀ = m - 1`, forcing equalities on BOTH `C₀×R₀` and `C₁×R₁`!
        have hz0_ge : m ≤ (queensOfColor D 0).length := by
          if hlt : (queensOfColor D 0).length < m then
            exfalso
            have heq00 : C₀.length + R₀.length = 2 * (queensOfColor D 0).length + 2 := by omega
            have heq11 : C₁.length + R₁.length = 2 * (queensOfColor D 0).length + 2 := by omega
            have ⟨hC0ev, hR0ev⟩ := grid_diag_cover_eq_even C₀ R₀ (queensOfColor D 0)
              hC0ne hR0ne (hC_nd.filter _) (hR_nd.filter _) h00_cov heq00
            have ⟨hC1ev, hR1ev⟩ := grid_diag_cover_eq_even C₁ R₁ (queensOfColor D 0)
              hC1ne hR1ne (hC_nd.filter _) (hR_nd.filter _) h11_cov heq11
            -- Now `|C₀| + |C₁| = 2m - 1 + dC` is even -> `dC` is odd, and `dR` is odd -> `dR = dC = 1`!
            omega
          else omega
        have hz1_ge : m ≤ (queensOfColor D 1).length := by
          if hlt : (queensOfColor D 1).length < m then
            exfalso
            have heq01 : C₀.length + R₁.length = 2 * (queensOfColor D 1).length + 2 := by omega
            have heq10 : C₁.length + R₀.length = 2 * (queensOfColor D 1).length + 2 := by omega
            have ⟨hC0ev, hR1ev⟩ := grid_diag_cover_eq_even C₀ R₁ (queensOfColor D 1)
              hC0ne hR1ne (hC_nd.filter _) (hR_nd.filter _) h01_cov heq01
            have ⟨hC1ev, hR0ev⟩ := grid_diag_cover_eq_even C₁ R₀ (queensOfColor D 1)
              hC1ne hR0ne (hC_nd.filter _) (hR_nd.filter _) h10_cov heq10
            omega
          else omega
        omega

/-- **Orthodox margin-axis necessity (`ORTHO_AXIS = {(0,0),(0,2),(2,0),(1,1)}`):**
    On `Q_(4m-1)` (`m ≥ 2`), if `D` is an orthodox `2m`-queen cover with frame `F`,
    then both `(F.ml, F.mr)` and `(F.mb, F.mt)` lie in `{(0,0), (0,2), (2,0), (1,1)}`. -/
def isOrthoAxis (ml mr : Nat) : Prop :=
  (ml = 0 ∧ mr = 0) ∨ (ml = 0 ∧ mr = 2) ∨ (ml = 2 ∧ mr = 0) ∨ (ml = 1 ∧ mr = 1)

theorem ortho_axis_necessary {m : Nat} (hm : 2 ≤ m)
    (D : DomSet (4 * m - 1) (2 * m)) (F : Frame D) (hortho : isOrthodox D) :
    isOrthoAxis F.ml F.mr ∧ isOrthoAxis F.mb F.mt := by
  have hab := F.hab; have hbn := F.hbn; have hcd := F.hcd; have hdn := F.hdn
  -- Generic 1D axis lemma: if `occ` has `≤ 2m` elements in `[0, 4m-2]`, and occupies either
  -- all `2m` evens or all `2m-1` odds, then outermost empty indices `lo < hi` have margins in `ORTHO_AXIS`.
  have haxis : ∀ (L : List Nat) (lo hi : Nat),
      L.Nodup → L.length ≤ 2 * m →
      lo < hi → hi < 4 * m - 1 →
      lo ∉ L → hi ∉ L →
      (∀ i < lo, i ∈ L) → (∀ i, hi < i → i < 4 * m - 1 → i ∈ L) →
      ((∀ i < 4 * m - 1, i % 2 = 0 → i ∈ L) ∨ (∀ i < 4 * m - 1, i % 2 = 1 → i ∈ L)) →
      isOrthoAxis lo (4 * m - 1 - 1 - hi) := by
    intro L lo hi hnd hlen hlt hhi hlo hhi_n hleft hright hor
    cases hor with
    | inl hev =>
      -- All `2m` evens `{0, 2, ..., 4m-2}` are in `L`! Since `|L| ≤ 2m`, `L` contains NO odd index!
      have hno_odd : ∀ i < 4 * m - 1, i % 2 = 1 → i ∉ L := by
        intro i hi_lt hi_odd hi_in
        let evs := (List.range (2 * m)).map (fun j => 2 * j)
        have hnd_e : (i :: evs).Nodup := by
          rw [List.nodup_cons]
          refine ⟨?_, nodup_map_of_inj List.nodup_range (fun _ _ _ _ h => by omega)⟩
          intro hm'; rw [List.mem_map] at hm'; match hm' with | ⟨j, _, hj⟩ => omega
        have hsub : ∀ x ∈ i :: evs, x ∈ L := by
          intro x hx; rw [List.mem_cons] at hx
          cases hx with
          | inl h => subst h; exact hi_in
          | inr h =>
            rw [List.mem_map] at h; match h with
            | ⟨j, hj, hx2⟩ => rw [List.mem_range] at hj; exact hev x (by omega) (by omega)
        have hle := nodup_length_le_of_subset hnd_e hsub
        simp only [evs, List.length_cons, List.length_map, List.length_range] at hle
        omega
      -- `0 ∈ L`, `1 ∉ L` -> `lo = 1`; `4m-2 ∈ L`, `4m-3 ∉ L` -> `hi = 4m-3` -> `(1, 1)`!
      have h0 : 0 ∈ L := hev 0 (by omega) rfl
      have h1 : 1 ∉ L := hno_odd 1 (by omega) rfl
      have hlast : 4 * m - 2 ∈ L := hev (4 * m - 2) (by omega) (by omega)
      have hprev : 4 * m - 3 ∉ L := hno_odd (4 * m - 3) (by omega) (by omega)
      have hlo_eq : lo = 1 := by
        have hge : 1 ≤ lo := by if h : lo = 0 then exact absurd (h ▸ h0) hlo else omega
        have hle' : lo ≤ 1 := by if h : 1 < lo then exact absurd (hleft 1 h) h1 else omega
        omega
      have hhi_eq : hi = 4 * m - 3 := by
        have hle' : hi ≤ 4 * m - 3 := by
          if h : hi = 4 * m - 2 then exact absurd (h ▸ hlast) hhi_n else omega
        have hge : 4 * m - 3 ≤ hi := by
          if h : hi < 4 * m - 3 then exact absurd (hright (4 * m - 3) h (by omega)) hprev else omega
        omega
      unfold isOrthoAxis; right; right; right; omega
    | inr hodd =>
      -- All `2m - 1` odds `{1, 3, ..., 4m-3}` are in `L`; since `|L| ≤ 2m`, AT MOST ONE even index is in `L`!
      have hatmost1 : ∀ e₁ e₂, e₁ < 4 * m - 1 → e₂ < 4 * m - 1 →
          e₁ % 2 = 0 → e₂ % 2 = 0 → e₁ ∈ L → e₂ ∈ L → e₁ = e₂ := by
        intro e₁ e₂ h1lt h2lt h1ev h2ev h1in h2in
        by_cases heq : e₁ = e₂
        · exact heq
        · exfalso
          let ods := (List.range (2 * m - 1)).map (fun j => 2 * j + 1)
          have hnd_o : (e₁ :: e₂ :: ods).Nodup := by
            rw [List.nodup_cons, List.nodup_cons]
            refine ⟨?_, ?_, nodup_map_of_inj List.nodup_range (fun _ _ _ _ h => by omega)⟩
            · simp only [List.mem_cons, not_or]
              refine ⟨heq, fun hm' => ?_⟩
              rw [List.mem_map] at hm'; match hm' with | ⟨j, _, hj⟩ => omega
            · intro hm'; rw [List.mem_map] at hm'; match hm' with | ⟨j, _, hj⟩ => omega
          have hsub : ∀ x ∈ e₁ :: e₂ :: ods, x ∈ L := by
            intro x hx; rw [List.mem_cons, List.mem_cons] at hx
            cases hx with
            | inl h => subst h; exact h1in
            | inr h2 => cases h2 with
              | inl h => subst h; exact h2in
              | inr h =>
                rw [List.mem_map] at h; match h with
                | ⟨j, hj, hx2⟩ => rw [List.mem_range] at hj; exact hodd x (by omega) (by omega)
          have hle := nodup_length_le_of_subset hnd_o hsub
          simp only [ods, List.length_cons, List.length_map, List.length_range] at hle
          omega
      -- `0, 2, 4m-4, 4m-2` are all distinct even indices (`m ≥ 2` => `2 < 4m-2`, `0 < 4m-4`, `0 < 4m-2`)
      have hlo_cases : (lo = 0 ∧ 0 ∉ L) ∨ (lo = 2 ∧ 0 ∈ L) := by
        by_cases h0 : 0 ∈ L
        · right
          have h1 : 1 ∈ L := hodd 1 (by omega) rfl
          have h2 : 2 ∉ L := fun h2in => by
            have := hatmost1 0 2 (by omega) (by omega) rfl rfl h0 h2in; omega
          have hge : 2 ≤ lo := by
            if h : lo = 0 then exact absurd (h ▸ h0) hlo
            else if h' : lo = 1 then exact absurd (h' ▸ h1) hlo
            else omega
          have hle' : lo ≤ 2 := by if h : 2 < lo then exact absurd (hleft 2 h) h2 else omega
          exact ⟨by omega, h0⟩
        · left
          have hle' : lo = 0 := by if h : 0 < lo then exact absurd (hleft 0 h) h0 else omega
          exact ⟨hle', h0⟩
      have hhi_cases : (hi = 4 * m - 2 ∧ 4 * m - 2 ∉ L) ∨ (hi = 4 * m - 4 ∧ 4 * m - 2 ∈ L) := by
        by_cases hlast : 4 * m - 2 ∈ L
        · right
          have hprev1 : 4 * m - 3 ∈ L := hodd (4 * m - 3) (by omega) (by omega)
          have hprev2 : 4 * m - 4 ∉ L := fun hin => by
            have := hatmost1 (4 * m - 4) (4 * m - 2) (by omega) (by omega) (by omega) (by omega) hin hlast; omega
          have hle' : hi ≤ 4 * m - 4 := by
            if h : hi = 4 * m - 2 then exact absurd (h ▸ hlast) hhi_n
            else if h' : hi = 4 * m - 3 then exact absurd (h' ▸ hprev1) hhi_n
            else omega
          have hge : 4 * m - 4 ≤ hi := by
            if h : hi < 4 * m - 4 then exact absurd (hright (4 * m - 4) h (by omega)) hprev2 else omega
          exact ⟨by omega, hlast⟩
        · left
          have hge : hi = 4 * m - 2 := by
            if h : hi < 4 * m - 2 then exact absurd (hright (4 * m - 2) h (by omega)) hlast else omega
          exact ⟨hge, hlast⟩
      unfold isOrthoAxis
      cases hlo_cases with
      | inl hlo0 => cases hhi_cases with
        | inl hhi0 => left; omega
        | inr hhi2 => right; left; omega
      | inr hlo2 => cases hhi_cases with
        | inl hhi0 => right; right; left; omega
        | inr hhi2 =>
          exfalso
          have := hatmost1 0 (4 * m - 2) (by omega) (by omega) rfl (by omega) hlo2.2 hhi2.2
          omega
  constructor
  · exact haxis (occCols D) F.a F.b (nodup_dedup _) (occCols_le_k D) F.hab F.hbn
      (fun h => F.empty_a ((mem_occCols D F.a).mp h))
      (fun h => F.empty_b ((mem_occCols D F.b).mp h))
      (fun x hx => (mem_occCols D x).mpr (F.occ_left x hx))
      (fun x h1 h2 => (mem_occCols D x).mpr (F.occ_right x h1 h2))
      (by
        cases hortho.2 with
        | inl h => exact Or.inl (fun x hx hm' => (mem_occCols D x).mpr (h x hx hm'))
        | inr h => exact Or.inr (fun x hx hm' => (mem_occCols D x).mpr (h x hx hm')))
  · exact haxis (occRows D) F.c F.d (nodup_dedup _) (occRows_le_k D) F.hcd F.hdn
      (fun h => F.empty_c ((mem_occRows D F.c).mp h))
      (fun h => F.empty_d ((mem_occRows D F.d).mp h))
      (fun y hy => (mem_occRows D y).mpr (F.occ_bottom y hy))
      (fun y h1 h2 => (mem_occRows D y).mpr (F.occ_top y h1 h2))
      (by
        cases hortho.1 with
        | inl h => exact Or.inl (fun y hy hm' => (mem_occRows D y).mpr (h y hy hm'))
        | inr h => exact Or.inr (fun y hy hm' => (mem_occRows D y).mpr (h y hy hm')))

#print axioms grid_diag_cover_le
#print axioms grid_diag_cover_eq_even
#print axioms nonorthodox_color_split
#print axioms ortho_axis_necessary

end QueenDom.GridNullstellensatz
