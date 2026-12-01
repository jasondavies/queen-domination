/-
  QueenDom/OddOrthodoxArith.lean

  Shared pure-core arithmetic primitives and soundness lemmas for Priority 4
  (`OddOrthodoxCheckers.lean`):
    - Pure-integer Cauchy-Schwarz inequality (`cauchy_schwarz_nat`),
    - Fast `Nat`-based `mod4N` and `anyStep` stepping search,
    - Symmetric arithmetic progression `symList` with O(1) closed-form
      `symCountN`, `symSumSqN`, `subElemN`, `addElemN`, and band decomposition,
    - Mod-2 and Mod-4 bounded remainder-sum-of-squares checkers (`canSumSqN`,
      `existsPairVecN`, `canSumSqMod4`, `existsPairVecMod4`),
    - Insertion sort `sortInt` + `existsPairVecExcept` for `Q_67` `EE` candidate extraction.
-/

import QueenDom.BoardCore
import QueenDom.EvenOddlineMoments
import QueenDom.OddOrthodoxProfiles

namespace QueenDom.OddOrthodoxArith

open QueenDom.BoardCore
open QueenDom.EvenOddlineMoments
open QueenDom.OddOrthodoxProfiles

/-! ### Pure-integer Cauchy-Schwarz inequality -/

theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    rw [Int.negSucc_mul_negSucc]
    exact Int.natCast_nonneg (n.succ * n.succ)

theorem int_natAbs_sq (x : Int) : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := by
  rw [Int.natCast_mul]
  cases x with
  | ofNat n => rfl
  | negSucc n => exact (Int.negSucc_mul_negSucc n n).symm

theorem cauchy_schwarz_int (xs : List Int) :
    (sumInt xs) * (sumInt xs) ≤ (xs.length : Int) * (sumSqN xs : Int) := by
  induction xs with
  | nil => simp [sumInt, sumSqN, sumNat]
  | cons x ts ih =>
    simp only [sumInt, sumSqN, List.map_cons, sumNat, List.length_cons] at ih ⊢
    let S := sumInt ts
    let Q : Int := (sumNat (ts.map (fun z => z.natAbs * z.natAbs)) : Int)
    let n : Int := (ts.length : Int)
    have hxq : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := int_natAbs_sq x
    have hcast : ((x.natAbs * x.natAbs + sumNat (ts.map (fun z => z.natAbs * z.natAbs)) : Nat) : Int) =
        x * x + Q := by dsimp only [Q]; omega
    rw [hcast]
    have hlhs : (x + S) * (x + S) = x * x + 2 * (x * S) + S * S := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm S x]; omega
    have hrhs : ((ts.length + 1 : Nat) : Int) * (x * x + Q) =
        n * (x * x) + x * x + n * Q + Q := by
      have h1 : ((ts.length + 1 : Nat) : Int) = n + 1 := by dsimp only [n]; omega
      rw [h1, Int.add_mul, Int.mul_add, Int.one_mul]; omega
    change (x + S) * (x + S) ≤ ((ts.length + 1 : Nat) : Int) * (x * x + Q)
    rw [hlhs, hrhs]
    cases hts : ts.length with
    | zero =>
      have hnil : ts = [] := List.eq_nil_of_length_eq_zero hts
      subst hnil
      simp only [S, Q, n, sumInt, List.map_nil, sumNat, List.length_nil]
      omega
    | succ m =>
      have hn_pos : (0 : Int) < n := by dsimp only [n]; omega
      have hsq_ge : 0 ≤ (n * x - S) * (n * x - S) := int_sq_nonneg (n * x - S)
      have hexp : (n * x - S) * (n * x - S) =
          n * (n * (x * x)) - 2 * n * (x * S) + S * S := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have h1 : n * x * (n * x) = n * (n * (x * x)) := by
          rw [Int.mul_assoc, Int.mul_left_comm x n x, ← Int.mul_assoc, Int.mul_assoc]
        have h2 : n * x * S = n * (x * S) := Int.mul_assoc n x S
        have h3 : S * (n * x) = n * (x * S) := by
          rw [Int.mul_comm S (n * x), Int.mul_assoc]
        have h4 : 2 * n * (x * S) = 2 * (n * (x * S)) := Int.mul_assoc 2 n (x * S)
        rw [h1, h2, h3, h4]; omega
      have hih : S * S ≤ n * Q := ih
      have hmul : n * (2 * (x * S)) ≤ n * (n * (x * x) + Q) := by
        have h1 : n * (2 * (x * S)) = 2 * n * (x * S) := by
          rw [← Int.mul_assoc, Int.mul_comm n 2]
        have h2 : n * (n * (x * x) + Q) = n * (n * (x * x)) + n * Q := Int.mul_add n _ Q
        omega
      have hstep : 2 * (x * S) ≤ n * (x * x) + Q := by
        apply Classical.byContradiction
        intro hlt
        have hdiff : 0 < n * (2 * (x * S) - (n * (x * x) + Q)) :=
          Int.mul_pos hn_pos (by omega)
        rw [Int.mul_sub] at hdiff
        omega
      omega

theorem cauchy_schwarz_nat (xs : List Int) :
    (sumInt xs).natAbs * (sumInt xs).natAbs ≤ xs.length * sumSqN xs := by
  have h := cauchy_schwarz_int xs
  rw [← int_natAbs_sq (sumInt xs), ← Int.natCast_mul] at h
  omega

theorem sumInt_natAbs_le (xs : List Int) (ext : Nat) (hbnd : ∀ x ∈ xs, x.natAbs ≤ ext) :
    (sumInt xs).natAbs ≤ xs.length * ext := by
  induction xs with
  | nil => simp [sumInt]
  | cons x ts ih =>
    simp only [sumInt, List.length_cons]
    have hx := hbnd x (List.mem_cons_self ..)
    have hts := ih (fun z hz => hbnd z (List.mem_cons_of_mem x hz))
    have : (x + sumInt ts).natAbs ≤ x.natAbs + (sumInt ts).natAbs := by omega
    have hmul : (ts.length + 1) * ext = ts.length * ext + ext := Nat.succ_mul _ _
    omega

theorem sumSqN_le (xs : List Int) (ext : Nat) (hbnd : ∀ x ∈ xs, x.natAbs ≤ ext) :
    sumSqN xs ≤ xs.length * (ext * ext) := by
  induction xs with
  | nil => simp [sumSqN, sumNat]
  | cons x ts ih =>
    simp only [sumSqN, List.map_cons, sumNat, List.length_cons] at ih ⊢
    have hx := hbnd x (List.mem_cons_self ..)
    have hxsq : x.natAbs * x.natAbs ≤ ext * ext := Nat.mul_le_mul hx hx
    have hts := ih (fun z hz => hbnd z (List.mem_cons_of_mem x hz))
    have hmul : (ts.length + 1) * (ext * ext) = ts.length * (ext * ext) + ext * ext :=
      Nat.succ_mul _ _
    omega

/-! ### Fast `mod4N` and `anyStep` -/

def mod4N : Int → Nat
  | Int.ofNat n => n % 4
  | Int.negSucc n => (3 - n % 4) % 4

theorem mod4N_eq (x : Int) : (mod4N x : Int) = x % 4 := by
  cases x with
  | ofNat n => simp [mod4N]
  | negSucc n => simp [mod4N]; omega

theorem mod4N_lt (x : Int) : mod4N x < 4 := by
  cases x <;> simp [mod4N] <;> omega

def anyStep (step : Int) (f : Int → Bool) : Nat → Int → Bool
  | 0, _ => false
  | n + 1, x => if f x then true else anyStep step f n (x + step)

theorem anyStep_of_step {step : Int} {f : Int → Bool} :
    ∀ (steps : Nat) (lo : Int) (k : Nat),
      k < steps → f (lo + (k : Int) * step) = true →
      anyStep step f steps lo = true
  | 0, _, _, hk, _ => by omega
  | n + 1, lo, 0, _, hf => by
    simp only [anyStep]
    have h0 : lo + ((0 : Nat) : Int) * step = lo := by omega
    rw [h0] at hf
    simp [hf]
  | n + 1, lo, k + 1, hk, hf => by
    simp only [anyStep]
    cases h : f lo
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply anyStep_of_step n (lo + step) k (by omega)
      have heq : lo + step + (k : Int) * step = lo + ((k + 1 : Nat) : Int) * step := by
        have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        rw [h1, Int.add_mul, Int.one_mul]; omega
      rw [heq]; exact hf
    · simp

theorem anyStep_of_mem {step : Int} (hstep : 0 < step) {f : Int → Bool}
    {steps : Nat} {lo x : Int}
    (hlo : lo ≤ x) (hmod : (x - lo) % step = 0)
    (hsteps : ((x - lo) / step).toNat < steps)
    (hf : f x = true) :
    anyStep step f steps lo = true := by
  let k : Nat := ((x - lo) / step).toNat
  apply anyStep_of_step steps lo k hsteps
  have hk_eq : (k : Int) = (x - lo) / step := by
    have hnn : 0 ≤ (x - lo) / step := Int.ediv_nonneg (by omega) (by omega)
    exact Int.toNat_of_nonneg hnn
  have hdiv : (x - lo) / step * step = x - lo := by
    have := Int.ediv_mul_add_emod (x - lo) step
    omega
  have hx : lo + (k : Int) * step = x := by rw [hk_eq, hdiv]; omega
  rw [hx]; exact hf

/-! ### Symmetric arithmetic progressions `symList` and closed-form statistics -/

def symListNat : Nat → List Int
  | 0 => [0]
  | 1 => [-1, 1]
  | n + 2 => -((n + 2 : Nat) : Int) :: ((n + 2 : Nat) : Int) :: symListNat n

def symList (a : Int) : List Int :=
  if a < 0 then [] else symListNat a.toNat

def symCountN (a : Int) : Nat :=
  if a < 0 then 0 else a.toNat + 1

def symSumSqN (a : Int) : Nat :=
  if a < 0 then 0
  else
    let n := a.toNat
    let k := n / 2
    if n % 2 == 0 then (4 * k * (k + 1) * (2 * k + 1)) / 3
    else (2 * (k + 1) * (2 * k + 1) * (2 * k + 3)) / 3

def maxWithPar (lim : Int) (p : Nat) : Int :=
  if lim < 0 then -1
  else if lim.toNat % 2 == p then lim else lim - 1

def inSym (lim : Int) (p : Nat) (x : Int) : Bool :=
  !(lim < 0) && x.natAbs ≤ lim.toNat && x.natAbs % 2 == p

def subElemN (cnt : Nat) (sm : Int) (sq : Nat) (present : Bool) (x : Int) : Nat × Int × Nat :=
  if present then (cnt - 1, sm - x, sq - x.natAbs * x.natAbs) else (cnt, sm, sq)

def addElemN (cnt : Nat) (sm : Int) (sq : Nat) (add : Bool) (x : Int) : Nat × Int × Nat :=
  if add then (cnt + 1, sm + x, sq + x.natAbs * x.natAbs) else (cnt, sm, sq)

theorem mem_symListNat_iff : ∀ (n : Nat) (x : Int),
    x ∈ symListNat n ↔ x.natAbs ≤ n ∧ x.natAbs % 2 = n % 2
  | 0, x => by simp [symListNat]; omega
  | 1, x => by simp [symListNat]; omega
  | n + 2, x => by
    simp only [symListNat, List.mem_cons, mem_symListNat_iff n x]
    omega

theorem nodup_symListNat : ∀ (n : Nat), (symListNat n).Nodup
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    simp only [symListNat, List.nodup_cons, List.mem_cons, mem_symListNat_iff n]
    refine ⟨?_, ?_, nodup_symListNat n⟩ <;> omega

theorem length_symListNat : ∀ (n : Nat), (symListNat n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [symListNat, length_symListNat n]

theorem sumInt_symListNat : ∀ (n : Nat), sumInt (symListNat n) = 0
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [symListNat, sumInt, sumInt_symListNat n]; omega

theorem symSumSq_step_even (k : Nat) :
    (4 * k * (k + 1) * (2 * k + 1)) / 3 + 2 * ((2 * k + 2) * (2 * k + 2)) =
      (4 * (k + 1) * (k + 2) * (2 * (k + 1) + 1)) / 3 := by
  have hdiv : ∀ j : Nat, 3 ∣ 4 * j * (j + 1) * (2 * j + 1) := by
    intro j
    have hmod : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    cases hmod with
    | inl h =>
      have hj : j = 3 * (j / 3) := by omega
      exact ⟨4 * (j / 3) * (j + 1) * (2 * j + 1), by grind⟩
    | inr h1 => cases h1 with
      | inl h =>
        have hj : 2 * j + 1 = 3 * (2 * (j / 3) + 1) := by omega
        exact ⟨4 * j * (j + 1) * (2 * (j / 3) + 1), by grind⟩
      | inr h =>
        have hj : j + 1 = 3 * ((j + 1) / 3) := by omega
        exact ⟨4 * j * ((j + 1) / 3) * (2 * j + 1), by grind⟩
  match hdiv k, hdiv (k + 1) with
  | ⟨q1, hq1⟩, ⟨q2, hq2⟩ =>
    have hmul : 4 * k * (k + 1) * (2 * k + 1) + 6 * ((2 * k + 2) * (2 * k + 2)) =
        4 * (k + 1) * (k + 2) * (2 * (k + 1) + 1) := by grind
    omega

theorem symSumSq_step_odd (k : Nat) :
    (2 * (k + 1) * (2 * k + 1) * (2 * k + 3)) / 3 + 2 * ((2 * k + 3) * (2 * k + 3)) =
      (2 * (k + 2) * (2 * (k + 1) + 1) * (2 * (k + 1) + 3)) / 3 := by
  have hdiv : ∀ j : Nat, 3 ∣ 2 * (j + 1) * (2 * j + 1) * (2 * j + 3) := by
    intro j
    have hmod : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    cases hmod with
    | inl h =>
      have hj : 2 * j + 3 = 3 * (2 * (j / 3) + 1) := by omega
      exact ⟨2 * (j + 1) * (2 * j + 1) * (2 * (j / 3) + 1), by grind⟩
    | inr h1 => cases h1 with
      | inl h =>
        have hj : 2 * j + 1 = 3 * (2 * (j / 3) + 1) := by omega
        exact ⟨2 * (j + 1) * (2 * (j / 3) + 1) * (2 * j + 3), by grind⟩
      | inr h =>
        have hj : j + 1 = 3 * ((j + 1) / 3) := by omega
        exact ⟨2 * ((j + 1) / 3) * (2 * j + 1) * (2 * j + 3), by grind⟩
  match hdiv k, hdiv (k + 1) with
  | ⟨q1, hq1⟩, ⟨q2, hq2⟩ =>
    have hmul : 2 * (k + 1) * (2 * k + 1) * (2 * k + 3) + 6 * ((2 * k + 3) * (2 * k + 3)) =
        2 * (k + 2) * (2 * (k + 1) + 1) * (2 * (k + 1) + 3) := by grind
    omega

theorem sumSqN_symListNat : ∀ (n : Nat),
    sumSqN (symListNat n) =
      if n % 2 == 0 then
        let k := n / 2; (4 * k * (k + 1) * (2 * k + 1)) / 3
      else
        let k := n / 2; (2 * (k + 1) * (2 * k + 1) * (2 * k + 3)) / 3
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih := sumSqN_symListNat n
    simp only [symListNat, sumSqN, List.map_cons, sumNat, Int.natAbs_neg, Int.natAbs_natCast] at ih ⊢
    by_cases hev : n % 2 = 0
    · have h1 : (n % 2 == 0) = true := by simp [hev]
      have h2 : ((n + 2) % 2 == 0) = true := by simp; omega
      simp only [h1, h2, ↓reduceIte] at ih ⊢
      have hk : (n + 2) / 2 = n / 2 + 1 := by omega
      rw [hk, ih]
      have hstep := symSumSq_step_even (n / 2)
      have hn : 2 * (n / 2) + 2 = n + 2 := by omega
      have hadd : n / 2 + 1 + 1 = n / 2 + 2 := by omega
      rw [hn] at hstep; rw [hadd]
      omega
    · have h1 : (n % 2 == 0) = false := by simp; omega
      have h2 : ((n + 2) % 2 == 0) = false := by simp; omega
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      have hk : (n + 2) / 2 = n / 2 + 1 := by omega
      rw [hk, ih]
      have hstep := symSumSq_step_odd (n / 2)
      have hn : n + 2 = 2 * (n / 2) + 3 := by omega
      have hsq : (n + 2) * (n + 2) = (2 * (n / 2) + 3) * (2 * (n / 2) + 3) := by rw [hn]
      have hadd : n / 2 + 1 + 1 = n / 2 + 2 := by omega
      rw [hsq, hadd]
      omega

theorem nodup_symList (a : Int) : (symList a).Nodup := by
  unfold symList; split
  · exact List.nodup_nil
  · exact nodup_symListNat a.toNat

theorem length_symList (a : Int) : (symList a).length = symCountN a := by
  unfold symList symCountN; split
  · rfl
  · exact length_symListNat a.toNat

theorem sumInt_symList (a : Int) : sumInt (symList a) = 0 := by
  unfold symList; split
  · rfl
  · exact sumInt_symListNat a.toNat

theorem sumSqN_symList (a : Int) : sumSqN (symList a) = symSumSqN a := by
  unfold symList symSumSqN; split
  · rfl
  · exact sumSqN_symListNat a.toNat

theorem maxWithPar_props (lim : Int) (p : Nat) (hp : p = 0 ∨ p = 1) :
    (maxWithPar lim p < 0 → ∀ x : Int, x.natAbs ≤ lim.toNat → lim ≥ 0 → x.natAbs % 2 ≠ p) ∧
    (∀ x : Int, x ∈ symList (maxWithPar lim p) ↔
      0 ≤ lim ∧ x.natAbs ≤ lim.toNat ∧ x.natAbs % 2 = p) ∧
    (∀ x : Int, inSym (maxWithPar lim p) p x = true ↔ x ∈ symList (maxWithPar lim p)) := by
  unfold maxWithPar symList inSym
  by_cases hneg : lim < 0
  · simp only [hneg, ↓reduceIte]
    refine ⟨fun _ _ _ hge => by omega, fun x => by simp; omega, fun x => by simp⟩
  · by_cases hpar : lim.toNat % 2 = p
    · have hpb : (lim.toNat % 2 == p) = true := by simp [hpar]
      simp only [hneg, hpb, ↓reduceIte]
      refine ⟨fun h => False.elim h, fun x => ?_, fun x => ?_⟩
      · rw [mem_symListNat_iff]; omega
      · rw [mem_symListNat_iff]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          decide_eq_true_eq, beq_iff_eq]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨⟨not_false, h1⟩, by omega⟩⟩
    · have hpb : (lim.toNat % 2 == p) = false := by simp [hpar]
      simp only [hneg, hpb, ↓reduceIte, Bool.false_eq_true]
      by_cases h0 : lim = 0
      · subst h0
        refine ⟨fun _ x hx _ => by omega, fun x => ?_, fun x => by simp⟩
        simp only [show (0 : Int) - 1 < 0 by omega, ↓reduceIte, List.not_mem_nil, false_iff]; omega
      · have hpos : ¬(lim - 1 < 0) := by omega
        simp only [hpos, ↓reduceIte]
        refine ⟨fun h => False.elim h, fun x => ?_, fun x => ?_⟩
        · rw [mem_symListNat_iff]; omega
        · rw [mem_symListNat_iff]
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq, beq_iff_eq]
          exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨⟨not_false, h1⟩, by omega⟩⟩

theorem mem_symList_iff_inSym (lim : Int) (p : Nat) (hp : p = 0 ∨ p = 1) (x : Int) :
    x ∈ symList (maxWithPar lim p) ↔ inSym (maxWithPar lim p) p x = true :=
  ((maxWithPar_props lim p hp).2.2 x).symm

theorem erase_stats {L : List Int} {x : Int} (hx : x ∈ L) :
    ((L.erase x).length, sumInt (L.erase x), sumSqN (L.erase x)) =
      subElemN L.length (sumInt L) (sumSqN L) true x := by
  have hperm := List.perm_cons_erase hx
  have hlen := hperm.length_eq
  have hsm := sumInt_perm hperm
  have hsq := sumSqN_perm hperm
  simp only [List.length_cons, sumInt, sumSqN, List.map_cons, sumNat] at hlen hsm hsq
  simp only [subElemN, ↓reduceIte, Prod.mk.injEq, sumSqN]
  exact ⟨by omega, by omega, by omega⟩

theorem subElemN_erase_eq {L : List Int} (b : Bool) (x : Int)
    (hb : b = true ↔ x ∈ L) :
    let L' := if b then L.erase x else L
    (L'.length, sumInt L', sumSqN L') = subElemN L.length (sumInt L) (sumSqN L) b x := by
  cases b
  · simp [subElemN]
  · simp only [↓reduceIte]; exact erase_stats (hb.mp rfl)

theorem addElemN_cons_eq {L : List Int} (b : Bool) (x : Int) :
    let L' := if b then x :: L else L
    (L'.length, sumInt L', sumSqN L') = addElemN L.length (sumInt L) (sumSqN L) b x := by
  cases b
  · simp [addElemN]
  · simp only [↓reduceIte, addElemN, List.length_cons, sumInt, sumSqN, List.map_cons, sumNat,
      Prod.mk.injEq]
    refine ⟨trivial, by omega, by omega⟩

/-- Exact band decomposition for `addHitD`: removing `symList prevMax` (and `+r` if `isNeg`)
    from `symList limD` gives a `Nodup` list `band` with exact closed-form `(length, sumInt, sumSqN)`. -/
theorem sym_band_stats {limD prevMax r : Int} {p : Nat} {isNeg : Bool}
    (hp : p = 0 ∨ p = 1)
    (hlimD : limD = maxWithPar limD p)
    (hprev : prevMax = maxWithPar prevMax p)
    (hge : 0 ≤ limD) (hr : 0 ≤ r) (hrp : r.natAbs % 2 = p)
    (hprev_lt : prevMax < r) (hr_le : r ≤ limD) :
    let band := (symList limD).filter (fun x => !(inSym prevMax p x) && !(isNeg && x == r))
    band.Nodup ∧
    (∀ x, x ∈ band ↔ inSym limD p x = true ∧ inSym prevMax p x = false ∧ !(isNeg && x == r) = true) ∧
    band.length = symCountN limD - symCountN prevMax - (if isNeg then 1 else 0) ∧
    sumInt band = (if isNeg then -r else 0) ∧
    sumSqN band = symSumSqN limD - symSumSqN prevMax - (if isNeg then r.natAbs * r.natAbs else 0) := by
  let band := (symList limD).filter (fun x => !(inSym prevMax p x) && !(isNeg && x == r))
  have hnd : band.Nodup := (nodup_symList limD).filter _
  have hmem_lim : ∀ x, x ∈ symList limD ↔ inSym limD p x = true := by
    intro x; rw [hlimD, mem_symList_iff_inSym _ p hp]
  have hmem_prev : ∀ x, x ∈ symList prevMax ↔ inSym prevMax p x = true := by
    intro x; rw [hprev, mem_symList_iff_inSym _ p hp]
  have hmem_band : ∀ x, x ∈ band ↔
      inSym limD p x = true ∧ inSym prevMax p x = false ∧ !(isNeg && x == r) = true := by
    intro x
    simp only [band, List.mem_filter, hmem_lim x, Bool.and_eq_true]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by simpa using h2, h3⟩,
           fun ⟨h1, h2, h3⟩ => ⟨h1, by simp [h2], h3⟩⟩
  -- Partition `symList limD` into `symList prevMax ++ (if isNeg then [r] else []) ++ band`!
  let mid : List Int := if isNeg then [r] else []
  have hr_in_lim : r ∈ symList limD := by
    rw [hmem_lim]; simp only [inSym, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, beq_iff_eq]; omega
  have hr_not_prev : r ∉ symList prevMax := by
    rw [hmem_prev]; simp only [inSym, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, beq_iff_eq]; omega
  have hprev_sub : ∀ x ∈ symList prevMax, x ∈ symList limD := by
    intro x hx; rw [hmem_prev] at hx; rw [hmem_lim]
    simp only [inSym, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, beq_iff_eq] at hx ⊢
    omega
  have hpart_nd : (symList prevMax ++ mid ++ band).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨nodup_symList prevMax, by unfold mid; split <;> simp, ?_⟩, hnd, ?_⟩
    · intro x hx y hy heq; subst heq
      unfold mid at hy; split at hy
      · simp only [List.mem_singleton] at hy; subst hy; exact hr_not_prev hx
      · cases hy
    · intro x hx y hy heq; subst heq
      have hxb := (hmem_band x).mp hy
      rw [List.mem_append] at hx
      cases hx with
      | inl h1 => have := (hmem_prev x).mp h1; rw [this] at hxb; cases hxb.2.1
      | inr h2 =>
        unfold mid at h2; split at h2
        · rename_i hneg
          simp only [List.mem_singleton] at h2; subst h2
          simp [hneg] at hxb
        · cases h2
  have hperm : (symList limD).Perm (symList prevMax ++ mid ++ band) := by
    apply nodup_perm_of_equiv (nodup_symList limD) hpart_nd
    intro x
    rw [List.mem_append, List.mem_append, hmem_band, hmem_prev]
    constructor
    · intro hx
      have hxin := (hmem_lim x).mp hx
      cases hpv : inSym prevMax p x
      · cases hneg : (isNeg && x == r)
        · exact Or.inr ⟨hxin, rfl, by simp⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at hneg
          left; right; simp [mid, hneg.1, hneg.2]
      · exact Or.inl (Or.inl rfl)
    · intro hx
      cases hx with
      | inl h1 =>
        cases h1 with
        | inl hpv => exact hprev_sub x ((hmem_prev x).mpr hpv)
        | inr hmid =>
          unfold mid at hmid; split at hmid
          · simp only [List.mem_singleton] at hmid; subst hmid; exact hr_in_lim
          · cases hmid
      | inr hb => exact (hmem_lim x).mpr hb.1
  have hlen := hperm.length_eq
  rw [List.length_append, List.length_append, length_symList, length_symList] at hlen
  have hsm := sumInt_perm hperm
  rw [sumInt_append, sumInt_append, sumInt_symList, sumInt_symList] at hsm
  have hsq := sumSqN_perm hperm
  rw [sumSqN_append, sumSqN_append, sumSqN_symList, sumSqN_symList] at hsq
  have hmid_len : mid.length = if isNeg then 1 else 0 := by cases isNeg <;> rfl
  have hmid_sm : sumInt mid = if isNeg then r else 0 := by cases isNeg <;> simp [mid, sumInt]
  have hmid_sq : sumSqN mid = if isNeg then r.natAbs * r.natAbs else 0 := by
    cases isNeg <;> simp [mid, sumSqN, sumNat]
  rw [hmid_len] at hlen; rw [hmid_sm] at hsm; rw [hmid_sq] at hsq
  exact ⟨hnd, hmem_band, by dsimp only [band] at hlen ⊢; omega,
         by cases isNeg <;> (simp only [↓reduceIte, Bool.false_eq_true] at hsm ⊢; dsimp only [band] at hsm ⊢; omega),
         by dsimp only [band] at hsq ⊢; omega⟩

/-! ### Mod-2 and Mod-4 bounded remainder checkers & soundness -/

def canSumSqN (ext : Nat) : Nat → Int → Nat → List Nat → Bool
  | 0, tsum, tsq, _ => tsum == 0 && tsq == 0
  | 1, tsum, tsq, [p0] =>
    tsum.natAbs ≤ ext && tsum.natAbs * tsum.natAbs == tsq && tsum.natAbs % 2 == p0
  | rem + 1, tsum, tsq, p0 :: restP =>
    let remN := rem + 1
    let extI : Int := ext
    if tsum.natAbs > remN * ext || tsq > remN * (ext * ext) || tsum.natAbs * tsum.natAbs > remN * tsq then
      false
    else
      let lo0 := max (-extI) (tsum - (rem : Int) * extI)
      let hi0 := min extI (tsum + (rem : Int) * extI)
      let lo := if lo0.natAbs % 2 == p0 then lo0 else lo0 + 1
      if lo > hi0 then false
      else
        let steps := (hi0 - lo).toNat / 2 + 1
        anyStep 2 (fun x =>
          let xsq := x.natAbs * x.natAbs
          xsq ≤ tsq && canSumSqN ext rem (tsum - x) (tsq - xsq) restP) steps lo
  | _, _, _, _ => false

theorem canSumSqN_sound (ext : Nat) :
    ∀ (xs : List Int) (ps : List Nat),
      xs.length = ps.length →
      (∀ x ∈ xs, x.natAbs ≤ ext) →
      xs.map (fun x => x.natAbs % 2) = ps →
      canSumSqN ext xs.length (sumInt xs) (sumSqN xs) ps = true
  | [], [], _, _, _ => by simp [canSumSqN, sumInt, sumSqN, sumNat]
  | [x], [p0], _, hbnd, hpar => by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
    have hx := hbnd x (List.mem_cons_self ..)
    simp only [List.length_singleton, canSumSqN, sumInt, sumSqN, List.map_cons, List.map_nil,
      sumNat, Int.add_zero, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨hx, trivial⟩, hpar⟩
  | x :: y :: ts, p0 :: p1 :: restP, hlen, hbnd, hpar => by
    have hpar_cons : x.natAbs % 2 = p0 ∧ (y :: ts).map (fun z => z.natAbs % 2) = p1 :: restP := by
      simpa using hpar
    have hx := hbnd x (List.mem_cons_self ..)
    have hrest_bnd : ∀ z ∈ y :: ts, z.natAbs ≤ ext :=
      fun z hz => hbnd z (List.mem_cons_of_mem x hz)
    have ih := canSumSqN_sound ext (y :: ts) (p1 :: restP) (by simpa using hlen) hrest_bnd hpar_cons.2
    have hcs := cauchy_schwarz_nat (x :: y :: ts)
    have hs1 := sumInt_natAbs_le (x :: y :: ts) ext hbnd
    have hs2 := sumSqN_le (x :: y :: ts) ext hbnd
    have hrest_s1 := sumInt_natAbs_le (y :: ts) ext hrest_bnd
    simp only [List.length_cons] at hcs hs1 hs2 hrest_s1 ⊢
    simp only [canSumSqN]
    have hcond_false :
        ((sumInt (x :: y :: ts)).natAbs > (ts.length + 1 + 1) * ext ||
         sumSqN (x :: y :: ts) > (ts.length + 1 + 1) * (ext * ext) ||
         (sumInt (x :: y :: ts)).natAbs * (sumInt (x :: y :: ts)).natAbs >
           (ts.length + 1 + 1) * sumSqN (x :: y :: ts)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hcond_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    let extI : Int := ext
    let tsum := sumInt (x :: y :: ts)
    let lo0 := max (-extI) (tsum - ((ts.length + 1 : Nat) : Int) * extI)
    let hi0 := min extI (tsum + ((ts.length + 1 : Nat) : Int) * extI)
    let lo := if lo0.natAbs % 2 == p0 then lo0 else lo0 + 1
    have htsum_eq : tsum = x + sumInt (y :: ts) := rfl
    have hrest_abs : (sumInt (y :: ts)).natAbs ≤ (ts.length + 1) * ext := hrest_s1
    have hmul_cast : (((ts.length + 1) * ext : Nat) : Int) = ((ts.length + 1 : Nat) : Int) * extI := by
      rw [Int.natCast_mul]
    have hx_ge_lo0 : lo0 ≤ x := by dsimp only [lo0]; omega
    have hx_le_hi0 : x ≤ hi0 := by dsimp only [hi0]; omega
    have hx_ge_lo : lo ≤ x := by
      dsimp only [lo]; split <;> rename_i hc
      · exact hx_ge_lo0
      · simp only [beq_iff_eq] at hc; omega
    have hnotgt : ¬(lo > hi0) := by omega
    change (if lo > hi0 then false else
      anyStep 2 (fun z =>
        let zsq := z.natAbs * z.natAbs
        zsq ≤ sumSqN (x :: y :: ts) &&
        canSumSqN ext (ts.length + 1) (tsum - z) (sumSqN (x :: y :: ts) - zsq) (p1 :: restP))
        ((hi0 - lo).toNat / 2 + 1) lo) = true
    simp only [hnotgt, ↓reduceIte]
    apply anyStep_of_mem (by omega : (0 : Int) < 2) hx_ge_lo
    · dsimp only [lo]; split <;> rename_i hc <;> simp only [beq_iff_eq] at hc <;> omega
    · omega
    · have hsq_eq : sumSqN (x :: y :: ts) = x.natAbs * x.natAbs + sumSqN (y :: ts) := rfl
      have hsub1 : tsum - x = sumInt (y :: ts) := by omega
      have hsub2 : sumSqN (x :: y :: ts) - x.natAbs * x.natAbs = sumSqN (y :: ts) := by omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, hsub1, hsub2]
      exact ⟨by omega, ih⟩
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | [_], _ :: _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _, _ => by simp at hlen

def existsPairVecN (ext : Nat) : Nat → Int → Nat → Nat → Int → List Nat → List Nat → Bool
  | 0, needD, need2, remS, needS, _, pS =>
    needD == 0 && canSumSqN ext remS needS need2 pS
  | 1, needD, need2, remS, needS, [p0], pS =>
    let dsq := needD.natAbs * needD.natAbs
    needD.natAbs ≤ ext && needD.natAbs % 2 == p0 && dsq ≤ need2 &&
      canSumSqN ext remS needS (need2 - dsq) pS
  | remD + 1, needD, need2, remS, needS, p0 :: restP, pS =>
    let extI : Int := ext
    if needD.natAbs > (remD + 1) * ext then false
    else
      let lo0 := max (-extI) (needD - (remD : Int) * extI)
      let hi0 := min extI (needD + (remD : Int) * extI)
      let lo := if lo0.natAbs % 2 == p0 then lo0 else lo0 + 1
      if lo > hi0 then false
      else
        let steps := (hi0 - lo).toNat / 2 + 1
        anyStep 2 (fun x =>
          let xsq := x.natAbs * x.natAbs
          xsq ≤ need2 && existsPairVecN ext remD (needD - x) (need2 - xsq) remS needS restP pS) steps lo
  | _, _, _, _, _, _, _ => false

theorem existsPairVecN_sound (ext : Nat) :
    ∀ (ds ss : List Int) (pD pS : List Nat),
      ds.length = pD.length → ss.length = pS.length →
      (∀ x ∈ ds, x.natAbs ≤ ext) → (∀ y ∈ ss, y.natAbs ≤ ext) →
      ds.map (fun x => x.natAbs % 2) = pD →
      ss.map (fun y => y.natAbs % 2) = pS →
      existsPairVecN ext ds.length (sumInt ds) (sumSqN ds + sumSqN ss) ss.length (sumInt ss) pD pS = true
  | [], ss, [], pS, _, hsLen, _, hsBnd, _, hsPar => by
    simp only [List.length_nil, existsPairVecN, sumInt, sumSqN, List.map_nil, sumNat, Nat.zero_add,
      beq_self_eq_true, Bool.true_and]
    exact canSumSqN_sound ext ss pS hsLen hsBnd hsPar
  | [x], ss, [p0], pS, _, hsLen, hdBnd, hsBnd, hdPar, hsPar => by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hdPar
    have hx := hdBnd x (List.mem_cons_self ..)
    simp only [List.length_singleton, existsPairVecN, sumInt, sumSqN, List.map_cons, List.map_nil,
      sumNat, Int.add_zero, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨hx, hdPar⟩, by omega⟩, ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact canSumSqN_sound ext ss pS hsLen hsBnd hsPar
  | x :: y :: ts, ss, p0 :: p1 :: restP, pS, hdLen, hsLen, hdBnd, hsBnd, hdPar, hsPar => by
    have hpar_cons : x.natAbs % 2 = p0 ∧ (y :: ts).map (fun z => z.natAbs % 2) = p1 :: restP := by
      simpa using hdPar
    have hx := hdBnd x (List.mem_cons_self ..)
    have hrest_bnd : ∀ z ∈ y :: ts, z.natAbs ≤ ext :=
      fun z hz => hdBnd z (List.mem_cons_of_mem x hz)
    have ih := existsPairVecN_sound ext (y :: ts) ss (p1 :: restP) pS
      (by simpa using hdLen) hsLen hrest_bnd hsBnd hpar_cons.2 hsPar
    have hs1 := sumInt_natAbs_le (x :: y :: ts) ext hdBnd
    have hrest_s1 := sumInt_natAbs_le (y :: ts) ext hrest_bnd
    simp only [List.length_cons] at hs1 hrest_s1 ⊢
    simp only [existsPairVecN]
    have hcond_false : ¬((sumInt (x :: y :: ts)).natAbs > (ts.length + 1 + 1) * ext) := by omega
    simp only [hcond_false, ↓reduceIte]
    let extI : Int := ext
    let tsum := sumInt (x :: y :: ts)
    let lo0 := max (-extI) (tsum - ((ts.length + 1 : Nat) : Int) * extI)
    let hi0 := min extI (tsum + ((ts.length + 1 : Nat) : Int) * extI)
    let lo := if lo0.natAbs % 2 == p0 then lo0 else lo0 + 1
    have htsum_eq : tsum = x + sumInt (y :: ts) := rfl
    have hmul_cast : (((ts.length + 1) * ext : Nat) : Int) = ((ts.length + 1 : Nat) : Int) * extI := by
      rw [Int.natCast_mul]
    have hx_ge_lo0 : lo0 ≤ x := by dsimp only [lo0]; omega
    have hx_le_hi0 : x ≤ hi0 := by dsimp only [hi0]; omega
    have hx_ge_lo : lo ≤ x := by
      dsimp only [lo]; split <;> rename_i hc
      · exact hx_ge_lo0
      · simp only [beq_iff_eq] at hc; omega
    have hnotgt : ¬(lo > hi0) := by omega
    change (if lo > hi0 then false else
      anyStep 2 (fun z =>
        let zsq := z.natAbs * z.natAbs
        zsq ≤ sumSqN (x :: y :: ts) + sumSqN ss &&
        existsPairVecN ext (ts.length + 1) (tsum - z) (sumSqN (x :: y :: ts) + sumSqN ss - zsq)
          ss.length (sumInt ss) (p1 :: restP) pS)
        ((hi0 - lo).toNat / 2 + 1) lo) = true
    simp only [hnotgt, ↓reduceIte]
    apply anyStep_of_mem (by omega : (0 : Int) < 2) hx_ge_lo
    · dsimp only [lo]; split <;> rename_i hc <;> simp only [beq_iff_eq] at hc <;> omega
    · omega
    · have hsq_eq : sumSqN (x :: y :: ts) = x.natAbs * x.natAbs + sumSqN (y :: ts) := rfl
      have hsub1 : tsum - x = sumInt (y :: ts) := by omega
      have hsub2 : sumSqN (x :: y :: ts) + sumSqN ss - x.natAbs * x.natAbs =
          sumSqN (y :: ts) + sumSqN ss := by omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, hsub1, hsub2]
      exact ⟨by omega, ih⟩
  | [], _, _ :: _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _, _, _, _, _ => by simp at hlen
  | [_], _, _ :: _ :: _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _ :: _, _, [_], _, hlen, _, _, _, _, _ => by simp at hlen

/-- Mod-4 version of `canSumSqN` (for `EO_0` and `EO_1`). -/
def canSumSqMod4 (ext : Nat) : Nat → Int → Nat → List Nat → Bool
  | 0, tsum, tsq, _ => tsum == 0 && tsq == 0
  | 1, tsum, tsq, [r0] =>
    tsum.natAbs ≤ ext && tsum.natAbs * tsum.natAbs == tsq && mod4N tsum == r0
  | rem + 1, tsum, tsq, r0 :: restR =>
    let remN := rem + 1
    let extI : Int := ext
    if tsum.natAbs > remN * ext || tsq > remN * (ext * ext) || tsum.natAbs * tsum.natAbs > remN * tsq then
      false
    else
      let lo0 := max (-extI) (tsum - (rem : Int) * extI)
      let hi0 := min extI (tsum + (rem : Int) * extI)
      let shift := (r0 + 4 - mod4N lo0) % 4
      let lo := lo0 + (shift : Int)
      if lo > hi0 then false
      else
        let steps := (hi0 - lo).toNat / 4 + 1
        anyStep 4 (fun x =>
          let xsq := x.natAbs * x.natAbs
          xsq ≤ tsq && canSumSqMod4 ext rem (tsum - x) (tsq - xsq) restR) steps lo
  | _, _, _, _ => false

theorem canSumSqMod4_sound (ext : Nat) :
    ∀ (xs : List Int) (rs : List Nat),
      xs.length = rs.length →
      (∀ x ∈ xs, x.natAbs ≤ ext) →
      xs.map mod4N = rs →
      canSumSqMod4 ext xs.length (sumInt xs) (sumSqN xs) rs = true
  | [], [], _, _, _ => by simp [canSumSqMod4, sumInt, sumSqN, sumNat]
  | [x], [r0], _, hbnd, hpar => by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
    have hx := hbnd x (List.mem_cons_self ..)
    simp only [List.length_singleton, canSumSqMod4, sumInt, sumSqN, List.map_cons, List.map_nil,
      sumNat, Int.add_zero, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨hx, trivial⟩, hpar⟩
  | x :: y :: ts, r0 :: r1 :: restR, hlen, hbnd, hpar => by
    have hpar_cons : mod4N x = r0 ∧ (y :: ts).map mod4N = r1 :: restR := by simpa using hpar
    have hx := hbnd x (List.mem_cons_self ..)
    have hrest_bnd : ∀ z ∈ y :: ts, z.natAbs ≤ ext :=
      fun z hz => hbnd z (List.mem_cons_of_mem x hz)
    have ih := canSumSqMod4_sound ext (y :: ts) (r1 :: restR) (by simpa using hlen) hrest_bnd hpar_cons.2
    have hcs := cauchy_schwarz_nat (x :: y :: ts)
    have hs1 := sumInt_natAbs_le (x :: y :: ts) ext hbnd
    have hs2 := sumSqN_le (x :: y :: ts) ext hbnd
    have hrest_s1 := sumInt_natAbs_le (y :: ts) ext hrest_bnd
    simp only [List.length_cons] at hcs hs1 hs2 hrest_s1 ⊢
    simp only [canSumSqMod4]
    have hcond_false :
        ((sumInt (x :: y :: ts)).natAbs > (ts.length + 1 + 1) * ext ||
         sumSqN (x :: y :: ts) > (ts.length + 1 + 1) * (ext * ext) ||
         (sumInt (x :: y :: ts)).natAbs * (sumInt (x :: y :: ts)).natAbs >
           (ts.length + 1 + 1) * sumSqN (x :: y :: ts)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hcond_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    let extI : Int := ext
    let tsum := sumInt (x :: y :: ts)
    let lo0 := max (-extI) (tsum - ((ts.length + 1 : Nat) : Int) * extI)
    let hi0 := min extI (tsum + ((ts.length + 1 : Nat) : Int) * extI)
    let shift := (r0 + 4 - mod4N lo0) % 4
    let lo := lo0 + (shift : Int)
    have htsum_eq : tsum = x + sumInt (y :: ts) := rfl
    have hmul_cast : (((ts.length + 1) * ext : Nat) : Int) = ((ts.length + 1 : Nat) : Int) * extI := by
      rw [Int.natCast_mul]
    have hx_ge_lo0 : lo0 ≤ x := by dsimp only [lo0]; omega
    have hx_le_hi0 : x ≤ hi0 := by dsimp only [hi0]; omega
    have hmod_x := mod4N_eq x
    have hmod_lo0 := mod4N_eq lo0
    have hr0_lt : r0 < 4 := hpar_cons.1 ▸ mod4N_lt x
    have hml0_lt : mod4N lo0 < 4 := mod4N_lt lo0
    have hx_ge_lo : lo ≤ x := by omega
    have hnotgt : ¬(lo > hi0) := by omega
    change (if lo > hi0 then false else
      anyStep 4 (fun z =>
        let zsq := z.natAbs * z.natAbs
        zsq ≤ sumSqN (x :: y :: ts) &&
        canSumSqMod4 ext (ts.length + 1) (tsum - z) (sumSqN (x :: y :: ts) - zsq) (r1 :: restR))
        ((hi0 - lo).toNat / 4 + 1) lo) = true
    simp only [hnotgt, ↓reduceIte]
    apply anyStep_of_mem (by omega : (0 : Int) < 4) hx_ge_lo
    · omega
    · omega
    · have hsq_eq : sumSqN (x :: y :: ts) = x.natAbs * x.natAbs + sumSqN (y :: ts) := rfl
      have hsub1 : tsum - x = sumInt (y :: ts) := by omega
      have hsub2 : sumSqN (x :: y :: ts) - x.natAbs * x.natAbs = sumSqN (y :: ts) := by omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, hsub1, hsub2]
      exact ⟨by omega, ih⟩
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | [_], _ :: _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _, _ => by simp at hlen

def existsPairVecMod4 (ext : Nat) : Nat → Int → Nat → Nat → Int → List Nat → List Nat → Bool
  | 0, needD, need2, remS, needS, _, rS =>
    needD == 0 && canSumSqMod4 ext remS needS need2 rS
  | 1, needD, need2, remS, needS, [r0], rS =>
    let dsq := needD.natAbs * needD.natAbs
    needD.natAbs ≤ ext && mod4N needD == r0 && dsq ≤ need2 &&
      canSumSqMod4 ext remS needS (need2 - dsq) rS
  | remD + 1, needD, need2, remS, needS, r0 :: restR, rS =>
    let extI : Int := ext
    if needD.natAbs > (remD + 1) * ext then false
    else
      let lo0 := max (-extI) (needD - (remD : Int) * extI)
      let hi0 := min extI (needD + (remD : Int) * extI)
      let shift := (r0 + 4 - mod4N lo0) % 4
      let lo := lo0 + (shift : Int)
      if lo > hi0 then false
      else
        let steps := (hi0 - lo).toNat / 4 + 1
        anyStep 4 (fun x =>
          let xsq := x.natAbs * x.natAbs
          xsq ≤ need2 && existsPairVecMod4 ext remD (needD - x) (need2 - xsq) remS needS restR rS) steps lo
  | _, _, _, _, _, _, _ => false

theorem existsPairVecMod4_sound (ext : Nat) :
    ∀ (ds ss : List Int) (rD rS : List Nat),
      ds.length = rD.length → ss.length = rS.length →
      (∀ x ∈ ds, x.natAbs ≤ ext) → (∀ y ∈ ss, y.natAbs ≤ ext) →
      ds.map mod4N = rD → ss.map mod4N = rS →
      existsPairVecMod4 ext ds.length (sumInt ds) (sumSqN ds + sumSqN ss) ss.length (sumInt ss) rD rS = true
  | [], ss, [], rS, _, hsLen, _, hsBnd, _, hsPar => by
    simp only [List.length_nil, existsPairVecMod4, sumInt, sumSqN, List.map_nil, sumNat, Nat.zero_add,
      beq_self_eq_true, Bool.true_and]
    exact canSumSqMod4_sound ext ss rS hsLen hsBnd hsPar
  | [x], ss, [r0], rS, _, hsLen, hdBnd, hsBnd, hdPar, hsPar => by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hdPar
    have hx := hdBnd x (List.mem_cons_self ..)
    simp only [List.length_singleton, existsPairVecMod4, sumInt, sumSqN, List.map_cons, List.map_nil,
      sumNat, Int.add_zero, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨hx, hdPar⟩, by omega⟩, ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact canSumSqMod4_sound ext ss rS hsLen hsBnd hsPar
  | x :: y :: ts, ss, r0 :: r1 :: restR, rS, hdLen, hsLen, hdBnd, hsBnd, hdPar, hsPar => by
    have hpar_cons : mod4N x = r0 ∧ (y :: ts).map mod4N = r1 :: restR := by simpa using hdPar
    have hx := hdBnd x (List.mem_cons_self ..)
    have hrest_bnd : ∀ z ∈ y :: ts, z.natAbs ≤ ext :=
      fun z hz => hdBnd z (List.mem_cons_of_mem x hz)
    have ih := existsPairVecMod4_sound ext (y :: ts) ss (r1 :: restR) rS
      (by simpa using hdLen) hsLen hrest_bnd hsBnd hpar_cons.2 hsPar
    have hs1 := sumInt_natAbs_le (x :: y :: ts) ext hdBnd
    have hrest_s1 := sumInt_natAbs_le (y :: ts) ext hrest_bnd
    simp only [List.length_cons] at hs1 hrest_s1 ⊢
    simp only [existsPairVecMod4]
    have hcond_false : ¬((sumInt (x :: y :: ts)).natAbs > (ts.length + 1 + 1) * ext) := by omega
    simp only [hcond_false, ↓reduceIte]
    let extI : Int := ext
    let tsum := sumInt (x :: y :: ts)
    let lo0 := max (-extI) (tsum - ((ts.length + 1 : Nat) : Int) * extI)
    let hi0 := min extI (tsum + ((ts.length + 1 : Nat) : Int) * extI)
    let shift := (r0 + 4 - mod4N lo0) % 4
    let lo := lo0 + (shift : Int)
    have htsum_eq : tsum = x + sumInt (y :: ts) := rfl
    have hmul_cast : (((ts.length + 1) * ext : Nat) : Int) = ((ts.length + 1 : Nat) : Int) * extI := by
      rw [Int.natCast_mul]
    have hx_ge_lo0 : lo0 ≤ x := by dsimp only [lo0]; omega
    have hx_le_hi0 : x ≤ hi0 := by dsimp only [hi0]; omega
    have hmod_x := mod4N_eq x
    have hmod_lo0 := mod4N_eq lo0
    have hr0_lt : r0 < 4 := hpar_cons.1 ▸ mod4N_lt x
    have hml0_lt : mod4N lo0 < 4 := mod4N_lt lo0
    have hx_ge_lo : lo ≤ x := by omega
    have hnotgt : ¬(lo > hi0) := by omega
    change (if lo > hi0 then false else
      anyStep 4 (fun z =>
        let zsq := z.natAbs * z.natAbs
        zsq ≤ sumSqN (x :: y :: ts) + sumSqN ss &&
        existsPairVecMod4 ext (ts.length + 1) (tsum - z) (sumSqN (x :: y :: ts) + sumSqN ss - zsq)
          ss.length (sumInt ss) (r1 :: restR) rS)
        ((hi0 - lo).toNat / 4 + 1) lo) = true
    simp only [hnotgt, ↓reduceIte]
    apply anyStep_of_mem (by omega : (0 : Int) < 4) hx_ge_lo
    · omega
    · omega
    · have hsq_eq : sumSqN (x :: y :: ts) = x.natAbs * x.natAbs + sumSqN (y :: ts) := rfl
      have hsub1 : tsum - x = sumInt (y :: ts) := by omega
      have hsub2 : sumSqN (x :: y :: ts) + sumSqN ss - x.natAbs * x.natAbs =
          sumSqN (y :: ts) + sumSqN ss := by omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, hsub1, hsub2]
      exact ⟨by omega, ih⟩
  | [], _, _ :: _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, _, [], _, hlen, _, _, _, _, _ => by simp at hlen
  | [_], _, _ :: _ :: _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _ :: _, _, [_], _, hlen, _, _, _, _, _ => by simp at hlen

/-! ### Insertion sort + `Q_67` `EE` candidate verifier -/

def insertInt (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertInt x ys

def sortInt : List Int → List Int
  | [] => []
  | x :: xs => insertInt x (sortInt xs)

theorem insertInt_perm (x : Int) : ∀ (l : List Int), (x :: l).Perm (insertInt x l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertInt; split
    · exact List.Perm.refl _
    · exact (List.Perm.swap y x ys).trans (List.Perm.cons y (insertInt_perm x ys))

theorem sortInt_perm : ∀ (l : List Int), l.Perm (sortInt l)
  | [] => List.Perm.refl _
  | x :: xs => (List.Perm.cons x (sortInt_perm xs)).trans (insertInt_perm x (sortInt xs))

/-- Enumerate all bounded vectors `(dEx, sEx)` with parities `pD, pS`, sums `(needD, needS)`,
    and total sum-of-squares `need2`, and check whether ANY solution violates `okPair dEx sEx`! -/
def existsBadSVec (ext : Nat) (okS : List Int → Bool) (accS : List Int) :
    Nat → Int → Nat → List Nat → Bool
  | 0, tsum, tsq, _ => tsum == 0 && tsq == 0 && !okS accS
  | 1, tsum, tsq, [p0] =>
    tsum.natAbs ≤ ext && tsum.natAbs * tsum.natAbs == tsq && tsum.natAbs % 2 == p0 &&
      !okS (tsum :: accS)
  | rem + 1, tsum, tsq, p0 :: restP =>
    let remN := rem + 1
    let extI : Int := ext
    if tsum.natAbs > remN * ext || tsq > remN * (ext * ext) || tsum.natAbs * tsum.natAbs > remN * tsq then
      false
    else
      let lo0 := max (-extI) (tsum - (rem : Int) * extI)
      let hi0 := min extI (tsum + (rem : Int) * extI)
      let lo := if lo0.natAbs % 2 == p0 then lo0 else lo0 + 1
      if lo > hi0 then false
      else
        let steps := (hi0 - lo).toNat / 2 + 1
        anyStep 2 (fun x =>
          let xsq := x.natAbs * x.natAbs
          xsq ≤ tsq && existsBadSVec ext okS (x :: accS) rem (tsum - x) (tsq - xsq) restP) steps lo
  | _, _, _, _ => false

theorem existsBadSVec_sound (ext : Nat) (okS : List Int → Bool)
    (hok_perm : ∀ l₁ l₂, l₁.Perm l₂ → okS l₁ = okS l₂) :
    ∀ (xs acc : List Int) (ps : List Nat),
      xs.length = ps.length →
      (∀ x ∈ xs, x.natAbs ≤ ext) →
      xs.map (fun x => x.natAbs % 2) = ps →
      okS (xs ++ acc) = false →
      existsBadSVec ext okS acc xs.length (sumInt xs) (sumSqN xs) ps = true
  | [], acc, [], _, _, _, hbad => by
    simp only [List.nil_append] at hbad
    simp [existsBadSVec, sumInt, sumSqN, sumNat, hbad]
  | [x], acc, [p0], _, hbnd, hpar, hbad => by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
    have hx := hbnd x (List.mem_cons_self ..)
    simp only [List.singleton_append] at hbad
    simp only [List.length_singleton, existsBadSVec, sumInt, sumSqN, List.map_cons, List.map_nil,
      sumNat, Int.add_zero, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true', hbad]
    exact ⟨⟨⟨hx, trivial⟩, hpar⟩, trivial⟩
  | x :: y :: ts, acc, p0 :: p1 :: restP, hlen, hbnd, hpar, hbad => by
    have hpar_cons : x.natAbs % 2 = p0 ∧ (y :: ts).map (fun z => z.natAbs % 2) = p1 :: restP := by
      simpa using hpar
    have hx := hbnd x (List.mem_cons_self ..)
    have hrest_bnd : ∀ z ∈ y :: ts, z.natAbs ≤ ext :=
      fun z hz => hbnd z (List.mem_cons_of_mem x hz)
    have hbad' : okS ((y :: ts) ++ (x :: acc)) = false := by
      rw [← hbad]; apply hok_perm
      exact (List.perm_middle.symm.trans (List.Perm.refl _)).symm
    have ih := existsBadSVec_sound ext okS hok_perm (y :: ts) (x :: acc) (p1 :: restP)
      (by simpa using hlen) hrest_bnd hpar_cons.2 hbad'
    have hcs := cauchy_schwarz_nat (x :: y :: ts)
    have hs1 := sumInt_natAbs_le (x :: y :: ts) ext hbnd
    have hs2 := sumSqN_le (x :: y :: ts) ext hbnd
    have hrest_s1 := sumInt_natAbs_le (y :: ts) ext hrest_bnd
    simp only [List.length_cons] at hcs hs1 hs2 hrest_s1 ⊢
    simp only [existsBadSVec]
    have hcond_false :
        ((sumInt (x :: y :: ts)).natAbs > (ts.length + 1 + 1) * ext ||
         sumSqN (x :: y :: ts) > (ts.length + 1 + 1) * (ext * ext) ||
         (sumInt (x :: y :: ts)).natAbs * (sumInt (x :: y :: ts)).natAbs >
           (ts.length + 1 + 1) * sumSqN (x :: y :: ts)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hcond_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    let extI : Int := ext
    let tsum := sumInt (x :: y :: ts)
    let lo0 := max (-extI) (tsum - ((ts.length + 1 : Nat) : Int) * extI)
    let hi0 := min extI (tsum + ((ts.length + 1 : Nat) : Int) * extI)
    let lo := if lo0.natAbs % 2 == p0 then lo0 else lo0 + 1
    have htsum_eq : tsum = x + sumInt (y :: ts) := rfl
    have hmul_cast : (((ts.length + 1) * ext : Nat) : Int) = ((ts.length + 1 : Nat) : Int) * extI := by
      rw [Int.natCast_mul]
    have hx_ge_lo0 : lo0 ≤ x := by dsimp only [lo0]; omega
    have hx_le_hi0 : x ≤ hi0 := by dsimp only [hi0]; omega
    have hx_ge_lo : lo ≤ x := by
      dsimp only [lo]; split <;> rename_i hc
      · exact hx_ge_lo0
      · simp only [beq_iff_eq] at hc; omega
    have hnotgt : ¬(lo > hi0) := by omega
    change (if lo > hi0 then false else
      anyStep 2 (fun z =>
        let zsq := z.natAbs * z.natAbs
        zsq ≤ sumSqN (x :: y :: ts) &&
        existsBadSVec ext okS (z :: acc) (ts.length + 1) (tsum - z) (sumSqN (x :: y :: ts) - zsq) (p1 :: restP))
        ((hi0 - lo).toNat / 2 + 1) lo) = true
    simp only [hnotgt, ↓reduceIte]
    apply anyStep_of_mem (by omega : (0 : Int) < 2) hx_ge_lo
    · dsimp only [lo]; split <;> rename_i hc <;> simp only [beq_iff_eq] at hc <;> omega
    · omega
    · have hsq_eq : sumSqN (x :: y :: ts) = x.natAbs * x.natAbs + sumSqN (y :: ts) := rfl
      have hsub1 : tsum - x = sumInt (y :: ts) := by omega
      have hsub2 : sumSqN (x :: y :: ts) - x.natAbs * x.natAbs = sumSqN (y :: ts) := by omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, hsub1, hsub2]
      exact ⟨by omega, ih⟩
  | [], _, _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _, _, [], hlen, _, _, _ => by simp at hlen
  | [_], _, _ :: _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _ :: _, _, [_], hlen, _, _, _ => by simp at hlen

def existsBadPairVec (ext : Nat) (okPair : List Int → List Int → Bool) (accD : List Int) :
    Nat → Int → Nat → Nat → Int → List Nat → List Nat → Bool
  | 0, needD, need2, remS, needS, _, pS =>
    needD == 0 && existsBadSVec ext (okPair accD) [] remS needS need2 pS
  | 1, needD, need2, remS, needS, [p0], pS =>
    let dsq := needD.natAbs * needD.natAbs
    needD.natAbs ≤ ext && needD.natAbs % 2 == p0 && dsq ≤ need2 &&
      existsBadSVec ext (okPair (needD :: accD)) [] remS needS (need2 - dsq) pS
  | remD + 1, needD, need2, remS, needS, p0 :: restP, pS =>
    let extI : Int := ext
    if needD.natAbs > (remD + 1) * ext then false
    else
      let lo0 := max (-extI) (needD - (remD : Int) * extI)
      let hi0 := min extI (needD + (remD : Int) * extI)
      let lo := if lo0.natAbs % 2 == p0 then lo0 else lo0 + 1
      if lo > hi0 then false
      else
        let steps := (hi0 - lo).toNat / 2 + 1
        anyStep 2 (fun x =>
          let xsq := x.natAbs * x.natAbs
          xsq ≤ need2 &&
            existsBadPairVec ext okPair (x :: accD) remD (needD - x) (need2 - xsq) remS needS restP pS) steps lo
  | _, _, _, _, _, _, _ => false

theorem existsBadPairVec_sound (ext : Nat) (okPair : List Int → List Int → Bool)
    (hok_perm : ∀ d₁ d₂ s₁ s₂, d₁.Perm d₂ → s₁.Perm s₂ → okPair d₁ s₁ = okPair d₂ s₂) :
    ∀ (ds accD ss : List Int) (pD pS : List Nat),
      ds.length = pD.length → ss.length = pS.length →
      (∀ x ∈ ds, x.natAbs ≤ ext) → (∀ y ∈ ss, y.natAbs ≤ ext) →
      ds.map (fun x => x.natAbs % 2) = pD →
      ss.map (fun y => y.natAbs % 2) = pS →
      okPair (ds ++ accD) ss = false →
      existsBadPairVec ext okPair accD ds.length (sumInt ds) (sumSqN ds + sumSqN ss) ss.length (sumInt ss) pD pS = true
  | [], accD, ss, [], pS, _, hsLen, _, hsBnd, _, hsPar, hbad => by
    simp only [List.nil_append] at hbad
    simp only [List.length_nil, existsBadPairVec, sumInt, sumSqN, List.map_nil, sumNat, Nat.zero_add,
      beq_self_eq_true, Bool.true_and]
    exact existsBadSVec_sound ext (okPair accD) (fun l₁ l₂ h => hok_perm accD accD l₁ l₂ (List.Perm.refl _) h)
      ss [] pS hsLen hsBnd hsPar (by simpa using hbad)
  | [x], accD, ss, [p0], pS, _, hsLen, hdBnd, hsBnd, hdPar, hsPar, hbad => by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hdPar
    have hx := hdBnd x (List.mem_cons_self ..)
    simp only [List.singleton_append] at hbad
    simp only [List.length_singleton, existsBadPairVec, sumInt, sumSqN, List.map_cons, List.map_nil,
      sumNat, Int.add_zero, Nat.add_zero, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨hx, hdPar⟩, by omega⟩, ?_⟩
    rw [Nat.add_sub_cancel_left]
    exact existsBadSVec_sound ext (okPair (x :: accD))
      (fun l₁ l₂ h => hok_perm _ _ l₁ l₂ (List.Perm.refl _) h)
      ss [] pS hsLen hsBnd hsPar (by simpa using hbad)
  | x :: y :: ts, accD, ss, p0 :: p1 :: restP, pS, hdLen, hsLen, hdBnd, hsBnd, hdPar, hsPar, hbad => by
    have hpar_cons : x.natAbs % 2 = p0 ∧ (y :: ts).map (fun z => z.natAbs % 2) = p1 :: restP := by
      simpa using hdPar
    have hx := hdBnd x (List.mem_cons_self ..)
    have hrest_bnd : ∀ z ∈ y :: ts, z.natAbs ≤ ext :=
      fun z hz => hdBnd z (List.mem_cons_of_mem x hz)
    have hbad' : okPair ((y :: ts) ++ (x :: accD)) ss = false := by
      rw [← hbad]; apply hok_perm _ _ _ _ List.perm_middle (List.Perm.refl _)
    have ih := existsBadPairVec_sound ext okPair hok_perm (y :: ts) (x :: accD) ss (p1 :: restP) pS
      (by simpa using hdLen) hsLen hrest_bnd hsBnd hpar_cons.2 hsPar hbad'
    have hs1 := sumInt_natAbs_le (x :: y :: ts) ext hdBnd
    have hrest_s1 := sumInt_natAbs_le (y :: ts) ext hrest_bnd
    simp only [List.length_cons] at hs1 hrest_s1 ⊢
    simp only [existsBadPairVec]
    have hcond_false : ¬((sumInt (x :: y :: ts)).natAbs > (ts.length + 1 + 1) * ext) := by omega
    simp only [hcond_false, ↓reduceIte]
    let extI : Int := ext
    let tsum := sumInt (x :: y :: ts)
    let lo0 := max (-extI) (tsum - ((ts.length + 1 : Nat) : Int) * extI)
    let hi0 := min extI (tsum + ((ts.length + 1 : Nat) : Int) * extI)
    let lo := if lo0.natAbs % 2 == p0 then lo0 else lo0 + 1
    have htsum_eq : tsum = x + sumInt (y :: ts) := rfl
    have hmul_cast : (((ts.length + 1) * ext : Nat) : Int) = ((ts.length + 1 : Nat) : Int) * extI := by
      rw [Int.natCast_mul]
    have hx_ge_lo0 : lo0 ≤ x := by dsimp only [lo0]; omega
    have hx_le_hi0 : x ≤ hi0 := by dsimp only [hi0]; omega
    have hx_ge_lo : lo ≤ x := by
      dsimp only [lo]; split <;> rename_i hc
      · exact hx_ge_lo0
      · simp only [beq_iff_eq] at hc; omega
    have hnotgt : ¬(lo > hi0) := by omega
    change (if lo > hi0 then false else
      anyStep 2 (fun z =>
        let zsq := z.natAbs * z.natAbs
        zsq ≤ sumSqN (x :: y :: ts) + sumSqN ss &&
        existsBadPairVec ext okPair (z :: accD) (ts.length + 1) (tsum - z)
          (sumSqN (x :: y :: ts) + sumSqN ss - zsq) ss.length (sumInt ss) (p1 :: restP) pS)
        ((hi0 - lo).toNat / 2 + 1) lo) = true
    simp only [hnotgt, ↓reduceIte]
    apply anyStep_of_mem (by omega : (0 : Int) < 2) hx_ge_lo
    · dsimp only [lo]; split <;> rename_i hc <;> simp only [beq_iff_eq] at hc <;> omega
    · omega
    · have hsq_eq : sumSqN (x :: y :: ts) = x.natAbs * x.natAbs + sumSqN (y :: ts) := rfl
      have hsub1 : tsum - x = sumInt (y :: ts) := by omega
      have hsub2 : sumSqN (x :: y :: ts) + sumSqN ss - x.natAbs * x.natAbs =
          sumSqN (y :: ts) + sumSqN ss := by omega
      simp only [Bool.and_eq_true, decide_eq_true_eq, hsub1, hsub2]
      exact ⟨by omega, ih⟩
  | [], _, _, _ :: _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, _, _, [], _, hlen, _, _, _, _, _, _ => by simp at hlen
  | [_], _, _, _ :: _ :: _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _ :: _, _, _, [_], _, hlen, _, _, _, _, _, _ => by simp at hlen

/-- Every list of integers `xs` can be partitioned into a permutation `ev ++ od` where
    all elements of `ev` are even and all elements of `od` are odd! -/
theorem perm_partition_mod2 (xs : List Int) :
    let ev := xs.filter (fun x => x.natAbs % 2 == 0)
    let od := xs.filter (fun x => x.natAbs % 2 == 1)
    xs.Perm (ev ++ od) ∧
    (ev ++ od).map (fun x => x.natAbs % 2) =
      List.replicate ev.length 0 ++ List.replicate od.length 1 := by
  let ev := xs.filter (fun x => x.natAbs % 2 == 0)
  let od := xs.filter (fun x => x.natAbs % 2 == 1)
  have hod : od = xs.filter (fun x => !(x.natAbs % 2 == 0)) :=
    List.filter_congr (fun x _ => by have : x.natAbs % 2 = 0 ∨ x.natAbs % 2 = 1 := by omega
                                     cases this with | inl h => simp [h] | inr h => simp [h])
  have hperm : xs.Perm (ev ++ od) := by
    rw [hod]; dsimp only [ev]
    clear hod od ev
    induction xs with
    | nil => exact List.Perm.refl []
    | cons a t ih =>
      cases h : (a.natAbs % 2 == 0)
      · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact (List.Perm.cons a ih).trans List.perm_middle.symm
      · simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact List.Perm.cons a ih
  have hmap_const : ∀ (L : List Int) (c : Nat), (∀ x ∈ L, x.natAbs % 2 = c) →
      L.map (fun x => x.natAbs % 2) = List.replicate L.length c := by
    intro L c hc
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ]
      rw [hc a (List.mem_cons_self ..), ih (fun z hz => hc z (List.mem_cons_of_mem a hz))]
  refine ⟨hperm, ?_⟩
  rw [List.map_append]
  rw [hmap_const ev 0 (fun x hx => by have := (List.mem_filter.mp hx).2; simpa using this)]
  rw [hmap_const od 1 (fun x hx => by have := (List.mem_filter.mp hx).2; simpa using this)]

/-- Mod-4 partition for odd integers (`mod4N x ∈ {1, 3}`). -/
theorem perm_partition_mod4_odd (xs : List Int) (hodd : ∀ x ∈ xs, mod4N x = 1 ∨ mod4N x = 3) :
    let r1 := xs.filter (fun x => mod4N x == 1)
    let r3 := xs.filter (fun x => mod4N x == 3)
    xs.Perm (r1 ++ r3) ∧
    (r1 ++ r3).map mod4N = List.replicate r1.length 1 ++ List.replicate r3.length 3 := by
  let r1 := xs.filter (fun x => mod4N x == 1)
  let r3 := xs.filter (fun x => mod4N x == 3)
  have hr3 : r3 = xs.filter (fun x => !(mod4N x == 1)) :=
    List.filter_congr (fun x hx => by
      cases hodd x hx with | inl h => simp [h] | inr h => simp [h])
  have hperm : xs.Perm (r1 ++ r3) := by
    rw [hr3]; dsimp only [r1]
    clear hr3 r3 r1 hodd
    induction xs with
    | nil => exact List.Perm.refl []
    | cons a t ih =>
      cases h : (mod4N a == 1)
      · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        exact (List.Perm.cons a ih).trans List.perm_middle.symm
      · simp only [List.filter_cons, h, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact List.Perm.cons a ih
  have hmap_const : ∀ (L : List Int) (c : Nat), (∀ x ∈ L, mod4N x = c) →
      L.map mod4N = List.replicate L.length c := by
    intro L c hc
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ]
      rw [hc a (List.mem_cons_self ..), ih (fun z hz => hc z (List.mem_cons_of_mem a hz))]
  refine ⟨hperm, ?_⟩
  rw [List.map_append]
  rw [hmap_const r1 1 (fun x hx => by have := (List.mem_filter.mp hx).2; simpa using this)]
  rw [hmap_const r3 3 (fun x hx => by have := (List.mem_filter.mp hx).2; simpa using this)]

#print axioms cauchy_schwarz_nat
#print axioms sumSqN_symList
#print axioms sym_band_stats
#print axioms existsPairVecN_sound
#print axioms existsPairVecMod4_sound
#print axioms existsBadPairVec_sound

end QueenDom.OddOrthodoxArith
