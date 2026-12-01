/-
  QueenDom/EvenOddlineMoments.lean

  Formal verification (pure Lean 4 core, zero Mathlib, zero `sorry`, zero `native_decide`)
  of Priority 3 — Proposition 4.1 & `even_oddline_moments.py`:
  Exact diagonal-moment exclusion for odd-line monochromatic `k`-queen dominating
  sets on even boards `Q_(2k)`, and kernel-verified exclusion of
  `Q_66, Q_68, Q_70, Q_72, Q_74`.

  Mathematical summary:
  Suppose `D : DomSet (2*k) k` (`k ≥ 2`) occupies every odd row and every odd column
  (`1, 3, ..., 2k - 1`). Then:
    1. `D` forms a permutation on `O × O` where `O = {1, 3, ..., 2k - 1}`, leaving
       `E = {0, 2, ..., 2k - 2}` completely empty in rows and columns.
    2. Its difference and sum diagonal multisets `T = D.queens.map diagT` and
       `S = D.queens.map diagS` satisfy:
         `∑ T = 0`, `∑ S = 2 ∑ O`, `∑ (t² : t ∈ T) + ∑ (s² : s ∈ S) = 4 ∑ (o² : o ∈ O)`.
    3. Covering `(0, 0) ∈ E × E` forces `0 ∈ T`. For each residue `r ∈ {0, 2} (mod 4)`,
       letting `m_r` be the smallest positive `m ≡ r (mod 4)` with `m > 2k - 2` or
       `±m ∉ T`, every `t ∈ allT` with `t ≡ r (mod 4)` and `|t| < m_r` lies in `T`,
       and every `s ∈ allS` with `s ≡ r (mod 4)` and `m_r ≤ s ≤ 4k - 4 - m_r` lies in `S`.
    4. Computing the required multisets `T_req, S_req` leaves remainders `T_extra, S_extra`
       matching exact first- and second-moment targets; exhaustive kernel verification
       (`by decide`, zero `native_decide`) proves zero solutions exist for
       `Q_66` (`k = 33`), `Q_68` (`k = 34`), `Q_70` (`k = 35`), `Q_72` (`k = 36`),
       and `Q_74` (`k = 37`).
-/

import QueenDom.BoardCore

namespace QueenDom.EvenOddlineMoments

open QueenDom.BoardCore

/-! ### Reusable multiset / permutation & diagonal-moment helpers -/

/-- If `sub` has no duplicates and every element of `sub` appears in `l`, then `l` is a
    permutation of `sub ++ rest` for some `rest`. -/
theorem exists_perm_append_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {sub l : List α}, sub.Nodup → (∀ x ∈ sub, x ∈ l) →
      ∃ rest : List α, l.Perm (sub ++ rest)
  | [], l, _, _ => ⟨l, List.Perm.refl l⟩
  | a :: as, l, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l := hsub a (List.mem_cons_self ..)
    have hperm1 : l.Perm (a :: l.erase a) := List.perm_cons_erase ha
    have hsub' : ∀ x ∈ as, x ∈ l.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
      have hxl : x ∈ l := hsub x (List.mem_cons_of_mem a hx)
      exact (List.mem_erase_of_ne hne).mpr hxl
    match exists_perm_append_of_nodup_subset hnd.2 hsub' with
    | ⟨rest, hperm2⟩ =>
      exact ⟨rest, hperm1.trans (List.Perm.cons a hperm2)⟩

/-- If `sub` has no duplicates, `sub ⊆ l`, and `sub.length = l.length`, then `l.Perm sub`. -/
theorem perm_of_nodup_subset_eq_length {α : Type} [DecidableEq α] {sub l : List α}
    (hnd : sub.Nodup) (hsub : ∀ x ∈ sub, x ∈ l) (hlen : sub.length = l.length) :
    l.Perm sub := by
  match exists_perm_append_of_nodup_subset hnd hsub with
  | ⟨rest, hperm⟩ =>
    have hlen' := hperm.length_eq
    rw [List.length_append] at hlen'
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hrest, List.append_nil] at hperm
    exact hperm

/-- Existence of a minimum witness in a list of natural numbers. -/
theorem exists_min_in_list (P : Nat → Prop) [DecidablePred P] :
    ∀ (xs : List Nat), (∃ x ∈ xs, P x) →
      ∃ m ∈ xs, P m ∧ ∀ x ∈ xs, x < m → ¬ P x
  | [], ⟨_, hmem, _⟩ => by cases hmem
  | a :: as, hex => by
    by_cases hP : P a
    · by_cases hrest : ∃ x ∈ as, P x
      · match exists_min_in_list P as hrest with
        | ⟨m, hm_mem, hmP, hm_min⟩ =>
          by_cases hlt : a ≤ m
          · refine ⟨a, List.mem_cons_self .., hP, fun x hx hxa => ?_⟩
            cases List.mem_cons.mp hx with
            | inl h => omega
            | inr h => exact hm_min x h (by omega)
          · refine ⟨m, List.mem_cons_of_mem a hm_mem, hmP, fun x hx hxm => ?_⟩
            cases List.mem_cons.mp hx with
            | inl h => omega
            | inr h => exact hm_min x h hxm
      · refine ⟨a, List.mem_cons_self .., hP, fun x hx hxa => ?_⟩
        cases List.mem_cons.mp hx with
        | inl h => omega
        | inr h => exact fun hPx => hrest ⟨x, h, hPx⟩
    · have hrest : ∃ x ∈ as, P x := by
        match hex with
        | ⟨x, hx, hPx⟩ =>
          cases List.mem_cons.mp hx with
          | inl h => exact absurd (h ▸ hPx) hP
          | inr h => exact ⟨x, h, hPx⟩
      match exists_min_in_list P as hrest with
      | ⟨m, hm_mem, hmP, hm_min⟩ =>
        refine ⟨m, List.mem_cons_of_mem a hm_mem, hmP, fun x hx hxm => ?_⟩
        cases List.mem_cons.mp hx with
        | inl h => exact h ▸ hP
        | inr h => exact hm_min x h hxm

theorem sumInt_map_sub {α : Type} (l : List α) (f g : α → Int) :
    sumInt (l.map (fun x => f x - g x)) = sumInt (l.map f) - sumInt (l.map g) := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih => simp only [List.map_cons, sumInt, ih]; omega

theorem sumInt_map_const_mul {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumInt (l.map (fun x => c * f x)) = c * sumInt (l.map f) := by
  induction l with
  | nil => simp [sumInt]
  | cons a t ih =>
    simp only [List.map_cons, sumInt, ih]
    rw [Int.mul_add]

theorem sq_diag_identity (x y : Int) :
    (y - x) * (y - x) + (x + y) * (x + y) = 2 * (x * x) + 2 * (y * y) := by
  have h1 : (y - x) * (y - x) = y * y - 2 * (x * y) + x * x := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
  have h2 : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
  omega

theorem sumInt_diagT (qs : List Coord) :
    sumInt (qs.map diagT) =
      sumInt (qs.map (fun q => (q.2 : Int))) - sumInt (qs.map (fun q => (q.1 : Int))) := by
  exact sumInt_map_sub qs (fun q => (q.2 : Int)) (fun q => (q.1 : Int))

theorem sumInt_diagS (qs : List Coord) :
    sumInt (qs.map diagS) =
      sumInt (qs.map (fun q => (q.1 : Int))) + sumInt (qs.map (fun q => (q.2 : Int))) := by
  exact sumInt_map_add qs (fun q => (q.1 : Int)) (fun q => (q.2 : Int))

theorem sumInt_diag_sq (qs : List Coord) :
    sumInt (qs.map (fun q => diagT q * diagT q)) +
    sumInt (qs.map (fun q => diagS q * diagS q)) =
      2 * sumInt (qs.map (fun q => (q.1 : Int) * (q.1 : Int))) +
      2 * sumInt (qs.map (fun q => (q.2 : Int) * (q.2 : Int))) := by
  induction qs with
  | nil => simp [sumInt]
  | cons q t ih =>
    simp only [List.map_cons, sumInt]
    have hsq := sq_diag_identity (q.1 : Int) (q.2 : Int)
    have hdt : diagT q = (q.2 : Int) - (q.1 : Int) := rfl
    have hds : diagS q = (q.1 : Int) + (q.2 : Int) := rfl
    rw [hdt, hds]
    omega

/-! ### Odd-line monochromatic covers on `Q_(2k)` -/

/-- Predicate: `Q_(2k)` admits a `k`-queen dominating set occupying all `k` odd rows and
    all `k` odd columns. -/
def HasOddlineCover (k : Nat) : Prop :=
  ∃ D : DomSet (2 * k) k,
    (∀ i < k, occRow D (2 * i + 1)) ∧ (∀ i < k, occCol D (2 * i + 1))

def oddIndices (k : Nat) : List Nat :=
  (List.range k).map (fun i => 2 * i + 1)

def oddSum1 (k : Nat) : Int :=
  sumInt ((oddIndices k).map (fun (o : Nat) => (o : Int)))

def oddSum2 (k : Nat) : Int :=
  sumInt ((oddIndices k).map (fun (o : Nat) => (o : Int) * (o : Int)))

def allT (k : Nat) : List Int :=
  (List.range (2 * k - 1)).map (fun (i : Nat) => 2 * (i : Int) - ((2 * k - 2 : Nat) : Int))

def allS (k : Nat) : List Int :=
  (List.range (2 * k - 1)).map (fun (i : Nat) => 2 * (i : Int) + 2)

def inAllT (k : Nat) (t : Int) : Bool :=
  decide (t % 2 = 0 ∧ -((2 * k - 2 : Nat) : Int) ≤ t ∧ t ≤ ((2 * k - 2 : Nat) : Int))

def inAllS (k : Nat) (s : Int) : Bool :=
  decide (s % 2 = 0 ∧ 2 ≤ s ∧ s ≤ ((4 * k - 2 : Nat) : Int))

def m0Cands (k : Nat) : List Nat :=
  (List.range (k / 2 + 1)).map (fun i => 4 * i + 4)

def m2Cands (k : Nat) : List Nat :=
  (List.range ((k + 1) / 2 + 1)).map (fun i => 4 * i + 2)

def reqT (k m0 m2 : Nat) : List Int :=
  (allT k).filter (fun t =>
    decide ((t % 4 = 0 ∧ t.natAbs < m0) ∨ (t % 4 = 2 ∧ t.natAbs < m2)))

def reqS (k m0 m2 : Nat) : List Int :=
  (allS k).filter (fun s =>
    decide ((s % 4 = 0 ∧ (m0 : Int) ≤ s ∧ s ≤ ((4 * k - 4 : Nat) : Int) - (m0 : Int)) ∨
            (s % 4 = 2 ∧ (m2 : Int) ≤ s ∧ s ≤ ((4 * k - 4 : Nat) : Int) - (m2 : Int))))

def sumSq (l : List Int) : Int :=
  sumInt (l.map (fun x => x * x))

/-- Sound boolean check: returns `true` only if NO valid remainder `(T_extra, S_extra)`
    of lengths `(remT, remS)` in `allT k` / `allS k` can satisfy the exact moment equations. -/
def noRemainderHit (k remT remS : Nat) (needT1 needS1 need2 : Int) : Bool :=
  match remT, remS with
  | 0, 0 => !(needT1 == 0 && needS1 == 0 && need2 == 0)
  | 1, 0 => !(inAllT k needT1 && needS1 == 0 && needT1 * needT1 == need2)
  | 0, 1 => !(needT1 == 0 && inAllS k needS1 && needS1 * needS1 == need2)
  | 1, 1 => !(inAllT k needT1 && inAllS k needS1 && needT1 * needT1 + needS1 * needS1 == need2)
  | 2, 0 =>
      !(needS1 == 0 && (allT k).any (fun t1 =>
        let t2 := needT1 - t1
        inAllT k t2 && t1 * t1 + t2 * t2 == need2))
  | 0, 2 =>
      !(needT1 == 0 && (allS k).any (fun s1 =>
        let s2 := needS1 - s1
        inAllS k s2 && s1 * s1 + s2 * s2 == need2))
  | _, _ => false

def pairExcluded (k m0 m2 : Nat) : Bool :=
  let tReq := reqT k m0 m2
  let sReq := reqS k m0 m2
  if tReq.length > k || sReq.length > k then true
  else
    let remT := k - tReq.length
    let remS := k - sReq.length
    let needT1 := -sumInt tReq
    let needS1 := 2 * oddSum1 k - sumInt sReq
    let need2 := 4 * oddSum2 k - sumSq tReq - sumSq sReq
    noRemainderHit k remT remS needT1 needS1 need2

/-- Complete executable odd-line monochromatic moment exclusion for `Q_(2k)`. -/
def evenOddlineExcluded (k : Nat) : Bool :=
  (m0Cands k).all fun m0 =>
    (m2Cands k).all fun m2 =>
      pairExcluded k m0 m2

/-! ### Structural properties of `allT`, `allS`, `noRemainderHit` -/

theorem nodup_allT (k : Nat) : (allT k).Nodup :=
  nodup_map_of_inj List.nodup_range (fun _ _ _ _ h => by omega)

theorem nodup_allS (k : Nat) : (allS k).Nodup :=
  nodup_map_of_inj List.nodup_range (fun _ _ _ _ h => by omega)

theorem mem_allT_iff {k : Nat} (hk : 1 ≤ k) (t : Int) :
    t ∈ allT k ↔ inAllT k t = true := by
  simp only [allT, inAllT, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · intro ⟨i, hi, hti⟩; omega
  · intro ⟨heven, hlo, hhi⟩
    refine ⟨((t + ((2 * k - 2 : Nat) : Int)) / 2).toNat, ?_, ?_⟩ <;> omega

theorem mem_allS_iff {k : Nat} (hk : 1 ≤ k) (s : Int) :
    s ∈ allS k ↔ inAllS k s = true := by
  simp only [allS, inAllS, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · intro ⟨i, hi, hsi⟩; omega
  · intro ⟨heven, hlo, hhi⟩
    refine ⟨((s - 2) / 2).toNat, ?_, ?_⟩ <;> omega

theorem noRemainderHit_sound {k : Nat} (hk : 1 ≤ k)
    {tEx sEx : List Int} {needT1 needS1 need2 : Int}
    (ht_in : ∀ t ∈ tEx, inAllT k t = true)
    (hs_in : ∀ s ∈ sEx, inAllS k s = true)
    (hT1 : sumInt tEx = needT1)
    (hS1 : sumInt sEx = needS1)
    (h2 : sumSq tEx + sumSq sEx = need2)
    (hno : noRemainderHit k tEx.length sEx.length needT1 needS1 need2 = true) :
    False := by
  cases tEx with
  | nil =>
    cases sEx with
    | nil =>
      simp only [List.length_nil, noRemainderHit, sumInt, sumSq, List.map_nil] at hno hT1 hS1 h2
      subst hT1; subst hS1; subst h2; simp at hno
    | cons s1 sr =>
      cases sr with
      | nil =>
        simp only [List.length_nil, List.length_cons, noRemainderHit, sumInt, sumSq,
          List.map_nil, List.map_cons, Int.add_zero, Int.zero_add] at hno hT1 hS1 h2
        have hs1 := hs_in s1 (List.mem_cons_self ..)
        subst hT1; subst hS1; subst h2
        simp [hs1] at hno
      | cons s2 sr' =>
        cases sr' with
        | nil =>
          simp only [List.length_nil, List.length_cons, noRemainderHit, sumInt, sumSq,
            List.map_nil, List.map_cons, Int.add_zero, Int.zero_add,
            Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hno hT1 hS1 h2
          have hs1 := hs_in s1 (List.mem_cons_self ..)
          have hs2 := hs_in s2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          cases hno with
          | inl hne => exact hne hT1.symm
          | inr hany =>
            have hmem : s1 ∈ allS k := (mem_allS_iff hk s1).mpr hs1
            have hfalse := List.any_eq_false.mp hany s1 hmem
            have hs2_eq : needS1 - s1 = s2 := by omega
            have hsq_eq : s1 * s1 + s2 * s2 = need2 := by omega
            simp [hs2_eq, hs2, hsq_eq] at hfalse
        | cons _ _ =>
          simp only [List.length_nil, List.length_cons, noRemainderHit] at hno
          cases hno
  | cons t1 tr =>
    cases tr with
    | nil =>
      cases sEx with
      | nil =>
        simp only [List.length_nil, List.length_cons, noRemainderHit, sumInt, sumSq,
          List.map_nil, List.map_cons, Int.add_zero] at hno hT1 hS1 h2
        have ht1 := ht_in t1 (List.mem_cons_self ..)
        subst hT1; subst hS1; subst h2
        simp [ht1] at hno
      | cons s1 sr =>
        cases sr with
        | nil =>
          simp only [List.length_nil, List.length_cons, noRemainderHit, sumInt, sumSq,
            List.map_nil, List.map_cons, Int.add_zero] at hno hT1 hS1 h2
          have ht1 := ht_in t1 (List.mem_cons_self ..)
          have hs1 := hs_in s1 (List.mem_cons_self ..)
          subst hT1; subst hS1; subst h2
          simp [ht1, hs1] at hno
        | cons _ _ =>
          simp only [List.length_nil, List.length_cons, noRemainderHit] at hno
          cases hno
    | cons t2 tr' =>
      cases tr' with
      | nil =>
        cases sEx with
        | nil =>
          simp only [List.length_nil, List.length_cons, noRemainderHit, sumInt, sumSq,
            List.map_nil, List.map_cons, Int.add_zero,
            Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hno hT1 hS1 h2
          have ht1 := ht_in t1 (List.mem_cons_self ..)
          have ht2 := ht_in t2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          cases hno with
          | inl hne => exact hne hS1.symm
          | inr hany =>
            have hmem : t1 ∈ allT k := (mem_allT_iff hk t1).mpr ht1
            have hfalse := List.any_eq_false.mp hany t1 hmem
            have ht2_eq : needT1 - t1 = t2 := by omega
            have hsq_eq : t1 * t1 + t2 * t2 = need2 := by omega
            simp [ht2_eq, ht2, hsq_eq] at hfalse
        | cons _ _ =>
          simp only [List.length_nil, List.length_cons, noRemainderHit] at hno
          cases hno
      | cons _ _ =>
        simp only [List.length_cons, noRemainderHit] at hno
        cases hno

/-! ### Main soundness theorem (Proposition 4.1) -/

/-- **Proposition 4.1 soundness:** if `evenOddlineExcluded k = true` (`k ≥ 2`), then `Q_(2k)`
    admits NO `k`-queen dominating set occupying all `k` odd rows and all `k` odd columns. -/
theorem evenOddlineExcluded_sound (k : Nat) (hk : 2 ≤ k)
    (hexcl : evenOddlineExcluded k = true) : ¬ HasOddlineCover k := by
  intro ⟨D, hoddR, hoddC⟩
  -- 1. `D.queens.map Prod.fst` and `D.queens.map Prod.snd` are permutations of `oddIndices k`.
  have hO_nd : (oddIndices k).Nodup :=
    nodup_map_of_inj List.nodup_range (fun _ _ _ _ h => by omega)
  have hO_len : (oddIndices k).length = k := by simp [oddIndices]
  have hpermX : (D.queens.map Prod.fst).Perm (oddIndices k) := by
    apply perm_of_nodup_subset_eq_length hO_nd
    · intro x hx
      simp only [oddIndices, List.mem_map, List.mem_range] at hx
      match hx with
      | ⟨i, hi, hix⟩ =>
        subst hix
        match hoddC i hi with
        | ⟨q, hq, hqx⟩ => exact List.mem_map.mpr ⟨q, hq, hqx⟩
    · rw [hO_len, List.length_map, D.card]
  have hpermY : (D.queens.map Prod.snd).Perm (oddIndices k) := by
    apply perm_of_nodup_subset_eq_length hO_nd
    · intro y hy
      simp only [oddIndices, List.mem_map, List.mem_range] at hy
      match hy with
      | ⟨i, hi, hiy⟩ =>
        subst hiy
        match hoddR i hi with
        | ⟨q, hq, hqy⟩ => exact List.mem_map.mpr ⟨q, hq, hqy⟩
    · rw [hO_len, List.length_map, D.card]
  -- Every queen lies on `O × O` (both coordinates odd and in `[1, 2k - 1]`).
  have hq_odd : ∀ q ∈ D.queens, q.1 % 2 = 1 ∧ q.2 % 2 = 1 ∧ 1 ≤ q.1 ∧ q.1 ≤ 2 * k - 1 ∧
      1 ≤ q.2 ∧ q.2 ≤ 2 * k - 1 := by
    intro q hq
    have hx : q.1 ∈ oddIndices k := hpermX.subset (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hy : q.2 ∈ oddIndices k := hpermY.subset (List.mem_map.mpr ⟨q, hq, rfl⟩)
    simp only [oddIndices, List.mem_map, List.mem_range] at hx hy
    match hx, hy with
    | ⟨i, hi, hix⟩, ⟨j, hj, hjy⟩ => omega
  -- Every even row / even column is empty.
  have heven_emptyC : ∀ a < k, ¬ occCol D (2 * a) := by
    intro a _ ⟨q, hq, hqx⟩
    have := hq_odd q hq; omega
  have heven_emptyR : ∀ b < k, ¬ occRow D (2 * b) := by
    intro b _ ⟨q, hq, hqy⟩
    have := hq_odd q hq; omega
  -- 2. Exact diagonal multisets `T`, `S` and their first & second moments.
  let T := D.queens.map diagT
  let S := D.queens.map diagS
  have hT_in : ∀ t ∈ T, inAllT k t = true := by
    intro t ht
    rw [List.mem_map] at ht
    match ht with
    | ⟨q, hq, hqt⟩ =>
      have := hq_odd q hq
      subst hqt; simp only [inAllT, decide_eq_true_eq]; unfold diagT; omega
  have hS_in : ∀ s ∈ S, inAllS k s = true := by
    intro s hs
    rw [List.mem_map] at hs
    match hs with
    | ⟨q, hq, hqs⟩ =>
      have := hq_odd q hq
      subst hqs; simp only [inAllS, decide_eq_true_eq]; unfold diagS; omega
  have hX1 : sumInt (D.queens.map (fun q => (q.1 : Int))) = oddSum1 k := by
    have h1 : D.queens.map (fun q => (q.1 : Int)) =
        (D.queens.map Prod.fst).map (fun (o : Nat) => (o : Int)) := by
      rw [List.map_map]; rfl
    rw [h1]; exact sumInt_perm (hpermX.map _)
  have hY1 : sumInt (D.queens.map (fun q => (q.2 : Int))) = oddSum1 k := by
    have h1 : D.queens.map (fun q => (q.2 : Int)) =
        (D.queens.map Prod.snd).map (fun (o : Nat) => (o : Int)) := by
      rw [List.map_map]; rfl
    rw [h1]; exact sumInt_perm (hpermY.map _)
  have hX2 : sumInt (D.queens.map (fun q => (q.1 : Int) * (q.1 : Int))) = oddSum2 k := by
    have h1 : D.queens.map (fun q => (q.1 : Int) * (q.1 : Int)) =
        (D.queens.map Prod.fst).map (fun (o : Nat) => (o : Int) * (o : Int)) := by
      rw [List.map_map]; rfl
    rw [h1]; exact sumInt_perm (hpermX.map _)
  have hY2 : sumInt (D.queens.map (fun q => (q.2 : Int) * (q.2 : Int))) = oddSum2 k := by
    have h1 : D.queens.map (fun q => (q.2 : Int) * (q.2 : Int)) =
        (D.queens.map Prod.snd).map (fun (o : Nat) => (o : Int) * (o : Int)) := by
      rw [List.map_map]; rfl
    rw [h1]; exact sumInt_perm (hpermY.map _)
  have hsumT : sumInt T = 0 := by
    dsimp only [T]; rw [sumInt_diagT, hX1, hY1]; omega
  have hsumS : sumInt S = 2 * oddSum1 k := by
    dsimp only [S]; rw [sumInt_diagS, hX1, hY1]; omega
  have hsum2 : sumSq T + sumSq S = 4 * oddSum2 k := by
    dsimp only [T, S, sumSq]
    rw [List.map_map, List.map_map]
    have h := sumInt_diag_sq D.queens
    rw [hX2, hY2] at h
    exact by simpa [Function.comp_def] using (by omega : sumInt (D.queens.map (fun q => diagT q * diagT q)) +
      sumInt (D.queens.map (fun q => diagS q * diagS q)) = 4 * oddSum2 k)
  -- 3. Corner `(0, 0)` forces `occT D 0`.
  have h0T : occT D 0 := by
    have hcov := empty_intersection_diag_covered D (by omega : 0 < 2 * k) (by omega : 0 < 2 * k)
      (heven_emptyC 0 (by omega)) (heven_emptyR 0 (by omega))
    cases hcov with
    | inl hT => simpa [diagT] using hT
    | inr hS =>
      match hS with
      | ⟨q, hq, hqs⟩ =>
        have := hq_odd q hq; unfold diagS at hqs; omega
  -- 4. Minimal missing radii `m0 ∈ m0Cands k`, `m2 ∈ m2Cands k`.
  let P (m : Nat) : Prop := (m > 2 * k - 2) ∨ ¬ occT D (m : Int) ∨ ¬ occT D (-(m : Int))
  have hex0 : ∃ m ∈ m0Cands k, P m := by
    refine ⟨4 * (k / 2) + 4, ?_, Or.inl (by omega)⟩
    simp only [m0Cands, List.mem_map, List.mem_range]
    exact ⟨k / 2, by omega, rfl⟩
  have hex2 : ∃ m ∈ m2Cands k, P m := by
    refine ⟨4 * ((k + 1) / 2) + 2, ?_, Or.inl (by omega)⟩
    simp only [m2Cands, List.mem_map, List.mem_range]
    exact ⟨(k + 1) / 2, by omega, rfl⟩
  match exists_min_in_list P (m0Cands k) hex0, exists_min_in_list P (m2Cands k) hex2 with
  | ⟨m0, hm0_mem, hm0_P, hm0_min⟩, ⟨m2, hm2_mem, hm2_P, hm2_min⟩ =>
    have hm0_mod : m0 % 4 = 0 ∧ 4 ≤ m0 := by
      simp only [m0Cands, List.mem_map, List.mem_range] at hm0_mem
      match hm0_mem with | ⟨i, _, hi⟩ => omega
    have hm2_mod : m2 % 4 = 2 ∧ 2 ≤ m2 := by
      simp only [m2Cands, List.mem_map, List.mem_range] at hm2_mem
      match hm2_mem with | ⟨i, _, hi⟩ => omega
    -- Every `t ∈ reqT k m0 m2` appears in `T`.
    have hreqT_sub : ∀ t ∈ reqT k m0 m2, t ∈ T := by
      intro t ht
      simp only [reqT, List.mem_filter, decide_eq_true_eq] at ht
      have ht_bnd := (mem_allT_iff (by omega) t).mp ht.1
      simp only [inAllT, decide_eq_true_eq] at ht_bnd
      have hocc : occT D t := by
        cases ht.2 with
        | inl h0 =>
          by_cases htz : t = 0
          · exact htz ▸ h0T
          · have hmem : t.natAbs ∈ m0Cands k := by
              simp only [m0Cands, List.mem_map, List.mem_range]
              exact ⟨t.natAbs / 4 - 1, by omega, by omega⟩
            have hnotP := hm0_min t.natAbs hmem h0.2
            have hpos : occT D (t.natAbs : Int) :=
              Classical.byContradiction fun h => hnotP (Or.inr (Or.inl h))
            have hneg : occT D (-(t.natAbs : Int)) :=
              Classical.byContradiction fun h => hnotP (Or.inr (Or.inr h))
            by_cases ht_ge : 0 ≤ t
            · have : (t.natAbs : Int) = t := by omega
              exact this ▸ hpos
            · have : -(t.natAbs : Int) = t := by omega
              exact this ▸ hneg
        | inr h2 =>
          have hmem : t.natAbs ∈ m2Cands k := by
            simp only [m2Cands, List.mem_map, List.mem_range]
            exact ⟨t.natAbs / 4, by omega, by omega⟩
          have hnotP := hm2_min t.natAbs hmem h2.2
          have hpos : occT D (t.natAbs : Int) :=
            Classical.byContradiction fun h => hnotP (Or.inr (Or.inl h))
          have hneg : occT D (-(t.natAbs : Int)) :=
            Classical.byContradiction fun h => hnotP (Or.inr (Or.inr h))
          by_cases ht_ge : 0 ≤ t
          · have : (t.natAbs : Int) = t := by omega
            exact this ▸ hpos
          · have : -(t.natAbs : Int) = t := by omega
            exact this ▸ hneg
      match hocc with
      | ⟨q, hq, hqt⟩ => exact List.mem_map.mpr ⟨q, hq, hqt⟩
    -- Helper: if `m` is even, satisfies `P m`, `s % 4 = m % 4`, and `m ≤ s ≤ 4k - 4 - m`, then `occS D s`.
    have hforceS : ∀ (m : Nat) (s : Int), m % 2 = 0 → P m → (m : Int) % 4 = s % 4 →
        (m : Int) ≤ s → s ≤ ((4 * k - 4 : Nat) : Int) - (m : Int) → occS D s := by
      intro m s hm_even hPm hmod hlo hhi
      have hm_le : m ≤ 2 * k - 2 := by omega
      have hmiss : ¬ occT D (m : Int) ∨ ¬ occT D (-(m : Int)) := by
        cases hPm with
        | inl hgt => omega
        | inr h => exact h
      let a : Nat := ((s - (m : Int)) / 4).toNat
      let b : Nat := ((s + (m : Int)) / 4).toNat
      have ha_lt : a < k := by omega
      have hb_lt : b < k := by omega
      have hab_sum : ((2 * a : Nat) : Int) + ((2 * b : Nat) : Int) = s := by omega
      have hab_diff : ((2 * b : Nat) : Int) - ((2 * a : Nat) : Int) = (m : Int) := by omega
      cases hmiss with
      | inl hno_pos =>
        have hcov := empty_intersection_diag_covered D (by omega : 2 * a < 2 * k)
          (by omega : 2 * b < 2 * k) (heven_emptyC a ha_lt) (heven_emptyR b hb_lt)
        cases hcov with
        | inl hT => unfold diagT at hT; rw [hab_diff] at hT; exact absurd hT hno_pos
        | inr hS => unfold diagS at hS; rw [hab_sum] at hS; exact hS
      | inr hno_neg =>
        have hcov := empty_intersection_diag_covered D (by omega : 2 * b < 2 * k)
          (by omega : 2 * a < 2 * k) (heven_emptyC b hb_lt) (heven_emptyR a ha_lt)
        cases hcov with
        | inl hT =>
          have hneg : diagT (2 * b, 2 * a) = -(m : Int) := by unfold diagT; omega
          rw [hneg] at hT; exact absurd hT hno_neg
        | inr hS =>
          have hsum : diagS (2 * b, 2 * a) = s := by unfold diagS; omega
          rw [hsum] at hS; exact hS
    -- Every `s ∈ reqS k m0 m2` appears in `S`.
    have hreqS_sub : ∀ s ∈ reqS k m0 m2, s ∈ S := by
      intro s hs
      simp only [reqS, List.mem_filter, decide_eq_true_eq] at hs
      have hocc : occS D s := by
        cases hs.2 with
        | inl h0 => exact hforceS m0 s (by omega) hm0_P (by omega) h0.2.1 h0.2.2
        | inr h2 => exact hforceS m2 s (by omega) hm2_P (by omega) h2.2.1 h2.2.2
      match hocc with
      | ⟨q, hq, hqs⟩ => exact List.mem_map.mpr ⟨q, hq, hqs⟩
    -- 5. Decompose `T ~ reqT ++ tEx` and `S ~ reqS ++ sEx`, and derive a contradiction from `pairExcluded`.
    have hpair : pairExcluded k m0 m2 = true := by
      simp only [evenOddlineExcluded, List.all_eq_true] at hexcl
      exact hexcl m0 hm0_mem m2 hm2_mem
    have hndT : (reqT k m0 m2).Nodup := (nodup_allT k).filter _
    have hndS : (reqS k m0 m2).Nodup := (nodup_allS k).filter _
    match exists_perm_append_of_nodup_subset hndT hreqT_sub,
          exists_perm_append_of_nodup_subset hndS hreqS_sub with
    | ⟨tEx, hpermT⟩, ⟨sEx, hpermS⟩ =>
      have hT_len : (reqT k m0 m2).length + tEx.length = k := by
        have := hpermT.length_eq
        rw [List.length_append] at this
        have hTk : T.length = k := by simp [T, D.card]
        omega
      have hS_len : (reqS k m0 m2).length + sEx.length = k := by
        have := hpermS.length_eq
        rw [List.length_append] at this
        have hSk : S.length = k := by simp [S, D.card]
        omega
      have hno : noRemainderHit k tEx.length sEx.length
          (-sumInt (reqT k m0 m2))
          (2 * oddSum1 k - sumInt (reqS k m0 m2))
          (4 * oddSum2 k - sumSq (reqT k m0 m2) - sumSq (reqS k m0 m2)) = true := by
        unfold pairExcluded at hpair
        have hcond_false : ((reqT k m0 m2).length > k || (reqS k m0 m2).length > k) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        dsimp only at hpair
        rw [hcond_false] at hpair
        simp only [Bool.false_eq_true, ↓reduceIte] at hpair
        have hrt : k - (reqT k m0 m2).length = tEx.length := by omega
        have hrs : k - (reqS k m0 m2).length = sEx.length := by omega
        rw [hrt, hrs] at hpair
        exact hpair
      have htEx_in : ∀ t ∈ tEx, inAllT k t = true :=
        fun t ht => hT_in t (hpermT.symm.subset (List.mem_append_right _ ht))
      have hsEx_in : ∀ s ∈ sEx, inAllS k s = true :=
        fun s hs => hS_in s (hpermS.symm.subset (List.mem_append_right _ hs))
      have hT1_eq : sumInt tEx = -sumInt (reqT k m0 m2) := by
        have h := sumInt_perm hpermT
        rw [sumInt_append, hsumT] at h; omega
      have hS1_eq : sumInt sEx = 2 * oddSum1 k - sumInt (reqS k m0 m2) := by
        have h := sumInt_perm hpermS
        rw [sumInt_append, hsumS] at h; omega
      have h2_eq : sumSq tEx + sumSq sEx =
          4 * oddSum2 k - sumSq (reqT k m0 m2) - sumSq (reqS k m0 m2) := by
        have h1 : sumSq T = sumSq (reqT k m0 m2) + sumSq tEx := by
          unfold sumSq; rw [sumInt_perm (hpermT.map _), List.map_append, sumInt_append]
        have h2 : sumSq S = sumSq (reqS k m0 m2) + sumSq sEx := by
          unfold sumSq; rw [sumInt_perm (hpermS.map _), List.map_append, sumInt_append]
        omega
      exact noRemainderHit_sound (by omega) htEx_in hsEx_in hT1_eq hS1_eq h2_eq hno

/-! ### Kernel-verified exclusions (`by decide`, zero `native_decide`) for `Q_66`–`Q_74` -/

theorem no_oddline_cover_q66 : ¬ HasOddlineCover 33 :=
  evenOddlineExcluded_sound 33 (by omega) (by decide)

theorem no_oddline_cover_q68 : ¬ HasOddlineCover 34 :=
  evenOddlineExcluded_sound 34 (by omega) (by decide)

theorem no_oddline_cover_q70 : ¬ HasOddlineCover 35 :=
  evenOddlineExcluded_sound 35 (by omega) (by decide)

theorem no_oddline_cover_q72 : ¬ HasOddlineCover 36 :=
  evenOddlineExcluded_sound 36 (by omega) (by decide)

theorem no_oddline_cover_q74 : ¬ HasOddlineCover 37 :=
  evenOddlineExcluded_sound 37 (by omega) (by decide)

#print axioms evenOddlineExcluded_sound
#print axioms no_oddline_cover_q66
#print axioms no_oddline_cover_q68
#print axioms no_oddline_cover_q70
#print axioms no_oddline_cover_q72
#print axioms no_oddline_cover_q74

end QueenDom.EvenOddlineMoments
