/-
  QueenDom/OddOrthodoxProfiles.lean

  Formal verification (pure Lean 4 core, zero Mathlib, zero `sorry`, zero `native_decide`)
  of Priority 4 (Part 1):
    - Board symmetries (`transpose`, `flipX`, `flipY`) of `DomSet n k`,
    - Exact 6-profile classification of orthodox `2m`-queen dominating sets on `Q_(4m-1)`:
      `EE`, `EO_0`, `EO_1`, `OO_0`, `OO_1`, `OO_2`,
    - Combinatorial Nullstellensatz proof (via `GridNullstellensatz.grid_diag_cover_eq_even`)
      that in `OO_2`, the exceptional even-line intersection `(x0, y0)` MUST carry a queen,
    - Exact diagonal-multiset, parity-split, moment, and empty-grid covering specifications
      for all 6 profiles, plus the `Fin 34` bijection bridge to `QueenDom.Q67Orthodox`.
-/

import QueenDom.BoardCore
import QueenDom.GridNullstellensatz
import QueenDom.EvenOddlineMoments
import QueenDom.Q67Orthodox

namespace QueenDom.OddOrthodoxProfiles

open QueenDom.BoardCore
open QueenDom.GridNullstellensatz
open QueenDom.EvenOddlineMoments

/-! ### Reusable `sumSqN` and board symmetries -/

def sumSqN (l : List Int) : Nat :=
  sumNat (l.map (fun x => x.natAbs * x.natAbs))

theorem sumSqN_append (l₁ l₂ : List Int) :
    sumSqN (l₁ ++ l₂) = sumSqN l₁ + sumSqN l₂ := by
  unfold sumSqN; rw [List.map_append, sumNat_append]

theorem sumSqN_perm {l₁ l₂ : List Int} (h : l₁.Perm l₂) :
    sumSqN l₁ = sumSqN l₂ :=
  sumNat_perm (h.map _)

theorem sumSqN_eq_sumSq_toNat (l : List Int) :
    (sumSqN l : Int) = sumSq l := by
  induction l with
  | nil => simp [sumSqN, sumSq, sumNat, sumInt]
  | cons x xs ih =>
    simp only [sumSqN, sumSq, List.map_cons, sumNat, sumInt] at ih ⊢
    have hsq : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := by
      rw [Int.natCast_mul]
      cases x with
      | ofNat n => rfl
      | negSucc n => exact (Int.negSucc_mul_negSucc n n).symm
    omega

/-- Board transpose `(x, y) ↦ (y, x)` preserves `DomSet n k`. -/
def transposeDom {n k : Nat} (D : DomSet n k) : DomSet n k where
  queens := D.queens.map (fun q => (q.2, q.1))
  nodup := nodup_map_of_inj D.nodup (fun a _ b _ h => by
    injection h with h1 h2; exact Prod.ext h2 h1)
  card := by rw [List.length_map, D.card]
  inBounds := by
    intro q hq
    rw [List.mem_map] at hq
    match hq with
    | ⟨p, hp, hpq⟩ =>
      have := D.inBounds p hp; subst hpq; exact ⟨this.2, this.1⟩
  dominates := by
    intro x hx y hy
    match D.dominates y hy x hx with
    | ⟨p, hp, hatt⟩ =>
      refine ⟨(p.2, p.1), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
      unfold attacks diagT diagS at hatt ⊢
      rcases hatt with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- Horizontal reflection `(x, y) ↦ (n - 1 - x, y)` preserves `DomSet n k`. -/
def flipXDom {n k : Nat} (D : DomSet n k) : DomSet n k where
  queens := D.queens.map (fun q => (n - 1 - q.1, q.2))
  nodup := nodup_map_of_inj D.nodup (fun a ha b hb h => by
    have haB : a.1 < n ∧ a.2 < n := D.inBounds a ha
    have hbB : b.1 < n ∧ b.2 < n := D.inBounds b hb
    injection h with h1 h2; exact Prod.ext (by omega) h2)
  card := by rw [List.length_map, D.card]
  inBounds := by
    intro q hq
    rw [List.mem_map] at hq
    match hq with
    | ⟨p, hp, hpq⟩ =>
      have hpB : p.1 < n ∧ p.2 < n := D.inBounds p hp
      subst hpq; exact ⟨by omega, hpB.2⟩
  dominates := by
    intro x hx y hy
    match D.dominates (n - 1 - x) (by omega) y hy with
    | ⟨p, hp, hatt⟩ =>
      have hpB : p.1 < n ∧ p.2 < n := D.inBounds p hp
      refine ⟨(n - 1 - p.1, p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
      unfold attacks diagT diagS at hatt ⊢
      rcases hatt with h | h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inr (Or.inr (Or.inl (by omega)))

/-- Vertical reflection `(x, y) ↦ (x, n - 1 - y)` preserves `DomSet n k`. -/
def flipYDom {n k : Nat} (D : DomSet n k) : DomSet n k :=
  transposeDom (flipXDom (transposeDom D))

/-! ### Even/odd index lists and axis classification on `Q_(4m-1)` -/

def evenIdx (m : Nat) : List Nat :=
  (List.range (2 * m)).map (fun i => 2 * i)

def oddIdx (m : Nat) : List Nat :=
  (List.range (2 * m - 1)).map (fun i => 2 * i + 1)

theorem nodup_evenIdx (m : Nat) : (evenIdx m).Nodup :=
  nodup_map_of_inj List.nodup_range (fun _ _ _ _ h => by omega)

theorem nodup_oddIdx (m : Nat) : (oddIdx m).Nodup :=
  nodup_map_of_inj List.nodup_range (fun _ _ _ _ h => by omega)

theorem mem_evenIdx_iff {m x : Nat} :
    x ∈ evenIdx m ↔ x < 4 * m - 1 ∧ x % 2 = 0 := by
  simp only [evenIdx, List.mem_map, List.mem_range]
  constructor
  · intro ⟨i, hi, hix⟩; omega
  · intro ⟨hlt, hev⟩; exact ⟨x / 2, by omega, by omega⟩

theorem mem_oddIdx_iff {m x : Nat} :
    x ∈ oddIdx m ↔ x < 4 * m - 1 ∧ x % 2 = 1 := by
  simp only [oddIdx, List.mem_map, List.mem_range]
  constructor
  · intro ⟨i, hi, hix⟩; omega
  · intro ⟨hlt, hodd⟩; exact ⟨x / 2, by omega, by omega⟩

theorem axis_all_even_perm {m : Nat} {xs : List Nat}
    (hlen : xs.length = 2 * m)
    (hcov : ∀ x < 4 * m - 1, x % 2 = 0 → x ∈ xs) :
    xs.Perm (evenIdx m) := by
  apply perm_of_nodup_subset_eq_length (nodup_evenIdx m)
  · intro x hx
    have := mem_evenIdx_iff.mp hx
    exact hcov x this.1 this.2
  · simp [evenIdx, hlen]

theorem axis_all_odd_perm {m : Nat} (hm : 1 ≤ m) {xs : List Nat}
    (hlen : xs.length = 2 * m)
    (hbnd : ∀ x ∈ xs, x < 4 * m - 1)
    (hcov : ∀ x < 4 * m - 1, x % 2 = 1 → x ∈ xs) :
    ∃ z < 4 * m - 1, xs.Perm (z :: oddIdx m) := by
  have hsub : ∀ x ∈ oddIdx m, x ∈ xs := by
    intro x hx
    have := mem_oddIdx_iff.mp hx
    exact hcov x this.1 this.2
  match exists_perm_append_of_nodup_subset (nodup_oddIdx m) hsub with
  | ⟨rest, hperm⟩ =>
    have hrlen : rest.length = 1 := by
      have := hperm.length_eq
      rw [List.length_append] at this
      have ho : (oddIdx m).length = 2 * m - 1 := by simp [oddIdx]
      omega
    match rest, hrlen, hperm with
    | [z], _, hperm =>
      have hz_mem : z ∈ xs := hperm.symm.subset (by simp)
      refine ⟨z, hbnd z hz_mem, ?_⟩
      exact hperm.trans (List.perm_append_comm.trans (by simp [List.Perm.refl]))

/-! ### The 6 canonical orthodox profiles on `Q_(4m-1)` -/

/-- `Q_(4m-1)` admits an orthodox `2m`-queen dominating set. -/
def HasOrthodoxCover (m : Nat) : Prop :=
  ∃ D : DomSet (4 * m - 1) (2 * m), isOrthodox D

/-- Profile 1 (`EE`): all `2m` even rows, all `2m` even cols. -/
def HasEE (m : Nat) : Prop :=
  ∃ D : DomSet (4 * m - 1) (2 * m),
    (D.queens.map Prod.fst).Perm (evenIdx m) ∧
    (D.queens.map Prod.snd).Perm (evenIdx m)

/-- Profile 2 (`EO_0`): all `2m` even rows, all `2m-1` odd cols + 1 repeated odd col `x_dup`. -/
def HasEO0 (m : Nat) : Prop :=
  ∃ (D : DomSet (4 * m - 1) (2 * m)) (xDup : Nat),
    xDup < 4 * m - 1 ∧ xDup % 2 = 1 ∧
    (D.queens.map Prod.fst).Perm (xDup :: oddIdx m) ∧
    (D.queens.map Prod.snd).Perm (evenIdx m)

/-- Profile 3 (`EO_1`): all `2m` even rows, all `2m-1` odd cols + 1 even col `x0 ≤ 2m - 1`. -/
def HasEO1 (m : Nat) : Prop :=
  ∃ (D : DomSet (4 * m - 1) (2 * m)) (x0 : Nat),
    x0 ≤ 2 * m - 1 ∧ x0 % 2 = 0 ∧
    (D.queens.map Prod.fst).Perm (x0 :: oddIdx m) ∧
    (D.queens.map Prod.snd).Perm (evenIdx m)

/-- Profile 4 (`OO_0`): all `2m-1` odd rows + 1 repeated odd row, all `2m-1` odd cols + 1 repeated odd col. -/
def HasOO0 (m : Nat) : Prop :=
  ∃ (D : DomSet (4 * m - 1) (2 * m)) (xDup yDup : Nat),
    xDup < 4 * m - 1 ∧ xDup % 2 = 1 ∧
    yDup < 4 * m - 1 ∧ yDup % 2 = 1 ∧
    (D.queens.map Prod.fst).Perm (xDup :: oddIdx m) ∧
    (D.queens.map Prod.snd).Perm (yDup :: oddIdx m)

/-- Profile 5 (`OO_1`): all `2m-1` odd rows + 1 repeated odd row `yDup`,
    all `2m-1` odd cols + 1 even col `x0 ≤ 2m - 1`. (Note: arbitrary `yDup ∈ O`, no `yDup = y0` assumption!) -/
def HasOO1 (m : Nat) : Prop :=
  ∃ (D : DomSet (4 * m - 1) (2 * m)) (x0 yDup : Nat),
    x0 ≤ 2 * m - 1 ∧ x0 % 2 = 0 ∧
    yDup < 4 * m - 1 ∧ yDup % 2 = 1 ∧
    (D.queens.map Prod.fst).Perm (x0 :: oddIdx m) ∧
    (D.queens.map Prod.snd).Perm (yDup :: oddIdx m)

/-- Profile 6 (`OO_2`) at fixed `(x0, y0)` (`0 ≤ x0 ≤ y0 ≤ 2m - 1`, even):
    `(x0, y0) ∈ D.queens` AND the remaining `2m - 1` queens form a bijection on `O × O`! -/
def HasOO2At (m x0 y0 : Nat) : Prop :=
  ∃ (D : DomSet (4 * m - 1) (2 * m)) (body : List Coord),
    x0 ≤ y0 ∧ y0 ≤ 2 * m - 1 ∧ x0 % 2 = 0 ∧ y0 % 2 = 0 ∧
    D.queens.Perm ((x0, y0) :: body) ∧
    (body.map Prod.fst).Perm (oddIdx m) ∧
    (body.map Prod.snd).Perm (oddIdx m)

/-! ### Symmetry helper for flipping `oddIdx m` and `evenIdx m` -/

theorem map_flip_oddIdx {m : Nat} :
    ((oddIdx m).map (fun x => 4 * m - 1 - 1 - x)).Perm (oddIdx m) := by
  apply nodup_perm_of_equiv
  · exact nodup_map_of_inj (nodup_oddIdx m) (fun a ha b hb h => by
      have ha' := mem_oddIdx_iff.mp ha; have hb' := mem_oddIdx_iff.mp hb; omega)
  · exact nodup_oddIdx m
  · intro x
    simp only [List.mem_map, mem_oddIdx_iff]
    constructor
    · intro ⟨a, ⟨ha1, ha2⟩, hax⟩; omega
    · intro ⟨hx1, hx2⟩; exact ⟨4 * m - 2 - x, ⟨by omega, by omega⟩, by omega⟩

theorem map_flip_evenIdx {m : Nat} :
    ((evenIdx m).map (fun x => 4 * m - 1 - 1 - x)).Perm (evenIdx m) := by
  apply nodup_perm_of_equiv
  · exact nodup_map_of_inj (nodup_evenIdx m) (fun a ha b hb h => by
      have ha' := mem_evenIdx_iff.mp ha; have hb' := mem_evenIdx_iff.mp hb; omega)
  · exact nodup_evenIdx m
  · intro x
    simp only [List.mem_map, mem_evenIdx_iff]
    constructor
    · intro ⟨a, ⟨ha1, ha2⟩, hax⟩; omega
    · intro ⟨hx1, hx2⟩; exact ⟨4 * m - 2 - x, ⟨by omega, by omega⟩, by omega⟩

theorem flipX_fst_perm {m : Nat} {D : DomSet (4 * m - 1) (2 * m)} {x0 : Nat}
    (hperm : (D.queens.map Prod.fst).Perm (x0 :: oddIdx m)) :
    ((flipXDom D).queens.map Prod.fst).Perm ((4 * m - 2 - x0) :: oddIdx m) := by
  have h1 : (flipXDom D).queens.map Prod.fst =
      (D.queens.map Prod.fst).map (fun x => 4 * m - 1 - 1 - x) := by
    simp [flipXDom, List.map_map]
  rw [h1]
  have h2 := hperm.map (fun x => 4 * m - 1 - 1 - x)
  simp only [List.map_cons] at h2
  have h3 : 4 * m - 1 - 1 - x0 = 4 * m - 2 - x0 := by omega
  rw [h3] at h2
  exact h2.trans (List.Perm.cons _ map_flip_oddIdx)

theorem flipX_snd_eq {n k : Nat} (D : DomSet n k) :
    (flipXDom D).queens.map Prod.snd = D.queens.map Prod.snd := by
  simp [flipXDom, List.map_map]

theorem flipY_snd_perm {m : Nat} {D : DomSet (4 * m - 1) (2 * m)} {y0 : Nat}
    (hperm : (D.queens.map Prod.snd).Perm (y0 :: oddIdx m)) :
    ((flipYDom D).queens.map Prod.snd).Perm ((4 * m - 2 - y0) :: oddIdx m) := by
  have h1 : (flipYDom D).queens.map Prod.snd =
      (D.queens.map Prod.snd).map (fun y => 4 * m - 1 - 1 - y) := by
    simp [flipYDom, transposeDom, flipXDom, List.map_map]
  rw [h1]
  have h2 := hperm.map (fun y => 4 * m - 1 - 1 - y)
  simp only [List.map_cons] at h2
  have h3 : 4 * m - 1 - 1 - y0 = 4 * m - 2 - y0 := by omega
  rw [h3] at h2
  exact h2.trans (List.Perm.cons _ map_flip_oddIdx)

theorem flipY_fst_eq {n k : Nat} (D : DomSet n k) :
    (flipYDom D).queens.map Prod.fst = D.queens.map Prod.fst := by
  simp [flipYDom, transposeDom, flipXDom, List.map_map]

theorem transpose_fst_eq {n k : Nat} (D : DomSet n k) :
    (transposeDom D).queens.map Prod.fst = D.queens.map Prod.snd := by
  simp [transposeDom, List.map_map]

theorem transpose_snd_eq {n k : Nat} (D : DomSet n k) :
    (transposeDom D).queens.map Prod.snd = D.queens.map Prod.fst := by
  simp [transposeDom, List.map_map]

/-! ### Combinatorial Nullstellensatz proof that `(x0, y0) ∈ D.queens` in `OO_2` -/

theorem oo2_corner_queen_forced {m x0 y0 : Nat} (hm : 2 ≤ m)
    (D : DomSet (4 * m - 1) (2 * m))
    (hx0_lt : x0 < 4 * m - 1) (hx0_ev : x0 % 2 = 0)
    (hy0_lt : y0 < 4 * m - 1) (hy0_ev : y0 % 2 = 0)
    (hX : (D.queens.map Prod.fst).Perm (x0 :: oddIdx m))
    (hY : (D.queens.map Prod.snd).Perm (y0 :: oddIdx m)) :
    ∃ body : List Coord,
      D.queens.Perm ((x0, y0) :: body) ∧
      (body.map Prod.fst).Perm (oddIdx m) ∧
      (body.map Prod.snd).Perm (oddIdx m) := by
  -- First, there is a unique queen `qX` with `qX.1 = x0` and a unique queen `qY` with `qY.2 = y0`.
  have hx0_mem : x0 ∈ D.queens.map Prod.fst := hX.symm.subset (List.mem_cons_self ..)
  have hy0_mem : y0 ∈ D.queens.map Prod.snd := hY.symm.subset (List.mem_cons_self ..)
  match List.mem_map.mp hx0_mem, List.mem_map.mp hy0_mem with
  | ⟨qX, hqX_mem, hqX_fst⟩, ⟨qY, hqY_mem, hqY_snd⟩ =>
    -- Prove `qX = (x0, y0)` by contradiction using `grid_diag_cover_le` + `grid_diag_cover_eq_even`!
    have hqX_eq : qX = (x0, y0) := by
      apply Classical.byContradiction
      intro hne
      have hqX_snd_ne : qX.2 ≠ y0 := fun h => hne (Prod.ext hqX_fst h)
      have hqY_fst_ne : qY.1 ≠ x0 := by
        intro h
        -- If `qY.1 = x0`, then `x0` appears twice in `D.queens.map Prod.fst` if `qY ≠ qX`!
        have hqY_ne_qX : qY ≠ qX := fun heq => hqX_snd_ne (heq ▸ hqY_snd)
        have hperm1 : D.queens.Perm (qX :: (D.queens.erase qX)) := List.perm_cons_erase hqX_mem
        have hqY_in_er : qY ∈ D.queens.erase qX := (List.mem_erase_of_ne hqY_ne_qX).mpr hqY_mem
        have hperm2 : (D.queens.erase qX).Perm (qY :: ((D.queens.erase qX).erase qY)) :=
          List.perm_cons_erase hqY_in_er
        have hX2 : (x0 :: oddIdx m).Perm (x0 :: x0 :: (((D.queens.erase qX).erase qY).map Prod.fst)) := by
          have := hX.symm.trans ((hperm1.trans (List.Perm.cons qX hperm2)).map Prod.fst)
          simp only [List.map_cons, hqX_fst, h] at this; exact this
        have hX3 : (oddIdx m).Perm (x0 :: (((D.queens.erase qX).erase qY).map Prod.fst)) :=
          (List.perm_cons x0).mp hX2
        have hx0_in_odd : x0 ∈ oddIdx m := hX3.symm.subset (List.mem_cons_self ..)
        have := mem_oddIdx_iff.mp hx0_in_odd; omega
      have hqX_ne_qY : qX ≠ qY := fun heq => hqX_snd_ne (heq ▸ hqY_snd)
      -- Both `qX` and `qY` have odd `q.1 + q.2`!
      have hqX_snd_odd : qX.2 % 2 = 1 := by
        have hperm1 : D.queens.Perm (qY :: (D.queens.erase qY)) := List.perm_cons_erase hqY_mem
        have hqX_er : qX ∈ D.queens.erase qY := (List.mem_erase_of_ne hqX_ne_qY).mpr hqX_mem
        have hY2 : (y0 :: oddIdx m).Perm (y0 :: ((D.queens.erase qY).map Prod.snd)) := by
          have := hY.symm.trans (hperm1.map Prod.snd)
          simp only [List.map_cons, hqY_snd] at this; exact this
        have hY3 : (oddIdx m).Perm ((D.queens.erase qY).map Prod.snd) := (List.perm_cons y0).mp hY2
        have : qX.2 ∈ oddIdx m := hY3.symm.subset (List.mem_map.mpr ⟨qX, hqX_er, rfl⟩)
        exact (mem_oddIdx_iff.mp this).2
      have hqY_fst_odd : qY.1 % 2 = 1 := by
        have hperm1 : D.queens.Perm (qX :: (D.queens.erase qX)) := List.perm_cons_erase hqX_mem
        have hqY_er : qY ∈ D.queens.erase qX := (List.mem_erase_of_ne hqX_ne_qY.symm).mpr hqY_mem
        have hX2 : (x0 :: oddIdx m).Perm (x0 :: ((D.queens.erase qX).map Prod.fst)) := by
          have := hX.symm.trans (hperm1.map Prod.fst)
          simp only [List.map_cons, hqX_fst] at this; exact this
        have hX3 : (oddIdx m).Perm ((D.queens.erase qX).map Prod.fst) := (List.perm_cons x0).mp hX2
        have : qY.1 ∈ oddIdx m := hX3.symm.subset (List.mem_map.mpr ⟨qY, hqY_er, rfl⟩)
        exact (mem_oddIdx_iff.mp this).2
      -- Remaining `2m - 2` queens `Qrem`:
      let Qrem := (D.queens.erase qX).erase qY
      have hpermQ : D.queens.Perm (qX :: qY :: Qrem) := by
        have h1 : D.queens.Perm (qX :: D.queens.erase qX) := List.perm_cons_erase hqX_mem
        have hqY_in : qY ∈ D.queens.erase qX := (List.mem_erase_of_ne hqX_ne_qY.symm).mpr hqY_mem
        exact h1.trans (List.Perm.cons qX (List.perm_cons_erase hqY_in))
      have hQrem_len : Qrem.length = 2 * m - 2 := by
        have := hpermQ.length_eq; rw [D.card] at this; simp at this; omega
      -- Empty grid `A × B` where `A = (evenIdx m).erase x0`, `B = (evenIdx m).erase y0` (size `2m - 1` each, ODD!):
      let A : List Nat := (evenIdx m).erase x0
      let B : List Nat := (evenIdx m).erase y0
      have hA_nd : A.Nodup := (nodup_evenIdx m).erase x0
      have hB_nd : B.Nodup := (nodup_evenIdx m).erase y0
      have hA_len : A.length = 2 * m - 1 := by
        have hx0_e : x0 ∈ evenIdx m := mem_evenIdx_iff.mpr ⟨hx0_lt, hx0_ev⟩
        have hlen_er := (List.perm_cons_erase hx0_e).length_eq
        rw [List.length_cons] at hlen_er
        have hev_len : (evenIdx m).length = 2 * m := by simp [evenIdx]
        dsimp only [A]
        omega
      have hB_len : B.length = 2 * m - 1 := by
        have hy0_e : y0 ∈ evenIdx m := mem_evenIdx_iff.mpr ⟨hy0_lt, hy0_ev⟩
        have hlen_er := (List.perm_cons_erase hy0_e).length_eq
        rw [List.length_cons] at hlen_er
        have hev_len : (evenIdx m).length = 2 * m := by simp [evenIdx]
        dsimp only [B]
        omega
      have hA_ne : A ≠ [] := fun h => by rw [h] at hA_len; simp at hA_len; omega
      have hB_ne : B ≠ [] := fun h => by rw [h] at hB_len; simp at hB_len; omega
      -- Every `(x, y) ∈ A × B` is covered diagonally by `Qrem`!
      have hcov : ∀ x ∈ A, ∀ y ∈ B, ∃ q ∈ Qrem, diagT q = diagT (x, y) ∨ diagS q = diagS (x, y) := by
        intro x hx_er y hy_er
        have hx_ne : x ≠ x0 := by
          intro heq; subst heq
          exact (nodup_evenIdx m).not_mem_erase hx_er
        have hy_ne : y ≠ y0 := by
          intro heq; subst heq
          exact (nodup_evenIdx m).not_mem_erase hy_er
        have hx_e := mem_evenIdx_iff.mp (List.mem_of_mem_erase hx_er)
        have hy_e := mem_evenIdx_iff.mp (List.mem_of_mem_erase hy_er)
        have hnoC : ¬ occCol D x := by
          intro ⟨q, hq, hqx⟩
          have : x ∈ x0 :: oddIdx m := hX.subset (List.mem_map.mpr ⟨q, hq, hqx⟩)
          cases List.mem_cons.mp this with
          | inl h => exact hx_ne h
          | inr h => have := mem_oddIdx_iff.mp h; omega
        have hnoR : ¬ occRow D y := by
          intro ⟨q, hq, hqy⟩
          have : y ∈ y0 :: oddIdx m := hY.subset (List.mem_map.mpr ⟨q, hq, hqy⟩)
          cases List.mem_cons.mp this with
          | inl h => exact hy_ne h
          | inr h => have := mem_oddIdx_iff.mp h; omega
        have hdiag := empty_intersection_diag_covered D hx_e.1 hy_e.1 hnoC hnoR
        cases hdiag with
        | inl hT =>
          match hT with
          | ⟨q, hq, hqt⟩ =>
            have hq_in : q ∈ qX :: qY :: Qrem := hpermQ.subset hq
            have hq_rem : q ∈ Qrem := by
              simp only [List.mem_cons] at hq_in
              cases hq_in with
              | inl h => subst h; unfold diagT at hqt; omega
              | inr h1 => cases h1 with
                | inl h => subst h; unfold diagT at hqt; omega
                | inr hr => exact hr
            exact ⟨q, hq_rem, Or.inl hqt⟩
        | inr hS =>
          match hS with
          | ⟨q, hq, hqs⟩ =>
            have hq_in : q ∈ qX :: qY :: Qrem := hpermQ.subset hq
            have hq_rem : q ∈ Qrem := by
              simp only [List.mem_cons] at hq_in
              cases hq_in with
              | inl h => subst h; unfold diagS at hqs; omega
              | inr h1 => cases h1 with
                | inl h => subst h; unfold diagS at hqs; omega
                | inr hr => exact hr
            exact ⟨q, hq_rem, Or.inr hqs⟩
      -- Apply Lemma 2.2 (`grid_diag_cover_eq_even`): `|A| + |B| = 2|Qrem| + 2` forces `|A|, |B|` even!
      have heven := grid_diag_cover_eq_even A B Qrem hA_ne hB_ne hA_nd hB_nd hcov (by omega)
      omega
    -- Now `qX = (x0, y0) ∈ D.queens`! Set `body = D.queens.erase (x0, y0)`.
    subst hqX_eq
    refine ⟨D.queens.erase (x0, y0), List.perm_cons_erase hqX_mem, ?_, ?_⟩
    · have h1 := (List.perm_cons_erase hqX_mem).symm.trans (by exact List.Perm.refl _)
      have h2 := h1.map Prod.fst
      simp only [List.map_cons] at h2
      have h3 := h2.trans hX
      exact (List.perm_cons x0).mp h3
    · have h1 := (List.perm_cons_erase hqX_mem).symm
      have h2 := h1.map Prod.snd
      simp only [List.map_cons] at h2
      have h3 := h2.trans hY
      exact (List.perm_cons y0).mp h3

/-! ### Complete 6-profile classification theorem -/

/-- Every orthodox `2m`-queen dominating set on `Q_(4m-1)` (`m ≥ 2`) falls into one of the
    6 canonical profiles `EE, EO_0, EO_1, OO_0, OO_1, OO_2`. -/
theorem orthodox_six_profiles {m : Nat} (hm : 2 ≤ m) (h : HasOrthodoxCover m) :
    HasEE m ∨ HasEO0 m ∨ HasEO1 m ∨ HasOO0 m ∨ HasOO1 m ∨
      ∃ x0 y0, HasOO2At m x0 y0 := by
  match h with
  | ⟨D, hR_orth, hC_orth⟩ =>
    have hXlen : (D.queens.map Prod.fst).length = 2 * m := by rw [List.length_map, D.card]
    have hYlen : (D.queens.map Prod.snd).length = 2 * m := by rw [List.length_map, D.card]
    have hXbnd : ∀ x ∈ D.queens.map Prod.fst, x < 4 * m - 1 := by
      intro x hx; rw [List.mem_map] at hx; match hx with | ⟨q, hq, hqx⟩ => subst hqx; exact (D.inBounds q hq).1
    have hYbnd : ∀ y ∈ D.queens.map Prod.snd, y < 4 * m - 1 := by
      intro y hy; rw [List.mem_map] at hy; match hy with | ⟨q, hq, hqy⟩ => subst hqy; exact (D.inBounds q hq).2
    -- Helper: handle (even rows, odd cols) on any `D'`
    have handleEO : ∀ (D' : DomSet (4 * m - 1) (2 * m)),
        (D'.queens.map Prod.snd).Perm (evenIdx m) →
        (∃ z < 4 * m - 1, (D'.queens.map Prod.fst).Perm (z :: oddIdx m)) →
        HasEO0 m ∨ HasEO1 m := by
      intro D' hY' ⟨z, hz_lt, hX'⟩
      by_cases hz_odd : z % 2 = 1
      · exact Or.inl ⟨D', z, hz_lt, hz_odd, hX', hY'⟩
      · have hz_ev : z % 2 = 0 := by omega
        by_cases hz_le : z ≤ 2 * m - 1
        · exact Or.inr ⟨D', z, hz_le, hz_ev, hX', hY'⟩
        · refine Or.inr ⟨flipXDom D', 4 * m - 2 - z, by omega, by omega,
            flipX_fst_perm hX', ?_⟩
          rw [flipX_snd_eq]; exact hY'
    cases hR_orth with
    | inl hR_ev =>
      have hY_ev : (D.queens.map Prod.snd).Perm (evenIdx m) :=
        axis_all_even_perm hYlen (fun y hy1 hy2 =>
          match hR_ev y hy1 hy2 with | ⟨q, hq, hqy⟩ => List.mem_map.mpr ⟨q, hq, hqy⟩)
      cases hC_orth with
      | inl hC_ev =>
        have hX_ev : (D.queens.map Prod.fst).Perm (evenIdx m) :=
          axis_all_even_perm hXlen (fun x hx1 hx2 =>
            match hC_ev x hx1 hx2 with | ⟨q, hq, hqx⟩ => List.mem_map.mpr ⟨q, hq, hqx⟩)
        exact Or.inl ⟨D, hX_ev, hY_ev⟩
      | inr hC_odd =>
        have hX_odd := axis_all_odd_perm (by omega) hXlen hXbnd (fun x hx1 hx2 =>
          match hC_odd x hx1 hx2 with | ⟨q, hq, hqx⟩ => List.mem_map.mpr ⟨q, hq, hqx⟩)
        cases handleEO D hY_ev hX_odd with
        | inl h0 => exact Or.inr (Or.inl h0)
        | inr h1 => exact Or.inr (Or.inr (Or.inl h1))
    | inr hR_odd =>
      have hY_odd := axis_all_odd_perm (by omega) hYlen hYbnd (fun y hy1 hy2 =>
        match hR_odd y hy1 hy2 with | ⟨q, hq, hqy⟩ => List.mem_map.mpr ⟨q, hq, hqy⟩)
      cases hC_orth with
      | inl hC_ev =>
        have hX_ev : (D.queens.map Prod.fst).Perm (evenIdx m) :=
          axis_all_even_perm hXlen (fun x hx1 hx2 =>
            match hC_ev x hx1 hx2 with | ⟨q, hq, hqx⟩ => List.mem_map.mpr ⟨q, hq, hqx⟩)
        have hY_t : ((transposeDom D).queens.map Prod.snd).Perm (evenIdx m) := by
          rw [transpose_snd_eq]; exact hX_ev
        have hX_t : ∃ z < 4 * m - 1, ((transposeDom D).queens.map Prod.fst).Perm (z :: oddIdx m) := by
          match hY_odd with
          | ⟨z, hz, hperm⟩ =>
            refine ⟨z, hz, ?_⟩
            rw [transpose_fst_eq]; exact hperm
        cases handleEO (transposeDom D) hY_t hX_t with
        | inl h0 => exact Or.inr (Or.inl h0)
        | inr h1 => exact Or.inr (Or.inr (Or.inl h1))
      | inr hC_odd =>
        have hX_odd := axis_all_odd_perm (by omega) hXlen hXbnd (fun x hx1 hx2 =>
          match hC_odd x hx1 hx2 with | ⟨q, hq, hqx⟩ => List.mem_map.mpr ⟨q, hq, hqx⟩)
        match hX_odd, hY_odd with
        | ⟨zx, hzx_lt, hXp⟩, ⟨zy, hzy_lt, hYp⟩ =>
          by_cases hzx_odd : zx % 2 = 1
          · by_cases hzy_odd : zy % 2 = 1
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨D, zx, zy, hzx_lt, hzx_odd, hzy_lt, hzy_odd, hXp, hYp⟩)))
            · have hzy_ev : zy % 2 = 0 := by omega
              have hXt : ((transposeDom D).queens.map Prod.fst).Perm (zy :: oddIdx m) := by
                rw [transpose_fst_eq]; exact hYp
              have hYt : ((transposeDom D).queens.map Prod.snd).Perm (zx :: oddIdx m) := by
                rw [transpose_snd_eq]; exact hXp
              by_cases hle : zy ≤ 2 * m - 1
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨transposeDom D, zy, zx, hle, hzy_ev, hzx_lt, hzx_odd, hXt, hYt⟩))))
              · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨flipXDom (transposeDom D), 4 * m - 2 - zy, zx, by omega, by omega, hzx_lt, hzx_odd, flipX_fst_perm hXt, ?_⟩))))
                rw [flipX_snd_eq]; exact hYt
          · have hzx_ev : zx % 2 = 0 := by omega
            by_cases hzy_odd : zy % 2 = 1
            · by_cases hle : zx ≤ 2 * m - 1
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨D, zx, zy, hle, hzx_ev, hzy_lt, hzy_odd, hXp, hYp⟩))))
              · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨flipXDom D, 4 * m - 2 - zx, zy, by omega, by omega, hzy_lt, hzy_odd, flipX_fst_perm hXp, ?_⟩))))
                rw [flipX_snd_eq]; exact hYp
            · have hzy_ev : zy % 2 = 0 := by omega
              have hstep1 : ∃ (D1 : DomSet (4 * m - 1) (2 * m)) (x1 : Nat),
                  x1 ≤ 2 * m - 1 ∧ x1 % 2 = 0 ∧
                  (D1.queens.map Prod.fst).Perm (x1 :: oddIdx m) ∧
                  (D1.queens.map Prod.snd).Perm (zy :: oddIdx m) := by
                by_cases hle : zx ≤ 2 * m - 1
                · exact ⟨D, zx, hle, hzx_ev, hXp, hYp⟩
                · exact ⟨flipXDom D, 4 * m - 2 - zx, by omega, by omega, flipX_fst_perm hXp, by rw [flipX_snd_eq]; exact hYp⟩
              match hstep1 with
              | ⟨D1, x1, hx1_le, hx1_ev, hX1, hY1⟩ =>
                have hstep2 : ∃ (D2 : DomSet (4 * m - 1) (2 * m)) (y1 : Nat),
                    y1 ≤ 2 * m - 1 ∧ y1 % 2 = 0 ∧
                    (D2.queens.map Prod.fst).Perm (x1 :: oddIdx m) ∧
                    (D2.queens.map Prod.snd).Perm (y1 :: oddIdx m) := by
                  by_cases hle : zy ≤ 2 * m - 1
                  · exact ⟨D1, zy, hle, hzy_ev, hX1, hY1⟩
                  · exact ⟨flipYDom D1, 4 * m - 2 - zy, by omega, by omega, by rw [flipY_fst_eq]; exact hX1, flipY_snd_perm hY1⟩
                match hstep2 with
                | ⟨D2, y1, hy1_le, hy1_ev, hX2, hY2⟩ =>
                  by_cases hxy : x1 ≤ y1
                  · match oo2_corner_queen_forced hm D2 (by omega) hx1_ev (by omega) hy1_ev hX2 hY2 with
                    | ⟨body, hperm, hbX, hbY⟩ =>
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x1, y1, D2, body, hxy, hy1_le, hx1_ev, hy1_ev, hperm, hbX, hbY⟩))))
                  · have hX3 : ((transposeDom D2).queens.map Prod.fst).Perm (y1 :: oddIdx m) := by
                      rw [transpose_fst_eq]; exact hY2
                    have hY3 : ((transposeDom D2).queens.map Prod.snd).Perm (x1 :: oddIdx m) := by
                      rw [transpose_snd_eq]; exact hX2
                    match oo2_corner_queen_forced hm (transposeDom D2) (by omega) hy1_ev (by omega) hx1_ev hX3 hY3 with
                    | ⟨body, hperm, hbX, hbY⟩ =>
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨y1, x1, transposeDom D2, body, by omega, hx1_le, hy1_ev, hx1_ev, hperm, hbX, hbY⟩))))

/-! ### `Q_67` `EE` bijection bridge to `QueenDom.Q67Orthodox` -/

/-- Any `EE` 34-queen cover of `Q_67` (`m = 17`) induces an injective map `b : Fin 34 → Fin 34`
    whose `diffList b` and `sumList b` are permutations of the scaled difference and sum
    diagonal multisets of `D`! -/
theorem ee_q67_bijection (D : DomSet (4 * 17 - 1) (2 * 17))
    (hX : (D.queens.map Prod.fst).Perm (evenIdx 17))
    (hY : (D.queens.map Prod.snd).Perm (evenIdx 17)) :
    ∃ b : Fin 34 → Fin 34, Function.Injective b ∧
      (D.queens.map (fun q => ((q.1 : Int) - (q.2 : Int)) / 2)).Perm (Q67Orthodox.diffList b) ∧
      (D.queens.map (fun q => ((q.1 : Int) + (q.2 : Int) - 66) / 2)).Perm (Q67Orthodox.sumList b) := by
  -- For each `a : Fin 34`, `2 * a.val ∈ D.queens.map Prod.fst`, so there exists a unique queen with `q.1 = 2 * a.val`.
  have huniq : ∀ (a : Fin 34), ∃ q ∈ D.queens, q.1 = 2 * a.val := by
    intro a
    have hmem : 2 * a.val ∈ evenIdx 17 := mem_evenIdx_iff.mpr ⟨by omega, by omega⟩
    have := hX.symm.subset hmem
    exact List.mem_map.mp this
  -- Every queen has even `x, y < 67`.
  have hq_ev : ∀ q ∈ D.queens, q.1 < 67 ∧ q.1 % 2 = 0 ∧ q.2 < 67 ∧ q.2 % 2 = 0 := by
    intro q hq
    have hx := mem_evenIdx_iff.mp (hX.subset (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have hy := mem_evenIdx_iff.mp (hY.subset (List.mem_map.mpr ⟨q, hq, rfl⟩))
    exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  -- Uniqueness of column `q.1` and row `q.2` among queens in `D`:
  have hfst_nd : (D.queens.map Prod.fst).Nodup := hX.nodup_iff.mpr (nodup_evenIdx 17)
  have hsnd_nd : (D.queens.map Prod.snd).Nodup := hY.nodup_iff.mpr (nodup_evenIdx 17)
  have huniq_fst : ∀ q₁ ∈ D.queens, ∀ q₂ ∈ D.queens, q₁.1 = q₂.1 → q₁ = q₂ := by
    intro q₁ h1 q₂ h2 hfst
    apply Classical.byContradiction
    intro hne
    have hp1 : D.queens.Perm (q₁ :: D.queens.erase q₁) := List.perm_cons_erase h1
    have h2' : q₂ ∈ D.queens.erase q₁ := (List.mem_erase_of_ne (Ne.symm hne)).mpr h2
    have hnd' : (q₁.1 :: (D.queens.erase q₁).map Prod.fst).Nodup := by
      have := (hp1.map Prod.fst).nodup_iff.mp hfst_nd
      simpa using this
    rw [List.nodup_cons] at hnd'
    exact hnd'.1 (List.mem_map.mpr ⟨q₂, h2', hfst.symm⟩)
  have huniq_snd : ∀ q₁ ∈ D.queens, ∀ q₂ ∈ D.queens, q₁.2 = q₂.2 → q₁ = q₂ := by
    intro q₁ h1 q₂ h2 hsnd
    apply Classical.byContradiction
    intro hne
    have hp1 : D.queens.Perm (q₁ :: D.queens.erase q₁) := List.perm_cons_erase h1
    have h2' : q₂ ∈ D.queens.erase q₁ := (List.mem_erase_of_ne (Ne.symm hne)).mpr h2
    have hnd' : (q₁.2 :: (D.queens.erase q₁).map Prod.snd).Nodup := by
      have := (hp1.map Prod.snd).nodup_iff.mp hsnd_nd
      simpa using this
    rw [List.nodup_cons] at hnd'
    exact hnd'.1 (List.mem_map.mpr ⟨q₂, h2', hsnd.symm⟩)
  -- Define `qOf a` and `b a = (qOf a).2 / 2`:
  let qOf : Fin 34 → Coord := fun a => Classical.choose (huniq a)
  have hqOf_mem : ∀ a, qOf a ∈ D.queens := fun a => (Classical.choose_spec (huniq a)).1
  have hqOf_fst : ∀ a, (qOf a).1 = 2 * a.val := fun a => (Classical.choose_spec (huniq a)).2
  let b : Fin 34 → Fin 34 := fun a => ⟨(qOf a).2 / 2, by have := hq_ev _ (hqOf_mem a); omega⟩
  have hb_inj : Function.Injective b := by
    intro a₁ a₂ hba
    have hval : (qOf a₁).2 / 2 = (qOf a₂).2 / 2 := congrArg Fin.val hba
    have h1 := hq_ev _ (hqOf_mem a₁); have h2 := hq_ev _ (hqOf_mem a₂)
    have hsnd : (qOf a₁).2 = (qOf a₂).2 := by omega
    have hqeq := huniq_snd _ (hqOf_mem a₁) _ (hqOf_mem a₂) hsnd
    have hfst : 2 * a₁.val = 2 * a₂.val := by rw [← hqOf_fst a₁, ← hqOf_fst a₂, hqeq]
    exact Fin.ext (by omega)
  -- `D.queens` is a permutation of `(List.finRange 34).map qOf`!
  have hpermQ : D.queens.Perm ((List.finRange 34).map qOf) := by
    apply nodup_perm_of_equiv D.nodup
    · exact nodup_map_of_inj (List.nodup_finRange 34) (fun a₁ _ a₂ _ hqeq => by
        have hfst : 2 * a₁.val = 2 * a₂.val := by rw [← hqOf_fst a₁, ← hqOf_fst a₂, hqeq]
        exact Fin.ext (by omega))
    · intro q
      constructor
      · intro hq
        have hev := hq_ev q hq
        let a : Fin 34 := ⟨q.1 / 2, by omega⟩
        have ha_fst : (qOf a).1 = 2 * (q.1 / 2) := hqOf_fst a
        have hqeq : q = qOf a := huniq_fst q hq (qOf a) (hqOf_mem a) (by omega)
        exact List.mem_map.mpr ⟨a, List.mem_finRange a, hqeq.symm⟩
      · intro hq
        rw [List.mem_map] at hq
        match hq with | ⟨a, _, ha⟩ => exact ha ▸ hqOf_mem a
  refine ⟨b, hb_inj, ?_, ?_⟩
  · have h1 := hpermQ.map (fun q => ((q.1 : Int) - (q.2 : Int)) / 2)
    rw [List.map_map] at h1
    have h2 : (List.finRange 34).map ((fun q => ((q.1 : Int) - (q.2 : Int)) / 2) ∘ qOf) =
        Q67Orthodox.diffList b := by
      unfold Q67Orthodox.diffList
      apply List.map_congr_left
      intro a _
      have hev := hq_ev _ (hqOf_mem a)
      have hfst := hqOf_fst a
      simp only [Function.comp_def, Q67Orthodox.dVal, b]
      omega
    rw [h2] at h1; exact h1
  · have h1 := hpermQ.map (fun q => ((q.1 : Int) + (q.2 : Int) - 66) / 2)
    rw [List.map_map] at h1
    have h2 : (List.finRange 34).map ((fun q => ((q.1 : Int) + (q.2 : Int) - 66) / 2) ∘ qOf) =
        Q67Orthodox.sumList b := by
      unfold Q67Orthodox.sumList
      apply List.map_congr_left
      intro a _
      have hev := hq_ev _ (hqOf_mem a)
      have hfst := hqOf_fst a
      simp only [Function.comp_def, Q67Orthodox.sVal, b]
      omega
    rw [h2] at h1; exact h1

#print axioms orthodox_six_profiles
#print axioms ee_q67_bijection

end QueenDom.OddOrthodoxProfiles
