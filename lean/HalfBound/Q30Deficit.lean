/-
  Analytic deficit exclusions and longer-span congruence of Section `sec:thirty`
  ("Half-size covers at order 30", paper/queen-domination-half-bound.tex):

  For any odd `k` and any `k`-queen dominating set `D` on `Q_(2k)`:
    * `deficit_not_0200` : `¬ (dR = 0 ∧ dC = 2)`
    * `deficit_not_2000` : `¬ (dR = 2 ∧ dC = 0)`
    * `deficit_not_0011` : `¬ (1 ≤ dT ∧ 1 ≤ dS)`
    * `deficit_not_0100` : `¬ (dR = 0 ∧ dC = 1)`
    * `deficit_not_1000` : `¬ (dR = 1 ∧ dC = 0)`
    * `longer_span_mod4` : if the empty column span `w = xMax - xMin` exceeds the
                           empty row span `yMax - yMin`, then `dR = dT = dS = 0`
                           and `w % 4 = 2`. The row-span version follows by transposition.

  Pure Lean 4 core: no Mathlib, no `sorry`, no `native_decide`.
-/
import HalfBound.Boundary

namespace HalfBound.Q30Deficit

open QueenDom.BoardCore HalfBound.GridMean HalfBound.Boundary

/-! ## Empty lines, distinct diagonal labels, and deficits -/

def emptyColsL {n k : Nat} (D : DomSet n k) : List Nat :=
  (List.range n).filter (fun x => D.queens.all (fun q => q.1 != x))

def emptyRowsL {n k : Nat} (D : DomSet n k) : List Nat :=
  (List.range n).filter (fun y => D.queens.all (fun q => q.2 != y))

def dedupInt : List Int → List Int
  | [] => []
  | x :: xs => if xs.any (· == x) then dedupInt xs else x :: dedupInt xs

theorem mem_dedupInt (l : List Int) (x : Int) : x ∈ dedupInt l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupInt]
  | cons a as ih =>
    simp only [dedupInt]
    by_cases h : as.any (· == a) = true
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h
      have hba : b = a := beq_iff_eq.mp hab
      constructor
      · exact Or.inr
      · rintro (rfl | hx); exact hba ▸ hb; exact hx
    · have hf : as.any (· == a) = false := by cases h' : as.any (· == a) <;> simp_all
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

theorem nodup_dedupInt (l : List Int) : (dedupInt l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [dedupInt]
    by_cases h : as.any (· == a) = true
    · simp only [h, ↓reduceIte]; exact ih
    · have hf : as.any (· == a) = false := by cases h' : as.any (· == a) <;> simp_all
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hmem
      have hmem' := (mem_dedupInt as a).mp hmem
      have : as.any (· == a) = true := List.any_eq_true.mpr ⟨a, hmem', beq_self_eq_true a⟩
      rw [this] at hf; cases hf

theorem dedupInt_length_le (l : List Int) : (dedupInt l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [dedupInt, List.length_cons]
    by_cases h : as.any (· == a) = true
    · simp only [h, ↓reduceIte]; omega
    · have hf : as.any (· == a) = false := by cases h' : as.any (· == a) <;> simp_all
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

theorem nodup_of_dedupInt_length (l : List Int) (h : l.length ≤ (dedupInt l).length) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [dedupInt, List.length_cons] at h
    by_cases ha : as.any (· == a) = true
    · simp only [ha, ↓reduceIte] at h
      have := dedupInt_length_le as; omega
    · have hf : as.any (· == a) = false := by cases h' : as.any (· == a) <;> simp_all
      rw [hf] at h; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at h
      refine List.nodup_cons.mpr ⟨?_, ih (by omega)⟩
      intro hmem
      have : as.any (· == a) = true := List.any_eq_true.mpr ⟨a, hmem, beq_self_eq_true a⟩
      rw [this] at hf; cases hf

def occDiffsL {n k : Nat} (D : DomSet n k) : List Int := dedupInt (D.queens.map diagT)
def occSumsL {n k : Nat} (D : DomSet n k) : List Int := dedupInt (D.queens.map diagS)

/-- Line deficits on `Q_(2k)` with `k` queens: `k` minus the number of occupied lines. -/
def dC {k : Nat} (D : DomSet (2 * k) k) : Nat := k - (occColsL D).length
def dR {k : Nat} (D : DomSet (2 * k) k) : Nat := k - (occColsL (transpose D)).length
def dT {k : Nat} (D : DomSet (2 * k) k) : Nat := k - (occDiffsL D).length
def dS {k : Nat} (D : DomSet (2 * k) k) : Nat := k - (occSumsL D).length

private theorem emptyCols_occCols_sum {n k : Nat} (D : DomSet n k) :
    (emptyColsL D).length + (occColsL D).length = n ∧
    sumInt (intList (emptyColsL D)) + sumInt (intList (occColsL D)) =
      sumInt (intList (List.range n)) := by
  have hpart : ∀ N : Nat,
      ((List.range N).filter (fun x => D.queens.all (fun q => q.1 != x))).length +
      ((List.range N).filter (fun x => !D.queens.all (fun q => q.1 != x))).length = N ∧
      sumInt (intList ((List.range N).filter (fun x => D.queens.all (fun q => q.1 != x)))) +
      sumInt (intList ((List.range N).filter (fun x => !D.queens.all (fun q => q.1 != x)))) =
      sumInt (intList (List.range N)) := by
    intro N
    induction N with
    | zero => simp [intList, sumInt]
    | succ N ih =>
      rw [List.range_succ, List.filter_append, List.filter_append, List.length_append,
        List.length_append]
      simp only [intList, List.map_append, sumInt_append, List.filter_cons, List.filter_nil]
      cases D.queens.all (fun q => q.1 != N) <;>
        simp [sumInt, intList] at ih ⊢ <;> omega
  exact hpart n

private theorem occCols_le_k {n k : Nat} (D : DomSet n k) : (occColsL D).length ≤ k := by
  have hp := dedup_cols_perm D
  have hle := dedup_length_le (D.queens.map Prod.fst)
  rw [hp.length_eq] at hle
  rw [List.length_map, D.card] at hle
  exact hle

private theorem emptyRows_eq_trans {n k : Nat} (D : DomSet n k) :
    emptyRowsL D = emptyColsL (transpose D) := by
  unfold emptyRowsL emptyColsL transpose
  congr 1; funext y
  simp [List.all_map, Function.comp_def]

private theorem emptyCols_len {k : Nat} (D : DomSet (2 * k) k) :
    (emptyColsL D).length = k + dC D := by
  have h1 := (emptyCols_occCols_sum D).1
  have h2 := occCols_le_k D
  unfold dC; omega

private theorem emptyRows_len {k : Nat} (D : DomSet (2 * k) k) :
    (emptyRowsL D).length = k + dR D := by
  rw [emptyRows_eq_trans]
  have h1 := (emptyCols_occCols_sum (transpose D)).1
  have h2 := occCols_le_k (transpose D)
  unfold dR; omega

private theorem empty_grid_diag_cover {n k : Nat} (D : DomSet n k) :
    ∀ x ∈ emptyColsL D, ∀ y ∈ emptyRowsL D,
      ∃ q ∈ D.queens, diagT q = diagT (x, y) ∨ diagS q = diagS (x, y) := by
  intro x hx y hy
  obtain ⟨hxR, hxAll⟩ := List.mem_filter.mp hx
  obtain ⟨hyR, hyAll⟩ := List.mem_filter.mp hy
  obtain ⟨q, hq, hatt⟩ := D.dominates x (List.mem_range.mp hxR) y (List.mem_range.mp hyR)
  have hqx : q.1 ≠ x := by
    have := List.all_eq_true.mp hxAll q hq; simp at this; exact this
  have hqy : q.2 ≠ y := by
    have := List.all_eq_true.mp hyAll q hq; simp at this; exact this
  unfold attacks at hatt
  rcases hatt with h | h | h | h
  · exact absurd h hqx
  · exact absurd h hqy
  · exact ⟨q, hq, Or.inl h⟩
  · exact ⟨q, hq, Or.inr h⟩

/-! ## The five odd-`k` deficit exclusions -/

/-- `(0, 2, *, *)` is impossible for odd `k` (Lemma `hb:grid-bound`). -/
theorem deficit_not_0200 {k : Nat} (hodd : k % 2 = 1) (D : DomSet (2 * k) k)
    (hR : dR D = 0) (hC : dC D = 2) : False := by
  have hXlen : (emptyColsL D).length = k + 2 := by rw [emptyCols_len, hC]
  have hYlen : (emptyRowsL D).length = k := by rw [emptyRows_len, hR]; omega
  have hXne : emptyColsL D ≠ [] := by intro h; rw [h] at hXlen; simp at hXlen
  have hYne : emptyRowsL D ≠ [] := by intro h; rw [h] at hYlen; simp at hYlen; omega
  have hbd := grid_ceil_bound (emptyColsL D) (emptyRowsL D) D.queens hXne hYne
    (List.nodup_range.filter _) (List.nodup_range.filter _) (empty_grid_diag_cover D)
  rw [hXlen, hYlen, D.card] at hbd
  omega

/-- `(2, 0, *, *)` is impossible for odd `k` (transposition of `deficit_not_0200`). -/
theorem deficit_not_2000 {k : Nat} (hodd : k % 2 = 1) (D : DomSet (2 * k) k)
    (hR : dR D = 2) (hC : dC D = 0) : False := by
  have hTR : dR (transpose D) = 0 := by
    unfold dR
    have : transpose (transpose D) = D := by
      cases D; simp [transpose, List.map_map, Function.comp_def]
    rw [this]; exact hC
  have hTC : dC (transpose D) = 2 := hR
  exact deficit_not_0200 hodd (transpose D) hTR hTC

/-- `(*, *, ≥1, ≥1)` is impossible for odd `k` (pairing the distinct diagonal labels into
`g ≤ k - 1` virtual points violates `Lemma hb:grid-bound`). -/
theorem deficit_not_0011 {k : Nat} (hodd : k % 2 = 1) (D : DomSet (2 * k) k)
    (hT : 1 ≤ dT D) (hS : 1 ≤ dS D) : False := by
  have hTlen : (occDiffsL D).length ≤ k - 1 := by unfold dT at hT; omega
  have hSlen : (occSumsL D).length ≤ k - 1 := by unfold dS at hS; omega
  -- Pad the shorter diagonal list (if nonempty; in fact both are nonempty since `k ≥ 1`!)
  have hQne : D.queens ≠ [] := by intro h; have := D.card; rw [h] at this; simp at this; omega
  obtain ⟨q0, hq0⟩ : ∃ q0, q0 ∈ D.queens := by
    cases h : D.queens with | nil => exact absurd h hQne | cons q _ => exact ⟨q, List.mem_cons_self ..⟩
  let t0 := diagT q0
  let s0 := diagS q0
  let Tpad := occDiffsL D ++ List.replicate (k - 1 - (occDiffsL D).length) t0
  let Spad := occSumsL D ++ List.replicate (k - 1 - (occSumsL D).length) s0
  have hTpad_len : Tpad.length = k - 1 := by simp [Tpad]; omega
  have hSpad_len : Spad.length = k - 1 := by simp [Spad]; omega
  -- Shift and double all coordinates so virtual intersections `(s - t + 4k, s + t + 4k)` are `Nat × Nat`
  let X2 : List Nat := (emptyColsL D).map (fun x => 2 * x + 4 * k)
  let Y2 : List Nat := (emptyRowsL D).map (fun y => 2 * y + 4 * k)
  let Qv : List Coord :=
    Tpad.zipWith (fun t s => ((s - t + 4 * (k : Int)).toNat, (s + t + 4 * (k : Int)).toNat)) Spad
  have hXlen : X2.length = k + dC D := by simp [X2, emptyCols_len]
  have hYlen : Y2.length = k + dR D := by simp [Y2, emptyRows_len]
  have hQvlen : Qv.length = k - 1 := by simp [Qv, hTpad_len, hSpad_len]
  have hXne : X2 ≠ [] := by intro h; rw [h] at hXlen; simp at hXlen; omega
  have hYne : Y2 ≠ [] := by intro h; rw [h] at hYlen; simp at hYlen; omega
  have hXnd : X2.Nodup := nodup_map_of_inj (List.nodup_range.filter _) (fun _ _ _ _ h => by omega)
  have hYnd : Y2.Nodup := nodup_map_of_inj (List.nodup_range.filter _) (fun _ _ _ _ h => by omega)
  have ht_bnd : ∀ t ∈ Tpad, -2 * (k : Int) ≤ t ∧ t ≤ 2 * (k : Int) := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ((mem_dedupInt _ _).mp ht)
      have := D.inBounds q hq; unfold onBoard diagT at *; omega
    · have : t = t0 := List.eq_of_mem_replicate ht
      subst this; have := D.inBounds q0 hq0; simp only [onBoard, t0, diagT] at this ⊢; omega
  have hs_bnd : ∀ s ∈ Spad, 0 ≤ s ∧ s ≤ 4 * (k : Int) := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ((mem_dedupInt _ _).mp hs)
      have := D.inBounds q hq; unfold onBoard diagS at *; omega
    · have : s = s0 := List.eq_of_mem_replicate hs
      subst this; have := D.inBounds q0 hq0; simp only [onBoard, s0, diagS] at this ⊢; omega
  have hzip_mem : ∀ (l₁ l₂ : List Int) (f : Int → Int → Coord),
      l₁.length = l₂.length →
      (∀ t ∈ l₁, ∃ s ∈ l₂, f t s ∈ l₁.zipWith f l₂) ∧
      (∀ s ∈ l₂, ∃ t ∈ l₁, f t s ∈ l₁.zipWith f l₂) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ f hlen; cases l₂ with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons a as ih =>
      intro l₂ f hlen; cases l₂ with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.length_cons] at hlen
        obtain ⟨ih1, ih2⟩ := ih bs f (by omega)
        constructor
        · intro t ht; rw [List.mem_cons] at ht
          rcases ht with rfl | ht
          · exact ⟨b, List.mem_cons_self .., List.mem_cons_self ..⟩
          · obtain ⟨s, hs, hmem⟩ := ih1 t ht
            exact ⟨s, List.mem_cons_of_mem _ hs, List.mem_cons_of_mem _ hmem⟩
        · intro s hs; rw [List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact ⟨a, List.mem_cons_self .., List.mem_cons_self ..⟩
          · obtain ⟨t, ht, hmem⟩ := ih2 s hs
            exact ⟨t, List.mem_cons_of_mem _ ht, List.mem_cons_of_mem _ hmem⟩
  have hcov : ∀ x' ∈ X2, ∀ y' ∈ Y2,
      ∃ q ∈ Qv, diagT q = diagT (x', y') ∨ diagS q = diagS (x', y') := by
    intro x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    obtain ⟨q, hq, hd⟩ := empty_grid_diag_cover D x hx y hy
    obtain ⟨hz1, hz2⟩ := hzip_mem Tpad Spad
      (fun t s => ((s - t + 4 * (k : Int)).toNat, (s + t + 4 * (k : Int)).toNat)) (by omega)
    rcases hd with hdt | hds
    · have htT : diagT q ∈ Tpad :=
        List.mem_append_left _ ((mem_dedupInt _ _).mpr (List.mem_map.mpr ⟨q, hq, rfl⟩))
      obtain ⟨s, hsS, hmem⟩ := hz1 (diagT q) htT
      have htb := ht_bnd (diagT q) htT
      have hsb := hs_bnd s hsS
      refine ⟨_, hmem, Or.inl ?_⟩
      unfold diagT at hdt htb ⊢; omega
    · have hsS : diagS q ∈ Spad :=
        List.mem_append_left _ ((mem_dedupInt _ _).mpr (List.mem_map.mpr ⟨q, hq, rfl⟩))
      obtain ⟨t, htT, hmem⟩ := hz2 (diagS q) hsS
      have htb := ht_bnd t htT
      have hsb := hs_bnd (diagS q) hsS
      refine ⟨_, hmem, Or.inr ?_⟩
      unfold diagS at hds hsb ⊢; omega
  have hbd := grid_ceil_bound X2 Y2 Qv hXne hYne hXnd hYnd hcov
  rw [hXlen, hYlen, hQvlen] at hbd
  omega

/-- `(0, 1, *, *)` is impossible for odd `k` (Lemma `hb:grid-bound` + `hb:single-repeat-congruence`). -/
theorem deficit_not_0100 {k : Nat} (hodd : k % 2 = 1) (D : DomSet (2 * k) k)
    (hR : dR D = 0) (hC : dC D = 1) : False := by
  have hXlen : (emptyColsL D).length = k + 1 := by rw [emptyCols_len, hC]
  have hYlen : (emptyRowsL D).length = k := by rw [emptyRows_len, hR]; omega
  have hmean := grid_mean (emptyColsL D) (emptyRowsL D) D.queens ((k + 1) / 2) ((k + 1) / 2)
    (List.nodup_range.filter _) (List.nodup_range.filter _)
    (by omega) (by omega) (by omega) (by omega) (by rw [D.card]; omega)
    (empty_grid_diag_cover D)
  rw [D.card] at hmean
  have hmean' : (k : Int) * sumInt (intList (emptyColsL D)) = ((k : Int) + 1) * sumU D.queens := by
    have e : 2 * (((k + 1) / 2 : Nat) : Int) = (k : Int) + 1 := by omega
    have hm' : (k : Int) * sumInt (intList (emptyColsL D)) =
        2 * (((k + 1) / 2 : Nat) : Int) * sumU D.queens := hmean
    rw [e] at hm'; exact hm'
  obtain ⟨hpart, hlen⟩ := range_partition D (2 * k)
  have hpart2 := emptyCols_occCols_sum D
  have hl0 : (List.range (2 * k)).filter (fun x => x % 2 == 0 && D.queens.all (fun q => q.1 != x)) =
      emptyColsPar D 0 := rfl
  have hl1 : (List.range (2 * k)).filter (fun x => x % 2 == 1 && D.queens.all (fun q => q.1 != x)) =
      emptyColsPar D 1 := rfl
  have ho : (List.range (2 * k)).filter (fun x => !D.queens.all (fun q => q.1 != x)) = occColsL D := rfl
  rw [hl0, hl1, ho] at hpart hlen
  have heq : sumInt (intList (emptyColsPar D 0)) + sumInt (intList (emptyColsPar D 1)) =
      sumInt (intList (emptyColsL D)) := by omega
  exact single_repeat_congruence D rfl (by omega) (by omega) (by rw [heq]; exact hmean')

/-- `(1, 0, *, *)` is impossible for odd `k` (transposition of `deficit_not_0100`). -/
theorem deficit_not_1000 {k : Nat} (hodd : k % 2 = 1) (D : DomSet (2 * k) k)
    (hR : dR D = 1) (hC : dC D = 0) : False := by
  have hTR : dR (transpose D) = 0 := by
    unfold dR
    have : transpose (transpose D) = D := by
      cases D; simp [transpose, List.map_map, Function.comp_def]
    rw [this]; exact hC
  exact deficit_not_0100 hodd (transpose D) hTR hR

/-! ## The longer-span congruence (`w ≡ 2 (mod 4)`) -/

private theorem sumInt_perm' {l₁ l₂ : List Int} (hp : l₁.Perm l₂) : sumInt l₁ = sumInt l₂ := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [sumInt, ih]
  | swap a b l => simp [sumInt]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The longer-span proposition** (Section `sec:thirty`):
for odd `k` and a `k`-queen cover `D` of `Q_(2k)`, if the empty column span `w = xMax - xMin`
exceeds the empty row span `yMax - yMin`, then `dR = dT = dS = 0` and `w % 4 = 2`. -/
theorem longer_span_mod4 {k : Nat} (hodd : k % 2 = 1) (D : DomSet (2 * k) k)
    (xMin xMax yMin yMax : Nat)
    (hxMin : xMin ∈ emptyColsL D) (hxMax : xMax ∈ emptyColsL D)
    (hyBnd : ∀ y ∈ emptyRowsL D, yMin ≤ y ∧ y ≤ yMax)
    (hspan : yMax - yMin < xMax - xMin) :
    dR D = 0 ∧ dT D = 0 ∧ dS D = 0 ∧ (xMax - xMin) % 4 = 2 := by
  have hxlt : xMin < xMax := by omega
  let Y := emptyRowsL D
  have hY_nd : Y.Nodup := List.nodup_range.filter _
  let T : List Coord := Y.map (fun y => (xMin, y)) ++ Y.map (fun y => (xMax, y))
  have hT_nd : T.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nodup_map_of_inj hY_nd (fun _ _ _ _ h => (Prod.mk.inj h).2),
            nodup_map_of_inj hY_nd (fun _ _ _ _ h => (Prod.mk.inj h).2), ?_⟩
    intro p hp1 q hp2 hpq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp2
    have := (Prod.mk.inj hpq).1; omega
  have hcov : ∀ p ∈ T, (∃ t ∈ occDiffsL D, diagT p = t) ∨ (∃ s ∈ occSumsL D, diagS p = s) := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp <;>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    · obtain ⟨q, hq, hd⟩ := empty_grid_diag_cover D xMin hxMin y hy
      rcases hd with h | h
      · exact Or.inl ⟨diagT q, (mem_dedupInt _ _).mpr (List.mem_map.mpr ⟨q, hq, rfl⟩), h.symm⟩
      · exact Or.inr ⟨diagS q, (mem_dedupInt _ _).mpr (List.mem_map.mpr ⟨q, hq, rfl⟩), h.symm⟩
    · obtain ⟨q, hq, hd⟩ := empty_grid_diag_cover D xMax hxMax y hy
      rcases hd with h | h
      · exact Or.inl ⟨diagT q, (mem_dedupInt _ _).mpr (List.mem_map.mpr ⟨q, hq, rfl⟩), h.symm⟩
      · exact Or.inr ⟨diagS q, (mem_dedupInt _ _).mpr (List.mem_map.mpr ⟨q, hq, rfl⟩), h.symm⟩
  have hinjT : ∀ t ∈ occDiffsL D, ∀ p₁ ∈ T, ∀ p₂ ∈ T, diagT p₁ = t → diagT p₂ = t → p₁ = p₂ := by
    intro t _ p1 hp1 p2 hp2 h1 h2
    rcases List.mem_append.mp hp1 with hp1 | hp1 <;>
    rcases List.mem_append.mp hp2 with hp2 | hp2 <;>
    obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hp1 <;>
    obtain ⟨y2, hy2, rfl⟩ := List.mem_map.mp hp2 <;>
    unfold diagT at h1 h2
    · exact congrArg (xMin, ·) (by omega)
    · have := hyBnd y1 hy1; have := hyBnd y2 hy2; omega
    · have := hyBnd y1 hy1; have := hyBnd y2 hy2; omega
    · exact congrArg (xMax, ·) (by omega)
  have hinjS : ∀ s ∈ occSumsL D, ∀ p₁ ∈ T, ∀ p₂ ∈ T, diagS p₁ = s → diagS p₂ = s → p₁ = p₂ := by
    intro s _ p1 hp1 p2 hp2 h1 h2
    rcases List.mem_append.mp hp1 with hp1 | hp1 <;>
    rcases List.mem_append.mp hp2 with hp2 | hp2 <;>
    obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hp1 <;>
    obtain ⟨y2, hy2, rfl⟩ := List.mem_map.mp hp2 <;>
    unfold diagS at h1 h2
    · exact congrArg (xMin, ·) (by omega)
    · have := hyBnd y1 hy1; have := hyBnd y2 hy2; omega
    · have := hyBnd y1 hy1; have := hyBnd y2 hy2; omega
    · exact congrArg (xMax, ·) (by omega)
  have hle := cover_card_le T (occDiffsL D) (occSumsL D)
    (fun p t => diagT p = t) (fun p s => diagS p = s) hT_nd hcov hinjT hinjS
  simp only [T, List.length_append, List.length_map] at hle
  have hYlen : Y.length = k + dR D := emptyRows_len D
  have hTlen_le : (occDiffsL D).length ≤ k := by
    have := dedupInt_length_le (D.queens.map diagT); rw [List.length_map, D.card] at this; exact this
  have hSlen_le : (occSumsL D).length ≤ k := by
    have := dedupInt_length_le (D.queens.map diagS); rw [List.length_map, D.card] at this; exact this
  have hdR0 : dR D = 0 := by omega
  have hYeq : Y.length = k := by omega
  have hTeq : (occDiffsL D).length = k := by omega
  have hSeq : (occSumsL D).length = k := by omega
  have hdT0 : dT D = 0 := by unfold dT; omega
  have hdS0 : dS D = 0 := by unfold dS; omega
  refine ⟨hdR0, hdT0, hdS0, ?_⟩
  -- Every target in `T` is hit by a UNIQUE diagonal label, and every label in `occDiffsL D`
  -- and `occSumsL D` hits a unique target in `T`!
  let Ta := (occDiffsL D).filter (fun t => Y.any (fun y => diagT (xMin, y) == t))
  let Tb := (occDiffsL D).filter (fun t => Y.any (fun y => diagT (xMax, y) == t))
  let Sa := (occSumsL D).filter (fun s => Y.any (fun y => diagS (xMin, y) == s))
  let Sb := (occSumsL D).filter (fun s => Y.any (fun y => diagS (xMax, y) == s))
  -- Partition `Y` on column `xMin` into `YaT` (hit by `occDiffsL D`) and `YaS` (rest, hit by `occSumsL D`)
  let YaT := Y.filter (fun y => (occDiffsL D).any (· == diagT (xMin, y)))
  let YaS := Y.filter (fun y => !(occDiffsL D).any (· == diagT (xMin, y)))
  let YbT := Y.filter (fun y => (occDiffsL D).any (· == diagT (xMax, y)))
  let YbS := Y.filter (fun y => !(occDiffsL D).any (· == diagT (xMax, y)))
  have hYa_split : Y.Perm (YaT ++ YaS) := by
    apply nodup_perm_of_equiv hY_nd
    · apply List.nodup_append.mpr
      refine ⟨hY_nd.filter _, hY_nd.filter _, fun a h1 b h2 hab => ?_⟩
      subst hab
      have b1 := (List.mem_filter.mp h1).2
      have b2 := (List.mem_filter.mp h2).2
      simp [b1] at b2
    · intro y; simp only [YaT, YaS, List.mem_append, List.mem_filter, Bool.not_eq_true']
      cases (occDiffsL D).any (· == diagT (xMin, y)) <;> simp
  have hYb_split : Y.Perm (YbT ++ YbS) := by
    apply nodup_perm_of_equiv hY_nd
    · apply List.nodup_append.mpr
      refine ⟨hY_nd.filter _, hY_nd.filter _, fun a h1 b h2 hab => ?_⟩
      subst hab
      have b1 := (List.mem_filter.mp h1).2
      have b2 := (List.mem_filter.mp h2).2
      simp [b1] at b2
    · intro y; simp only [YbT, YbS, List.mem_append, List.mem_filter, Bool.not_eq_true']
      cases (occDiffsL D).any (· == diagT (xMax, y)) <;> simp
  -- `YaT.map (· - xMin)` and `YbT.map (· - xMax)` are disjoint `Nodup` subsets of `occDiffsL D`
  -- `YaS.map (· + xMin)` and `YbS.map (· + xMax)` are disjoint `Nodup` subsets of `occSumsL D`
  have hT_sub : (YaT.map (fun y => diagT (xMin, y)) ++ YbT.map (fun y => diagT (xMax, y))) ⊆ occDiffsL D := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht <;>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht <;>
    obtain ⟨_, hhit⟩ := List.mem_filter.mp hy <;>
    obtain ⟨t', ht', heq⟩ := List.any_eq_true.mp hhit <;>
    exact (beq_iff_eq.mp heq) ▸ ht'
  have hS_sub : (YaS.map (fun y => diagS (xMin, y)) ++ YbS.map (fun y => diagS (xMax, y))) ⊆ occSumsL D := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs <;>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs <;>
    obtain ⟨hyY, hnoT⟩ := List.mem_filter.mp hy
    · rcases hcov (xMin, y) (List.mem_append_left _ (List.mem_map.mpr ⟨y, hyY, rfl⟩)) with ⟨t, ht, htx⟩ | ⟨s', hs', hsx⟩
      · simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hnoT
        exact absurd htx.symm (hnoT t ht)
      · exact hsx ▸ hs'
    · rcases hcov (xMax, y) (List.mem_append_right _ (List.mem_map.mpr ⟨y, hyY, rfl⟩)) with ⟨t, ht, htx⟩ | ⟨s', hs', hsx⟩
      · simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hnoT
        exact absurd htx.symm (hnoT t ht)
      · exact hsx ▸ hs'
  have hT_nd' : (YaT.map (fun y => diagT (xMin, y)) ++ YbT.map (fun y => diagT (xMax, y))).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nodup_map_of_inj (hY_nd.filter _) (fun _ _ _ _ h => by unfold diagT at h; omega),
            nodup_map_of_inj (hY_nd.filter _) (fun _ _ _ _ h => by unfold diagT at h; omega), ?_⟩
    intro t1 ht1 t2 ht2 h12
    obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp ht1
    obtain ⟨y2, hy2, rfl⟩ := List.mem_map.mp ht2
    have := hyBnd y1 (List.mem_filter.mp hy1).1
    have := hyBnd y2 (List.mem_filter.mp hy2).1
    unfold diagT at h12; omega
  have hS_nd' : (YaS.map (fun y => diagS (xMin, y)) ++ YbS.map (fun y => diagS (xMax, y))).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nodup_map_of_inj (hY_nd.filter _) (fun _ _ _ _ h => by unfold diagS at h; omega),
            nodup_map_of_inj (hY_nd.filter _) (fun _ _ _ _ h => by unfold diagS at h; omega), ?_⟩
    intro s1 hs1 s2 hs2 h12
    obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hs1
    obtain ⟨y2, hy2, rfl⟩ := List.mem_map.mp hs2
    have := hyBnd y1 (List.mem_filter.mp hy1).1
    have := hyBnd y2 (List.mem_filter.mp hy2).1
    unfold diagS at h12; omega
  have hT_le' := hT_nd'.length_le_of_subset hT_sub
  have hS_le' := hS_nd'.length_le_of_subset hS_sub
  simp only [List.length_append, List.length_map] at hT_le' hS_le'
  have hYa_len : YaT.length + YaS.length = k := by
    have := hYa_split.length_eq; rw [List.length_append] at this; omega
  have hYb_len : YbT.length + YbS.length = k := by
    have := hYb_split.length_eq; rw [List.length_append] at this; omega
  have hT_eq' : YaT.length + YbT.length = k := by omega
  have hS_eq' : YaS.length + YbS.length = k := by omega
  -- Hence BOTH are permutations of `occDiffsL D` and `occSumsL D`!
  have hperm_of_sub : ∀ (A B : List Int), A.Nodup → B.Nodup → A ⊆ B → A.length = B.length → A.Perm B := by
    intro A B hAnd hBnd hsub hlen
    apply nodup_perm_of_equiv hAnd hBnd
    intro z; constructor
    · exact fun hz => hsub hz
    · intro hz
      refine Classical.byContradiction fun hna => ?_
      have hsub' : (z :: A) ⊆ B := by
        intro w hw; rw [List.mem_cons] at hw; rcases hw with rfl | hw; exact hz; exact hsub hw
      have := (List.nodup_cons.mpr ⟨hna, hAnd⟩).length_le_of_subset hsub'
      simp only [List.length_cons] at this; omega
  have hT_perm : (YaT.map (fun y => diagT (xMin, y)) ++ YbT.map (fun y => diagT (xMax, y))).Perm (occDiffsL D) :=
    hperm_of_sub _ _ hT_nd' (nodup_dedupInt _) hT_sub (by simp; omega)
  have hS_perm : (YaS.map (fun y => diagS (xMin, y)) ++ YbS.map (fun y => diagS (xMax, y))).Perm (occSumsL D) :=
    hperm_of_sub _ _ hS_nd' (nodup_dedupInt _) hS_sub (by simp; omega)
  -- Also `occDiffsL D` is a permutation of `D.queens.map diagT` (and `occSumsL D` of `D.queens.map diagS`)
  have hDT_perm : (occDiffsL D).Perm (D.queens.map diagT) := by
    have hnd : (D.queens.map diagT).Nodup :=
      nodup_of_dedupInt_length _ (by rw [List.length_map, D.card]; exact Nat.le_of_eq hTeq.symm)
    apply nodup_perm_of_equiv (nodup_dedupInt _) hnd
    intro z; exact mem_dedupInt _ z
  have hDS_perm : (occSumsL D).Perm (D.queens.map diagS) := by
    have hnd : (D.queens.map diagS).Nodup :=
      nodup_of_dedupInt_length _ (by rw [List.length_map, D.card]; exact Nat.le_of_eq hSeq.symm)
    apply nodup_perm_of_equiv (nodup_dedupInt _) hnd
    intro z; exact mem_dedupInt _ z
  -- Sum identity: `sumInt (occDiffsL D) + sumInt (occSumsL D) = 2 * sumV D.queens`
  have hsum_TS : sumInt (occDiffsL D) + sumInt (occSumsL D) = 2 * sumV D.queens := by
    rw [sumInt_perm' hDT_perm, sumInt_perm' hDS_perm]
    unfold sumV
    have : ∀ (Q : List Coord), sumInt (Q.map diagT) + sumInt (Q.map diagS) =
        2 * sumInt (Q.map (fun q => (q.2 : Int))) := by
      intro Q; induction Q with
      | nil => rfl
      | cons q qs ih => simp only [List.map_cons, sumInt, diagT, diagS] at ih ⊢; omega
    exact this D.queens
  have hsum_shift : ∀ (l : List Nat) (c : Int),
      sumInt (l.map (fun y : Nat => (y : Int) + c)) = sumInt (intList l) + (l.length : Int) * c := by
    intro l c; induction l with
    | nil => simp [intList, sumInt]
    | cons y ys ih => simp only [List.map_cons, intList, sumInt, List.length_cons] at ih ⊢; push_cast; grind
  have hsum_sub : ∀ (l : List Nat) (c : Int),
      sumInt (l.map (fun y : Nat => (y : Int) - c)) = sumInt (intList l) - (l.length : Int) * c := by
    intro l c; induction l with
    | nil => simp [intList, sumInt]
    | cons y ys ih => simp only [List.map_cons, intList, sumInt, List.length_cons] at ih ⊢; push_cast; grind
  have hsum_bdy : sumInt (occDiffsL D) + sumInt (occSumsL D) =
      2 * sumInt (intList Y) + ((xMax : Int) - (xMin : Int)) * (2 * (YaT.length : Int) - (k : Int)) := by
    rw [← sumInt_perm' hT_perm, ← sumInt_perm' hS_perm, sumInt_append, sumInt_append]
    have e1 : YaT.map (fun y => diagT (xMin, y)) = YaT.map (fun y : Nat => (y : Int) - (xMin : Int)) := rfl
    have e2 : YbT.map (fun y => diagT (xMax, y)) = YbT.map (fun y : Nat => (y : Int) - (xMax : Int)) := rfl
    have e3 : YaS.map (fun y => diagS (xMin, y)) = YaS.map (fun y : Nat => (y : Int) + (xMin : Int)) := by
      apply List.map_congr_left; intro y _; unfold diagS; omega
    have e4 : YbS.map (fun y => diagS (xMax, y)) = YbS.map (fun y : Nat => (y : Int) + (xMax : Int)) := by
      apply List.map_congr_left; intro y _; unfold diagS; omega
    rw [e1, e2, e3, e4, hsum_sub, hsum_sub, hsum_shift, hsum_shift]
    have hYsum1 : sumInt (intList YaT) + sumInt (intList YaS) = sumInt (intList Y) := by
      rw [← sumInt_append]
      simpa [intList, List.map_append] using (sumInt_perm' (hYa_split.map (fun y : Nat => (y : Int)))).symm
    have hYsum2 : sumInt (intList YbT) + sumInt (intList YbS) = sumInt (intList Y) := by
      rw [← sumInt_append]
      simpa [intList, List.map_append] using (sumInt_perm' (hYb_split.map (fun y : Nat => (y : Int)))).symm
    have h1 : (YaS.length : Int) = (k : Int) - (YaT.length : Int) := by omega
    have h2 : (YbT.length : Int) = (k : Int) - (YaT.length : Int) := by omega
    have h3 : (YbS.length : Int) = (YaT.length : Int) := by omega
    rw [h1, h2, h3]
    grind
  have hrow_sum : sumInt (intList Y) + sumV D.queens = (k : Int) * (2 * (k : Int) - 1) := by
    have hocc_rows : (occColsL (transpose D)).length = k := by
      unfold dR at hdR0; have := occCols_le_k (transpose D); omega
    obtain ⟨w, hcolsum, hw0, hwbnd⟩ := queen_colsum (transpose D) (by omega)
    rw [hocc_rows, Nat.sub_self, Nat.mul_zero] at hwbnd
    have hwz : w = 0 := by omega
    have hsum_trans : sumU (transpose D).queens = sumV D.queens := by
      unfold sumU sumV transpose; simp [List.map_map, Function.comp_def]
    have hpart := (emptyCols_occCols_sum (transpose D)).2
    rw [← emptyRows_eq_trans] at hpart
    change sumInt (intList Y) + sumInt (intList (occColsL (transpose D))) =
      sumInt (intList (List.range (2 * k))) at hpart
    have hsumR := sumInt_range (2 * k)
    have h2 : sumInt (intList (List.range (2 * k))) = (k : Int) * (2 * (k : Int) - 1) := by
      have e : ((2 * k : Nat) : Int) = 2 * (k : Int) := by omega
      rw [e] at hsumR; grind
    omega
  have hkey : ((xMax - xMin : Nat) : Int) * (2 * (YaT.length : Int) - (k : Int)) =
      4 * sumV D.queens - 2 * (k : Int) * (2 * (k : Int) - 1) := by
    have e : ((xMax - xMin : Nat) : Int) = (xMax : Int) - (xMin : Int) := by omega
    rw [e]; grind
  -- Modulo 4: `2 * k * (2k - 1) ≡ 2 (mod 4)` and `2j - k` is odd, so `w % 4 = 2`!
  have hmod : (((xMax - xMin : Nat) : Int) * (2 * (YaT.length : Int) - (k : Int))) % 4 = 2 := by
    rw [hkey]
    have hk2 : (k : Int) = 2 * ((k / 2 : Nat) : Int) + 1 := by omega
    rw [hk2]
    generalize ((k / 2 : Nat) : Int) = t
    have : 4 * sumV D.queens - 2 * (2 * t + 1) * (2 * (2 * t + 1) - 1) =
        4 * (sumV D.queens - 4 * t * t - 3 * t - 1) + 2 := by grind
    rw [this]; omega
  -- Check `w % 4 ∈ {0, 1, 2, 3}`
  have hodd_fac : (2 * (YaT.length : Int) - (k : Int)) % 2 = 1 := by omega
  have hw4 : ((xMax - xMin : Nat) : Int) % 4 = 2 := by
    have hrem := Int.mul_emod ((xMax - xMin : Nat) : Int) (2 * (YaT.length : Int) - (k : Int)) 4
    rw [hmod] at hrem
    have hr1 : ((xMax - xMin : Nat) : Int) % 4 = 0 ∨ ((xMax - xMin : Nat) : Int) % 4 = 1 ∨
        ((xMax - xMin : Nat) : Int) % 4 = 2 ∨ ((xMax - xMin : Nat) : Int) % 4 = 3 := by omega
    have hr2 : (2 * (YaT.length : Int) - (k : Int)) % 4 = 1 ∨
        (2 * (YaT.length : Int) - (k : Int)) % 4 = 3 := by omega
    rcases hr1 with r1 | r1 | r1 | r1 <;> rcases hr2 with r2 | r2 <;> rw [r1, r2] at hrem <;> omega
  omega

end HalfBound.Q30Deficit
