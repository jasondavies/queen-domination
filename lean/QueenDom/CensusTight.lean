/-
  Formal Lean 4 proof (pure Lean 4 core, zero external dependencies, zero sorry,
  zero native_decide) of Priority 1: the tightened corner-capacity and
  distinct-missing-diagonal frame census bounds used by:
    - code/frame/odd_census.py  (`excluded_tight`)
    - code/frame/even_census.py (`excluded_even`)

  Main theorems:
    * `excludedTightOdd_sound`:  No dominating set D of Q_(2k-1) with k queens and frame F
                                 is excluded by `excludedTightOdd`.
    * `excludedTightEven_sound`: No dominating set D of Q_(2k) with k queens and frame F
                                 is excluded by `excludedTightEven`.
-/
import QueenDom.BoardCore

namespace QueenDom.CensusTight

open QueenDom.BoardCore

/-! ### Exact computable definitions matching `odd_census.py` and `even_census.py` -/

def cornerCap (dr dc a b d repBudget : Nat) : Nat :=
  if a == 0 || b == 0 || d == 0 then 0
  else
    let d' := min d (a + b - 1)
    let maxByDiag := d' + min repBudget (d' * (min a b - 1))
    let maxByLines := min (a + dc) (min (b + dr) (a * b))
    min maxByDiag maxByLines

def maxRange (hi : Nat) (f : Nat → Nat) : Nat :=
  (List.range (hi + 1)).foldl (fun acc x => max acc (f x)) 0

theorem le_foldl_max {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
    ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    have ⟨hinit, hmem⟩ := ih (max init (f a))
    constructor
    · omega
    · intro x hx
      rw [List.mem_cons] at hx
      cases hx with
      | inl hxa => subst hxa; omega
      | inr hxs => exact hmem x hxs

theorem le_maxRange {hi x : Nat} (f : Nat → Nat) (hx : x ≤ hi) :
    f x ≤ maxRange hi f := by
  unfold maxRange
  exact (le_foldl_max (List.range (hi + 1)) f 0).2 x (List.mem_range.mpr (by omega))

def bestCornerQueens (ml mr mb mt dr dc dt ds dmissMax : Nat) : Nat :=
  maxRange (min dmissMax (ml + mb)) fun d_bl =>
    maxRange (min (dmissMax - d_bl) (mr + mt)) fun d_tr =>
      maxRange (min (dmissMax - d_bl - d_tr) (mr + mb)) fun d_br =>
        maxRange (min (dmissMax - d_bl - d_tr - d_br) (ml + mt)) fun d_tl =>
          (maxRange ds fun r =>
            cornerCap dr dc ml mb d_bl r + cornerCap dr dc mr mt d_tr (ds - r)) +
          (maxRange dt fun r =>
            cornerCap dr dc mr mb d_br r + cornerCap dr dc ml mt d_tl (dt - r))

/-- Exact Lean translation of `odd_census.excluded_tight(n, case)`. -/
def excludedTightOdd (n ml mr mb mt dr dc dt ds : Nat) : Bool :=
  let k := (n + 1) / 2
  let w : Int := (n : Int) - 1 - ml - mr
  let h : Int := (n : Int) - 1 - mb - mt
  let M := ml + mr + mb + mt
  let d0 : Int := 4 - dr - dc - dt - ds
  let d1 : Int := if w ≥ h then min d0 (2 - dt - ds - 2 * dr + if w == h then 2 else 0) else d0
  let d2 : Int := if h ≥ w then min d1 (2 - dt - ds - 2 * dc + if w == h then 2 else 0) else d1
  if d2 < 0 then true
  else if M ≤ k then false
  else decide (M > k + bestCornerQueens ml mr mb mt dr dc dt ds d2.toNat)

/-- Exact Lean translation of `even_census.excluded_even(n, case)`. -/
def excludedTightEven (n ml mr mb mt dr dc dt ds : Nat) : Bool :=
  let k := n / 2
  let w : Int := (n : Int) - 1 - ml - mr
  let h : Int := (n : Int) - 1 - mb - mt
  let M := ml + mr + mb + mt
  let d0 : Int := 2 - dr - dc - dt - ds
  let d1 : Int := if w ≥ h then min d0 (-dt - ds - 2 * dr + if w == h then 2 else 0) else d0
  let d2 : Int := if h ≥ w then min d1 (-dt - ds - 2 * dc + if w == h then 2 else 0) else d1
  if d2 < 0 then true
  else if M ≤ k then false
  else decide (M > k + bestCornerQueens ml mr mb mt dr dc dt ds d2.toNat)

/-! ### General subset repeat / deficit inequalities -/

/-- For any sublist/filtered subset `Q` of a Nodup list `D` and any map `f`,
    the repeats inside `Q` (`|Q| - |dedup(Q.map f)|`) are bounded by the global deficit
    `|D| - |dedup(D.map f)|`. -/
theorem subset_repeats_le_deficit {α β : Type} [DecidableEq α] [DecidableEq β]
    (D Q : List α) (f : α → β)
    (hD : D.Nodup) (hQ : Q.Nodup) (hsub : ∀ x ∈ Q, x ∈ D) :
    Q.length - (dedup (Q.map f)).length ≤ D.length - (dedup (D.map f)).length := by
  let rest := D.filter (fun x => !(decide (x ∈ Q)))
  have hQ_eq : (D.filter (fun x => decide (x ∈ Q))).length = Q.length := by
    apply nodup_filter_length_eq (hD.filter _) hQ
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩
  have hD_split : Q.length + rest.length = D.length := by
    rw [← hQ_eq]
    exact length_filter_add_not D (fun x => decide (x ∈ Q))
  -- Every element of `dedup (D.map f)` lies either in `dedup (Q.map f)` or in `rest.map f`.
  have hcover : (dedup (D.map f)).length ≤ (dedup (Q.map f)).length + rest.length := by
    let U := dedup (Q.map f) ++ rest.map f
    have hsubU : ∀ y ∈ dedup (D.map f), y ∈ U := by
      intro y hy
      rw [mem_dedup, List.mem_map] at hy
      match hy with
      | ⟨x, hxD, hfx⟩ =>
        subst hfx
        rw [List.mem_append]
        by_cases hxQ : x ∈ Q
        · exact Or.inl (mem_dedup.mpr (List.mem_map.mpr ⟨x, hxQ, rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨x, by
            simp only [rest, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
            exact ⟨hxD, hxQ⟩, rfl⟩)
    have hle := nodup_length_le_of_subset (nodup_dedup (D.map f)) hsubU
    rw [List.length_append, List.length_map] at hle
    exact hle
  have hQ_dedup_le : (dedup (Q.map f)).length ≤ Q.length := by
    calc (dedup (Q.map f)).length ≤ (Q.map f).length := dedup_length_le _
      _ = Q.length := List.length_map ..
  have hD_dedup_le : (dedup (D.map f)).length ≤ D.length := by
    calc (dedup (D.map f)).length ≤ (D.map f).length := dedup_length_le _
      _ = D.length := List.length_map ..
  omega

/-- Disjoint image subsets: if `Q₁, Q₂ ⊆ D` have disjoint `f`-images, then their combined
    repeats `(|Q₁| - |f(Q₁)|) + (|Q₂| - |f(Q₂)|)` are bounded by `|D| - |f(D)|`. -/
theorem disjoint_image_repeats_le_deficit {α β : Type} [DecidableEq α] [DecidableEq β]
    (D Q₁ Q₂ : List α) (f : α → β)
    (hD : D.Nodup) (hQ₁ : Q₁.Nodup) (hQ₂ : Q₂.Nodup)
    (hsub₁ : ∀ x ∈ Q₁, x ∈ D) (hsub₂ : ∀ x ∈ Q₂, x ∈ D)
    (hdisj_img : ∀ x ∈ Q₁, ∀ y ∈ Q₂, f x ≠ f y) :
    (Q₁.length - (dedup (Q₁.map f)).length) + (Q₂.length - (dedup (Q₂.map f)).length) ≤
      D.length - (dedup (D.map f)).length := by
  have hQ12_nd : (Q₁ ++ Q₂).Nodup := by
    rw [List.nodup_append]
    refine ⟨hQ₁, hQ₂, ?_⟩
    intro x hx y hy heq
    subst heq
    exact hdisj_img x hx x hy rfl
  have hsub12 : ∀ x ∈ Q₁ ++ Q₂, x ∈ D := by
    intro x hx
    rw [List.mem_append] at hx
    cases hx with
    | inl h => exact hsub₁ x h
    | inr h => exact hsub₂ x h
  have hdedup_eq : (dedup ((Q₁ ++ Q₂).map f)).length =
      (dedup (Q₁.map f)).length + (dedup (Q₂.map f)).length := by
    have hnd_app : (dedup (Q₁.map f) ++ dedup (Q₂.map f)).Nodup := by
      rw [List.nodup_append]
      refine ⟨nodup_dedup _, nodup_dedup _, ?_⟩
      intro u hu v hv heq
      subst heq
      rw [mem_dedup, List.mem_map] at hu hv
      match hu, hv with
      | ⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩ => exact hdisj_img x hx y hy (hfx.trans hfy.symm)
    rw [← List.length_append]
    apply nodup_filter_length_eq (nodup_dedup _) hnd_app
    intro y
    simp only [mem_dedup, List.mem_append, List.mem_map]
    constructor
    · intro ⟨x, hx, hfx⟩
      cases hx with
      | inl h1 => exact Or.inl ⟨x, h1, hfx⟩
      | inr h2 => exact Or.inr ⟨x, h2, hfx⟩
    · intro h
      cases h with
      | inl h1 => match h1 with | ⟨x, hx, hfx⟩ => exact ⟨x, Or.inl hx, hfx⟩
      | inr h2 => match h2 with | ⟨x, hx, hfx⟩ => exact ⟨x, Or.inr hx, hfx⟩
  have hmain := subset_repeats_le_deficit D (Q₁ ++ Q₂) f hD hQ12_nd hsub12
  rw [List.length_append, hdedup_eq] at hmain
  have h1 : (dedup (Q₁.map f)).length ≤ Q₁.length := by
    calc (dedup (Q₁.map f)).length ≤ (Q₁.map f).length := dedup_length_le _
      _ = Q₁.length := List.length_map ..
  have h2 : (dedup (Q₂.map f)).length ≤ Q₂.length := by
    calc (dedup (Q₂.map f)).length ≤ (Q₂.map f).length := dedup_length_le _
      _ = Q₂.length := List.length_map ..
  omega

/-! ### Rectangle corner capacity lemma (`cornerCap`) -/

/-- Cartesian product of two lists. -/
def listProd {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

theorem mem_listProd {α β : Type} {xs : List α} {ys : List β} {p : α × β} :
    p ∈ listProd xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  unfold listProd
  rw [List.mem_flatMap]
  constructor
  · intro ⟨x, hx, hp⟩
    rw [List.mem_map] at hp
    match hp with
    | ⟨y, hy, hxy⟩ => subst hxy; exact ⟨hx, hy⟩
  · intro ⟨hx, hy⟩
    exact ⟨p.1, hx, List.mem_map.mpr ⟨p.2, hy, rfl⟩⟩

theorem listProd_length {α β : Type} (xs : List α) (ys : List β) :
    (listProd xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs' ih =>
    unfold listProd at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      Nat.succ_mul]
    omega

/-- Any Nodup subset `Q` of an `a × b` coordinate box `[x0, x0+a) × [y0, y0+b)` satisfies
    `|Q| ≤ cornerCap (dR D) (dC D) a b d repBudget` where `d = |dedup (Q.map f)|`
    (`f = diagS` or `f = diagT`) and `|Q| - d ≤ repBudget`. -/
theorem corner_card_le_cornerCap {n k : Nat} (D : DomSet n k)
    (Q : List Coord) (x0 y0 a b : Nat) (isS : Bool) (repBudget : Nat)
    (hQ_nd : Q.Nodup)
    (hQ_sub : ∀ q ∈ Q, q ∈ D.queens)
    (hQ_box : ∀ q ∈ Q, x0 ≤ q.1 ∧ q.1 < x0 + a ∧ y0 ≤ q.2 ∧ q.2 < y0 + b)
    (hrep : Q.length - (dedup (Q.map (if isS then diagS else diagT))).length ≤ repBudget) :
    Q.length ≤ cornerCap (dR D) (dC D) a b
      (dedup (Q.map (if isS then diagS else diagT))).length repBudget := by
  let f : Coord → Int := if isS then diagS else diagT
  let d := (dedup (Q.map f)).length
  have hd_le_Q : d ≤ Q.length := by
    calc d ≤ (Q.map f).length := dedup_length_le _
      _ = Q.length := List.length_map ..
  -- Case 1: `a = 0 ∨ b = 0 ∨ d = 0` -> `Q = []`
  if hzero : a == 0 || b == 0 || d == 0 then
    have hnil : Q = [] := by
      cases Q with
      | nil => rfl
      | cons q qs =>
        exfalso
        have hbox := hQ_box q (List.mem_cons_self ..)
        have hd_pos : 0 < d := List.length_pos_of_mem (mem_dedup.mpr (List.mem_map.mpr
          ⟨q, List.mem_cons_self .., rfl⟩))
        simp only [Bool.or_eq_true, beq_iff_eq] at hzero
        cases hzero with
        | inl h1 => cases h1 with | inl ha => omega | inr hb => omega
        | inr hd0 => omega
    simp [hnil]
  else
    have ha_pos : 0 < a := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hzero; omega
    have hb_pos : 0 < b := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hzero; omega
    have hd_pos : 0 < d := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hzero; omega
    -- Bound 1: `d ≤ a + b - 1`
    have hd_le_ab : d ≤ a + b - 1 := by
      cases isS with
      | true =>
        let vals := (List.range (a + b - 1)).map (fun i : Nat => (x0 : Int) + (y0 : Int) + (i : Int))
        have hsub : ∀ v ∈ dedup (Q.map f), v ∈ vals := by
          intro v hv
          rw [mem_dedup, List.mem_map] at hv
          match hv with
          | ⟨q, hq, hfq⟩ =>
            have hbox := hQ_box q hq
            rw [List.mem_map]
            refine ⟨(q.1 - x0) + (q.2 - y0), List.mem_range.mpr (by omega), ?_⟩
            simp only [f, ↓reduceIte, diagS] at hfq
            omega
        have hle := nodup_length_le_of_subset (nodup_dedup _) hsub
        rw [List.length_map, List.length_range] at hle
        exact hle
      | false =>
        let vals := (List.range (a + b - 1)).map (fun i : Nat => ((y0 : Int) - ((x0 : Int) + (a : Int) - 1) + (i : Int)))
        have hsub : ∀ v ∈ dedup (Q.map f), v ∈ vals := by
          intro v hv
          rw [mem_dedup, List.mem_map] at hv
          match hv with
          | ⟨q, hq, hfq⟩ =>
            have hbox := hQ_box q hq
            rw [List.mem_map]
            refine ⟨(q.2 - y0) + (x0 + a - 1 - q.1), List.mem_range.mpr (by omega), ?_⟩
            simp only [f, Bool.false_eq_true, ↓reduceIte, diagT] at hfq
            omega
        have hle := nodup_length_le_of_subset (nodup_dedup _) hsub
        rw [List.length_map, List.length_range] at hle
        exact hle
    -- Bound 2: Each fiber of `f` on `Q` has size ≤ `min a b`, so `|Q| ≤ d * min a b`
    have hQ_le_d_min : Q.length ≤ d * min a b := by
      rw [← sumNat_fibers Q f]
      have hfib : ∀ v ∈ dedup (Q.map f),
          (Q.filter (fun q => decide (f q = v))).length ≤ min a b := by
        intro v _
        have hle_a : (Q.filter (fun q => decide (f q = v))).length ≤ a := by
          let xs := (List.range a).map (fun i => x0 + i)
          have hinj : ∀ q₁ ∈ Q.filter (fun q => decide (f q = v)),
              ∀ q₂ ∈ Q.filter (fun q => decide (f q = v)), q₁.1 = q₂.1 → q₁ = q₂ := by
            intro q₁ hq₁ q₂ hq₂ hx
            simp only [List.mem_filter, decide_eq_true_eq] at hq₁ hq₂
            apply Prod.ext hx
            cases isS with
            | true => simp only [f, ↓reduceIte, diagS] at hq₁ hq₂; omega
            | false => simp only [f, Bool.false_eq_true, ↓reduceIte, diagT] at hq₁ hq₂; omega
          have hnd_x := nodup_map_of_inj (hQ_nd.filter _) hinj
          have hsub_x : ∀ x ∈ (Q.filter (fun q => decide (f q = v))).map Prod.fst, x ∈ xs := by
            intro x hx
            rw [List.mem_map] at hx
            match hx with
            | ⟨q, hq, hqx⟩ =>
              rw [List.mem_filter] at hq
              have hbox := hQ_box q hq.1
              exact List.mem_map.mpr ⟨q.1 - x0, List.mem_range.mpr (by omega), by omega⟩
          have hle := nodup_length_le_of_subset hnd_x hsub_x
          rw [List.length_map, List.length_map, List.length_range] at hle
          exact hle
        have hle_b : (Q.filter (fun q => decide (f q = v))).length ≤ b := by
          let ys := (List.range b).map (fun i => y0 + i)
          have hinj : ∀ q₁ ∈ Q.filter (fun q => decide (f q = v)),
              ∀ q₂ ∈ Q.filter (fun q => decide (f q = v)), q₁.2 = q₂.2 → q₁ = q₂ := by
            intro q₁ hq₁ q₂ hq₂ hy
            simp only [List.mem_filter, decide_eq_true_eq] at hq₁ hq₂
            apply Prod.ext _ hy
            cases isS with
            | true => simp only [f, ↓reduceIte, diagS] at hq₁ hq₂; omega
            | false => simp only [f, Bool.false_eq_true, ↓reduceIte, diagT] at hq₁ hq₂; omega
          have hnd_y := nodup_map_of_inj (hQ_nd.filter _) hinj
          have hsub_y : ∀ y ∈ (Q.filter (fun q => decide (f q = v))).map Prod.snd, y ∈ ys := by
            intro y hy
            rw [List.mem_map] at hy
            match hy with
            | ⟨q, hq, hqy⟩ =>
              rw [List.mem_filter] at hq
              have hbox := hQ_box q hq.1
              exact List.mem_map.mpr ⟨q.2 - y0, List.mem_range.mpr (by omega), by omega⟩
          have hle := nodup_length_le_of_subset hnd_y hsub_y
          rw [List.length_map, List.length_map, List.length_range] at hle
          exact hle
        omega
      calc
        sumNat ((dedup (Q.map f)).map (fun v => (Q.filter (fun q => decide (f q = v))).length))
          ≤ sumNat ((dedup (Q.map f)).map (fun _ => min a b)) := sumNat_map_le _ _ _ hfib
        _ = d * min a b := sumNat_map_const _ _
    -- Bound 3: `|Q| ≤ a * b`
    have hQ_le_ab : Q.length ≤ a * b := by
      let box := listProd ((List.range a).map (fun i => x0 + i)) ((List.range b).map (fun j => y0 + j))
      have hsub : ∀ q ∈ Q, q ∈ box := by
        intro q hq
        have hbox := hQ_box q hq
        rw [mem_listProd]
        exact ⟨List.mem_map.mpr ⟨q.1 - x0, List.mem_range.mpr (by omega), by omega⟩,
               List.mem_map.mpr ⟨q.2 - y0, List.mem_range.mpr (by omega), by omega⟩⟩
      have hle := nodup_length_le_of_subset hQ_nd hsub
      rw [listProd_length, List.length_map, List.length_map, List.length_range, List.length_range] at hle
      exact hle
    -- Bound 4: `|Q| ≤ a + dC D` and `|Q| ≤ b + dR D`
    have hQ_le_a_dc : Q.length ≤ a + dC D := by
      have hcol_sub := subset_repeats_le_deficit D.queens Q Prod.fst D.nodup hQ_nd hQ_sub
      have hcols_le_a : (dedup (Q.map Prod.fst)).length ≤ a := by
        let xs := (List.range a).map (fun i => x0 + i)
        have hsub : ∀ x ∈ dedup (Q.map Prod.fst), x ∈ xs := by
          intro x hx
          rw [mem_dedup, List.mem_map] at hx
          match hx with
          | ⟨q, hq, hqx⟩ =>
            have hbox := hQ_box q hq
            exact List.mem_map.mpr ⟨q.1 - x0, List.mem_range.mpr (by omega), by omega⟩
        have hle := nodup_length_le_of_subset (nodup_dedup _) hsub
        rw [List.length_map, List.length_range] at hle
        exact hle
      have hD_card := D.card
      unfold dC occCols
      omega
    have hQ_le_b_dr : Q.length ≤ b + dR D := by
      have hrow_sub := subset_repeats_le_deficit D.queens Q Prod.snd D.nodup hQ_nd hQ_sub
      have hrows_le_b : (dedup (Q.map Prod.snd)).length ≤ b := by
        let ys := (List.range b).map (fun j => y0 + j)
        have hsub : ∀ y ∈ dedup (Q.map Prod.snd), y ∈ ys := by
          intro y hy
          rw [mem_dedup, List.mem_map] at hy
          match hy with
          | ⟨q, hq, hqy⟩ =>
            have hbox := hQ_box q hq
            exact List.mem_map.mpr ⟨q.2 - y0, List.mem_range.mpr (by omega), by omega⟩
        have hle := nodup_length_le_of_subset (nodup_dedup _) hsub
        rw [List.length_map, List.length_range] at hle
        exact hle
      have hD_card := D.card
      unfold dR occRows
      omega
    -- Combine all bounds into `cornerCap`
    have hd_min_eq : min d (a + b - 1) = d := Nat.min_eq_left hd_le_ab
    have hQ_diag_bound : Q.length ≤ d + d * (min a b - 1) := by
      have hm_pos : 1 ≤ min a b := by omega
      have hmul : d + d * (min a b - 1) = d * min a b := by
        calc
          d + d * (min a b - 1) = d * 1 + d * (min a b - 1) := by rw [Nat.mul_one]
          _ = d * (1 + (min a b - 1)) := (Nat.mul_add d 1 (min a b - 1)).symm
          _ = d * min a b := by congr 1; omega
      omega
    have hzero_f : (a == 0 || b == 0 || d == 0) = false := by
      cases hc : (a == 0 || b == 0 || d == 0)
      · rfl
      · exact absurd hc hzero
    change Q.length ≤ cornerCap (dR D) (dC D) a b d repBudget
    unfold cornerCap
    rw [hzero_f]
    simp only [Bool.false_eq_true, ↓reduceIte, hd_min_eq]
    dsimp only [d, f] at hrep hd_le_Q hd_min_eq hQ_diag_bound ⊢
    omega

/-! ### Four corner regions and missing-diagonal waste bounds -/

def cornerBL {n k : Nat} {D : DomSet n k} (F : Frame D) : List Coord :=
  D.queens.filter (fun q => decide (q.1 < F.a ∧ q.2 < F.c))
def cornerTR {n k : Nat} {D : DomSet n k} (F : Frame D) : List Coord :=
  D.queens.filter (fun q => decide (F.b < q.1 ∧ F.d < q.2))
def cornerBR {n k : Nat} {D : DomSet n k} (F : Frame D) : List Coord :=
  D.queens.filter (fun q => decide (F.b < q.1 ∧ q.2 < F.c))
def cornerTL {n k : Nat} {D : DomSet n k} (F : Frame D) : List Coord :=
  D.queens.filter (fun q => decide (q.1 < F.a ∧ F.d < q.2))

/-- Exterior margin bound: `ml + mr + mb + mt ≤ k + |BL| + |TR| + |BR| + |TL|`. -/
theorem margins_le_k_plus_corners {n k : Nat} {D : DomSet n k} (F : Frame D) :
    F.ml + F.mr + F.mb + F.mt ≤
      k + (cornerBL F).length + (cornerTR F).length + (cornerBR F).length + (cornerTL F).length := by
  have hab := F.hab; have hbn := F.hbn; have hcd := F.hcd; have hdn := F.hdn
  let isExtCol : Coord → Bool := fun q => decide (q.1 < F.a ∨ F.b < q.1)
  let isExtRow : Coord → Bool := fun q => decide (q.2 < F.c ∨ F.d < q.2)
  let isCorner : Coord → Bool := fun q => isExtCol q && isExtRow q
  -- 1. Every exterior column (`< a` or `> b`) has a queen, so `ml + mr ≤ |{q ∈ D : isExtCol q}|`
  have hExtCol_ge : F.ml + F.mr ≤ (D.queens.filter isExtCol).length := by
    let extCols := List.range F.a ++ (List.range (n - 1 - F.b)).map (fun i => F.b + 1 + i)
    have hnd_ec : extCols.Nodup := by
      unfold extCols
      rw [List.nodup_append]
      refine ⟨List.nodup_range, nodup_map_of_inj List.nodup_range (fun _ _ _ _ h => by omega), ?_⟩
      intro x hx y hy heq
      subst heq
      rw [List.mem_range] at hx
      rw [List.mem_map] at hy
      match hy with | ⟨_, _, h2⟩ => omega
    have hsub : ∀ x ∈ extCols, x ∈ (D.queens.filter isExtCol).map Prod.fst := by
      intro x hx
      rw [List.mem_append] at hx
      have hocc : occCol D x := by
        cases hx with
        | inl h1 => exact F.occ_left x (List.mem_range.mp h1)
        | inr h2 =>
          rw [List.mem_map] at h2
          match h2 with
          | ⟨i, hi, heq⟩ =>
            rw [List.mem_range] at hi
            exact F.occ_right x (by omega) (by omega)
      match hocc with
      | ⟨q, hq, hqx⟩ =>
        refine List.mem_map.mpr ⟨q, ?_, hqx⟩
        simp only [List.mem_filter, isExtCol, decide_eq_true_eq]
        refine ⟨hq, ?_⟩
        cases hx with
        | inl h1 => left; rw [List.mem_range] at h1; omega
        | inr h2 => right; rw [List.mem_map] at h2; match h2 with | ⟨_, _, heq⟩ => omega
    have hle := nodup_length_le_of_subset hnd_ec hsub
    rw [List.length_map] at hle
    simp only [extCols, List.length_append, List.length_map, List.length_range] at hle
    unfold Frame.ml Frame.mr
    exact hle
  -- 2. Every exterior row (`< c` or `> d`) has a queen, so `mb + mt ≤ |{q ∈ D : isExtRow q}|`
  have hExtRow_ge : F.mb + F.mt ≤ (D.queens.filter isExtRow).length := by
    let extRows := List.range F.c ++ (List.range (n - 1 - F.d)).map (fun i => F.d + 1 + i)
    have hnd_er : extRows.Nodup := by
      unfold extRows
      rw [List.nodup_append]
      refine ⟨List.nodup_range, nodup_map_of_inj List.nodup_range (fun _ _ _ _ h => by omega), ?_⟩
      intro x hx y hy heq
      subst heq
      rw [List.mem_range] at hx
      rw [List.mem_map] at hy
      match hy with | ⟨_, _, h2⟩ => omega
    have hsub : ∀ y ∈ extRows, y ∈ (D.queens.filter isExtRow).map Prod.snd := by
      intro y hy
      rw [List.mem_append] at hy
      have hocc : occRow D y := by
        cases hy with
        | inl h1 => exact F.occ_bottom y (List.mem_range.mp h1)
        | inr h2 =>
          rw [List.mem_map] at h2
          match h2 with
          | ⟨i, hi, heq⟩ =>
            rw [List.mem_range] at hi
            exact F.occ_top y (by omega) (by omega)
      match hocc with
      | ⟨q, hq, hqy⟩ =>
        refine List.mem_map.mpr ⟨q, ?_, hqy⟩
        simp only [List.mem_filter, isExtRow, decide_eq_true_eq]
        refine ⟨hq, ?_⟩
        cases hy with
        | inl h1 => left; rw [List.mem_range] at h1; omega
        | inr h2 => right; rw [List.mem_map] at h2; match h2 with | ⟨_, _, heq⟩ => omega
    have hle := nodup_length_le_of_subset hnd_er hsub
    rw [List.length_map] at hle
    simp only [extRows, List.length_append, List.length_map, List.length_range] at hle
    unfold Frame.mb Frame.mt
    exact hle
  -- 3. Pointwise: `eC(q) + eR(q) ≤ 1 + isCorner(q)` summed over `D.queens`
  have hsum : (D.queens.filter isExtCol).length + (D.queens.filter isExtRow).length ≤
      k + (D.queens.filter isCorner).length := by
    have hsum' : (D.queens.filter isExtCol).length + (D.queens.filter isExtRow).length ≤
        D.queens.length + (D.queens.filter isCorner).length := by
      rw [← sumNat_map_indicator, ← sumNat_map_indicator, ← sumNat_map_indicator,
        ← Nat.mul_one D.queens.length, ← sumNat_map_const D.queens 1,
        ← sumNat_map_add, ← sumNat_map_add]
      apply sumNat_map_le
      intro q _
      cases hc : isExtCol q <;> cases hr : isExtRow q <;> simp [isCorner, hc, hr]
    have hcard := D.card
    omega
  -- 4. `D.queens.filter isCorner` is the disjoint union of `BL, TR, BR, TL`
  have hcor_eq : (D.queens.filter isCorner).length =
      (cornerBL F).length + (cornerTR F).length + (cornerBR F).length + (cornerTL F).length := by
    let U := cornerBL F ++ cornerTR F ++ cornerBR F ++ cornerTL F
    have hU_nd : U.Nodup := by
      have hnd1 := D.nodup.filter (fun q => decide (q.1 < F.a ∧ q.2 < F.c))
      have hnd2 := D.nodup.filter (fun q => decide (F.b < q.1 ∧ F.d < q.2))
      have hnd3 := D.nodup.filter (fun q => decide (F.b < q.1 ∧ q.2 < F.c))
      have hnd4 := D.nodup.filter (fun q => decide (q.1 < F.a ∧ F.d < q.2))
      unfold U cornerBL cornerTR cornerBR cornerTL
      rw [List.nodup_append, List.nodup_append, List.nodup_append]
      refine ⟨⟨⟨hnd1, hnd2, ?_⟩, hnd3, ?_⟩, hnd4, ?_⟩
      · intro x hx y hy heq; subst heq
        simp only [List.mem_filter, decide_eq_true_eq] at hx hy; omega
      · intro x hx y hy heq; subst heq
        simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hx hy
        cases hx with | inl h => omega | inr h => omega
      · intro x hx y hy heq; subst heq
        simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hx hy
        cases hx with
        | inl h => cases h with | inl h' => omega | inr h' => omega
        | inr h => omega
    have hlen : (D.queens.filter isCorner).length = U.length := by
      apply nodup_filter_length_eq (D.nodup.filter _) hU_nd
      intro q
      simp only [U, cornerBL, cornerTR, cornerBR, cornerTL, isCorner, isExtCol, isExtRow,
        List.mem_append, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨hq, hx, hy⟩
        cases hx with
        | inl hxa => cases hy with
          | inl hyc => exact Or.inl (Or.inl (Or.inl ⟨hq, hxa, hyc⟩))
          | inr hyd => exact Or.inr ⟨hq, hxa, hyd⟩
        | inr hxb => cases hy with
          | inl hyc => exact Or.inl (Or.inr ⟨hq, hxb, hyc⟩)
          | inr hyd => exact Or.inl (Or.inl (Or.inr ⟨hq, hxb, hyd⟩))
      · intro h
        cases h with
        | inl h1 => cases h1 with
          | inl h2 => cases h2 with
            | inl h3 => exact ⟨h3.1, Or.inl h3.2.1, Or.inl h3.2.2⟩
            | inr h3 => exact ⟨h3.1, Or.inr h3.2.1, Or.inr h3.2.2⟩
          | inr h2 => exact ⟨h2.1, Or.inr h2.2.1, Or.inl h2.2.2⟩
        | inr h1 => exact ⟨h1.1, Or.inl h1.2.1, Or.inr h1.2.2⟩
    rw [hlen]
    simp only [U, List.length_append]
  omega

/-- Distinct missing diagonals across the four corners (`S` for BL/TR, `T` for BR/TL). -/
def cornerMissingDiags {n k : Nat} {D : DomSet n k} (F : Frame D) : List DiagLine :=
  (dedup ((cornerBL F).map diagS)).map Sum.inr ++
  (dedup ((cornerTR F).map diagS)).map Sum.inr ++
  (dedup ((cornerBR F).map diagT)).map Sum.inl ++
  (dedup ((cornerTL F).map diagT)).map Sum.inl

/-- Every diagonal in `cornerMissingDiags F` is occupied, misses `frameBoundary F` completely,
    misses `vertSides F` and `horizSides F`, and is not a box diagonal; and the list is `Nodup`. -/
theorem cornerMissingDiags_props {n k : Nat} {D : DomSet n k} (F : Frame D) :
    (cornerMissingDiags F).Nodup ∧
    ∀ L ∈ cornerMissingDiags F,
      L ∈ occDiags D ∧
      isBoxDiag F L = false ∧
      ((frameBoundary F).filter (onDiagLine L)).length = 0 ∧
      ((vertSides F).filter (onDiagLine L)).length = 0 ∧
      ((horizSides F).filter (onDiagLine L)).length = 0 := by
  have hab := F.hab; have hcd := F.hcd
  -- Helper characterization of each component's range
  have hBL_lt : ∀ s ∈ dedup ((cornerBL F).map diagS), s < (F.a : Int) + (F.c : Int) := by
    intro s hs; rw [mem_dedup, List.mem_map] at hs
    match hs with
    | ⟨q, hq, hqs⟩ =>
      simp only [cornerBL, List.mem_filter, decide_eq_true_eq] at hq
      unfold diagS at hqs; omega
  have hTR_gt : ∀ s ∈ dedup ((cornerTR F).map diagS), (F.b : Int) + (F.d : Int) < s := by
    intro s hs; rw [mem_dedup, List.mem_map] at hs
    match hs with
    | ⟨q, hq, hqs⟩ =>
      simp only [cornerTR, List.mem_filter, decide_eq_true_eq] at hq
      unfold diagS at hqs; omega
  have hBR_lt : ∀ t ∈ dedup ((cornerBR F).map diagT), t < (F.c : Int) - (F.b : Int) := by
    intro t ht; rw [mem_dedup, List.mem_map] at ht
    match ht with
    | ⟨q, hq, hqt⟩ =>
      simp only [cornerBR, List.mem_filter, decide_eq_true_eq] at hq
      unfold diagT at hqt; omega
  have hTL_gt : ∀ t ∈ dedup ((cornerTL F).map diagT), (F.d : Int) - (F.a : Int) < t := by
    intro t ht; rw [mem_dedup, List.mem_map] at ht
    match ht with
    | ⟨q, hq, hqt⟩ =>
      simp only [cornerTL, List.mem_filter, decide_eq_true_eq] at hq
      unfold diagT at hqt; omega
  constructor
  · unfold cornerMissingDiags
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨nodup_map_of_inj (nodup_dedup _) (fun _ _ _ _ h => Sum.inr.inj h),
              nodup_map_of_inj (nodup_dedup _) (fun _ _ _ _ h => Sum.inr.inj h), ?_⟩,
            nodup_map_of_inj (nodup_dedup _) (fun _ _ _ _ h => Sum.inl.inj h), ?_⟩,
            nodup_map_of_inj (nodup_dedup _) (fun _ _ _ _ h => Sum.inl.inj h), ?_⟩
    · intro x hx y hy heq; subst heq
      rw [List.mem_map] at hx hy
      match hx, hy with
      | ⟨s₁, hs₁, h1⟩, ⟨s₂, hs₂, h2⟩ =>
        have : s₁ = s₂ := Sum.inr.inj (h1.trans h2.symm)
        have := hBL_lt s₁ hs₁; have := hTR_gt s₂ hs₂; omega
    · intro x hx y hy heq; subst heq
      rw [List.mem_append, List.mem_map, List.mem_map] at hx
      rw [List.mem_map] at hy
      match hy with
      | ⟨_, _, h2⟩ =>
        cases hx with
        | inl h =>
          match h with
          | ⟨_, _, h1⟩ => cases h1.trans h2.symm
        | inr h =>
          match h with
          | ⟨_, _, h1⟩ => cases h1.trans h2.symm
    · intro x hx y hy heq; subst heq
      rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map] at hx
      rw [List.mem_map] at hy
      match hy with
      | ⟨t₂, ht₂, h2⟩ =>
        cases hx with
        | inl h => cases h with
          | inl h' =>
            match h' with
            | ⟨_, _, h1⟩ => cases h1.trans h2.symm
          | inr h' =>
            match h' with
            | ⟨_, _, h1⟩ => cases h1.trans h2.symm
        | inr h =>
          match h with
          | ⟨t₁, ht₁, h1⟩ =>
            have : t₁ = t₂ := Sum.inl.inj (h1.trans h2.symm)
            have := hBR_lt t₁ ht₁; have := hTL_gt t₂ ht₂; omega
  · intro L hL
    -- Every square on boundary / vertSides / horizSides lies in `[a, b] × [c, d]`,
    -- so `a + c ≤ diagS p ≤ b + d` and `c - b ≤ diagT p ≤ d - a`.
    have hbd_in : ∀ p ∈ frameBoundary F, F.a ≤ p.1 ∧ p.1 ≤ F.b ∧ F.c ≤ p.2 ∧ p.2 ≤ F.d := by
      intro p hp; rw [mem_frameBoundary] at hp; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
    have hv_in : ∀ p ∈ vertSides F, F.a ≤ p.1 ∧ p.1 ≤ F.b ∧ F.c ≤ p.2 ∧ p.2 ≤ F.d := by
      intro p hp; rw [mem_vertSides] at hp
      exact ⟨by cases hp.1 with | inl h => omega | inr h => omega,
             by cases hp.1 with | inl h => omega | inr h => omega, hp.2.1, hp.2.2⟩
    have hh_in : ∀ p ∈ horizSides F, F.a ≤ p.1 ∧ p.1 ≤ F.b ∧ F.c ≤ p.2 ∧ p.2 ≤ F.d := by
      intro p hp; rw [mem_horizSides] at hp
      exact ⟨hp.1, hp.2.1,
             by cases hp.2.2 with | inl h => omega | inr h => omega,
             by cases hp.2.2 with | inl h => omega | inr h => omega⟩
    have hmiss_S : ∀ s, (s < (F.a : Int) + (F.c : Int) ∨ (F.b : Int) + (F.d : Int) < s) →
        isBoxDiag F (.inr s) = false ∧
        ((frameBoundary F).filter (onDiagLine (.inr s))).length = 0 ∧
        ((vertSides F).filter (onDiagLine (.inr s))).length = 0 ∧
        ((horizSides F).filter (onDiagLine (.inr s))).length = 0 := by
      intro s hrange
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold isBoxDiag
        have hne : s ≠ (F.a : Int) + (F.d : Int) := by omega
        simp [hne]
      · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp; simp only [onDiagLine_inr, diagS]
        have := hbd_in p hp; omega
      · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp; simp only [onDiagLine_inr, diagS]
        have := hv_in p hp; omega
      · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp; simp only [onDiagLine_inr, diagS]
        have := hh_in p hp; omega
    have hmiss_T : ∀ t, (t < (F.c : Int) - (F.b : Int) ∨ (F.d : Int) - (F.a : Int) < t) →
        isBoxDiag F (.inl t) = false ∧
        ((frameBoundary F).filter (onDiagLine (.inl t))).length = 0 ∧
        ((vertSides F).filter (onDiagLine (.inl t))).length = 0 ∧
        ((horizSides F).filter (onDiagLine (.inl t))).length = 0 := by
      intro t hrange
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold isBoxDiag
        have hne : t ≠ (F.c : Int) - (F.a : Int) := by omega
        simp [hne]
      · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp; simp only [onDiagLine_inl, diagT]
        have := hbd_in p hp; omega
      · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp; simp only [onDiagLine_inl, diagT]
        have := hv_in p hp; omega
      · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro p hp; simp only [onDiagLine_inl, diagT]
        have := hh_in p hp; omega
    unfold cornerMissingDiags at hL
    simp only [List.mem_append, List.mem_map] at hL
    cases hL with
    | inl h1 => cases h1 with
      | inl h2 => cases h2 with
        | inl hBL =>
          match hBL with
          | ⟨s, hs, heq⟩ =>
            subst heq
            have hocc : Sum.inr s ∈ occDiags D := by
              rw [mem_dedup, List.mem_map] at hs
              match hs with
              | ⟨q, hq, hqs⟩ =>
                simp only [cornerBL, List.mem_filter] at hq
                unfold occDiags; rw [List.mem_append]; right
                exact List.mem_map.mpr ⟨s, (mem_occSs D s).mpr ⟨q, hq.1, hqs⟩, rfl⟩
            exact ⟨hocc, hmiss_S s (Or.inl (hBL_lt s hs))⟩
        | inr hTR =>
          match hTR with
          | ⟨s, hs, heq⟩ =>
            subst heq
            have hocc : Sum.inr s ∈ occDiags D := by
              rw [mem_dedup, List.mem_map] at hs
              match hs with
              | ⟨q, hq, hqs⟩ =>
                simp only [cornerTR, List.mem_filter] at hq
                unfold occDiags; rw [List.mem_append]; right
                exact List.mem_map.mpr ⟨s, (mem_occSs D s).mpr ⟨q, hq.1, hqs⟩, rfl⟩
            exact ⟨hocc, hmiss_S s (Or.inr (hTR_gt s hs))⟩
      | inr hBR =>
        match hBR with
        | ⟨t, ht, heq⟩ =>
          subst heq
          have hocc : Sum.inl t ∈ occDiags D := by
            rw [mem_dedup, List.mem_map] at ht
            match ht with
            | ⟨q, hq, hqt⟩ =>
              simp only [cornerBR, List.mem_filter] at hq
              unfold occDiags; rw [List.mem_append]; left
              exact List.mem_map.mpr ⟨t, (mem_occTs D t).mpr ⟨q, hq.1, hqt⟩, rfl⟩
          exact ⟨hocc, hmiss_T t (Or.inl (hBR_lt t ht))⟩
    | inr hTL =>
      match hTL with
      | ⟨t, ht, heq⟩ =>
        subst heq
        have hocc : Sum.inl t ∈ occDiags D := by
          rw [mem_dedup, List.mem_map] at ht
          match ht with
          | ⟨q, hq, hqt⟩ =>
            simp only [cornerTL, List.mem_filter] at hq
            unfold occDiags; rw [List.mem_append]; left
            exact List.mem_map.mpr ⟨t, (mem_occTs D t).mpr ⟨q, hq.1, hqt⟩, rfl⟩
        exact ⟨hocc, hmiss_T t (Or.inr (hTL_gt t ht))⟩

/-- Each missing diagonal contributes `2` to `WF_total`, `1` to `WV_total`, and `1` to `WH_total`. -/
theorem missing_diags_le_wastes {n k : Nat} {D : DomSet n k} (F : Frame D) :
    2 * (cornerMissingDiags F).length ≤ WF_total F ∧
    (cornerMissingDiags F).length ≤ WV_total F ∧
    (cornerMissingDiags F).length ≤ WH_total F := by
  have ⟨hM_nd, hM_prop⟩ := cornerMissingDiags_props F
  let M := cornerMissingDiags F
  -- Generic helper: for any colour `p` and any `S` & `cap`, if every `L ∈ M_p` has
  -- `hits(L, S) = 0` and `c ≤ cap L`, then `c * |M_p| ≤ diagWasteOn D S p cap`.
  have hcol_bound : ∀ (p c : Nat) (S : List Coord) (cap : DiagLine → Nat),
      (∀ L ∈ M, L ∈ occDiags D ∧ (S.filter (onDiagLine L)).length = 0 ∧ c ≤ cap L) →
      c * (M.filter (fun L => decide (diagLineColor L = p))).length ≤ diagWasteOn D S p cap := by
    intro p c S cap hcond
    let Ls := occDiagsColor D p
    let Mp := M.filter (fun L => decide (diagLineColor L = p))
    have hsub : ∀ L ∈ Mp, L ∈ Ls.filter (fun L => decide (L ∈ M)) := by
      intro L hL
      simp only [Mp, Ls, occDiagsColor, List.mem_filter, decide_eq_true_eq] at hL ⊢
      exact ⟨⟨(hcond L hL.1).1, hL.2⟩, hL.1⟩
    have hle_len : Mp.length ≤ (Ls.filter (fun L => decide (L ∈ M))).length :=
      nodup_length_le_of_subset (hM_nd.filter _) hsub
    have hsum_le :
        c * (Ls.filter (fun L => decide (L ∈ M))).length ≤
          sumNat (Ls.map (fun L => cap L - (S.filter (onDiagLine L)).length)) := by
      have hpart := sumNat_map_filter_add Ls (fun L => decide (L ∈ M))
        (fun L => cap L - (S.filter (onDiagLine L)).length)
      have h1 : c * (Ls.filter (fun L => decide (L ∈ M))).length ≤
          sumNat ((Ls.filter (fun L => decide (L ∈ M))).map
            (fun L => cap L - (S.filter (onDiagLine L)).length)) := by
        rw [Nat.mul_comm, ← sumNat_map_const (Ls.filter (fun L => decide (L ∈ M))) c]
        apply sumNat_map_le
        intro L hL
        rw [List.mem_filter, decide_eq_true_eq] at hL
        have ⟨_, hzero, hge⟩ := hcond L hL.2
        omega
      omega
    have hmul_le : c * Mp.length ≤ c * (Ls.filter (fun L => decide (L ∈ M))).length :=
      Nat.mul_le_mul_left c hle_len
    dsimp only [Mp, Ls] at hmul_le hsum_le
    unfold diagWasteOn
    omega
  have hM_split :
      (M.filter (fun L => decide (diagLineColor L = 0))).length +
      (M.filter (fun L => decide (diagLineColor L = 1))).length = M.length := by
    have h1 : M.filter (fun L => decide (diagLineColor L = 1)) =
        M.filter (fun L => !(decide (diagLineColor L = 0))) :=
      List.filter_congr (fun L _ => decide_diagLineColor_eq_one L)
    rw [h1]
    exact length_filter_add_not M (fun L => decide (diagLineColor L = 0))
  -- Filter-preserves-zero helper
  have hzero_filter : ∀ (S : List Coord) (qpred : Coord → Bool) (L : DiagLine),
      (S.filter (onDiagLine L)).length = 0 →
      ((S.filter qpred).filter (onDiagLine L)).length = 0 := by
    intro S qpred L h0
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0 ⊢
    intro x hx
    rw [List.mem_filter] at hx
    exact h0 x hx.1
  have hF0 := hcol_bound 0 2 ((frameBoundary F).filter (fun q => decide (sqColor q = 0))) (fun _ => 2)
    (fun L hL => by
      have ⟨hocc, _, hbd, _, _⟩ := hM_prop L hL
      exact ⟨hocc, hzero_filter _ _ L hbd, Nat.le_refl 2⟩)
  have hF1 := hcol_bound 1 2 ((frameBoundary F).filter (fun q => decide (sqColor q = 1))) (fun _ => 2)
    (fun L hL => by
      have ⟨hocc, _, hbd, _, _⟩ := hM_prop L hL
      exact ⟨hocc, hzero_filter _ _ L hbd, Nat.le_refl 2⟩)
  have hV0 := hcol_bound 0 1 ((vertSides F).filter (fun q => decide (sqColor q = 0)))
    (fun L => 1 + if isBoxDiag F L then 1 else 0)
    (fun L hL => by
      have ⟨hocc, _, _, hv, _⟩ := hM_prop L hL
      exact ⟨hocc, hzero_filter _ _ L hv, by omega⟩)
  have hV1 := hcol_bound 1 1 ((vertSides F).filter (fun q => decide (sqColor q = 1)))
    (fun L => 1 + if isBoxDiag F L then 1 else 0)
    (fun L hL => by
      have ⟨hocc, _, _, hv, _⟩ := hM_prop L hL
      exact ⟨hocc, hzero_filter _ _ L hv, by omega⟩)
  have hH0 := hcol_bound 0 1 ((horizSides F).filter (fun q => decide (sqColor q = 0)))
    (fun L => 1 + if isBoxDiag F L then 1 else 0)
    (fun L hL => by
      have ⟨hocc, _, _, _, hh⟩ := hM_prop L hL
      exact ⟨hocc, hzero_filter _ _ L hh, by omega⟩)
  have hH1 := hcol_bound 1 1 ((horizSides F).filter (fun q => decide (sqColor q = 1)))
    (fun L => 1 + if isBoxDiag F L then 1 else 0)
    (fun L hL => by
      have ⟨hocc, _, _, _, hh⟩ := hM_prop L hL
      exact ⟨hocc, hzero_filter _ _ L hh, by omega⟩)
  unfold WF_total WF_color WV_total WV_color WH_total WH_color
  dsimp only [M] at hF0 hF1 hV0 hV1 hH0 hH1 hM_split
  omega

/-- Master corner-distribution bound: given any `dmissMax` with `(cornerMissingDiags F).length ≤ dmissMax`,
    `|BL| + |TR| + |BR| + |TL| ≤ bestCornerQueens ml mr mb mt dr dc dt ds dmissMax`. -/
theorem corners_le_bestCornerQueens {n k : Nat} {D : DomSet n k} (F : Frame D)
    (dmissMax : Nat) (hdmiss : (cornerMissingDiags F).length ≤ dmissMax) :
    (cornerBL F).length + (cornerTR F).length + (cornerBR F).length + (cornerTL F).length ≤
      bestCornerQueens F.ml F.mr F.mb F.mt (dR D) (dC D) (dT D) (dS D) dmissMax := by
  have hab := F.hab; have hbn := F.hbn; have hcd := F.hcd; have hdn := F.hdn
  let d_bl := (dedup ((cornerBL F).map diagS)).length
  let d_tr := (dedup ((cornerTR F).map diagS)).length
  let d_br := (dedup ((cornerBR F).map diagT)).length
  let d_tl := (dedup ((cornerTL F).map diagT)).length
  have hsum_d : d_bl + d_tr + d_br + d_tl = (cornerMissingDiags F).length := by
    unfold cornerMissingDiags
    simp only [List.length_append, List.length_map]
    rfl
  -- Each `d_*` is at most `a + b` (in fact `≤ a + b - 1` when nonempty, `0` when empty)
  have hd_bl_le : d_bl ≤ F.ml + F.mb := by
    have hml : F.ml = F.a := rfl
    have hmb : F.mb = F.c := rfl
    if h0 : F.ml = 0 ∨ F.mb = 0 then
      have hnil : cornerBL F = [] := by
        unfold cornerBL
        rw [List.filter_eq_nil_iff]; intro q _; simp only [decide_eq_true_eq]; omega
      simp [d_bl, hnil, dedup]
    else
      let vals := (List.range (F.ml + F.mb)).map (fun i : Nat => (i : Int))
      have hsub : ∀ v ∈ dedup ((cornerBL F).map diagS), v ∈ vals := by
        intro v hv; rw [mem_dedup, List.mem_map] at hv
        match hv with
        | ⟨q, hq, hqs⟩ =>
          simp only [cornerBL, List.mem_filter, decide_eq_true_eq] at hq
          unfold diagS at hqs
          exact List.mem_map.mpr ⟨q.1 + q.2, List.mem_range.mpr (by omega), by omega⟩
      have hle := nodup_length_le_of_subset (nodup_dedup _) hsub
      rw [List.length_map, List.length_range] at hle; exact hle
  have hd_tr_le : d_tr ≤ F.mr + F.mt := by
    have hmr : F.mr = n - 1 - F.b := rfl
    have hmt : F.mt = n - 1 - F.d := rfl
    if h0 : F.mr = 0 ∨ F.mt = 0 then
      have hnil : cornerTR F = [] := by
        unfold cornerTR
        rw [List.filter_eq_nil_iff]; intro q hq; simp only [decide_eq_true_eq]
        have hb := D.inBounds q hq
        unfold onBoard at hb; omega
      simp [d_tr, hnil, dedup]
    else
      let vals := (List.range (F.mr + F.mt)).map (fun i : Nat => ((F.b + 1 + F.d + 1 + i : Nat) : Int))
      have hsub : ∀ v ∈ dedup ((cornerTR F).map diagS), v ∈ vals := by
        intro v hv; rw [mem_dedup, List.mem_map] at hv
        match hv with
        | ⟨q, hq, hqs⟩ =>
          simp only [cornerTR, List.mem_filter, decide_eq_true_eq] at hq
          have hb := D.inBounds q hq.1
          unfold onBoard at hb; unfold diagS at hqs
          exact List.mem_map.mpr ⟨(q.1 - (F.b + 1)) + (q.2 - (F.d + 1)), List.mem_range.mpr (by omega), by omega⟩
      have hle := nodup_length_le_of_subset (nodup_dedup _) hsub
      rw [List.length_map, List.length_range] at hle; exact hle
  have hd_br_le : d_br ≤ F.mr + F.mb := by
    have hmr : F.mr = n - 1 - F.b := rfl
    have hmb : F.mb = F.c := rfl
    if h0 : F.mr = 0 ∨ F.mb = 0 then
      have hnil : cornerBR F = [] := by
        unfold cornerBR
        rw [List.filter_eq_nil_iff]; intro q hq; simp only [decide_eq_true_eq]
        have hb := D.inBounds q hq
        unfold onBoard at hb; omega
      simp [d_br, hnil, dedup]
    else
      let vals := (List.range (F.mr + F.mb)).map (fun i : Nat => (i : Int) - ((n - 1 : Nat) : Int))
      have hsub : ∀ v ∈ dedup ((cornerBR F).map diagT), v ∈ vals := by
        intro v hv; rw [mem_dedup, List.mem_map] at hv
        match hv with
        | ⟨q, hq, hqt⟩ =>
          simp only [cornerBR, List.mem_filter, decide_eq_true_eq] at hq
          have hb := D.inBounds q hq.1
          unfold onBoard at hb; unfold diagT at hqt
          exact List.mem_map.mpr ⟨q.2 + (n - 1 - q.1), List.mem_range.mpr (by omega), by omega⟩
      have hle := nodup_length_le_of_subset (nodup_dedup _) hsub
      rw [List.length_map, List.length_range] at hle; exact hle
  have hd_tl_le : d_tl ≤ F.ml + F.mt := by
    have hml : F.ml = F.a := rfl
    have hmt : F.mt = n - 1 - F.d := rfl
    if h0 : F.ml = 0 ∨ F.mt = 0 then
      have hnil : cornerTL F = [] := by
        unfold cornerTL
        rw [List.filter_eq_nil_iff]; intro q hq; simp only [decide_eq_true_eq]
        have hb := D.inBounds q hq
        unfold onBoard at hb; omega
      simp [d_tl, hnil, dedup]
    else
      let vals := (List.range (F.ml + F.mt)).map (fun i : Nat => ((F.d + 1 : Int) - ((F.a - 1 : Nat) : Int) + (i : Int)))
      have hsub : ∀ v ∈ dedup ((cornerTL F).map diagT), v ∈ vals := by
        intro v hv; rw [mem_dedup, List.mem_map] at hv
        match hv with
        | ⟨q, hq, hqt⟩ =>
          simp only [cornerTL, List.mem_filter, decide_eq_true_eq] at hq
          have hb := D.inBounds q hq.1
          unfold onBoard at hb; unfold diagT at hqt
          exact List.mem_map.mpr ⟨(q.2 - (F.d + 1)) + (F.a - 1 - q.1), List.mem_range.mpr (by omega), by omega⟩
      have hle := nodup_length_le_of_subset (nodup_dedup _) hsub
      rw [List.length_map, List.length_range] at hle; exact hle
  -- Disjoint S-repeats for BL & TR, disjoint T-repeats for BR & TL
  let r_bl := (cornerBL F).length - d_bl
  let r_tr := (cornerTR F).length - d_tr
  let r_br := (cornerBR F).length - d_br
  let r_tl := (cornerTL F).length - d_tl
  have hS_reps : r_bl + r_tr ≤ dS D := by
    have hdisj : ∀ x ∈ cornerBL F, ∀ y ∈ cornerTR F, diagS x ≠ diagS y := by
      intro x hx y hy
      simp only [cornerBL, cornerTR, List.mem_filter, decide_eq_true_eq] at hx hy
      unfold diagS; omega
    have h := disjoint_image_repeats_le_deficit D.queens (cornerBL F) (cornerTR F) diagS
      D.nodup (D.nodup.filter _) (D.nodup.filter _)
      (fun x hx => (List.mem_filter.mp hx).1) (fun x hx => (List.mem_filter.mp hx).1) hdisj
    rw [D.card] at h
    exact h
  have hT_reps : r_br + r_tl ≤ dT D := by
    have hdisj : ∀ x ∈ cornerBR F, ∀ y ∈ cornerTL F, diagT x ≠ diagT y := by
      intro x hx y hy
      simp only [cornerBR, cornerTL, List.mem_filter, decide_eq_true_eq] at hx hy
      unfold diagT; omega
    have h := disjoint_image_repeats_le_deficit D.queens (cornerBR F) (cornerTL F) diagT
      D.nodup (D.nodup.filter _) (D.nodup.filter _)
      (fun x hx => (List.mem_filter.mp hx).1) (fun x hx => (List.mem_filter.mp hx).1) hdisj
    rw [D.card] at h
    exact h
  -- Apply `corner_card_le_cornerCap` to each of the 4 corners
  have hBL_cap : (cornerBL F).length ≤ cornerCap (dR D) (dC D) F.ml F.mb d_bl r_bl :=
    corner_card_le_cornerCap D (cornerBL F) 0 0 F.ml F.mb true r_bl
      (D.nodup.filter _) (fun q hq => (List.mem_filter.mp hq).1)
      (fun q hq => by
        simp only [cornerBL, List.mem_filter, decide_eq_true_eq] at hq
        unfold Frame.ml Frame.mb; omega)
      (Nat.le_refl _)
  have hTR_cap : (cornerTR F).length ≤ cornerCap (dR D) (dC D) F.mr F.mt d_tr (dS D - r_bl) :=
    corner_card_le_cornerCap D (cornerTR F) (F.b + 1) (F.d + 1) F.mr F.mt true (dS D - r_bl)
      (D.nodup.filter _) (fun q hq => (List.mem_filter.mp hq).1)
      (fun q hq => by
        simp only [cornerTR, List.mem_filter, decide_eq_true_eq] at hq
        have hb := D.inBounds q hq.1
        unfold Frame.mr Frame.mt onBoard at *; omega)
      (by simp only [↓reduceIte]; change r_tr ≤ dS D - r_bl; omega)
  have hBR_cap : (cornerBR F).length ≤ cornerCap (dR D) (dC D) F.mr F.mb d_br r_br :=
    corner_card_le_cornerCap D (cornerBR F) (F.b + 1) 0 F.mr F.mb false r_br
      (D.nodup.filter _) (fun q hq => (List.mem_filter.mp hq).1)
      (fun q hq => by
        simp only [cornerBR, List.mem_filter, decide_eq_true_eq] at hq
        have hb := D.inBounds q hq.1
        unfold Frame.mr Frame.mb onBoard at *; omega)
      (Nat.le_refl _)
  have hTL_cap : (cornerTL F).length ≤ cornerCap (dR D) (dC D) F.ml F.mt d_tl (dT D - r_br) :=
    corner_card_le_cornerCap D (cornerTL F) 0 (F.d + 1) F.ml F.mt false (dT D - r_br)
      (D.nodup.filter _) (fun q hq => (List.mem_filter.mp hq).1)
      (fun q hq => by
        simp only [cornerTL, List.mem_filter, decide_eq_true_eq] at hq
        have hb := D.inBounds q hq.1
        unfold Frame.ml Frame.mt onBoard at *; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; change r_tl ≤ dT D - r_br; omega)
  -- Compare with `bestCornerQueens` via `le_maxRange`
  have hS_max :
      cornerCap (dR D) (dC D) F.ml F.mb d_bl r_bl +
      cornerCap (dR D) (dC D) F.mr F.mt d_tr (dS D - r_bl) ≤
        maxRange (dS D) (fun r =>
          cornerCap (dR D) (dC D) F.ml F.mb d_bl r +
          cornerCap (dR D) (dC D) F.mr F.mt d_tr (dS D - r)) :=
    le_maxRange (fun r => cornerCap (dR D) (dC D) F.ml F.mb d_bl r +
      cornerCap (dR D) (dC D) F.mr F.mt d_tr (dS D - r)) (by omega)
  have hT_max :
      cornerCap (dR D) (dC D) F.mr F.mb d_br r_br +
      cornerCap (dR D) (dC D) F.ml F.mt d_tl (dT D - r_br) ≤
        maxRange (dT D) (fun r =>
          cornerCap (dR D) (dC D) F.mr F.mb d_br r +
          cornerCap (dR D) (dC D) F.ml F.mt d_tl (dT D - r)) :=
    le_maxRange (fun r => cornerCap (dR D) (dC D) F.mr F.mb d_br r +
      cornerCap (dR D) (dC D) F.ml F.mt d_tl (dT D - r)) (by omega)
  have h4 := le_maxRange (fun x =>
      (maxRange (dS D) fun r => cornerCap (dR D) (dC D) F.ml F.mb d_bl r + cornerCap (dR D) (dC D) F.mr F.mt d_tr (dS D - r)) +
      (maxRange (dT D) fun r => cornerCap (dR D) (dC D) F.mr F.mb d_br r + cornerCap (dR D) (dC D) F.ml F.mt x (dT D - r)))
    (x := d_tl) (hi := min (dmissMax - d_bl - d_tr - d_br) (F.ml + F.mt)) (by omega)
  have h3 := le_maxRange (fun x =>
      maxRange (min (dmissMax - d_bl - d_tr - x) (F.ml + F.mt)) fun d_tl' =>
        (maxRange (dS D) fun r => cornerCap (dR D) (dC D) F.ml F.mb d_bl r + cornerCap (dR D) (dC D) F.mr F.mt d_tr (dS D - r)) +
        (maxRange (dT D) fun r => cornerCap (dR D) (dC D) F.mr F.mb x r + cornerCap (dR D) (dC D) F.ml F.mt d_tl' (dT D - r)))
    (x := d_br) (hi := min (dmissMax - d_bl - d_tr) (F.mr + F.mb)) (by omega)
  have h2 := le_maxRange (fun x =>
      maxRange (min (dmissMax - d_bl - x) (F.mr + F.mb)) fun d_br' =>
        maxRange (min (dmissMax - d_bl - x - d_br') (F.ml + F.mt)) fun d_tl' =>
          (maxRange (dS D) fun r => cornerCap (dR D) (dC D) F.ml F.mb d_bl r + cornerCap (dR D) (dC D) F.mr F.mt x (dS D - r)) +
          (maxRange (dT D) fun r => cornerCap (dR D) (dC D) F.mr F.mb d_br' r + cornerCap (dR D) (dC D) F.ml F.mt d_tl' (dT D - r)))
    (x := d_tr) (hi := min (dmissMax - d_bl) (F.mr + F.mt)) (by omega)
  have h1 := le_maxRange (fun x =>
      maxRange (min (dmissMax - x) (F.mr + F.mt)) fun d_tr' =>
        maxRange (min (dmissMax - x - d_tr') (F.mr + F.mb)) fun d_br' =>
          maxRange (min (dmissMax - x - d_tr' - d_br') (F.ml + F.mt)) fun d_tl' =>
            (maxRange (dS D) fun r => cornerCap (dR D) (dC D) F.ml F.mb x r + cornerCap (dR D) (dC D) F.mr F.mt d_tr' (dS D - r)) +
            (maxRange (dT D) fun r => cornerCap (dR D) (dC D) F.mr F.mb d_br' r + cornerCap (dR D) (dC D) F.ml F.mt d_tl' (dT D - r)))
    (x := d_bl) (hi := min dmissMax (F.ml + F.mb)) (by omega)
  unfold bestCornerQueens
  omega

/-! ### Main soundness theorems for `odd_census.py` and `even_census.py` -/

/-- **Theorem (Priority 1 — Odd Census Soundness):**
    For every odd board `Q_(2k-1)` (`k ≥ 1`), every `k`-queen dominating set `D` with frame `F`
    survives `excludedTightOdd` (matching `code/frame/odd_census.py:excluded_tight`). -/
theorem excludedTightOdd_sound {k : Nat} (hk : 1 ≤ k)
    (D : DomSet (2 * k - 1) k) (F : Frame D) :
    excludedTightOdd (2 * k - 1) F.ml F.mr F.mb F.mt (dR D) (dC D) (dT D) (dS D) = false := by
  have hab := F.hab; have hbn := F.hbn; have hcd := F.hcd; have hdn := F.hdn
  have hWF := WF_total_odd F hk
  have ⟨hMF, hMV, hMH⟩ := missing_diags_le_wastes F
  let dm := (cornerMissingDiags F).length
  have hw_eq : ((2 * k - 1 : Nat) : Int) - 1 - F.ml - F.mr = (F.w : Int) := by
    unfold Frame.ml Frame.mr Frame.w; omega
  have hh_eq : ((2 * k - 1 : Nat) : Int) - 1 - F.mb - F.mt = (F.h : Int) := by
    unfold Frame.mb Frame.mt Frame.h; omega
  have hk_eq : (2 * k - 1 + 1) / 2 = k := by omega
  have hdm_d0 : (dm : Int) ≤ 4 - (dR D : Int) - (dC D : Int) - (dT D : Int) - (dS D : Int) := by
    omega
  have hdm_V : F.h ≤ F.w →
      (dm : Int) ≤ 2 - (dT D : Int) - (dS D : Int) - 2 * (dR D : Int) +
        if (F.w : Int) == (F.h : Int) then 2 else 0 := by
    intro hwh
    have hWV := WV_total_odd_le F hk hwh
    by_cases heq : F.w = F.h <;> simp [heq] at hWV ⊢ <;> omega
  have hdm_H : F.w ≤ F.h →
      (dm : Int) ≤ 2 - (dT D : Int) - (dS D : Int) - 2 * (dC D : Int) +
        if (F.w : Int) == (F.h : Int) then 2 else 0 := by
    intro hhw
    have hWH := WH_total_odd_le F hk hhw
    by_cases heq : F.w = F.h <;> simp [heq] at hWH ⊢ <;> omega
  unfold excludedTightOdd
  dsimp only
  rw [hk_eq, hw_eq, hh_eq]
  let d0 : Int := 4 - ↑(dR D) - ↑(dC D) - ↑(dT D) - ↑(dS D)
  let d1 : Int := if (F.w : Int) ≥ (F.h : Int)
    then min d0 (2 - ↑(dT D) - ↑(dS D) - 2 * ↑(dR D) + if (F.w : Int) == (F.h : Int) then 2 else 0)
    else d0
  let d2 : Int := if (F.h : Int) ≥ (F.w : Int)
    then min d1 (2 - ↑(dT D) - ↑(dS D) - 2 * ↑(dC D) + if (F.w : Int) == (F.h : Int) then 2 else 0)
    else d1
  change (if d2 < 0 then true
          else if F.ml + F.mr + F.mb + F.mt ≤ k then false
          else decide (F.ml + F.mr + F.mb + F.mt >
            k + bestCornerQueens F.ml F.mr F.mb F.mt (dR D) (dC D) (dT D) (dS D) d2.toNat)) = false
  have hdm_le_d1 : (dm : Int) ≤ d1 := by
    dsimp only [d1]
    split
    · rename_i hge
      exact Int.le_min.mpr ⟨hdm_d0, hdm_V (by omega)⟩
    · exact hdm_d0
  have hdm_le_d2 : (dm : Int) ≤ d2 := by
    dsimp only [d2]
    split
    · rename_i hge
      exact Int.le_min.mpr ⟨hdm_le_d1, hdm_H (by omega)⟩
    · exact hdm_le_d1
  have hd2_nonneg : ¬ (d2 < 0) := by omega
  simp only [hd2_nonneg, ↓reduceIte]
  if hMk : F.ml + F.mr + F.mb + F.mt ≤ k then
    simp [hMk]
  else
    simp only [hMk, ↓reduceIte, decide_eq_false_iff_not]
    have hM := margins_le_k_plus_corners F
    have hC := corners_le_bestCornerQueens F d2.toNat (by omega)
    omega

/-- **Theorem (Priority 1 — Even Census Soundness):**
    For every even board `Q_(2k)`, every `k`-queen dominating set `D` with frame `F`
    survives `excludedTightEven` (matching `code/frame/even_census.py:excluded_even`). -/
theorem excludedTightEven_sound {k : Nat}
    (D : DomSet (2 * k) k) (F : Frame D) :
    excludedTightEven (2 * k) F.ml F.mr F.mb F.mt (dR D) (dC D) (dT D) (dS D) = false := by
  have hab := F.hab; have hbn := F.hbn; have hcd := F.hcd; have hdn := F.hdn
  have hWF := WF_total_even F
  have ⟨hMF, hMV, hMH⟩ := missing_diags_le_wastes F
  let dm := (cornerMissingDiags F).length
  have hw_eq : ((2 * k : Nat) : Int) - 1 - F.ml - F.mr = (F.w : Int) := by
    unfold Frame.ml Frame.mr Frame.w; omega
  have hh_eq : ((2 * k : Nat) : Int) - 1 - F.mb - F.mt = (F.h : Int) := by
    unfold Frame.mb Frame.mt Frame.h; omega
  have hk_eq : (2 * k) / 2 = k := by omega
  have hdm_d0 : (dm : Int) ≤ 2 - (dR D : Int) - (dC D : Int) - (dT D : Int) - (dS D : Int) := by
    omega
  have hdm_V : F.h ≤ F.w →
      (dm : Int) ≤ -(dT D : Int) - (dS D : Int) - 2 * (dR D : Int) +
        if (F.w : Int) == (F.h : Int) then 2 else 0 := by
    intro hwh
    have hWV := WV_total_even_le F hwh
    by_cases heq : F.w = F.h <;> simp [heq] at hWV ⊢ <;> omega
  have hdm_H : F.w ≤ F.h →
      (dm : Int) ≤ -(dT D : Int) - (dS D : Int) - 2 * (dC D : Int) +
        if (F.w : Int) == (F.h : Int) then 2 else 0 := by
    intro hhw
    have hWH := WH_total_even_le F hhw
    by_cases heq : F.w = F.h <;> simp [heq] at hWH ⊢ <;> omega
  unfold excludedTightEven
  dsimp only
  rw [hk_eq, hw_eq, hh_eq]
  let d0 : Int := 2 - ↑(dR D) - ↑(dC D) - ↑(dT D) - ↑(dS D)
  let d1 : Int := if (F.w : Int) ≥ (F.h : Int)
    then min d0 (-↑(dT D) - ↑(dS D) - 2 * ↑(dR D) + if (F.w : Int) == (F.h : Int) then 2 else 0)
    else d0
  let d2 : Int := if (F.h : Int) ≥ (F.w : Int)
    then min d1 (-↑(dT D) - ↑(dS D) - 2 * ↑(dC D) + if (F.w : Int) == (F.h : Int) then 2 else 0)
    else d1
  change (if d2 < 0 then true
          else if F.ml + F.mr + F.mb + F.mt ≤ k then false
          else decide (F.ml + F.mr + F.mb + F.mt >
            k + bestCornerQueens F.ml F.mr F.mb F.mt (dR D) (dC D) (dT D) (dS D) d2.toNat)) = false
  have hdm_le_d1 : (dm : Int) ≤ d1 := by
    dsimp only [d1]
    split
    · rename_i hge
      exact Int.le_min.mpr ⟨hdm_d0, hdm_V (by omega)⟩
    · exact hdm_d0
  have hdm_le_d2 : (dm : Int) ≤ d2 := by
    dsimp only [d2]
    split
    · rename_i hge
      exact Int.le_min.mpr ⟨hdm_le_d1, hdm_H (by omega)⟩
    · exact hdm_le_d1
  have hd2_nonneg : ¬ (d2 < 0) := by omega
  simp only [hd2_nonneg, ↓reduceIte]
  if hMk : F.ml + F.mr + F.mb + F.mt ≤ k then
    simp [hMk]
  else
    simp only [hMk, ↓reduceIte, decide_eq_false_iff_not]
    have hM := margins_le_k_plus_corners F
    have hC := corners_le_bestCornerQueens F d2.toNat (by omega)
    omega

#print axioms excludedTightOdd_sound
#print axioms excludedTightEven_sound

end QueenDom.CensusTight
