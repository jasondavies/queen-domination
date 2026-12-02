/-
  Boundary and endpoint symmetry lemmas of Section 4
  (paper/queen-domination-half-bound.tex):

    * `radius_boundary`     : Lemma `hb:radius-boundary`
                              (equal spans & equal midpoint-distance multisets on
                               a `g × g` grid covered by `≤ 2g - 1` diagonals)
    * `two_radius_symmetry` : Lemma `hb:two-radius-symmetry`
                              (elementary max-magnitude peeling proof, no power sums)
    * `zero_in_hull`        : Integer combinatorial core of Lemma `hb:zero-in-hull`
                              (endpoint and half-shift structure of `R` when `0 ∈ X`)

  Pure Lean 4 core: no Mathlib, no `sorry`, no `native_decide`.
-/
import HalfBound.Board

namespace HalfBound.Boundary

open QueenDom.BoardCore HalfBound.GridMean

/-! ## Elementary list helpers -/

private theorem nodup_append {α : Type} {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun x hx _ hy hxy => hdisj x hx (hxy ▸ hy)⟩

private theorem sum_filter_le {α : Type} (l : List α) (f : α → Nat) :
    ∀ N : Nat, ((List.range N).map (fun r => (l.filter (fun a => f a == r)).length)).sum ≤ l.length := by
  intro N
  induction l with
  | nil =>
    have : ∀ m, ((List.range m).map (fun _ : Nat => 0)).sum = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append]; simpa using ih
    simpa using Nat.le_of_eq (this N)
  | cons x xs ih =>
    have hstep : ∀ m,
        ((List.range m).map (fun r => ((x :: xs).filter (fun a => f a == r)).length)).sum =
        ((List.range m).map (fun r => (xs.filter (fun a => f a == r)).length)).sum +
        (if f x < m then 1 else 0) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.map_append, List.map_singleton, List.sum_append, ihm]
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero, List.filter_cons]
        by_cases hfx : f x = m
        · simp [hfx]; omega
        · have hbeq : (f x == m) = false := by simp [hfx]
          rw [hbeq]
          by_cases hlt : f x < m
          · have hlt' : f x < m + 1 := by omega
            simp [hlt, hlt']; omega
          · have hlt' : ¬ f x < m + 1 := by omega
            simp [hlt, hlt']
    rw [hstep N, List.length_cons]
    by_cases hlt : f x < N <;> simp [hlt] <;> omega

private theorem sum_filter_eq {α : Type} (l : List α) (f : α → Nat) (N : Nat)
    (hbnd : ∀ a ∈ l, f a < N) :
    ((List.range N).map (fun r => (l.filter (fun a => f a == r)).length)).sum = l.length := by
  induction l with
  | nil =>
    have : ∀ m, ((List.range m).map (fun _ : Nat => 0)).sum = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append]; simpa using ih
    simpa using this N
  | cons x xs ih =>
    have hstep : ∀ m,
        ((List.range m).map (fun r => ((x :: xs).filter (fun a => f a == r)).length)).sum =
        ((List.range m).map (fun r => (xs.filter (fun a => f a == r)).length)).sum +
        (if f x < m then 1 else 0) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.map_append, List.map_singleton, List.sum_append, ihm]
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero, List.filter_cons]
        by_cases hfx : f x = m
        · simp [hfx]; omega
        · have hbeq : (f x == m) = false := by simp [hfx]
          rw [hbeq]
          by_cases hlt : f x < m
          · have hlt' : f x < m + 1 := by omega
            simp [hlt, hlt']; omega
          · have hlt' : ¬ f x < m + 1 := by omega
            simp [hlt, hlt']
    have hxlt : f x < N := hbnd x (List.mem_cons_self ..)
    rw [hstep N, ih (fun a ha => hbnd a (List.mem_cons_of_mem _ ha)), List.length_cons]
    simp [hxlt]

/-- Pigeonhole / injection count: if every element of a `Nodup` list `T` is covered by some
element of `D` (via `hitD`) or `S` (via `hitS`), and each `t ∈ D` (resp. `s ∈ S`) hits at most
1 element of `T`, then `T.length ≤ D.length + S.length`. -/
theorem cover_card_le {α β γ : Type} (T : List α) (D : List β) (S : List γ)
    (hitD : α → β → Prop) (hitS : α → γ → Prop)
    (hT_nd : T.Nodup)
    (hcov : ∀ p ∈ T, (∃ t ∈ D, hitD p t) ∨ (∃ s ∈ S, hitS p s))
    (hinjD : ∀ t ∈ D, ∀ p₁ ∈ T, ∀ p₂ ∈ T, hitD p₁ t → hitD p₂ t → p₁ = p₂)
    (hinjS : ∀ s ∈ S, ∀ p₁ ∈ T, ∀ p₂ ∈ T, hitS p₁ s → hitS p₂ s → p₁ = p₂) :
    T.length ≤ D.length + S.length := by
  let pool : List (Sum β γ) := D.map Sum.inl ++ S.map Sum.inr
  have hmap : ∀ p ∈ T, ∃ u ∈ pool,
      match u with | Sum.inl t => hitD p t | Sum.inr s => hitS p s := by
    intro p hp
    rcases hcov p hp with ⟨t, ht, hdt⟩ | ⟨s, hs, hss⟩
    · exact ⟨Sum.inl t, List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩), hdt⟩
    · exact ⟨Sum.inr s, List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩), hss⟩
  classical
  let pick (p : α) : Option (Sum β γ) :=
    if h : p ∈ T then some (Classical.choose (hmap p h)) else none
  have hsub : T.map pick ⊆ pool.map some := by
    intro o ho
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    simp only [pick, hp, ↓reduceDIte]
    exact List.mem_map.mpr ⟨_, (Classical.choose_spec (hmap p hp)).1, rfl⟩
  have hnd : (T.map pick).Nodup := by
    apply nodup_map_of_inj hT_nd
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [pick, hp₁, hp₂, ↓reduceDIte, Option.some.injEq] at heq
    have hs₁ := Classical.choose_spec (hmap p₁ hp₁)
    have hs₂ := Classical.choose_spec (hmap p₂ hp₂)
    rw [← heq] at hs₂
    cases hu : Classical.choose (hmap p₁ hp₁) with
    | inl t =>
      rw [hu] at hs₁ hs₂
      have ht : t ∈ D := by
        rcases List.mem_append.mp hs₁.1 with h | h
        · obtain ⟨t', ht', he⟩ := List.mem_map.mp h; cases he; exact ht'
        · obtain ⟨_, _, he⟩ := List.mem_map.mp h; cases he
      exact hinjD t ht p₁ hp₁ p₂ hp₂ hs₁.2 hs₂.2
    | inr s =>
      rw [hu] at hs₁ hs₂
      have hs : s ∈ S := by
        rcases List.mem_append.mp hs₁.1 with h | h
        · obtain ⟨_, _, he⟩ := List.mem_map.mp h; cases he
        · obtain ⟨s', hs', he⟩ := List.mem_map.mp h; cases he; exact hs'
      exact hinjS s hs p₁ hp₁ p₂ hp₂ hs₁.2 hs₂.2
  have hle := hnd.length_le_of_subset hsub
  simp only [List.length_map, List.length_append, pool] at hle
  exact hle

/-! ## Lemma `hb:radius-boundary` -/

/-- **Radius boundary lemma** (Lemma `hb:radius-boundary`):
let `g ≥ 2`. If `X, Y : List Int` are duplicate-free of length `g` and `X × Y` is covered
diagonally by `D, S` with `|D| + |S| ≤ 2g - 1`, then the spans `xMax - xMin` and `yMax - yMin`
agree, and the multisets of doubled distances from the respective midpoints coincide. -/
theorem radius_boundary (X Y D S : List Int)
    (hX_nd : X.Nodup) (hY_nd : Y.Nodup)
    (hXY : X.length = Y.length) (hg : 2 ≤ X.length)
    (hDS : D.length + S.length ≤ 2 * X.length - 1)
    (hcov : ∀ x ∈ X, ∀ y ∈ Y, (∃ t ∈ D, y - x = t) ∨ (∃ s ∈ S, y + x = s))
    (xMin xMax yMin yMax : Int)
    (hxMin : xMin ∈ X) (hxMax : xMax ∈ X) (hxBnd : ∀ x ∈ X, xMin ≤ x ∧ x ≤ xMax)
    (hyMin : yMin ∈ Y) (hyMax : yMax ∈ Y) (hyBnd : ∀ y ∈ Y, yMin ≤ y ∧ y ≤ yMax) :
    xMax - xMin = yMax - yMin ∧
    (X.map (fun x => Int.natAbs (2 * x - (xMin + xMax)))).Perm
      (Y.map (fun y => Int.natAbs (2 * y - (yMin + yMax)))) := by
  have hxlt : xMin < xMax := by
    by_cases heq : xMin = xMax
    · cases X with
      | nil => simp at hg
      | cons a xs =>
        cases xs with
        | nil => simp at hg
        | cons b ys =>
          rw [List.nodup_cons] at hX_nd
          have ha := hxBnd a (List.mem_cons_self ..)
          have hb := hxBnd b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hab : a = b := by omega
          exact absurd (hab ▸ List.mem_cons_self ..) hX_nd.1
    · have := hxBnd xMax hxMax; omega
  have hylt : yMin < yMax := by
    by_cases heq : yMin = yMax
    · cases Y with
      | nil => rw [List.length_nil] at hXY; omega
      | cons a ys =>
        cases ys with
        | nil => simp at hXY; omega
        | cons b zs =>
          rw [List.nodup_cons] at hY_nd
          have ha := hyBnd a (List.mem_cons_self ..)
          have hb := hyBnd b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hab : a = b := by omega
          exact absurd (hab ▸ List.mem_cons_self ..) hY_nd.1
    · have := hyBnd yMax hyMax; omega
  -- Step 1: equal spans
  have hspan : xMax - xMin = yMax - yMin := by
    by_cases hgt : yMax - yMin < xMax - xMin
    · let T : List (Int × Int) := Y.map (fun y => (xMin, y)) ++ Y.map (fun y => (xMax, y))
      have hT_nd : T.Nodup := by
        apply nodup_append
        · exact nodup_map_of_inj hY_nd (fun _ _ _ _ h => (Prod.mk.inj h).2)
        · exact nodup_map_of_inj hY_nd (fun _ _ _ _ h => (Prod.mk.inj h).2)
        · intro p hp1 hp2
          obtain ⟨y1, _, rfl⟩ := List.mem_map.mp hp1
          obtain ⟨y2, _, h⟩ := List.mem_map.mp hp2
          have := (Prod.mk.inj h).1; omega
      have hT_le := cover_card_le T D S
        (fun p t => p.2 - p.1 = t) (fun p s => p.2 + p.1 = s) hT_nd
        (by
          intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp; exact hcov xMin hxMin y hy
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp; exact hcov xMax hxMax y hy)
        (by
          intro t _ p1 hp1 p2 hp2 h1 h2
          rcases List.mem_append.mp hp1 with hp1 | hp1 <;>
          rcases List.mem_append.mp hp2 with hp2 | hp2 <;>
          obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hp1 <;>
          obtain ⟨y2, hy2, rfl⟩ := List.mem_map.mp hp2
          · exact congrArg (xMin, ·) (by omega)
          · have := hyBnd y1 hy1; have := hyBnd y2 hy2; omega
          · have := hyBnd y1 hy1; have := hyBnd y2 hy2; omega
          · exact congrArg (xMax, ·) (by omega))
        (by
          intro s _ p1 hp1 p2 hp2 h1 h2
          rcases List.mem_append.mp hp1 with hp1 | hp1 <;>
          rcases List.mem_append.mp hp2 with hp2 | hp2 <;>
          obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hp1 <;>
          obtain ⟨y2, hy2, rfl⟩ := List.mem_map.mp hp2
          · exact congrArg (xMin, ·) (by omega)
          · have := hyBnd y1 hy1; have := hyBnd y2 hy2; omega
          · have := hyBnd y1 hy1; have := hyBnd y2 hy2; omega
          · exact congrArg (xMax, ·) (by omega))
      simp only [T, List.length_append, List.length_map] at hT_le
      omega
    · by_cases hlt : xMax - xMin < yMax - yMin
      · let T : List (Int × Int) := X.map (fun x => (x, yMin)) ++ X.map (fun x => (x, yMax))
        have hT_nd : T.Nodup := by
          apply nodup_append
          · exact nodup_map_of_inj hX_nd (fun _ _ _ _ h => (Prod.mk.inj h).1)
          · exact nodup_map_of_inj hX_nd (fun _ _ _ _ h => (Prod.mk.inj h).1)
          · intro p hp1 hp2
            obtain ⟨x1, _, rfl⟩ := List.mem_map.mp hp1
            obtain ⟨x2, _, h⟩ := List.mem_map.mp hp2
            have := (Prod.mk.inj h).2; omega
        have hT_le := cover_card_le T D S
          (fun p t => p.2 - p.1 = t) (fun p s => p.2 + p.1 = s) hT_nd
          (by
            intro p hp
            rcases List.mem_append.mp hp with hp | hp
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact hcov x hx yMin hyMin
            · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp; exact hcov x hx yMax hyMax)
          (by
            intro t _ p1 hp1 p2 hp2 h1 h2
            rcases List.mem_append.mp hp1 with hp1 | hp1 <;>
            rcases List.mem_append.mp hp2 with hp2 | hp2 <;>
            obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hp1 <;>
            obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hp2
            · exact congrArg (·, yMin) (by omega)
            · have := hxBnd x1 hx1; have := hxBnd x2 hx2; omega
            · have := hxBnd x1 hx1; have := hxBnd x2 hx2; omega
            · exact congrArg (·, yMax) (by omega))
          (by
            intro s _ p1 hp1 p2 hp2 h1 h2
            rcases List.mem_append.mp hp1 with hp1 | hp1 <;>
            rcases List.mem_append.mp hp2 with hp2 | hp2 <;>
            obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hp1 <;>
            obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hp2
            · exact congrArg (·, yMin) (by omega)
            · have := hxBnd x1 hx1; have := hxBnd x2 hx2; omega
            · have := hxBnd x1 hx1; have := hxBnd x2 hx2; omega
            · exact congrArg (·, yMax) (by omega))
        simp only [T, List.length_append, List.length_map] at hT_le
        omega
      · omega
  refine ⟨hspan, ?_⟩
  -- Step 2: radius-by-radius boundary matching
  let cx := xMin + xMax
  let cy := yMin + yMax
  let W : Nat := (xMax - xMin).toNat
  have hW : (W : Int) = xMax - xMin := by omega
  have hWy : (W : Int) = yMax - yMin := by omega
  let radX (x : Int) : Nat := Int.natAbs (2 * x - cx)
  let radY (y : Int) : Nat := Int.natAbs (2 * y - cy)
  let radT (t : Int) : Nat := Int.natAbs ((Int.natAbs (2 * t - (cy - cx)) : Int) - (W : Int))
  let radS (s : Int) : Nat := Int.natAbs ((Int.natAbs (2 * s - (cy + cx)) : Int) - (W : Int))
  let a (r : Nat) : Nat := (X.filter (fun x => radX x == r)).length
  let b (r : Nat) : Nat := (Y.filter (fun y => radY y == r)).length
  let nD (r : Nat) : Nat := (D.filter (fun t => radT t == r)).length
  let nS (r : Nat) : Nat := (S.filter (fun s => radS s == r)).length
  have hrad_hor : ∀ r < W, 2 * a r ≤ nD r + nS r := by
    intro r hr
    let Xr := X.filter (fun x => radX x == r)
    let Dr := D.filter (fun t => radT t == r)
    let Sr := S.filter (fun s => radS s == r)
    let T : List (Int × Int) := Xr.map (fun x => (x, yMin)) ++ Xr.map (fun x => (x, yMax))
    have hXr_nd : Xr.Nodup := hX_nd.filter _
    have hT_nd : T.Nodup := by
      apply nodup_append
      · exact nodup_map_of_inj hXr_nd (fun _ _ _ _ h => (Prod.mk.inj h).1)
      · exact nodup_map_of_inj hXr_nd (fun _ _ _ _ h => (Prod.mk.inj h).1)
      · intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨_, _, h⟩ := List.mem_map.mp hp2
        have := (Prod.mk.inj h).2; omega
    have hle := cover_card_le T Dr Sr
      (fun p t => p.2 - p.1 = t) (fun p s => p.2 + p.1 = s) hT_nd
      (by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp <;>
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp <;>
        obtain ⟨hxX, hxr⟩ := List.mem_filter.mp hx <;>
        have hxr' : radX x = r := beq_iff_eq.mp hxr
        · rcases hcov x hxX yMin hyMin with ⟨t, ht, htx⟩ | ⟨s, hs, hsx⟩
          · left; refine ⟨t, List.mem_filter.mpr ⟨ht, beq_iff_eq.mpr ?_⟩, htx⟩
            simp only [radT, radX, cx, cy] at hxr' ⊢; omega
          · right; refine ⟨s, List.mem_filter.mpr ⟨hs, beq_iff_eq.mpr ?_⟩, hsx⟩
            simp only [radS, radX, cx, cy] at hxr' ⊢; omega
        · rcases hcov x hxX yMax hyMax with ⟨t, ht, htx⟩ | ⟨s, hs, hsx⟩
          · left; refine ⟨t, List.mem_filter.mpr ⟨ht, beq_iff_eq.mpr ?_⟩, htx⟩
            simp only [radT, radX, cx, cy] at hxr' ⊢; omega
          · right; refine ⟨s, List.mem_filter.mpr ⟨hs, beq_iff_eq.mpr ?_⟩, hsx⟩
            simp only [radS, radX, cx, cy] at hxr' ⊢; omega)
      (by
        intro t _ p1 hp1 p2 hp2 h1 h2
        rcases List.mem_append.mp hp1 with hp1 | hp1 <;>
        rcases List.mem_append.mp hp2 with hp2 | hp2 <;>
        obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hp1 <;>
        obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hp2 <;>
        have hr1 : radX x1 = r := beq_iff_eq.mp (List.mem_filter.mp hx1).2 <;>
        have hr2 : radX x2 = r := beq_iff_eq.mp (List.mem_filter.mp hx2).2
        · exact congrArg (·, yMin) (by omega)
        · simp only [radX, cx] at hr1 hr2; omega
        · simp only [radX, cx] at hr1 hr2; omega
        · exact congrArg (·, yMax) (by omega))
      (by
        intro s _ p1 hp1 p2 hp2 h1 h2
        rcases List.mem_append.mp hp1 with hp1 | hp1 <;>
        rcases List.mem_append.mp hp2 with hp2 | hp2 <;>
        obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hp1 <;>
        obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hp2 <;>
        have hr1 : radX x1 = r := beq_iff_eq.mp (List.mem_filter.mp hx1).2 <;>
        have hr2 : radX x2 = r := beq_iff_eq.mp (List.mem_filter.mp hx2).2
        · exact congrArg (·, yMin) (by omega)
        · simp only [radX, cx] at hr1 hr2; omega
        · simp only [radX, cx] at hr1 hr2; omega
        · exact congrArg (·, yMax) (by omega))
    simp only [T, List.length_append, List.length_map] at hle
    exact (show 2 * a r = Xr.length + Xr.length by simp only [a, Xr]; omega) ▸ hle
  have hrad_ver : ∀ r < W, 2 * b r ≤ nD r + nS r := by
    intro r hr
    let Yr := Y.filter (fun y => radY y == r)
    let Dr := D.filter (fun t => radT t == r)
    let Sr := S.filter (fun s => radS s == r)
    let T : List (Int × Int) := Yr.map (fun y => (xMin, y)) ++ Yr.map (fun y => (xMax, y))
    have hYr_nd : Yr.Nodup := hY_nd.filter _
    have hT_nd : T.Nodup := by
      apply nodup_append
      · exact nodup_map_of_inj hYr_nd (fun _ _ _ _ h => (Prod.mk.inj h).2)
      · exact nodup_map_of_inj hYr_nd (fun _ _ _ _ h => (Prod.mk.inj h).2)
      · intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨_, _, h⟩ := List.mem_map.mp hp2
        have := (Prod.mk.inj h).1; omega
    have hle := cover_card_le T Dr Sr
      (fun p t => p.2 - p.1 = t) (fun p s => p.2 + p.1 = s) hT_nd
      (by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp <;>
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp <;>
        obtain ⟨hyY, hyr⟩ := List.mem_filter.mp hy <;>
        have hyr' : radY y = r := beq_iff_eq.mp hyr
        · rcases hcov xMin hxMin y hyY with ⟨t, ht, htx⟩ | ⟨s, hs, hsx⟩
          · left; refine ⟨t, List.mem_filter.mpr ⟨ht, beq_iff_eq.mpr ?_⟩, htx⟩
            simp only [radT, radY, cx, cy] at hyr' ⊢; omega
          · right; refine ⟨s, List.mem_filter.mpr ⟨hs, beq_iff_eq.mpr ?_⟩, hsx⟩
            simp only [radS, radY, cx, cy] at hyr' ⊢; omega
        · rcases hcov xMax hxMax y hyY with ⟨t, ht, htx⟩ | ⟨s, hs, hsx⟩
          · left; refine ⟨t, List.mem_filter.mpr ⟨ht, beq_iff_eq.mpr ?_⟩, htx⟩
            simp only [radT, radY, cx, cy] at hyr' ⊢; omega
          · right; refine ⟨s, List.mem_filter.mpr ⟨hs, beq_iff_eq.mpr ?_⟩, hsx⟩
            simp only [radS, radY, cx, cy] at hyr' ⊢; omega)
      (by
        intro t _ p1 hp1 p2 hp2 h1 h2
        rcases List.mem_append.mp hp1 with hp1 | hp1 <;>
        rcases List.mem_append.mp hp2 with hp2 | hp2 <;>
        obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hp1 <;>
        obtain ⟨y2, hy2, rfl⟩ := List.mem_map.mp hp2 <;>
        have hr1 : radY y1 = r := beq_iff_eq.mp (List.mem_filter.mp hy1).2 <;>
        have hr2 : radY y2 = r := beq_iff_eq.mp (List.mem_filter.mp hy2).2
        · exact congrArg (xMin, ·) (by omega)
        · simp only [radY, cy] at hr1 hr2; omega
        · simp only [radY, cy] at hr1 hr2; omega
        · exact congrArg (xMax, ·) (by omega))
      (by
        intro s _ p1 hp1 p2 hp2 h1 h2
        rcases List.mem_append.mp hp1 with hp1 | hp1 <;>
        rcases List.mem_append.mp hp2 with hp2 | hp2 <;>
        obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hp1 <;>
        obtain ⟨y2, hy2, rfl⟩ := List.mem_map.mp hp2 <;>
        have hr1 : radY y1 = r := beq_iff_eq.mp (List.mem_filter.mp hy1).2 <;>
        have hr2 : radY y2 = r := beq_iff_eq.mp (List.mem_filter.mp hy2).2
        · exact congrArg (xMin, ·) (by omega)
        · simp only [radY, cy] at hr1 hr2; omega
        · simp only [radY, cy] at hr1 hr2; omega
        · exact congrArg (xMax, ·) (by omega))
    simp only [T, List.length_append, List.length_map] at hle
    exact (show 2 * b r = Yr.length + Yr.length by simp only [b, Yr]; omega) ▸ hle
  have hrad_W : 2 ≤ nD W + nS W := by
    let DW := D.filter (fun t => radT t == W)
    let SW := S.filter (fun s => radS s == W)
    let C2 : List (Int × Int) := [(xMin, yMin), (xMin, yMax)]
    have hC2_nd : C2.Nodup :=
      List.nodup_cons.mpr ⟨fun h => by simp at h; omega, by simp⟩
    have hle := cover_card_le C2 DW SW
      (fun p t => p.2 - p.1 = t) (fun p s => p.2 + p.1 = s) hC2_nd
      (by
        intro p hp
        simp only [C2, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · rcases hcov xMin hxMin yMin hyMin with ⟨t, ht, htx⟩ | ⟨s, hs, hsx⟩
          · left; refine ⟨t, List.mem_filter.mpr ⟨ht, beq_iff_eq.mpr ?_⟩, htx⟩
            simp only [radT, cx, cy]; omega
          · right; refine ⟨s, List.mem_filter.mpr ⟨hs, beq_iff_eq.mpr ?_⟩, hsx⟩
            simp only [radS, cx, cy]; omega
        · rcases hcov xMin hxMin yMax hyMax with ⟨t, ht, htx⟩ | ⟨s, hs, hsx⟩
          · left; refine ⟨t, List.mem_filter.mpr ⟨ht, beq_iff_eq.mpr ?_⟩, htx⟩
            simp only [radT, cx, cy]; omega
          · right; refine ⟨s, List.mem_filter.mpr ⟨hs, beq_iff_eq.mpr ?_⟩, hsx⟩
            simp only [radS, cx, cy]; omega)
      (by
        intro t _ p1 hp1 p2 hp2 h1 h2
        simp only [C2, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
        rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> first | rfl | omega)
      (by
        intro s _ p1 hp1 p2 hp2 h1 h2
        simp only [C2, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
        rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> first | rfl | omega)
    simpa [C2] using hle
  have haW : a W = 2 := by
    have hperm : (X.filter (fun x => radX x == W)).Perm [xMin, xMax] := by
      apply nodup_perm_of_equiv (hX_nd.filter _)
      · exact List.nodup_cons.mpr ⟨by simp; omega, by simp⟩
      · intro x; simp only [List.mem_filter, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false, radX, cx]
        constructor
        · rintro ⟨hxX, hrad⟩; have := hxBnd x hxX; omega
        · rintro (rfl | rfl)
          · exact ⟨hxMin, by omega⟩
          · exact ⟨hxMax, by omega⟩
    simpa [a] using hperm.length_eq
  have hbW : b W = 2 := by
    have hperm : (Y.filter (fun y => radY y == W)).Perm [yMin, yMax] := by
      apply nodup_perm_of_equiv (hY_nd.filter _)
      · exact List.nodup_cons.mpr ⟨by simp; omega, by simp⟩
      · intro y; simp only [List.mem_filter, beq_iff_eq, List.mem_cons, List.not_mem_nil, or_false, radY, cy]
        constructor
        · rintro ⟨hyY, hrad⟩; have := hyBnd y hyY; omega
        · rintro (rfl | rfl)
          · exact ⟨hyMin, by omega⟩
          · exact ⟨hyMax, by omega⟩
    simpa [b] using hperm.length_eq
  have hsumA : ((List.range W).map a).sum = X.length - 2 := by
    have h := sum_filter_eq X radX (W + 1) (fun x hx => by have := hxBnd x hx; simp only [radX, cx]; omega)
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero] at h
    change ((List.range W).map a).sum + a W = X.length at h
    omega
  have hsumB : ((List.range W).map b).sum = X.length - 2 := by
    have h := sum_filter_eq Y radY (W + 1) (fun y hy => by have := hyBnd y hy; simp only [radY, cy]; omega)
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero] at h
    change ((List.range W).map b).sum + b W = Y.length at h
    omega
  have hsumMax : 2 + 2 * ((List.range W).map (fun r => max (a r) (b r))).sum ≤ D.length + S.length := by
    have hD := sum_filter_le D radT (W + 1)
    have hS := sum_filter_le S radS (W + 1)
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero] at hD hS
    change ((List.range W).map nD).sum + nD W ≤ D.length at hD
    change ((List.range W).map nS).sum + nS W ≤ S.length at hS
    have hpoint : ∀ (l : List Nat), (∀ r ∈ l, r < W) →
        2 * (l.map (fun r => max (a r) (b r))).sum ≤ (l.map nD).sum + (l.map nS).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hr := hl r (List.mem_cons_self ..)
        have h1 := hrad_hor r hr
        have h2 := hrad_ver r hr
        have h3 := ih (fun r' hr' => hl r' (List.mem_cons_of_mem _ hr'))
        omega
    have hp := hpoint (List.range W) (fun r hr => List.mem_range.mp hr)
    omega
  have hmax_le : ((List.range W).map (fun r => max (a r) (b r))).sum ≤ X.length - 2 := by omega
  have heq_lt : ∀ r < W, a r = b r := by
    have hle_eq : ∀ (l : List Nat) (f g : Nat → Nat),
        (∀ r ∈ l, f r ≤ g r) → (l.map g).sum ≤ (l.map f).sum → ∀ r ∈ l, f r = g r := by
      intro l f g hle hsum
      induction l with
      | nil => intro r hr; cases hr
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons] at hsum
        have hxs : (xs.map f).sum ≤ (xs.map g).sum := by
          clear hsum ih
          induction xs with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.map_cons, List.sum_cons]
            have := hle y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            have := ihy (fun r hr => hle r (by
              rw [List.mem_cons] at hr ⊢
              rcases hr with rfl | hr
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ hr)))
            omega
        have hx := hle x (List.mem_cons_self ..)
        intro r hr
        rw [List.mem_cons] at hr
        rcases hr with rfl | hr
        · omega
        · exact ih (fun r' hr' => hle r' (List.mem_cons_of_mem _ hr')) (by omega) r hr
    have hAeq := hle_eq (List.range W) a (fun r => max (a r) (b r))
      (fun r _ => Nat.le_max_left _ _) (by omega)
    have hBeq := hle_eq (List.range W) b (fun r => max (a r) (b r))
      (fun r _ => Nat.le_max_right _ _) (by omega)
    intro r hr
    exact (hAeq r (List.mem_range.mpr hr)).trans (hBeq r (List.mem_range.mpr hr)).symm
  rw [List.perm_iff_count]
  intro r
  have hcnt : ∀ (L : List Int) (f : Int → Nat),
      (L.map f).count r = (L.filter (fun z => f z == r)).length := by
    intro L f
    induction L with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.map_cons, List.count_cons, List.filter_cons]
      by_cases h : f z = r
      · simp [h, ih]
      · have hb1 : (f z == r) = false := by simp [h]
        simp [hb1, ih]
  rw [hcnt X radX, hcnt Y radY]
  by_cases hlt : r < W
  · exact heq_lt r hlt
  · by_cases heq : r = W
    · subst heq; exact haW.trans hbW.symm
    · have h0X : (X.filter (fun x => radX x == r)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx; simp only [radX, cx]; have := hxBnd x hx; simp; omega
      have h0Y : (Y.filter (fun y => radY y == r)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro y hy; simp only [radY, cy]; have := hyBnd y hy; simp; omega
      rw [h0X, h0Y]

/-! ## Lemma `hb:two-radius-symmetry` -/

private theorem exists_max_abs (L : List Int) (hne : L ≠ []) :
    ∃ M : Nat, (∃ v ∈ L, Int.natAbs v = M) ∧ ∀ v ∈ L, Int.natAbs v ≤ M := by
  induction L with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      exact ⟨Int.natAbs x, ⟨x, List.mem_cons_self .., rfl⟩,
        fun v hv => by simp at hv; subst hv; exact Nat.le_refl _⟩
    | cons y ys =>
      obtain ⟨M, ⟨v0, hv0, hvM⟩, hle⟩ := ih (by simp)
      by_cases h : Int.natAbs x ≤ M
      · exact ⟨M, ⟨v0, List.mem_cons_of_mem _ hv0, hvM⟩, fun v hv => by
          rw [List.mem_cons] at hv; rcases hv with rfl | hv; exact h; exact hle v hv⟩
      · exact ⟨Int.natAbs x, ⟨x, List.mem_cons_self .., rfl⟩, fun v hv => by
          rw [List.mem_cons] at hv; rcases hv with rfl | hv
          · exact Nat.le_refl _
          · exact Nat.le_trans (hle v hv) (by omega)⟩

private theorem perm_of_perm_map_inj {α β : Type} [DecidableEq α] (f : α → β)
    (hinj : ∀ x y, f x = f y → x = y) {l₁ l₂ : List α}
    (hp : (l₁.map f).Perm (l₂.map f)) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    have := hp.length_eq; simp at this
    cases l₂ with | nil => exact List.Perm.nil | cons _ _ => simp at this
  | cons x xs ih =>
    have hmem : f x ∈ l₂.map f := hp.mem_iff.mp (List.mem_cons_self ..)
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have hxy : x = y := hinj x y hfy.symm
    subst hxy
    have hperm2 : l₂.Perm (x :: l₂.erase x) := List.perm_cons_erase hy
    have hmap2 : (l₂.map f).Perm (f x :: (l₂.erase x).map f) := hperm2.map f
    have htail : (xs.map f).Perm ((l₂.erase x).map f) :=
      List.Perm.cons_inv (hp.trans hmap2)
    exact (List.Perm.cons x (ih htail)).trans hperm2.symm

/-- Centred version of Lemma `hb:two-radius-symmetry` (elementary max-magnitude peeling). -/
theorem two_radius_symmetry_zero (e : Int) (he : 0 < e) :
    ∀ n : Nat, ∀ L : List Int, L.length ≤ n →
      (L.map (fun v => Int.natAbs (v + e))).Perm (L.map (fun v => Int.natAbs (v - e))) →
      L.Perm (L.map (fun v => -v)) := by
  intro n
  induction n with
  | zero =>
    intro L hlen _
    cases L with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro L hlen hperm
    cases L with
    | nil => exact List.Perm.nil
    | cons x xs =>
      let L0 := x :: xs
      obtain ⟨M, ⟨v0, hv0, hvM⟩, hle⟩ := exists_max_abs L0 (by simp [L0])
      by_cases hM0 : M = 0
      · have hall0 : ∀ v ∈ L0, v = 0 := fun v hv => by have := hle v hv; omega
        have hmap : L0.map (fun v => -v) = L0 := by
          have : ∀ l : List Int, (∀ v ∈ l, v = 0) → l.map (fun v => -v) = l := by
            intro l hl; induction l with
            | nil => rfl
            | cons a as ihl =>
              have ha := hl a (List.mem_cons_self ..)
              simp [ha, ihl (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
          exact this L0 hall0
        rw [hmap]
      · have hboth : (M : Int) ∈ L0 ∧ (-(M : Int)) ∈ L0 := by
          have hv0_cases : v0 = (M : Int) ∨ v0 = -(M : Int) := by omega
          rcases hv0_cases with rfl | rfl
          · refine ⟨hv0, ?_⟩
            have hmem : Int.natAbs ((M : Int) + e) ∈ L0.map (fun v => Int.natAbs (v + e)) :=
              List.mem_map.mpr ⟨(M : Int), hv0, rfl⟩
            obtain ⟨w, hw, hweq⟩ := List.mem_map.mp (hperm.mem_iff.mp hmem)
            have hwle := hle w hw
            have : w = -(M : Int) := by omega
            rwa [← this]
          · refine ⟨?_, hv0⟩
            have hmem : Int.natAbs (-(M : Int) - e) ∈ L0.map (fun v => Int.natAbs (v - e)) :=
              List.mem_map.mpr ⟨-(M : Int), hv0, rfl⟩
            obtain ⟨w, hw, hweq⟩ := List.mem_map.mp (hperm.mem_iff.mpr hmem)
            have hwle := hle w hw
            have : w = (M : Int) := by omega
            rwa [← this]
        obtain ⟨hMp, hMm⟩ := hboth
        let L1 := L0.erase (M : Int)
        have hp1 : L0.Perm ((M : Int) :: L1) := List.perm_cons_erase hMp
        have hMm1 : -(M : Int) ∈ L1 := by
          have hmem : -(M : Int) ∈ (M : Int) :: L1 := hp1.mem_iff.mp hMm
          rw [List.mem_cons] at hmem
          rcases hmem with h | h
          · omega
          · exact h
        let L2 := L1.erase (-(M : Int))
        have hp2 : L0.Perm ((M : Int) :: (-(M : Int)) :: L2) :=
          hp1.trans (List.Perm.cons _ (List.perm_cons_erase hMm1))
        have hlen2 : L2.length ≤ n := by
          have := hp2.length_eq; simp only [L0, List.length_cons] at this hlen; omega
        have hperm2 : (L2.map (fun v => Int.natAbs (v + e))).Perm
            (L2.map (fun v => Int.natAbs (v - e))) := by
          have hA : (L0.map (fun v => Int.natAbs (v + e))).Perm
              (Int.natAbs ((M : Int) + e) :: Int.natAbs (-(M : Int) + e) ::
                L2.map (fun v => Int.natAbs (v + e))) := hp2.map _
          have hB : (L0.map (fun v => Int.natAbs (v - e))).Perm
              (Int.natAbs ((M : Int) - e) :: Int.natAbs (-(M : Int) - e) ::
                L2.map (fun v => Int.natAbs (v - e))) := hp2.map _
          have hcomb := (hA.symm.trans hperm).trans hB
          have e1 : Int.natAbs (-(M : Int) - e) = Int.natAbs ((M : Int) + e) := by omega
          have e2 : Int.natAbs ((M : Int) - e) = Int.natAbs (-(M : Int) + e) := by omega
          rw [e1, e2] at hcomb
          have hswap : (Int.natAbs (-(M : Int) + e) :: Int.natAbs ((M : Int) + e) ::
              L2.map (fun v => Int.natAbs (v - e))).Perm
              (Int.natAbs ((M : Int) + e) :: Int.natAbs (-(M : Int) + e) ::
                L2.map (fun v => Int.natAbs (v - e))) := List.Perm.swap _ _ _
          exact List.Perm.cons_inv (List.Perm.cons_inv (hcomb.trans hswap))
        have ih2 := ih L2 hlen2 hperm2
        have hpair : ((M : Int) :: (-(M : Int)) :: L2).Perm
            ((-(M : Int)) :: (-(-(M : Int))) :: L2.map (fun v => -v)) := by
          rw [show -(-(M : Int)) = (M : Int) by omega]
          exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ ih2))
        exact (hp2.trans hpair).trans (hp2.map (fun v => -v)).symm

/-- **Two-radius symmetry** (Lemma `hb:two-radius-symmetry`, doubled-centre form
so both integer and half-integer centres `c = s / 2` work over `Int`):
if `{|2u - s + e| : u ∈ H}` and `{|2u - s - e| : u ∈ H}` coincide as multisets
for some `e > 0`, then `H` is symmetric about `s / 2`, i.e. `H.Perm (H.map (fun u => s - u))`. -/
theorem two_radius_symmetry (H : List Int) (s e : Int) (he : 0 < e)
    (hperm : (H.map (fun u => Int.natAbs (2 * u - s + e))).Perm
             (H.map (fun u => Int.natAbs (2 * u - s - e)))) :
    H.Perm (H.map (fun u => s - u)) := by
  let L := H.map (fun u => 2 * u - s)
  have hpermL : (L.map (fun v => Int.natAbs (v + e))).Perm
      (L.map (fun v => Int.natAbs (v - e))) := by
    simpa [L, List.map_map, Function.comp_def] using hperm
  have hsym := two_radius_symmetry_zero e he L.length L (Nat.le_refl _) hpermL
  have hmap : L.map (fun v => -v) = (H.map (fun u => s - u)).map (fun u => 2 * u - s) := by
    simp only [L, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro u _; omega
  rw [hmap] at hsym
  exact perm_of_perm_map_inj (fun u => 2 * u - s) (fun _ _ h => by omega) hsym

/-! ## Lemma `hb:zero-in-hull` -/

private theorem sumInt_map_add_const (l : List Int) (c : Int) :
    sumInt (l.map (fun y => y + c)) = sumInt l + (l.length : Int) * c := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [List.map_cons, sumInt, List.length_cons, ih]
    push_cast; grind

private theorem sumInt_perm {l₁ l₂ : List Int} (hp : l₁.Perm l₂) : sumInt l₁ = sumInt l₂ := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [sumInt, ih]
  | swap a b l => simp [sumInt]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Integer combinatorial core of the zero-in-hull lemma** (Lemma `hb:zero-in-hull`):
let `k = 2m ≥ 2` and `M = 2k - 1 = 4m - 1`. Suppose `R` is a duplicate-free subset of
`{0, ..., M}` of size `2m`, `U` is a duplicate-free list of `m` positive integers, and `L`
has size `2m` such that `({0} ∪ U ∪ (-U)) × R` is covered diagonally by `L` and every
element of `{0, ..., M} \ R` lies in `[rMin, rMax]`. Then:
1. `L.Perm R`, `0 ∈ R`, `M ∈ R`;
2. there is a unique `u ∈ U` with `2 * u > M`;
3. `y ∈ R ↔ y = 0 ∨ y = M ∨ y ∈ U ∨ M - y ∈ U`, hence `R.Perm (R.map (M - ·))`;
4. `H := R.filter (2 * · < M)` has size `m` and satisfies `R.Perm (H ++ H.map (u + ·))`
   and `H.Perm (H.map ((M - u) - ·))`. -/
theorem zero_in_hull (m : Nat) (hm : 1 ≤ m)
    (R U L : List Int)
    (hR_nd : R.Nodup) (hU_nd : U.Nodup)
    (hR_len : R.length = 2 * m) (hU_len : U.length = m) (hL_len : L.length = 2 * m)
    (hR_bnd : ∀ y ∈ R, 0 ≤ y ∧ y ≤ (4 * m - 1 : Int))
    (hU_pos : ∀ u ∈ U, 0 < u)
    (hcov0 : ∀ y ∈ R, y ∈ L)
    (hcovU : ∀ u ∈ U, ∀ y ∈ R, y - u ∈ L ∨ y + u ∈ L)
    (hocc_in_hull : ∀ z : Int, 0 ≤ z → z ≤ (4 * m - 1 : Int) → z ∉ R →
      ∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≤ z ∧ z ≤ r₂) :
    let M : Int := (4 * m - 1 : Int)
    L.Perm R ∧ (0 : Int) ∈ R ∧ M ∈ R ∧
    (∃ u ∈ U, M < 2 * u ∧ (∀ u' ∈ U, M < 2 * u' → u' = u) ∧
      (∀ y : Int, y ∈ R ↔ y = 0 ∨ y = M ∨ y ∈ U ∨ M - y ∈ U) ∧
      R.Perm (R.map (fun y => M - y)) ∧
      let H := R.filter (fun y => decide (2 * y < M))
      H.length = m ∧
      R.Perm (H ++ H.map (fun y => u + y)) ∧
      H.Perm (H.map (fun y => (M - u) - y))) := by
  intro M
  -- 1. `L.Perm R` (if `R ⊆ L`, `R.Nodup`, and `|L| = |R|`, then `L.Perm R`)
  have hL_perm_R : L.Perm R := by
    have hperm_of_sub : ∀ (A B : List Int), A.Nodup → A ⊆ B → B.length = A.length → B.Perm A := by
      intro A
      induction A with
      | nil =>
        intro B _ _ hlen
        cases B with | nil => exact List.Perm.nil | cons _ _ => simp at hlen
      | cons x xs ih =>
        intro B hnd hsub hlen
        rw [List.nodup_cons] at hnd
        have hxB : x ∈ B := hsub (List.mem_cons_self ..)
        have hpB : B.Perm (x :: B.erase x) := List.perm_cons_erase hxB
        have hsub' : xs ⊆ B.erase x := by
          intro y hy
          have hyB : y ∈ x :: B.erase x := hpB.mem_iff.mp (hsub (List.mem_cons_of_mem _ hy))
          rw [List.mem_cons] at hyB
          rcases hyB with rfl | hy'
          · exact absurd hy hnd.1
          · exact hy'
        have hlen' : (B.erase x).length = xs.length := by
          have := hpB.length_eq; simp only [List.length_cons] at this hlen; omega
        exact hpB.trans (List.Perm.cons x (ih (B.erase x) hnd.2 hsub' hlen'))
    exact hperm_of_sub R L hR_nd (fun y hy => hcov0 y hy) (by omega)
  have hcovU_R : ∀ u ∈ U, ∀ y ∈ R, y - u ∈ R ∨ y + u ∈ R := fun u hu y hy => by
    rcases hcovU u hu y hy with h | h
    · exact Or.inl (hL_perm_R.mem_iff.mp h)
    · exact Or.inr (hL_perm_R.mem_iff.mp h)
  -- 2. `0 ∈ R` and `M ∈ R`
  have h0R : (0 : Int) ∈ R := by
    refine Classical.byContradiction fun hnr => ?_
    obtain ⟨r₁, hr₁, _, _, hle, _⟩ := hocc_in_hull 0 (by omega) (by omega) hnr
    have := hR_bnd r₁ hr₁
    have hr0 : r₁ = 0 := by omega
    exact hnr (hr0 ▸ hr₁)
  have hMR : M ∈ R := by
    refine Classical.byContradiction fun hnr => ?_
    obtain ⟨_, _, r₂, hr₂, _, hge⟩ := hocc_in_hull M (by omega) (by omega) hnr
    have := hR_bnd r₂ hr₂
    have hrM : r₂ = M := by omega
    exact hnr (hrM ▸ hr₂)
  -- 3. `U ⊆ R` and `M - U ⊆ R`
  have hUR : ∀ u ∈ U, u ∈ R := fun u hu => by
    have hp := hU_pos u hu
    rcases hcovU_R u hu 0 h0R with h | h
    · have := hR_bnd (0 - u) h; omega
    · simpa using h
  have hMUR : ∀ u ∈ U, M - u ∈ R := fun u hu => by
    have hp := hU_pos u hu
    rcases hcovU_R u hu M hMR with h | h
    · exact h
    · have := hR_bnd (M + u) h; omega
  -- 4. Split `R` into `H = {y ∈ R : 2y < M}` and `Rhi = {y ∈ R : M < 2y}`
  let H := R.filter (fun y => decide (2 * y < M))
  let Rhi := R.filter (fun y => decide (M < 2 * y))
  have hR_split : R.Perm (H ++ Rhi) := by
    apply nodup_perm_of_equiv hR_nd
    · apply nodup_append (hR_nd.filter _) (hR_nd.filter _)
      intro y hy1 hy2
      have h1 : 2 * y < M := of_decide_eq_true (List.mem_filter.mp hy1).2
      have h2 : M < 2 * y := of_decide_eq_true (List.mem_filter.mp hy2).2
      omega
    · intro y
      simp only [H, Rhi, List.mem_append, List.mem_filter, decide_eq_true_eq]
      constructor
      · intro hy; by_cases hlt : 2 * y < M
        · exact Or.inl ⟨hy, hlt⟩
        · exact Or.inr ⟨hy, by omega⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
  -- Any `u ∈ U` with `2 * u > M` bijects `H` with `Rhi` via `y ↦ y + u`, hence is unique!
  have hbig_bij : ∀ u ∈ U, M < 2 * u →
      H.length = m ∧ Rhi.Perm (H.map (fun y => u + y)) ∧
      (m : Int) * u = sumInt Rhi - sumInt H := by
    intro u hu hubig
    have hsub1 : H.map (fun y => u + y) ⊆ Rhi := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      obtain ⟨hyR, hylt⟩ := List.mem_filter.mp hy
      have hylt' : 2 * y < M := of_decide_eq_true hylt
      have hyb := hR_bnd y hyR
      have hadd : y + u ∈ R := by
        rcases hcovU_R u hu y hyR with h | h
        · have := hR_bnd (y - u) h; omega
        · exact h
      exact List.mem_filter.mpr ⟨by simpa [Int.add_comm] using hadd, decide_eq_true (by omega)⟩
    have hsub2 : Rhi.map (fun y => y - u) ⊆ H := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      obtain ⟨hyR, hygt⟩ := List.mem_filter.mp hy
      have hygt' : M < 2 * y := of_decide_eq_true hygt
      have hyb := hR_bnd y hyR
      have hsub : y - u ∈ R := by
        rcases hcovU_R u hu y hyR with h | h
        · exact h
        · have := hR_bnd (y + u) h; omega
      exact List.mem_filter.mpr ⟨hsub, decide_eq_true (by omega)⟩
    have hnd1 : (H.map (fun y => u + y)).Nodup :=
      nodup_map_of_inj (hR_nd.filter _) (fun _ _ _ _ h => by omega)
    have hnd2 : (Rhi.map (fun y => y - u)).Nodup :=
      nodup_map_of_inj (hR_nd.filter _) (fun _ _ _ _ h => by omega)
    have hle1 := hnd1.length_le_of_subset hsub1
    have hle2 := hnd2.length_le_of_subset hsub2
    simp only [List.length_map] at hle1 hle2
    have htot := hR_split.length_eq
    rw [List.length_append] at htot
    have hHlen : H.length = m := by omega
    have hperm : Rhi.Perm (H.map (fun y => u + y)) := by
      apply nodup_perm_of_equiv (hR_nd.filter _) hnd1
      intro z
      constructor
      · intro hz
        refine Classical.byContradiction fun hnm => ?_
        have hsub' : (z :: H.map (fun y => u + y)) ⊆ Rhi := by
          intro w hw; rw [List.mem_cons] at hw
          rcases hw with rfl | hw; exact hz; exact hsub1 hw
        have := (List.nodup_cons.mpr ⟨hnm, hnd1⟩).length_le_of_subset hsub'
        simp only [List.length_cons, List.length_map] at this; omega
      · exact fun hz => hsub1 hz
    have hsum : sumInt Rhi = sumInt H + (m : Int) * u := by
      rw [sumInt_perm hperm]
      have : H.map (fun y => u + y) = H.map (fun y => y + u) := by
        apply List.map_congr_left; intro y _; omega
      rw [this, sumInt_map_add_const, hHlen]
    exact ⟨hHlen, hperm, by omega⟩
  have hbig_uniq : ∀ u₁ ∈ U, ∀ u₂ ∈ U, M < 2 * u₁ → M < 2 * u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ h1 h2
    have e1 := (hbig_bij u₁ hu₁ h1).2.2
    have e2 := (hbig_bij u₂ hu₂ h2).2.2
    have : (m : Int) * (u₁ - u₂) = 0 := by grind
    rcases Int.mul_eq_zero.mp this with h | h
    · omega
    · omega
  -- 5. Handle `m = 1` and `m ≥ 2`
  refine ⟨hL_perm_R, h0R, hMR, ?_⟩
  by_cases hm1 : m = 1
  · -- `m = 1`, `M = 3`, `R` has 2 elements including `0, 3`, `U` has 1 positive element in `R`, so `U = [3]`!
    have hR03 : R.Perm [0, M] := by
      have hnd0M : ([0, M] : List Int).Nodup :=
        List.nodup_cons.mpr ⟨by simp; omega, by simp⟩
      apply nodup_perm_of_equiv hR_nd hnd0M
      intro y
      constructor
      · intro hy
        refine Classical.byContradiction fun hnm => ?_
        have hsub' : (y :: [0, M]) ⊆ R := by
          intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl; exact hy; exact h0R; exact hMR
        have := (List.nodup_cons.mpr ⟨hnm, hnd0M⟩).length_le_of_subset hsub'
        simp only [List.length_cons, List.length_nil] at this; omega
      · intro hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl; exact h0R; exact hMR
    cases U with
    | nil => simp at hU_len; omega
    | cons u us =>
      cases us with
      | cons _ _ => simp at hU_len; omega
      | nil =>
        have huR := hUR u (List.mem_cons_self ..)
        have huM : u = M := by
          have := hR03.mem_iff.mp huR
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          have := hU_pos u (List.mem_cons_self ..); omega
        subst huM
        obtain ⟨hHlen, hRhi_perm, _⟩ := hbig_bij M (List.mem_cons_self ..) (by omega)
        refine ⟨M, List.mem_cons_self .., by omega, ?_, ?_, ?_, hHlen, ?_, ?_⟩
        · intro u' hu' _; simp at hu'; exact hu'
        · intro y
          rw [hR03.mem_iff]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega
        · have hRmap : (R.map (fun y => M - y)).Perm [M, 0] := by
            simpa using hR03.map (fun y => M - y)
          exact (hR03.trans (List.Perm.swap _ _ _)).trans hRmap.symm
        · exact hR_split.trans (List.Perm.append_left H hRhi_perm)
        · have hH0 : H.Perm [0] := by
            apply nodup_perm_of_equiv (hR_nd.filter _) (by simp : ([0] : List Int).Nodup)
            intro y; simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
            rw [hR03.mem_iff]
            simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          have hHmap : (H.map (fun y => (M - M) - y)).Perm [0] := by
            simpa using hH0.map (fun y => (M - M) - y)
          exact hH0.trans hHmap.symm
  · have hMnotU : M ∉ U := by
      intro hMU
      have hsub : R ⊆ [0, M] := by
        intro y hy
        have hyb := hR_bnd y hy
        rcases hcovU_R M hMU y hy with h | h
        · have := hR_bnd (y - M) h
          simp only [List.mem_cons]; right; left; omega
        · have := hR_bnd (y + M) h
          simp only [List.mem_cons]; left; omega
      have hle := hR_nd.length_le_of_subset hsub
      simp only [List.length_cons, List.length_nil] at hle; omega
    let MU := U.map (fun u => M - u)
    let Unew := MU.filter (fun z => !U.any (· == z))
    let I := U.filter (fun u => U.any (· == M - u))
    have hMU_nd : MU.Nodup := nodup_map_of_inj hU_nd (fun _ _ _ _ h => by omega)
    have hI_len : Unew.length + I.length = m := by
      have hpart : MU.Perm (Unew ++ MU.filter (fun z => U.any (· == z))) := by
        apply nodup_perm_of_equiv hMU_nd
        · apply nodup_append (hMU_nd.filter _) (hMU_nd.filter _)
          intro z h1 h2
          have b1 := (List.mem_filter.mp h1).2
          have b2 := (List.mem_filter.mp h2).2
          simp [b2] at b1
        · intro z
          simp only [Unew, List.mem_append, List.mem_filter, Bool.not_eq_true']
          cases U.any (· == z) <;> simp
      have hIeq : (MU.filter (fun z => U.any (· == z))).length = I.length := by
        have hperm : (MU.filter (fun z => U.any (· == z))).Perm (I.map (fun u => M - u)) := by
          apply nodup_perm_of_equiv (hMU_nd.filter _)
            (nodup_map_of_inj (hU_nd.filter _) (fun _ _ _ _ h => by omega))
          intro z
          simp only [MU, List.mem_filter, List.mem_map, List.any_eq_true, beq_iff_eq]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, hvu⟩⟩
            exact ⟨u, ⟨hu, ⟨v, hv, by omega⟩⟩, rfl⟩
          · rintro ⟨u, ⟨hu, ⟨v, hv, hvu⟩⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, by omega⟩⟩
        rw [hperm.length_eq, List.length_map]
      have hlen := hpart.length_eq
      rw [List.length_append, hIeq, List.length_map, hU_len] at hlen
      omega
    have hUnion_nd : ([0, M] ++ U ++ Unew).Nodup := by
      have h0M_nd : ([0, M] : List Int).Nodup :=
        List.nodup_cons.mpr ⟨by simp; omega, by simp⟩
      have h1 : ([0, M] ++ U).Nodup := by
        apply nodup_append h0M_nd hU_nd
        intro z hz1 hz2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1
        rcases hz1 with rfl | rfl
        · have := hU_pos 0 hz2; omega
        · exact hMnotU hz2
      apply nodup_append h1 (hMU_nd.filter _)
      intro z hz1 hz2
      obtain ⟨hzMU, hnotU⟩ := List.mem_filter.mp hz2
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hzMU
      rcases List.mem_append.mp hz1 with hz0M | hzU
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz0M
        rcases hz0M with h0 | hM
        · have : u = M := by omega
          exact hMnotU (this ▸ hu)
        · have := hU_pos u hu; omega
      · simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hnotU
        exact hnotU (M - u) hzU rfl
    have hUnion_sub : ([0, M] ++ U ++ Unew) ⊆ R := by
      intro z hz
      rcases List.mem_append.mp hz with hz1 | hz2
      · rcases List.mem_append.mp hz1 with hz0M | hzU
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz0M
          rcases hz0M with rfl | rfl; exact h0R; exact hMR
        · exact hUR z hzU
      · obtain ⟨hzMU, _⟩ := List.mem_filter.mp hz2
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hzMU
        exact hMUR u hu
    have hUnion_le := hUnion_nd.length_le_of_subset hUnion_sub
    simp only [List.length_append, List.length_cons, List.length_nil] at hUnion_le
    have hI_ge2 : 2 ≤ I.length := by omega
    have hex_u : ∃ u ∈ U, M < 2 * u := by
      cases hI : I with
      | nil => rw [hI] at hI_ge2; simp at hI_ge2
      | cons x xs =>
        have hxI : x ∈ I := by rw [hI]; exact List.mem_cons_self ..
        obtain ⟨hxU, hxMU⟩ := List.mem_filter.mp hxI
        obtain ⟨y, hyU, hyx⟩ := List.any_eq_true.mp hxMU
        have hyx' : y = M - x := beq_iff_eq.mp hyx
        by_cases hbig : M < 2 * x
        · exact ⟨x, hxU, hbig⟩
        · exact ⟨y, hyU, by omega⟩
    obtain ⟨u, huU, hubig⟩ := hex_u
    have hI_sub : I ⊆ [u, M - u] := by
      intro x hxI
      obtain ⟨hxU, hxMU⟩ := List.mem_filter.mp hxI
      obtain ⟨y, hyU, hyx⟩ := List.any_eq_true.mp hxMU
      have hyx' : y = M - x := beq_iff_eq.mp hyx
      simp only [List.mem_cons]
      by_cases hbig : M < 2 * x
      · exact Or.inl (hbig_uniq x hxU u huU hbig hubig)
      · have hybig : M < 2 * y := by omega
        have := hbig_uniq y hyU u huU hybig hubig
        exact Or.inr (Or.inl (by omega))
    have hI_nd : I.Nodup := hU_nd.filter _
    have hI_le2 : I.length ≤ 2 := by
      have := hI_nd.length_le_of_subset hI_sub
      simp only [List.length_cons, List.length_nil] at this; exact this
    have hUnion_eq : ([0, M] ++ U ++ Unew).length = R.length := by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hR_perm_union : R.Perm ([0, M] ++ U ++ Unew) := by
      apply nodup_perm_of_equiv hR_nd hUnion_nd
      intro y
      constructor
      · intro hy
        refine Classical.byContradiction fun hnm => ?_
        have hsub' : (y :: ([0, M] ++ U ++ Unew)) ⊆ R := by
          intro w hw; rw [List.mem_cons] at hw
          rcases hw with rfl | hw; exact hy; exact hUnion_sub hw
        have := (List.nodup_cons.mpr ⟨hnm, hUnion_nd⟩).length_le_of_subset hsub'
        simp only [List.length_cons] at this; omega
      · exact fun hy => hUnion_sub hy
    have hR_iff : ∀ y : Int, y ∈ R ↔ y = 0 ∨ y = M ∨ y ∈ U ∨ M - y ∈ U := by
      intro y
      rw [hR_perm_union.mem_iff]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        Unew, MU, List.mem_filter, List.mem_map, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      constructor
      · rintro (((rfl | rfl) | hyU) | ⟨⟨v, hv, hvy⟩, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl hyU))
        · exact Or.inr (Or.inr (Or.inr (show M - y = v by omega ▸ hv)))
      · rintro (rfl | rfl | hyU | hMyU)
        · exact Or.inl (Or.inl (Or.inl rfl))
        · exact Or.inl (Or.inl (Or.inr rfl))
        · exact Or.inl (Or.inr hyU)
        · by_cases hyU : y ∈ U
          · exact Or.inl (Or.inr hyU)
          · exact Or.inr ⟨⟨M - y, hMyU, by omega⟩, fun v hv hve => hyU (hve ▸ hv)⟩
    have hR_sym : R.Perm (R.map (fun y => M - y)) := by
      apply nodup_perm_of_equiv hR_nd (nodup_map_of_inj hR_nd (fun _ _ _ _ h => by omega))
      intro y
      rw [List.mem_map]
      constructor
      · intro hy
        refine ⟨M - y, ?_, by omega⟩
        rw [hR_iff] at hy ⊢
        rcases hy with rfl | rfl | h | h
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (Or.inr (by simpa [show M - (M - y) = y by omega] using h)))
        · exact Or.inr (Or.inr (Or.inl h))
      · rintro ⟨z, hz, rfl⟩
        rw [hR_iff] at hz ⊢
        rcases hz with rfl | rfl | h | h
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (Or.inr (by simpa [show M - (M - z) = z by omega] using h)))
        · exact Or.inr (Or.inr (Or.inl h))
    obtain ⟨hHlen, hRhi_perm, _⟩ := hbig_bij u huU hubig
    have hH_sym : H.Perm (H.map (fun y => (M - u) - y)) := by
      apply nodup_perm_of_equiv (hR_nd.filter _)
        (nodup_map_of_inj (hR_nd.filter _) (fun _ _ _ _ h => by omega))
      intro y
      rw [List.mem_map]
      have hmem_H : ∀ z, z ∈ H ↔ M - u - z ∈ H := by
        intro z
        constructor
        · intro hz
          obtain ⟨hzR, hzlt⟩ := List.mem_filter.mp hz
          have hzlt' : 2 * z < M := of_decide_eq_true hzlt
          have hMzR : M - z ∈ R :=
            hR_sym.mem_iff.mpr (List.mem_map.mpr ⟨z, hzR, rfl⟩)
          have hMz_hi : M - z ∈ Rhi :=
            List.mem_filter.mpr ⟨hMzR, decide_eq_true (by omega)⟩
          obtain ⟨w, hwH, hwu⟩ := List.mem_map.mp (hRhi_perm.mem_iff.mp hMz_hi)
          have : M - u - z = w := by omega
          rwa [this]
        · intro hz
          obtain ⟨hzR, hzlt⟩ := List.mem_filter.mp hz
          have hzlt' : 2 * (M - u - z) < M := of_decide_eq_true hzlt
          have hadd : u + (M - u - z) ∈ Rhi :=
            hRhi_perm.mem_iff.mpr (List.mem_map.mpr ⟨M - u - z, hz, rfl⟩)
          have hMzR : M - z ∈ R := by
            have h1 := (List.mem_filter.mp hadd).1
            rw [show u + (M - u - z) = M - z by omega] at h1
            exact h1
          have hzR' : z ∈ R :=
            hR_sym.mem_iff.mpr (List.mem_map.mpr ⟨M - z, hMzR, by omega⟩)
          have hMzgt : M < 2 * (M - z) := by
            have h1 := of_decide_eq_true (List.mem_filter.mp hadd).2
            omega
          exact List.mem_filter.mpr ⟨hzR', decide_eq_true (by omega)⟩
      constructor
      · intro hy; exact ⟨(M - u) - y, (hmem_H y).mp hy, by omega⟩
      · rintro ⟨w, hw, rfl⟩
        have h1 := (hmem_H ((M - u) - w)).mpr
        rw [show M - u - (M - u - w) = w by omega] at h1
        exact h1 hw
    exact ⟨u, huU, hubig, fun u' hu' hb => hbig_uniq u' hu' u huU hb hubig,
      hR_iff, hR_sym, hHlen, hR_split.trans (List.Perm.append_left H hRhi_perm), hH_sym⟩

end HalfBound.Boundary
