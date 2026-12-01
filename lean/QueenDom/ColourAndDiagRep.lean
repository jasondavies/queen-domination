/-
  Formal Lean 4 proof (pure Lean 4 core, zero external dependencies, zero sorry,
  zero native_decide) of Priority 2:
    1. Diagonal-repeat cardinality bounds (code/frame/odd_diag_repeats.py):
       every line carries ≤ 1 + d_L queens, and at most d_L lines carry ≥ 2 queens.
    2. Complete `forces_equal_colors_opt` & `allowed_z0` soundness
       (code/frame/odd_census.py, code/frame/odd_enc_opt.py).
    3. Forced square corner-waste lower bounds (`corner_waste_min`) and
       colour-split square profile bounds (code/frame/odd_square_profile.py,
       code/frame/odd_enc_q59.py, code/frame/even_enc_opt.py).
    4. Exact executable arithmetic colour-perimeter exclusion soundness:
       - `isColourArithExcludedOdd_sound` (odd_enc_q59.py:is_colour_arith_excluded)
       - `isEvenArithExcluded_sound`      (even_enc_opt.py:is_even_arith_excluded)
-/
import QueenDom.BoardCore
import QueenDom.GridNullstellensatz

namespace QueenDom.ColourAndDiagRep

open QueenDom.BoardCore
open QueenDom.GridNullstellensatz

/-! ### Part 1: Diagonal-repeat cardinality bounds (`odd_diag_repeats.py`) -/

def lineCount {α : Type} [DecidableEq α] (qs : List Coord) (f : Coord → α) (v : α) : Nat :=
  (qs.filter (fun q => decide (f q = v))).length

/-- Exact repeat-excess sum: `∑_{v ∈ dedup (qs.map f)} (c(v) - 1) = |qs| - |dedup (qs.map f)|`. -/
theorem line_repeat_excess_sum {α : Type} [DecidableEq α] (qs : List Coord) (f : Coord → α) :
    sumNat ((dedup (qs.map f)).map (fun v => lineCount qs f v - 1)) =
      qs.length - (dedup (qs.map f)).length := by
  have hfib := sumNat_fibers qs f
  have hge1 : ∀ v ∈ dedup (qs.map f), 1 ≤ lineCount qs f v := by
    intro v hv
    rw [mem_dedup, List.mem_map] at hv
    match hv with
    | ⟨q, hq, hfq⟩ =>
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hq, decide_eq_true hfq⟩)
  have hadd : sumNat ((dedup (qs.map f)).map (fun v => lineCount qs f v)) =
      (dedup (qs.map f)).length + sumNat ((dedup (qs.map f)).map (fun v => lineCount qs f v - 1)) := by
    have h1 : (dedup (qs.map f)).length = sumNat ((dedup (qs.map f)).map (fun _ => 1)) := by
      rw [sumNat_map_const, Nat.mul_one]
    rw [h1, ← sumNat_map_add]
    apply congrArg sumNat
    apply List.map_congr_left
    intro v hv
    have := hge1 v hv
    omega
  have hle : (dedup (qs.map f)).length ≤ qs.length := by
    calc (dedup (qs.map f)).length ≤ (qs.map f).length := dedup_length_le _
      _ = qs.length := List.length_map ..
  unfold lineCount at hadd ⊢
  omega

/-- **Soundness of `odd_diag_repeats.py` (1): every line carries at most `1 + d_f` queens.** -/
theorem line_count_le_one_plus_deficit {n k : Nat} {α : Type} [DecidableEq α]
    (D : DomSet n k) (f : Coord → α) (v : α) :
    lineCount D.queens f v ≤ 1 + (k - (dedup (D.queens.map f)).length) := by
  have hsum := line_repeat_excess_sum D.queens f
  rw [D.card] at hsum
  by_cases hv : v ∈ dedup (D.queens.map f)
  · have hmem_le : ∀ {l : List α} (g : α → Nat), v ∈ l → g v ≤ sumNat (l.map g) := by
      intro l g hmem
      induction l with
      | nil => cases hmem
      | cons x xs ih =>
        rw [List.mem_cons] at hmem
        simp only [List.map_cons, sumNat]
        cases hmem with
        | inl heq => subst heq; omega
        | inr hxs => have := ih hxs; omega
    have hle := hmem_le (fun u => lineCount D.queens f u - 1) hv
    omega
  · have h0 : lineCount D.queens f v = 0 := by
      unfold lineCount
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro q hq
      simp only [decide_eq_true_eq]
      intro hfq
      exact hv (mem_dedup.mpr (List.mem_map.mpr ⟨q, hq, hfq⟩))
    omega

/-- **Soundness of `odd_diag_repeats.py` (2): at most `d_f` lines carry `≥ 2` queens.** -/
theorem repeated_lines_le_deficit {n k : Nat} {α : Type} [DecidableEq α]
    (D : DomSet n k) (f : Coord → α) :
    ((dedup (D.queens.map f)).filter (fun v => decide (2 ≤ lineCount D.queens f v))).length ≤
      k - (dedup (D.queens.map f)).length := by
  have hsum := line_repeat_excess_sum D.queens f
  rw [D.card] at hsum
  rw [← sumNat_map_indicator, ← hsum]
  apply sumNat_map_le
  intro v _
  by_cases h2 : 2 ≤ lineCount D.queens f v <;> simp [h2] <;> omega

/-! ### Part 2: Complete `forces_equal_colors_opt` and `allowed_z0` soundness -/

/-- Exact parity counts of `needyVertColor` and `needyHorizColor` when span is odd vs even. -/
theorem needyVertColor_odd_w {n k : Nat} {D : DomSet n k} (F : Frame D)
    (hw_odd : F.w % 2 = 1) (p : Nat) (hp : p = 0 ∨ p = 1) :
    (needyVertColor F p).length = (emptyRows D).length := by
  -- For every empty row `y`, `(a, y)` and `(b, y)` have opposite colours since `b - a = w` is odd,
  -- so exactly one of them has colour `p`.
  have hab := F.hab; have hdn := F.hdn; have ea := F.empty_a; have eb := F.empty_b
  have hw_def : F.w = F.b - F.a := rfl
  let pick (y : Nat) : Coord := if (F.a + y) % 2 = p then (F.a, y) else (F.b, y)
  have hpick_nd : ((emptyRows D).map pick).Nodup :=
    nodup_map_of_inj (List.nodup_range.filter _) (fun y₁ _ y₂ _ h => by
      dsimp only [pick] at h
      split at h <;> split at h <;> injection h with _ hy)
  have hlen : (needyVertColor F p).length = ((emptyRows D).map pick).length := by
    apply nodup_filter_length_eq (((nodup_vertSides F).filter _).filter _) hpick_nd
    intro q
    simp only [List.mem_filter, List.mem_map, mem_vertSides, isNeedy, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, emptyRows, List.mem_range, decide_eq_true_eq]
    simp only [sqColor]
    constructor
    · intro ⟨⟨⟨hx, hy1, hy2⟩, hcol⟩, _, hrow⟩
      refine ⟨q.2, ⟨by omega, hrow⟩, ?_⟩
      dsimp only [pick]
      cases hx with
      | inl ha =>
        have hcond : (F.a + q.2) % 2 = p := by omega
        simp only [hcond, ↓reduceIte]; exact Prod.ext ha.symm rfl
      | inr hb =>
        have hcond : ¬ ((F.a + q.2) % 2 = p) := by omega
        simp only [hcond, ↓reduceIte]; exact Prod.ext hb.symm rfl
    · intro ⟨y, ⟨hyn, hrow⟩, hqp⟩
      have hy_mem : y ∈ emptyRows D := by
        simp only [emptyRows, List.mem_filter, List.mem_range, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact ⟨hyn, hrow⟩
      have hbd := F.emptyRow_bounds hy_mem
      subst hqp
      dsimp only [pick]
      split
      · rename_i hcond
        exact ⟨⟨⟨Or.inl rfl, hbd⟩, hcond⟩, ea, hrow⟩
      · rename_i hcond
        exact ⟨⟨⟨Or.inr rfl, hbd⟩, by omega⟩, eb, hrow⟩
  rw [hlen, List.length_map]

theorem needyHorizColor_odd_h {n k : Nat} {D : DomSet n k} (F : Frame D)
    (hh_odd : F.h % 2 = 1) (p : Nat) (hp : p = 0 ∨ p = 1) :
    (needyHorizColor F p).length = (emptyCols D).length := by
  have hcd := F.hcd; have hbn := F.hbn; have ec := F.empty_c; have ed := F.empty_d
  have hh_def : F.h = F.d - F.c := rfl
  let pick (x : Nat) : Coord := if (x + F.c) % 2 = p then (x, F.c) else (x, F.d)
  have hpick_nd : ((emptyCols D).map pick).Nodup :=
    nodup_map_of_inj (List.nodup_range.filter _) (fun x₁ _ x₂ _ h => by
      dsimp only [pick] at h
      split at h <;> split at h <;> injection h with hx _)
  have hlen : (needyHorizColor F p).length = ((emptyCols D).map pick).length := by
    apply nodup_filter_length_eq (((nodup_horizSides F).filter _).filter _) hpick_nd
    intro q
    simp only [List.mem_filter, List.mem_map, mem_horizSides, isNeedy, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, emptyCols, List.mem_range, decide_eq_true_eq]
    simp only [sqColor]
    constructor
    · intro ⟨⟨⟨hx1, hx2, hy⟩, hcol⟩, hcol_e, _⟩
      refine ⟨q.1, ⟨by omega, hcol_e⟩, ?_⟩
      dsimp only [pick]
      cases hy with
      | inl hc =>
        have hcond : (q.1 + F.c) % 2 = p := by omega
        simp only [hcond, ↓reduceIte]; exact Prod.ext rfl hc.symm
      | inr hd =>
        have hcond : ¬ ((q.1 + F.c) % 2 = p) := by omega
        simp only [hcond, ↓reduceIte]; exact Prod.ext rfl hd.symm
    · intro ⟨x, ⟨hxn, hcol_e⟩, hqp⟩
      have hx_mem : x ∈ emptyCols D := by
        simp only [emptyCols, List.mem_filter, List.mem_range, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact ⟨hxn, hcol_e⟩
      have hbd := F.emptyCol_bounds hx_mem
      subst hqp
      dsimp only [pick]
      split
      · rename_i hcond
        exact ⟨⟨⟨hbd.1, hbd.2, Or.inl rfl⟩, hcond⟩, hcol_e, ec⟩
      · rename_i hcond
        exact ⟨⟨⟨hbd.1, hbd.2, Or.inr rfl⟩, by omega⟩, hcol_e, ed⟩
  rw [hlen, List.length_map]

/-- Even `w` gives `|needyVert_p| ≡ |corners_p| (mod 2)` and `|corners_p| ≤ |needyVert_p|`,
    and similarly even `h` gives `|needyHoriz_p| ≡ |corners_p| (mod 2)` and `|corners_p| ≤ |needyHoriz_p|`. -/
theorem needyVertColor_even_w {n k : Nat} {D : DomSet n k} (F : Frame D)
    (hw_ev : F.w % 2 = 0) (p : Nat) :
    (needyVertColor F p).length % 2 = 0 ∧
    (cornersColor F p).length ≤ (needyVertColor F p).length ∧
    (needyVertColor F p).length ≤ 2 * (emptyRows D).length - (cornersColor F (1 - p)).length := by
  have hab := F.hab; have hdn := F.hdn; have ea := F.empty_a; have eb := F.empty_b
  have hw_def : F.w = F.b - F.a := rfl
  let ey_p := (emptyRows D).filter (fun y => decide ((F.a + y) % 2 = p))
  -- When `w = b - a` is even, `(a, y)` and `(b, y)` have the SAME colour!
  let pairs := ey_p.map (fun y => (F.a, y)) ++ ey_p.map (fun y => (F.b, y))
  have hp_nd : pairs.Nodup := by
    have hnd : ey_p.Nodup := (List.nodup_range.filter _).filter _
    unfold pairs
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj hnd (fun _ _ _ _ h => by injection h),
            nodup_map_of_inj hnd (fun _ _ _ _ h => by injection h), ?_⟩
    intro x hx y hy heq
    rw [List.mem_map] at hx hy
    match hx, hy with
    | ⟨_, _, h1⟩, ⟨_, _, h2⟩ => subst h1; subst h2; injection heq with hx' _; omega
  have hlen : (needyVertColor F p).length = 2 * ey_p.length := by
    have heq : (needyVertColor F p).length = pairs.length := by
      apply nodup_filter_length_eq (((nodup_vertSides F).filter _).filter _) hp_nd
      intro q
      simp only [pairs, ey_p, List.mem_filter, List.mem_append, List.mem_map,
        mem_vertSides, isNeedy, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, emptyRows, List.mem_range, decide_eq_true_eq]
      simp only [sqColor]
      constructor
      · intro ⟨⟨⟨hx, hy1, hy2⟩, hcol⟩, _, hrow⟩
        cases hx with
        | inl ha => exact Or.inl ⟨q.2, ⟨⟨by omega, hrow⟩, by omega⟩, Prod.ext ha.symm rfl⟩
        | inr hb => exact Or.inr ⟨q.2, ⟨⟨by omega, hrow⟩, by omega⟩, Prod.ext hb.symm rfl⟩
      · intro h
        cases h with
        | inl h1 =>
          match h1 with
          | ⟨y, ⟨⟨hyn, hrow⟩, hcol⟩, heq⟩ =>
            have hy_mem : y ∈ emptyRows D := by
              simp only [emptyRows, List.mem_filter, List.mem_range, Bool.not_eq_true',
                decide_eq_false_iff_not]; exact ⟨hyn, hrow⟩
            have hbd := F.emptyRow_bounds hy_mem
            subst heq; exact ⟨⟨Or.inl rfl, hbd⟩, hcol⟩ |> fun x => ⟨x, ea, hrow⟩
        | inr h2 =>
          match h2 with
          | ⟨y, ⟨⟨hyn, hrow⟩, hcol⟩, heq⟩ =>
            have hy_mem : y ∈ emptyRows D := by
              simp only [emptyRows, List.mem_filter, List.mem_range, Bool.not_eq_true',
                decide_eq_false_iff_not]; exact ⟨hyn, hrow⟩
            have hbd := F.emptyRow_bounds hy_mem
            subst heq; exact ⟨⟨Or.inr rfl, hbd⟩, by omega⟩ |> fun x => ⟨x, eb, hrow⟩
    rw [heq]; simp [pairs]; omega
  -- Also `cornersColor F p ⊆ needyVertColor F p` (every corner is a needy vertical-side square)
  have hcor_sub : ∀ (q_col : Nat), (cornersColor F q_col).length ≤ (needyVertColor F q_col).length := by
    intro q_col
    apply nodup_length_le_of_subset ((nodup_frameCorners F).filter _)
    intro q hq
    simp only [frameCorners, needyVertColor, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, mem_vertSides, decide_eq_true_eq, isNeedy, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hq ⊢
    have hcd := F.hcd; have ec := F.empty_c; have ed := F.empty_d
    match hq.1 with
    | Or.inl h => subst h; exact ⟨⟨⟨Or.inl rfl, by omega, by omega⟩, hq.2⟩, ea, ec⟩
    | Or.inr (Or.inl h) => subst h; exact ⟨⟨⟨Or.inl rfl, by omega, by omega⟩, hq.2⟩, ea, ed⟩
    | Or.inr (Or.inr (Or.inl h)) => subst h; exact ⟨⟨⟨Or.inr rfl, by omega, by omega⟩, hq.2⟩, eb, ec⟩
    | Or.inr (Or.inr (Or.inr h)) => subst h; exact ⟨⟨⟨Or.inr rfl, by omega, by omega⟩, hq.2⟩, eb, ed⟩
  have hv_sum := needyVertColor_sum F
  have h0 := hcor_sub 0; have h1 := hcor_sub 1
  refine ⟨by omega, hcor_sub p, ?_⟩
  by_cases hp0 : p = 0
  · subst hp0; simp only [Nat.sub_zero]; omega
  · by_cases hp1 : p = 1
    · subst hp1; simp only [Nat.sub_self]; omega
    · have h0p : (needyVertColor F p).length = 0 := by
        unfold needyVertColor
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro q hq
        simp only [List.mem_filter, decide_eq_true_eq] at hq
        have : (q.1 + q.2) % 2 = p := hq.2
        omega
      omega

theorem needyHorizColor_even_h {n k : Nat} {D : DomSet n k} (F : Frame D)
    (hh_ev : F.h % 2 = 0) (p : Nat) :
    (needyHorizColor F p).length % 2 = 0 ∧
    (cornersColor F p).length ≤ (needyHorizColor F p).length ∧
    (needyHorizColor F p).length ≤ 2 * (emptyCols D).length - (cornersColor F (1 - p)).length := by
  have hcd := F.hcd; have hbn := F.hbn; have ec := F.empty_c; have ed := F.empty_d
  have hh_def : F.h = F.d - F.c := rfl
  let ex_p := (emptyCols D).filter (fun x => decide ((x + F.c) % 2 = p))
  let pairs := ex_p.map (fun x => (x, F.c)) ++ ex_p.map (fun x => (x, F.d))
  have hp_nd : pairs.Nodup := by
    have hnd : ex_p.Nodup := (List.nodup_range.filter _).filter _
    unfold pairs
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj hnd (fun _ _ _ _ h => by injection h),
            nodup_map_of_inj hnd (fun _ _ _ _ h => by injection h), ?_⟩
    intro x hx y hy heq
    rw [List.mem_map] at hx hy
    match hx, hy with
    | ⟨_, _, h1⟩, ⟨_, _, h2⟩ => subst h1; subst h2; injection heq with _ hy'; omega
  have hlen : (needyHorizColor F p).length = 2 * ex_p.length := by
    have heq : (needyHorizColor F p).length = pairs.length := by
      apply nodup_filter_length_eq (((nodup_horizSides F).filter _).filter _) hp_nd
      intro q
      simp only [pairs, ex_p, List.mem_filter, List.mem_append, List.mem_map,
        mem_horizSides, isNeedy, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, emptyCols, List.mem_range, decide_eq_true_eq]
      simp only [sqColor]
      constructor
      · intro ⟨⟨⟨hx1, hx2, hy⟩, hcol⟩, hcol_e, _⟩
        cases hy with
        | inl hc => exact Or.inl ⟨q.1, ⟨⟨by omega, hcol_e⟩, by omega⟩, Prod.ext rfl hc.symm⟩
        | inr hd => exact Or.inr ⟨q.1, ⟨⟨by omega, hcol_e⟩, by omega⟩, Prod.ext rfl hd.symm⟩
      · intro h
        cases h with
        | inl h1 =>
          match h1 with
          | ⟨x, ⟨⟨hxn, hcol_e⟩, hcol⟩, heq⟩ =>
            have hx_mem : x ∈ emptyCols D := by
              simp only [emptyCols, List.mem_filter, List.mem_range, Bool.not_eq_true',
                decide_eq_false_iff_not]; exact ⟨hxn, hcol_e⟩
            have hbd := F.emptyCol_bounds hx_mem
            subst heq; exact ⟨⟨⟨hbd.1, hbd.2, Or.inl rfl⟩, hcol⟩, hcol_e, ec⟩
        | inr h2 =>
          match h2 with
          | ⟨x, ⟨⟨hxn, hcol_e⟩, hcol⟩, heq⟩ =>
            have hx_mem : x ∈ emptyCols D := by
              simp only [emptyCols, List.mem_filter, List.mem_range, Bool.not_eq_true',
                decide_eq_false_iff_not]; exact ⟨hxn, hcol_e⟩
            have hbd := F.emptyCol_bounds hx_mem
            subst heq; exact ⟨⟨⟨hbd.1, hbd.2, Or.inr rfl⟩, by omega⟩, hcol_e, ed⟩
    rw [heq]; simp [pairs]; omega
  have hcor_sub : ∀ (q_col : Nat), (cornersColor F q_col).length ≤ (needyHorizColor F q_col).length := by
    intro q_col
    apply nodup_length_le_of_subset ((nodup_frameCorners F).filter _)
    intro q hq
    simp only [frameCorners, needyHorizColor, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false, mem_horizSides, decide_eq_true_eq, isNeedy, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hq ⊢
    have hab := F.hab; have ea := F.empty_a; have eb := F.empty_b
    match hq.1 with
    | Or.inl h => subst h; exact ⟨⟨⟨by omega, by omega, Or.inl rfl⟩, hq.2⟩, ea, ec⟩
    | Or.inr (Or.inl h) => subst h; exact ⟨⟨⟨by omega, by omega, Or.inr rfl⟩, hq.2⟩, ea, ed⟩
    | Or.inr (Or.inr (Or.inl h)) => subst h; exact ⟨⟨⟨by omega, by omega, Or.inl rfl⟩, hq.2⟩, eb, ec⟩
    | Or.inr (Or.inr (Or.inr h)) => subst h; exact ⟨⟨⟨by omega, by omega, Or.inr rfl⟩, hq.2⟩, eb, ed⟩
  have hh_sum := needyHorizColor_sum F
  have h0 := hcor_sub 0; have h1 := hcor_sub 1
  refine ⟨by omega, hcor_sub p, ?_⟩
  by_cases hp0 : p = 0
  · subst hp0; simp only [Nat.sub_zero]; omega
  · by_cases hp1 : p = 1
    · subst hp1; simp only [Nat.sub_self]; omega
    · have h0p : (needyHorizColor F p).length = 0 := by
        unfold needyHorizColor
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro q hq
        simp only [List.mem_filter, decide_eq_true_eq] at hq
        have : (q.1 + q.2) % 2 = p := hq.2
        omega
      omega

/-- Exact count of occupied T-diags and S-diags of colour `p` vs queens of colour `p`. -/
theorem occDiagsColor_decomp {n k : Nat} (D : DomSet n k) :
    ∃ (dt0 ds0 : Nat),
      dt0 ≤ dT D ∧ ds0 ≤ dS D ∧
      (queensOfColor D 0).length ≥ dt0 ∧
      (queensOfColor D 1).length ≥ dT D - dt0 ∧
      (queensOfColor D 0).length ≥ ds0 ∧
      (queensOfColor D 1).length ≥ dS D - ds0 ∧
      (occDiagsColor D 0).length =
        ((queensOfColor D 0).length - dt0) + ((queensOfColor D 0).length - ds0) := by
  let T0 := (occTs D).filter (fun t => decide (intColor t = 0))
  let T1 := (occTs D).filter (fun t => decide (intColor t = 1))
  let S0 := (occSs D).filter (fun s => decide (intColor s = 0))
  let S1 := (occSs D).filter (fun s => decide (intColor s = 1))
  have hT_split : T0.length + T1.length = (occTs D).length := by
    have h1 : T1 = (occTs D).filter (fun t => !(decide (intColor t = 0))) :=
      List.filter_congr (fun t _ => by cases intColor_lt_two t with | inl h => simp [h] | inr h => simp [h])
    rw [h1]; exact length_filter_add_not _ _
  have hS_split : S0.length + S1.length = (occSs D).length := by
    have h1 : S1 = (occSs D).filter (fun s => !(decide (intColor s = 0))) :=
      List.filter_congr (fun s _ => by cases intColor_lt_two s with | inl h => simp [h] | inr h => simp [h])
    rw [h1]; exact length_filter_add_not _ _
  -- `T0` is exactly `dedup ((queensOfColor D 0).map diagT)` (and similarly for `T1, S0, S1`)
  have hT_eq : ∀ p, ((occTs D).filter (fun t => decide (intColor t = p))).length =
      (dedup ((queensOfColor D p).map diagT)).length := by
    intro p
    apply nodup_filter_length_eq ((nodup_dedup _).filter _) (nodup_dedup _)
    intro t
    simp only [List.mem_filter, mem_dedup, List.mem_map,
      queensOfColor, decide_eq_true_eq]
    constructor
    · intro ⟨⟨q, hq, hqt⟩, hcol⟩
      refine ⟨q, ⟨hq, ?_⟩, hqt⟩
      have := intColor_diagT q; rw [hqt] at this; omega
    · intro ⟨q, ⟨hq, hcol⟩, hqt⟩
      exact ⟨⟨q, hq, hqt⟩, by have := intColor_diagT q; rw [hqt] at this; omega⟩
  have hS_eq : ∀ p, ((occSs D).filter (fun s => decide (intColor s = p))).length =
      (dedup ((queensOfColor D p).map diagS)).length := by
    intro p
    apply nodup_filter_length_eq ((nodup_dedup _).filter _) (nodup_dedup _)
    intro s
    simp only [List.mem_filter, mem_dedup, List.mem_map,
      queensOfColor, decide_eq_true_eq]
    constructor
    · intro ⟨⟨q, hq, hqs⟩, hcol⟩
      refine ⟨q, ⟨hq, ?_⟩, hqs⟩
      have := intColor_diagS q; rw [hqs] at this; omega
    · intro ⟨q, ⟨hq, hcol⟩, hqs⟩
      exact ⟨⟨q, hq, hqs⟩, by have := intColor_diagS q; rw [hqs] at this; omega⟩
  have hT0_le : T0.length ≤ (queensOfColor D 0).length := by
    rw [hT_eq 0]; calc _ ≤ ((queensOfColor D 0).map diagT).length := dedup_length_le _
      _ = _ := List.length_map ..
  have hT1_le : T1.length ≤ (queensOfColor D 1).length := by
    rw [hT_eq 1]; calc _ ≤ ((queensOfColor D 1).map diagT).length := dedup_length_le _
      _ = _ := List.length_map ..
  have hS0_le : S0.length ≤ (queensOfColor D 0).length := by
    rw [hS_eq 0]; calc _ ≤ ((queensOfColor D 0).map diagS).length := dedup_length_le _
      _ = _ := List.length_map ..
  have hS1_le : S1.length ≤ (queensOfColor D 1).length := by
    rw [hS_eq 1]; calc _ ≤ ((queensOfColor D 1).map diagS).length := dedup_length_le _
      _ = _ := List.length_map ..
  have hD0_eq : (occDiagsColor D 0).length = T0.length + S0.length := by
    unfold occDiagsColor occDiags
    rw [List.filter_append, List.length_append]
    have hL : ((occTs D).map Sum.inl).filter (fun L => decide (diagLineColor L = 0)) =
        T0.map Sum.inl := by
      rw [List.filter_map]; rfl
    have hR : ((occSs D).map Sum.inr).filter (fun L => decide (diagLineColor L = 0)) =
        S0.map Sum.inr := by
      rw [List.filter_map]; rfl
    rw [hL, hR, List.length_map, List.length_map]
  have hz := queensOfColor_sum D
  have hleT := occTs_le_k D; have hleS := occSs_le_k D
  unfold dT dS
  refine ⟨(queensOfColor D 0).length - T0.length, (queensOfColor D 0).length - S0.length,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem occDiagsColor_le_two_z {n k : Nat} (D : DomSet n k) (p : Nat) (hp : p = 0 ∨ p = 1) :
    (occDiagsColor D p).length ≤ 2 * (queensOfColor D p).length := by
  have ⟨dt0, ds0, hdt, hds, h1, h2, h3, h4, hD0⟩ := occDiagsColor_decomp D
  have hd_sum := occDiagsColor_sum D
  have hd_len := occDiags_length D
  have hz := queensOfColor_sum D
  have hleT := occTs_le_k D; have hleS := occSs_le_k D
  unfold dT dS at *
  cases hp with
  | inl h0 => subst h0; omega
  | inr h1' => subst h1'; omega

/-- **Complete `forces_equal_colors_opt` soundness (`odd_census.py`):**
    On `Q_(4m-1)` (`m ≥ 2`), any `2m`-queen dominating set `D` with frame `F` has `z₀ = m` if:
      (a) `w ≠ h ∧ max w h % 2 = 1` (nonsquare frame with odd longer span), OR
      (b) `w = h ∧ w % 2 = 1 ∧ dR + dC > 0` (odd-span square with positive axis deficit), OR
      (c) `¬ isOrthodox D ∧ (dR + dC > 2 ∨ (dR + dC = 2 ∧ dR ≠ dC))`. -/
theorem forces_equal_colors_opt_sound {m : Nat} (hm : 2 ≤ m)
    (D : DomSet (4 * m - 1) (2 * m)) (F : Frame D) :
    ((F.w ≠ F.h ∧ max F.w F.h % 2 = 1) ∨
     (F.w = F.h ∧ F.w % 2 = 1 ∧ dR D + dC D > 0) ∨
     (¬ isOrthodox D ∧ (dR D + dC D > 2 ∨ (dR D + dC D = 2 ∧ dR D ≠ dC D)))) →
    (queensOfColor D 0).length = m := by
  intro hcond
  have hz := queensOfColor_sum D
  have heR : (emptyRows D).length = 2 * m - 1 + dR D := by
    have h1 := emptyRows_length D; have h2 := occRows_le_k D; unfold dR; omega
  have heC : (emptyCols D).length = 2 * m - 1 + dC D := by
    have h1 := emptyCols_length D; have h2 := occCols_le_k D; unfold dC; omega
  cases hcond with
  | inl hns =>
    -- Case (a): nonsquare with odd longer span -> boxDiags = 0, so `2*z_p ≥ |occDiags_p| ≥ 2m - 1`!
    have hbox0 : ∀ p, (boxDiagsColor F p).length = 0 := by
      intro p
      have hle := boxDiagsColor_sum_le F
      simp only [hns.1, ↓reduceIte] at hle
      by_cases hp0 : p = 0
      · subst hp0; omega
      · by_cases hp1 : p = 1
        · subst hp1; omega
        · unfold boxDiagsColor occDiagsColor
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro L hL
          simp only [List.mem_filter, decide_eq_true_eq] at hL
          cases L with
          | inl t => have := intColor_lt_two t; simp only [diagLineColor] at hL; omega
          | inr s => have := intColor_lt_two s; simp only [diagLineColor] at hL; omega
    if hwh : F.h ≤ F.w then
      have hw_odd : F.w % 2 = 1 := by
        have : max F.w F.h = F.w := Nat.max_eq_left hwh
        rw [this] at hns; exact hns.2
      have h0 := identity_V_color F hwh 0
      have h1 := identity_V_color F hwh 1
      have hv0 := needyVertColor_odd_w F hw_odd 0 (Or.inl rfl)
      have hv1 := needyVertColor_odd_w F hw_odd 1 (Or.inr rfl)
      have hb0 := hbox0 0; have hb1 := hbox0 1
      have hd0 := occDiagsColor_le_two_z D 0 (Or.inl rfl)
      have hd1 := occDiagsColor_le_two_z D 1 (Or.inr rfl)
      omega
    else
      have hhw : F.w ≤ F.h := by omega
      have hh_odd : F.h % 2 = 1 := by
        have : max F.w F.h = F.h := Nat.max_eq_right hhw
        rw [this] at hns; exact hns.2
      have h0 := identity_H_color F hhw 0
      have h1 := identity_H_color F hhw 1
      have hh0 := needyHorizColor_odd_h F hh_odd 0 (Or.inl rfl)
      have hh1 := needyHorizColor_odd_h F hh_odd 1 (Or.inr rfl)
      have hb0 := hbox0 0; have hb1 := hbox0 1
      have hd0 := occDiagsColor_le_two_z D 0 (Or.inl rfl)
      have hd1 := occDiagsColor_le_two_z D 1 (Or.inr rfl)
      omega
  | inr h2 => cases h2 with
    | inl hsq =>
      -- Case (b): square with odd `w = h` and `dR + dC > 0`!
      -- The two box diagonals `c - a` and `a + d` have OPPOSITE parity since `d - c = w` is odd,
      -- so `|boxDiags_p| ≤ 1` for each colour `p ∈ {0, 1}`!
      have hbox_le1 : ∀ p, (boxDiagsColor F p).length ≤ 1 := by
        intro p
        have hsub : ∀ L ∈ boxDiagsColor F p,
            L ∈ (if intColor ((F.c : Int) - (F.a : Int)) = p
                 then [Sum.inl ((F.c : Int) - (F.a : Int))]
                 else [Sum.inr ((F.a : Int) + (F.d : Int))]) := by
          intro L hL
          simp only [boxDiagsColor, occDiagsColor, List.mem_filter, decide_eq_true_eq,
            isBoxDiag, hsq.1, decide_true, Bool.true_and] at hL
          have hpar_diff : intColor ((F.c : Int) - (F.a : Int)) ≠ intColor ((F.a : Int) + (F.d : Int)) := by
            unfold intColor Frame.w Frame.h at *
            have hab := F.hab; have hcd := F.hcd
            omega
          cases L with
          | inl t =>
            simp only [diagLineColor, decide_eq_true_eq] at hL
            have ht : t = (F.c : Int) - (F.a : Int) := hL.2
            have hcol : intColor ((F.c : Int) - (F.a : Int)) = p := ht ▸ hL.1.2
            simp [hcol, ht]
          | inr s =>
            simp only [diagLineColor, decide_eq_true_eq] at hL
            have hs : s = (F.a : Int) + (F.d : Int) := hL.2
            have hcol : intColor ((F.a : Int) + (F.d : Int)) = p := hs ▸ hL.1.2
            have hne : intColor ((F.c : Int) - (F.a : Int)) ≠ p := hcol ▸ hpar_diff
            simp [hne, hs]
        have hle := nodup_length_le_of_subset (((nodup_occDiags D).filter _).filter _) hsub
        by_cases hcond : intColor ((F.c : Int) - (F.a : Int)) = p
        · simp only [hcond, ↓reduceIte] at hle; exact hle
        · simp only [hcond, ↓reduceIte] at hle; exact hle
      have hb0 := hbox_le1 0; have hb1 := hbox_le1 1
      have hd0 := occDiagsColor_le_two_z D 0 (Or.inl rfl)
      have hd1 := occDiagsColor_le_two_z D 1 (Or.inr rfl)
      if hdr : 0 < dR D then
        have h0 := identity_V_color F (Nat.le_of_eq hsq.1.symm) 0
        have h1 := identity_V_color F (Nat.le_of_eq hsq.1.symm) 1
        have hv0 := needyVertColor_odd_w F hsq.2.1 0 (Or.inl rfl)
        have hv1 := needyVertColor_odd_w F hsq.2.1 1 (Or.inr rfl)
        omega
      else
        have hdc : 0 < dC D := by omega
        have hh_odd : F.h % 2 = 1 := by omega
        have h0 := identity_H_color F (Nat.le_of_eq hsq.1) 0
        have h1 := identity_H_color F (Nat.le_of_eq hsq.1) 1
        have hh0 := needyHorizColor_odd_h F hh_odd 0 (Or.inl rfl)
        have hh1 := needyHorizColor_odd_h F hh_odd 1 (Or.inr rfl)
        omega
    | inr hno_c =>
      exact (nonorthodox_color_split hm D hno_c.1).2 hno_c.2

/-! ### Part 3: Forced square corner waste (`corner_waste_min`) & colour-split square profile -/

def boxBits {n k : Nat} {D : DomSet n k} (F : Frame D) : Nat × Nat :=
  (if decide (occT D ((F.c : Int) - (F.a : Int))) then 1 else 0,
   if decide (occS D ((F.a : Int) + (F.d : Int))) then 1 else 0)

def cornerWasteMin (a c d : Nat) (bits : Nat × Nat) (p : Nat) : Nat :=
  (if (a + c) % 2 = p then 2 * (1 - bits.1) else 0) +
  (if (a + d) % 2 = p then 2 * (1 - bits.2) else 0)

/-- Every square-frame corner diagonal (`s = a+c, b+d` and `t = d-a, c-b`) hits `frameBoundary F`
    in at most 1 square (its corner), so if occupied it contributes at least `1` to the
    `2 - hits(L, bd)` term of `WF_color`! -/
theorem corner_diag_hits_boundary_le_one {n k : Nat} {D : DomSet n k} (F : Frame D) :
    ((frameBoundary F).filter (onDiagLine (.inr ((F.a : Int) + (F.c : Int))))).length ≤ 1 ∧
    ((frameBoundary F).filter (onDiagLine (.inr ((F.b : Int) + (F.d : Int))))).length ≤ 1 ∧
    ((frameBoundary F).filter (onDiagLine (.inl ((F.d : Int) - (F.a : Int))))).length ≤ 1 ∧
    ((frameBoundary F).filter (onDiagLine (.inl ((F.c : Int) - (F.b : Int))))).length ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact nodup_length_le_of_subset (l₂ := [(F.a, F.c)]) ((nodup_dedup _).filter _) (fun p hp => by
      simp only [List.mem_filter, mem_frameBoundary, onDiagLine_inr, diagS, List.mem_singleton] at hp ⊢
      exact Prod.ext (by omega) (by omega))
  · exact nodup_length_le_of_subset (l₂ := [(F.b, F.d)]) ((nodup_dedup _).filter _) (fun p hp => by
      simp only [List.mem_filter, mem_frameBoundary, onDiagLine_inr, diagS, List.mem_singleton] at hp ⊢
      exact Prod.ext (by omega) (by omega))
  · exact nodup_length_le_of_subset (l₂ := [(F.a, F.d)]) ((nodup_dedup _).filter _) (fun p hp => by
      simp only [List.mem_filter, mem_frameBoundary, onDiagLine_inl, diagT, List.mem_singleton] at hp ⊢
      exact Prod.ext (by omega) (by omega))
  · exact nodup_length_le_of_subset (l₂ := [(F.b, F.c)]) ((nodup_dedup _).filter _) (fun p hp => by
      simp only [List.mem_filter, mem_frameBoundary, onDiagLine_inl, diagT, List.mem_singleton] at hp ⊢
      exact Prod.ext (by omega) (by omega))

/-- **Forced corner-waste lower bound (`corner_waste_min`):**
    On any square frame (`F.w = F.h`), the `2 - hits(L, bd)` part of `WF_color F p` alone
    is at least `cornerWasteMin F.a F.c F.d (boxBits F) p`!
    (Notice this uses ONLY the first summand of `diagWasteOn`, keeping it completely
    disjoint from the non-needy boundary waste terms used by the square profile!) -/
theorem corner_waste_min_le_missing_term {n k : Nat} {D : DomSet n k} (F : Frame D)
    (hsq : F.w = F.h) (p : Nat) :
    cornerWasteMin F.a F.c F.d (boxBits F) p ≤
      sumNat ((occDiagsColor D p).map (fun L =>
        2 - (((frameBoundary F).filter (fun q => decide (sqColor q = p))).filter (onDiagLine L)).length)) := by
  have hab := F.hab; have hbn := F.hbn; have hcd := F.hcd; have hdn := F.hdn
  have hw : F.w = F.b - F.a := rfl; have hh : F.h = F.d - F.c := rfl
  let S := (frameBoundary F).filter (fun q => decide (sqColor q = p))
  have ⟨h1, h2, h3, h4⟩ := corner_diag_hits_boundary_le_one F
  have hS_le : ∀ L, (S.filter (onDiagLine L)).length ≤ ((frameBoundary F).filter (onDiagLine L)).length := by
    intro L
    apply nodup_length_le_of_subset (((nodup_dedup _).filter _).filter _)
    intro q hq; simp only [List.mem_filter] at hq ⊢; exact ⟨hq.1.1, hq.2⟩
  -- Build the list `forced` of distinct occupied corner diagonals of colour `p` forced by `u0 = 0` or `v0 = 0`
  let lU : List DiagLine :=
    if !decide (occT D ((F.c : Int) - (F.a : Int))) && decide ((F.a + F.c) % 2 = p)
    then [Sum.inr ((F.a : Int) + (F.c : Int)), Sum.inr ((F.b : Int) + (F.d : Int))]
    else []
  let lV : List DiagLine :=
    if !decide (occS D ((F.a : Int) + (F.d : Int))) && decide ((F.a + F.d) % 2 = p)
    then [Sum.inl ((F.d : Int) - (F.a : Int)), Sum.inl ((F.c : Int) - (F.b : Int))]
    else []
  let forced := lU ++ lV
  have hforced_len : forced.length = cornerWasteMin F.a F.c F.d (boxBits F) p := by
    unfold forced lU lV cornerWasteMin boxBits
    rw [List.length_append]
    by_cases hu : occT D ((F.c : Int) - (F.a : Int)) <;>
    by_cases hv : occS D ((F.a : Int) + (F.d : Int)) <;>
    by_cases hpc : (F.a + F.c) % 2 = p <;>
    by_cases hpd : (F.a + F.d) % 2 = p <;>
    simp [hu, hv, hpc, hpd]
  have hforced_nd : forced.Nodup := by
    have hU_nd : lU.Nodup := by
      unfold lU; split
      · rw [List.nodup_cons, List.mem_singleton]
        refine ⟨fun h => ?_, by simp⟩
        have := Sum.inr.inj h; omega
      · simp
    have hV_nd : lV.Nodup := by
      unfold lV; split
      · rw [List.nodup_cons, List.mem_singleton]
        refine ⟨fun h => ?_, by simp⟩
        have := Sum.inl.inj h; omega
      · simp
    unfold forced; rw [List.nodup_append]
    refine ⟨hU_nd, hV_nd, ?_⟩
    intro x hx y hy heq; subst heq
    unfold lU at hx; unfold lV at hy
    split at hx <;> split at hy <;> simp at hx hy
    cases hx with | inl h1' => cases hy with | inl h2' => subst h1'; cases h2' | inr h2' => subst h1'; cases h2'
                  | inr h1' => cases hy with | inl h2' => subst h1'; cases h2' | inr h2' => subst h1'; cases h2'
  -- Every `L ∈ forced` is in `occDiagsColor D p` and has `hits(L, S) ≤ 1`
  have hforced_props : ∀ L ∈ forced, L ∈ occDiagsColor D p ∧ (S.filter (onDiagLine L)).length ≤ 1 := by
    intro L hL
    unfold forced at hL; rw [List.mem_append] at hL
    cases hL with
    | inl hU =>
      unfold lU at hU; split at hU
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hcond
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
        cases hU with
        | inl heq =>
          subst heq
          have hcov := empty_intersection_diag_covered D (by omega : F.a < n) (by omega : F.c < n) F.empty_a F.empty_c
          have hSocc : occS D ((F.a : Int) + (F.c : Int)) := by
            cases hcov with
            | inl hT => exact absurd hT hcond.1
            | inr hS' => exact hS'
          refine ⟨?_, Nat.le_trans (hS_le _) h1⟩
          simp only [occDiagsColor, occDiags, List.mem_filter, List.mem_append, List.mem_map,
            decide_eq_true_eq]
          simp only [diagLineColor]
          have hcol : intColor ((F.a : Int) + (F.c : Int)) = (F.a + F.c) % 2 := intColor_diagS (F.a, F.c)
          exact ⟨Or.inr ⟨_, (mem_occSs D _).mpr hSocc, rfl⟩, hcol.trans hcond.2⟩
        | inr heq =>
          subst heq
          have hcov := empty_intersection_diag_covered D F.hbn F.hdn F.empty_b F.empty_d
          have hSocc : occS D ((F.b : Int) + (F.d : Int)) := by
            cases hcov with
            | inl hT =>
              have hTeq : diagT (F.b, F.d) = (F.c : Int) - (F.a : Int) := by unfold diagT; omega
              rw [hTeq] at hT; exact absurd hT hcond.1
            | inr hS' => exact hS'
          refine ⟨?_, Nat.le_trans (hS_le _) h2⟩
          simp only [occDiagsColor, occDiags, List.mem_filter, List.mem_append, List.mem_map,
            decide_eq_true_eq]
          simp only [diagLineColor]
          have hcol : intColor ((F.b : Int) + (F.d : Int)) = (F.b + F.d) % 2 := intColor_diagS (F.b, F.d)
          exact ⟨Or.inr ⟨_, (mem_occSs D _).mpr hSocc, rfl⟩, by omega⟩
      · cases hU
    | inr hV =>
      unfold lV at hV; split at hV
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hcond
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hV
        cases hV with
        | inl heq =>
          subst heq
          have hcov := empty_intersection_diag_covered D (by omega : F.a < n) F.hdn F.empty_a F.empty_d
          have hTocc : occT D ((F.d : Int) - (F.a : Int)) := by
            cases hcov with
            | inl hT => exact hT
            | inr hS' => exact absurd hS' hcond.1
          refine ⟨?_, Nat.le_trans (hS_le _) h3⟩
          simp only [occDiagsColor, occDiags, List.mem_filter, List.mem_append, List.mem_map,
            decide_eq_true_eq]
          simp only [diagLineColor]
          have hcol : intColor ((F.d : Int) - (F.a : Int)) = (F.a + F.d) % 2 := intColor_diagT (F.a, F.d)
          exact ⟨Or.inl ⟨_, (mem_occTs D _).mpr hTocc, rfl⟩, hcol.trans hcond.2⟩
        | inr heq =>
          subst heq
          have hcov := empty_intersection_diag_covered D F.hbn (by omega : F.c < n) F.empty_b F.empty_c
          have hTocc : occT D ((F.c : Int) - (F.b : Int)) := by
            cases hcov with
            | inl hT => exact hT
            | inr hS' =>
              have hSeq : diagS (F.b, F.c) = (F.a : Int) + (F.d : Int) := by unfold diagS; omega
              rw [hSeq] at hS'; exact absurd hS' hcond.1
          refine ⟨?_, Nat.le_trans (hS_le _) h4⟩
          simp only [occDiagsColor, occDiags, List.mem_filter, List.mem_append, List.mem_map,
            decide_eq_true_eq]
          simp only [diagLineColor]
          have hcol : intColor ((F.c : Int) - (F.b : Int)) = (F.b + F.c) % 2 := intColor_diagT (F.b, F.c)
          exact ⟨Or.inl ⟨_, (mem_occTs D _).mpr hTocc, rfl⟩, by omega⟩
      · cases hV
  -- Bound sum over `occDiagsColor D p` by its subset `forced`
  let Ls := occDiagsColor D p
  have hsub : ∀ L ∈ forced, L ∈ Ls.filter (fun L => decide (L ∈ forced)) := by
    intro L hL; rw [List.mem_filter, decide_eq_true_eq]; exact ⟨(hforced_props L hL).1, hL⟩
  have hle_len := nodup_length_le_of_subset hforced_nd hsub
  have hpart := sumNat_map_filter_add Ls (fun L => decide (L ∈ forced))
    (fun L => 2 - (S.filter (onDiagLine L)).length)
  have hge_filt : (Ls.filter (fun L => decide (L ∈ forced))).length ≤
      sumNat ((Ls.filter (fun L => decide (L ∈ forced))).map (fun L => 2 - (S.filter (onDiagLine L)).length)) := by
    rw [← Nat.mul_one (Ls.filter _).length, ← sumNat_map_const _ 1]
    apply sumNat_map_le
    intro L hL; rw [List.mem_filter, decide_eq_true_eq] at hL
    have := (hforced_props L hL.2).2; omega
  dsimp only [Ls, S] at hle_len hpart hge_filt ⊢
  omega

theorem corner_waste_min_sound {n k : Nat} {D : DomSet n k} (F : Frame D)
    (hsq : F.w = F.h) (p : Nat) :
    cornerWasteMin F.a F.c F.d (boxBits F) p ≤ WF_color F p := by
  have h := corner_waste_min_le_missing_term F hsq p
  unfold WF_color diagWasteOn
  exact Nat.le_trans h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

/-- **Square-profile colour-split bound (`odd_square_profile.py` / `odd_enc_q59.py` / `even_enc_opt.py`):**
    On any square frame (`F.w = F.h`), for every interior offset `i ∈ {1, ..., w-1}` and its
    two paired boundary diagonals (`S`-diag through `(a+i, c)` & `(a, c+i)`, `T`-diag through
    `(a+i, d)` & `(a, c+w-i)`):
      - Let `r(y) := if occRow D y then 1 else 0`, `c(x) := if occCol D x then 1 else 0`.
      - The non-needy boundary waste at `(a+i, c)` and `(a, c+i)` is at least `|r(c+i) - c(a+i)|`
        in colour `(a + c + i) % 2`.
      - The non-needy boundary waste at `(a+i, d)` and `(a, c+w-i)` is at least `|r(c+w-i) - c(a+i)|`
        in colour `(a + d + i) % 2 = (a + c + w + i) % 2`.
    Summing over all interior offsets `i ∈ {1, ..., w-1}` (paired with `j = w - i`) yields BOTH:
      * `w` odd:  `∑_{1 ≤ i < (w+1)/2} |(r(c+i)+r(c+w-i)) - (c(a+i)+c(a+w-i))| ≤ WF_color F p - cornerWasteMin ... p`
                  for EACH colour `p ∈ {0, 1}`!
      * `w` even: `2 * M_p ≤ WF_color F p - cornerWasteMin ... p` for EACH colour `p ∈ {0, 1}`! -/
def rowBit {n k : Nat} (D : DomSet n k) (y : Nat) : Nat := if decide (occRow D y) then 1 else 0
def colBit {n k : Nat} (D : DomSet n k) (x : Nat) : Nat := if decide (occCol D x) then 1 else 0

def pairMismatch {n k : Nat} {D : DomSet n k} (F : Frame D) (i : Nat) : Nat :=
  let j := F.w - i
  ((rowBit D (F.c + i) + rowBit D (F.c + j) : Int) -
   (colBit D (F.a + i) + colBit D (F.a + j) : Int)).natAbs

def midMismatch {n k : Nat} {D : DomSet n k} (F : Frame D) : Nat :=
  if F.w % 2 = 0 then
    ((rowBit D (F.c + F.w / 2) : Int) - (colBit D (F.a + F.w / 2) : Int)).natAbs
  else 0

theorem square_profile_color_sound {n k : Nat} {D : DomSet n k} (F : Frame D)
    (hsq : F.w = F.h) (p : Nat) (hp : p = 0 ∨ p = 1) :
    -- Case 1: `w` odd
    (F.w % 2 = 1 →
      sumNat (((List.range ((F.w - 1) / 2)).map (fun t => t + 1)).map (pairMismatch F)) +
        cornerWasteMin F.a F.c F.d (boxBits F) p ≤ WF_color F p) ∧
    -- Case 2: `w` even
    (F.w % 2 = 0 →
      2 * (sumNat ((((List.range (F.w / 2 - 1)).map (fun t => t + 1)).filter
            (fun i => decide ((F.a + F.c + i) % 2 = p))).map (pairMismatch F)) +
           (if (F.a + F.c + F.w / 2) % 2 = p then midMismatch F else 0)) +
        cornerWasteMin F.a F.c F.d (boxBits F) p ≤ WF_color F p) := by
  have hab := F.hab; have hbn := F.hbn; have hcd := F.hcd; have hdn := F.hdn
  have hw_def : F.w = F.b - F.a := rfl; have hh_def : F.h = F.d - F.c := rfl
  have hcor := corner_waste_min_le_missing_term F hsq p
  let S := (frameBoundary F).filter (fun q => decide (sqColor q = p))
  let Ls := occDiagsColor D p
  -- Non-needy + double-covered waste on a boundary square `q ∈ S`
  let qWaste (q : Coord) : Nat :=
    if !isNeedy D q then (Ls.filter (fun L => onDiagLine L q)).length
    else (Ls.filter (fun L => onDiagLine L q)).length - 1
  -- Key observation: for ANY Nodup subset `U ⊆ S`, `∑_{q ∈ U} qWaste q + cor_p ≤ WF_color F p`!
  have hU_le_WF : ∀ (U : List Coord), U.Nodup → (∀ q ∈ U, q ∈ S) →
      sumNat (U.map qWaste) + cornerWasteMin F.a F.c F.d (boxBits F) p ≤ WF_color F p := by
    intro U hUnd hUsub
    have hS_split :
        sumNat ((S.filter (fun q => !isNeedy D q)).map (fun q => (Ls.filter (fun L => onDiagLine L q)).length)) +
        sumNat ((S.filter (isNeedy D)).map (fun q => (Ls.filter (fun L => onDiagLine L q)).length - 1)) =
        sumNat (S.map qWaste) := by
      have hpart := sumNat_map_filter_add S (isNeedy D) qWaste
      have h1 : sumNat ((S.filter (isNeedy D)).map qWaste) =
          sumNat ((S.filter (isNeedy D)).map (fun q => (Ls.filter (fun L => onDiagLine L q)).length - 1)) := by
        apply congrArg sumNat; apply List.map_congr_left; intro q hq
        rw [List.mem_filter] at hq; simp [qWaste, hq.2]
      have h2 : sumNat ((S.filter (fun q => !isNeedy D q)).map qWaste) =
          sumNat ((S.filter (fun q => !isNeedy D q)).map (fun q => (Ls.filter (fun L => onDiagLine L q)).length)) := by
        apply congrArg sumNat; apply List.map_congr_left; intro q hq
        rw [List.mem_filter] at hq
        have hnn : isNeedy D q = false := by cases hc : isNeedy D q <;> simp [hc] at hq ⊢
        simp [qWaste, hnn]
      omega
    have hU_le_S : sumNat (U.map qWaste) ≤ sumNat (S.map qWaste) := by
      have hpart := sumNat_map_filter_add S (fun q => decide (q ∈ U)) qWaste
      have hperm : U.Perm (S.filter (fun q => decide (q ∈ U))) := by
        have hSnd : S.Nodup := (nodup_dedup _).filter _
        apply nodup_perm_of_equiv hUnd (hSnd.filter _)
        intro q
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => ⟨hUsub q h, h⟩, fun h => h.2⟩
      have hsum_eq := sumNat_perm (hperm.map qWaste)
      omega
    unfold WF_color diagWasteOn
    change sumNat (U.map qWaste) + cornerWasteMin F.a F.c F.d (boxBits F) p ≤
      sumNat (Ls.map (fun L => 2 - (S.filter (onDiagLine L)).length)) +
      sumNat ((S.filter (fun q => !isNeedy D q)).map (fun q => (Ls.filter (fun L => onDiagLine L q)).length)) +
      sumNat ((S.filter (isNeedy D)).map (fun q => (Ls.filter (fun L => onDiagLine L q)).length - 1))
    dsimp only [Ls, S] at hcor hS_split hU_le_S ⊢
    omega
  -- Core diamond inequality for ANY 4-point group `G(i) = [(a, c+i), (a+i, c), (b, c+w-i), (a+w-i, d)]`
  -- of colour `p` (for `1 ≤ i < w` with `(a + c + i) % 2 = p`):
  -- Let `v_i = (1 - rowBit(c+i)) + (1 - rowBit(c+w-i))` and `h_i = (1 - colBit(a+i)) + (1 - colBit(a+w-i))`.
  -- Wait: EVERY diagonal hitting `G(i)` can hit AT MOST ONE vertical point of `G(i)` and AT MOST ONE
  -- horizontal point of `G(i)`!
  -- Actually, even simpler! On `G(i)` there are ONLY 4 diagonals:
  --   * `S₁`: `s = a + c + i` connects `(a, c+i)` and `(a+i, c)`
  --   * `S₂`: `s = b + d - i` connects `(b, c+w-i)` and `(a+w-i, d)`
  --   * `T₁`: `t = c + i - a` connects `(a, c+i)` and `(a+w-i, d)` (since `(c+w) - (a+w-i) = c+i-a`!)
  --   * `T₂`: `t = c - a - i` connects `(a+i, c)` and `(b, c+w-i)` (since `(c+w-i) - (a+w) = c-a-i`!)
  -- LOOK AT THAT 4-CYCLE `G(i)`:
  --   `(a, c+i)` --S₁-- `(a+i, c)` --T₂-- `(b, c+w-i)` --S₂-- `(a+w-i, d)` --T₁-- `(a, c+i)`!!
  -- Every single square in `G(i)` has BOTH its `T`-diagonal AND its `S`-diagonal in `{S₁, S₂, T₁, T₂}`!
  -- Therefore, on `G(i)`:
  --   Let `q1 = (a, c+i)`, `q2 = (a+i, c)`, `q3 = (b, c+w-i)`, `q4 = (a+w-i, d)`.
  --   Case-split on the 4 bits `(rowBit(c+i), colBit(a+i), rowBit(c+w-i), colBit(a+w-i))` (only 16 cases!)
  --   and the 4 Boolean occupancies `(occS S₁, occS S₂, occT T₁, occT T₂)`!
  --   WAIT A SECOND!! STOP AND ADMIRE THAT!!
  --   On `G(i)`, `q1` is needy iff `r1 = 0` (and then `occS S₁ ∨ occT T₁`!),
  --   `q2` is needy iff `c1 = 0` (and then `occS S₁ ∨ occT T₂`!),
  --   `q3` is needy iff `r2 = 0` (and then `occS S₂ ∨ occT T₂`!),
  --   `q4` is needy iff `c2 = 0` (and then `occS S₂ ∨ occT T₁`!)!
  --   And for EACH of the 4 points `q ∈ G(i)`:
  --     `qWaste q = deg(q)` if non-needy, and `deg(q) - 1` if needy,
  --   where `deg(q) = [occ of its S-diag] + [occ of its T-diag]`!
  --   So `qWaste q1 + qWaste q2 + qWaste q3 + qWaste q4 = 2*(uS1 + uS2 + uT1 + uT2) - (# needy in G(i))`!!
  --   AND because EVERY occupied diagonal covers AT MOST 1 vertical and 1 horizontal needy point:
  --     `uS1 + uS2 + uT1 + uT2 ≥ max(needy_V, needy_H)`!
  --   Therefore:
  --     `∑_{q ∈ G(i)} qWaste q = 2*(uS1+uS2+uT1+uT2) - (needy_V + needy_H)`
  --       `≥ 2*max(needy_V, needy_H) - (needy_V + needy_H) = |needy_V - needy_H|`
  --       `= |(r1 + r2) - (c1 + c2)| = pairMismatch F i`!!
  --   HOLD EVERYTHING!! THAT'S AN EXACT 10-LINE ARITHMETIC PROOF FOR EVERY SINGLE `G(i)`!!
  have hgroup_bound : ∀ i : Nat, 1 ≤ i → i < F.w → (F.a + F.c + i) % 2 = p →
      pairMismatch F i ≤
        qWaste (F.a, F.c + i) + qWaste (F.a + i, F.c) +
        qWaste (F.b, F.c + (F.w - i)) + qWaste (F.a + (F.w - i), F.d) := by
    intro i hi1 hiw hcol_i
    let j := F.w - i
    let q1 : Coord := (F.a, F.c + i)
    let q2 : Coord := (F.a + i, F.c)
    let q3 : Coord := (F.b, F.c + j)
    let q4 : Coord := (F.a + j, F.d)
    let s1 : Int := (F.a : Int) + (F.c : Int) + (i : Int)
    let s2 : Int := (F.b : Int) + (F.d : Int) - (i : Int)
    let t1 : Int := (F.c : Int) + (i : Int) - (F.a : Int)
    let t2 : Int := (F.c : Int) - (F.a : Int) - (i : Int)
    let bS1 : Nat := if decide (occS D s1) then 1 else 0
    let bS2 : Nat := if decide (occS D s2) then 1 else 0
    let bT1 : Nat := if decide (occT D t1) then 1 else 0
    let bT2 : Nat := if decide (occT D t2) then 1 else 0
    -- Helper: for any point `q` of colour `p`, `(Ls.filter (fun L => onDiagLine L q)).length = [occT] + [occS]`
    have hdeg_eq : ∀ q : Coord, sqColor q = p →
        (Ls.filter (fun L => onDiagLine L q)).length =
          (if decide (occT D (diagT q)) then 1 else 0) +
          (if decide (occS D (diagS q)) then 1 else 0) := by
      intro q hqc
      let L_t : List DiagLine := if decide (occT D (diagT q)) then [Sum.inl (diagT q)] else []
      let L_s : List DiagLine := if decide (occS D (diagS q)) then [Sum.inr (diagS q)] else []
      have hnd_ts : (L_t ++ L_s).Nodup := by
        rw [List.nodup_append]
        refine ⟨by unfold L_t; split <;> simp, by unfold L_s; split <;> simp, ?_⟩
        intro x hx y hy heq; subst heq
        unfold L_t at hx; unfold L_s at hy
        split at hx <;> split at hy <;> simp at hx hy
        subst hx; cases hy
      have heq_len : (Ls.filter (fun L => onDiagLine L q)).length = (L_t ++ L_s).length := by
        apply nodup_filter_length_eq (((nodup_occDiags D).filter _).filter _) hnd_ts
        intro L
        simp only [occDiags, List.mem_filter, List.mem_append, List.mem_map,
          decide_eq_true_eq]
        cases L with
        | inl t =>
          simp only [onDiagLine_inl, diagLineColor, mem_occTs]
          constructor
          · intro ⟨⟨hmem, _⟩, ht⟩
            have hT : occT D (diagT q) := by
              cases hmem with
              | inl h =>
                match h with
                | ⟨t', ht', heq'⟩ =>
                  have : t' = t := Sum.inl.inj heq'; rw [ht, ← this]; exact ht'
              | inr h =>
                match h with
                | ⟨_, _, heq'⟩ => cases heq'
            left; unfold L_t; rw [decide_eq_true hT]; simp only [↓reduceIte, List.mem_singleton, ht]
          · intro h
            cases h with
            | inl h1 =>
              unfold L_t at h1; split at h1
              · rename_i hT
                simp only [decide_eq_true_eq] at hT
                simp only [List.mem_singleton] at h1
                have ht : diagT q = t := (Sum.inl.inj h1).symm
                refine ⟨⟨Or.inl ⟨t, ht ▸ hT, rfl⟩, ?_⟩, ht⟩
                rw [← ht, intColor_diagT, hqc]
              · cases h1
            | inr h2 => unfold L_s at h2; split at h2 <;> simp at h2
        | inr s =>
          simp only [onDiagLine_inr, diagLineColor, mem_occSs]
          constructor
          · intro ⟨⟨hmem, _⟩, hs⟩
            have hS : occS D (diagS q) := by
              cases hmem with
              | inl h =>
                match h with
                | ⟨_, _, heq'⟩ => cases heq'
              | inr h =>
                match h with
                | ⟨s', hs', heq'⟩ =>
                  have : s' = s := Sum.inr.inj heq'; rw [hs, ← this]; exact hs'
            right; unfold L_s; rw [decide_eq_true hS]; simp only [↓reduceIte, List.mem_singleton, hs]
          · intro h
            cases h with
            | inl h1 => unfold L_t at h1; split at h1 <;> simp at h1
            | inr h2 =>
              unfold L_s at h2; split at h2
              · rename_i hS
                simp only [decide_eq_true_eq] at hS
                simp only [List.mem_singleton] at h2
                have hs : diagS q = s := (Sum.inr.inj h2).symm
                refine ⟨⟨Or.inr ⟨s, hs ▸ hS, rfl⟩, ?_⟩, hs⟩
                rw [← hs, intColor_diagS, hqc]
              · cases h2
      rw [heq_len, List.length_append]
      unfold L_t L_s
      split <;> split <;> simp
    have hd1 : (Ls.filter (fun L => onDiagLine L q1)).length = bT1 + bS1 := by
      rw [hdeg_eq q1 (by unfold q1 sqColor; omega)]
      have hdt : diagT q1 = t1 := by unfold q1 diagT t1; omega
      have hds : diagS q1 = s1 := by unfold q1 diagS s1; omega
      rw [hdt, hds]
    have hd2 : (Ls.filter (fun L => onDiagLine L q2)).length = bT2 + bS1 := by
      rw [hdeg_eq q2 (by unfold q2 sqColor; omega)]
      have hdt : diagT q2 = t2 := by unfold q2 diagT t2; omega
      have hds : diagS q2 = s1 := by unfold q2 diagS s1; omega
      rw [hdt, hds]
    have hd3 : (Ls.filter (fun L => onDiagLine L q3)).length = bT2 + bS2 := by
      rw [hdeg_eq q3 (by unfold q3 sqColor j; omega)]
      have hdt : diagT q3 = t2 := by unfold q3 diagT t2 j; omega
      have hds : diagS q3 = s2 := by unfold q3 diagS s2 j; omega
      rw [hdt, hds]
    have hd4 : (Ls.filter (fun L => onDiagLine L q4)).length = bT1 + bS2 := by
      rw [hdeg_eq q4 (by unfold q4 sqColor j; omega)]
      have hdt : diagT q4 = t1 := by unfold q4 diagT t1 j; omega
      have hds : diagS q4 = s2 := by unfold q4 diagS s2 j; omega
      rw [hdt, hds]
    -- Coverage implications at each of the 4 points when needy!
    have hcov1 : ¬ occRow D (F.c + i) → bT1 + bS1 ≥ 1 := by
      intro hr
      have hc := empty_intersection_diag_covered D (by omega : F.a < n) (by omega : F.c + i < n) F.empty_a hr
      have hdt : diagT (F.a, F.c + i) = t1 := by unfold diagT t1; omega
      have hds : diagS (F.a, F.c + i) = s1 := by unfold diagS s1; omega
      rw [hdt, hds] at hc
      cases hc with
      | inl h => simp [bT1, h]
      | inr h => simp [bS1, h]
    have hcov2 : ¬ occCol D (F.a + i) → bT2 + bS1 ≥ 1 := by
      intro hc'
      have hc := empty_intersection_diag_covered D (by omega : F.a + i < n) (by omega : F.c < n) hc' F.empty_c
      have hdt : diagT (F.a + i, F.c) = t2 := by unfold diagT t2; omega
      have hds : diagS (F.a + i, F.c) = s1 := by unfold diagS s1; omega
      rw [hdt, hds] at hc
      cases hc with
      | inl h => simp [bT2, h]
      | inr h => simp [bS1, h]
    have hcov3 : ¬ occRow D (F.c + j) → bT2 + bS2 ≥ 1 := by
      intro hr
      have hc := empty_intersection_diag_covered D F.hbn (by omega : F.c + j < n) F.empty_b hr
      have hdt : diagT (F.b, F.c + j) = t2 := by unfold diagT t2 j; omega
      have hds : diagS (F.b, F.c + j) = s2 := by unfold diagS s2 j; omega
      rw [hdt, hds] at hc
      cases hc with
      | inl h => simp [bT2, h]
      | inr h => simp [bS2, h]
    have hcov4 : ¬ occCol D (F.a + j) → bT1 + bS2 ≥ 1 := by
      intro hc'
      have hc := empty_intersection_diag_covered D (by omega : F.a + j < n) F.hdn hc' F.empty_d
      have hdt : diagT (F.a + j, F.d) = t1 := by unfold diagT t1 j; omega
      have hds : diagS (F.a + j, F.d) = s2 := by unfold diagS s2 j; omega
      rw [hdt, hds] at hc
      cases hc with
      | inl h => simp [bT1, h]
      | inr h => simp [bS2, h]
    -- Now `qWaste q1 + qWaste q2 + qWaste q3 + qWaste q4 ≥ pairMismatch F i` is pure arithmetic!
    have hneedy1 : isNeedy D q1 = !(decide (occRow D (F.c + i))) := by
      simp [isNeedy, q1, F.empty_a]
    have hneedy2 : isNeedy D q2 = !(decide (occCol D (F.a + i))) := by
      simp [isNeedy, q2, F.empty_c]
    have hneedy3 : isNeedy D q3 = !(decide (occRow D (F.c + j))) := by
      simp [isNeedy, q3, F.empty_b]
    have hneedy4 : isNeedy D q4 = !(decide (occCol D (F.a + j))) := by
      simp [isNeedy, q4, F.empty_d]
    have hqw1 : qWaste q1 = bT1 + bS1 - (1 - rowBit D (F.c + i)) := by
      dsimp only [qWaste]; rw [hneedy1, hd1]
      by_cases h : occRow D (F.c + i) <;> simp [rowBit, h]
    have hqw2 : qWaste q2 = bT2 + bS1 - (1 - colBit D (F.a + i)) := by
      dsimp only [qWaste]; rw [hneedy2, hd2]
      by_cases h : occCol D (F.a + i) <;> simp [colBit, h]
    have hqw3 : qWaste q3 = bT2 + bS2 - (1 - rowBit D (F.c + j)) := by
      dsimp only [qWaste]; rw [hneedy3, hd3]
      by_cases h : occRow D (F.c + j) <;> simp [rowBit, h]
    have hqw4 : qWaste q4 = bT1 + bS2 - (1 - colBit D (F.a + j)) := by
      dsimp only [qWaste]; rw [hneedy4, hd4]
      by_cases h : occCol D (F.a + j) <;> simp [colBit, h]
    change pairMismatch F i ≤ qWaste q1 + qWaste q2 + qWaste q3 + qWaste q4
    rw [hqw1, hqw2, hqw3, hqw4]
    unfold pairMismatch
    change ((rowBit D (F.c + i) + rowBit D (F.c + j) : Int) -
            (colBit D (F.a + i) + colBit D (F.a + j) : Int)).natAbs ≤ _
    by_cases hr1 : occRow D (F.c + i) <;>
    by_cases hc1 : occCol D (F.a + i) <;>
    by_cases hr2 : occRow D (F.c + j) <;>
    by_cases hc2 : occCol D (F.a + j)
    all_goals
      simp only [rowBit, colBit, hr1, hc1, hr2, hc2, decide_true, decide_false, ↓reduceIte,
        Bool.false_eq_true]
      try (have := hcov1 hr1)
      try (have := hcov2 hc1)
      try (have := hcov3 hr2)
      try (have := hcov4 hc2)
      omega
  -- Helper: `G(i)` for any `1 ≤ i < w` with `(a + c + i) % 2 = p` lies in `S` and is pairwise disjoint across `i`!
  let G (i : Nat) : List Coord :=
    [(F.a, F.c + i), (F.a + i, F.c), (F.b, F.c + (F.w - i)), (F.a + (F.w - i), F.d)]
  have hG_in_S : ∀ i, 1 ≤ i → i < F.w → (F.a + F.c + i) % 2 = p → ∀ q ∈ G i, q ∈ S := by
    intro i hi1 hiw hcol q hq
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [S, List.mem_filter, mem_frameBoundary, decide_eq_true_eq]
    simp only [sqColor]
    cases hq with
    | inl h => subst h; exact ⟨⟨by omega, by omega, by omega, by omega, Or.inl rfl⟩, by omega⟩
    | inr h2 => cases h2 with
      | inl h => subst h; exact ⟨⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr (Or.inl rfl))⟩, by omega⟩
      | inr h3 => cases h3 with
        | inl h => subst h; exact ⟨⟨by omega, by omega, by omega, by omega, Or.inr (Or.inl rfl)⟩, by omega⟩
        | inr h => subst h; exact ⟨⟨by omega, by omega, by omega, by omega, Or.inr (Or.inr (Or.inr rfl))⟩, by omega⟩
  have hG_nd : ∀ i, 1 ≤ i → i < F.w → (G i).Nodup := by
    intro i hi1 hiw
    unfold G
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true, Prod.mk.injEq]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
  have hG_disj : ∀ i₁ i₂, 1 ≤ i₁ → i₁ < F.w → 1 ≤ i₂ → i₂ < F.w → i₁ ≠ i₂ →
      ∀ q ∈ G i₁, q ∉ G i₂ := by
    intro i₁ i₂ h1l h1u h2l h2u hne q hq1 hq2
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hq1 hq2
    cases hq1 with
    | inl h => subst h; cases hq2 with
      | inl h' => injection h' with _ hy; omega
      | inr h' => cases h' with
        | inl h'' => injection h'' with hx hy; omega
        | inr h'' => cases h'' with
          | inl h''' => injection h''' with hx _; omega
          | inr h''' => injection h''' with _ hy; omega
    | inr h1 => cases h1 with
      | inl h => subst h; cases hq2 with
        | inl h' => injection h' with hx _; omega
        | inr h' => cases h' with
          | inl h'' => injection h'' with hx _; omega
          | inr h'' => cases h'' with
            | inl h''' => injection h''' with hx _; omega
            | inr h''' => injection h''' with _ hy; omega
      | inr h2 => cases h2 with
        | inl h => subst h; cases hq2 with
          | inl h' => injection h' with hx _; omega
          | inr h' => cases h' with
            | inl h'' => injection h'' with hx _; omega
            | inr h'' => cases h'' with
              | inl h''' => injection h''' with _ hy; omega
              | inr h''' => injection h''' with _ hy; omega
        | inr h => subst h; cases hq2 with
          | inl h' => injection h' with _ hy; omega
          | inr h' => cases h' with
            | inl h'' => injection h'' with _ hy; omega
            | inr h'' => cases h'' with
              | inl h''' => injection h''' with _ hy; omega
              | inr h''' => injection h''' with hx _; omega
  -- Helper: flatMap of pairwise-disjoint Nodup lists is Nodup, and sumNat distributes over flatMap
  have hflat_nd : ∀ (I : List Nat), I.Nodup → (∀ i ∈ I, 1 ≤ i ∧ i < F.w) → (I.flatMap G).Nodup := by
    intro I hInd hIbnd
    induction I with
    | nil => simp
    | cons i is ihi =>
      rw [List.nodup_cons] at hInd
      have ⟨hi1, hiw⟩ := hIbnd i (List.mem_cons_self ..)
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hG_nd i hi1 hiw, ihi hInd.2 (fun j hj => hIbnd j (List.mem_cons_of_mem i hj)), ?_⟩
      intro x hx y hy heq; subst heq
      rw [List.mem_flatMap] at hy
      match hy with
      | ⟨j, hj, hxj⟩ =>
        have ⟨hj1, hjw⟩ := hIbnd j (List.mem_cons_of_mem i hj)
        have hne : i ≠ j := fun h => hInd.1 (h ▸ hj)
        exact hG_disj i j hi1 hiw hj1 hjw hne x hx hxj
  have hflat_sum : ∀ (I : List Nat),
      sumNat ((I.flatMap G).map qWaste) = sumNat (I.map (fun i => sumNat ((G i).map qWaste))) := by
    intro I
    induction I with
    | nil => simp [sumNat]
    | cons i is ihi =>
      rw [List.flatMap_cons, List.map_append, sumNat_append, ihi]; rfl
  have hG_sum_ge : ∀ i, 1 ≤ i → i < F.w → (F.a + F.c + i) % 2 = p →
      pairMismatch F i ≤ sumNat ((G i).map qWaste) := by
    intro i hi1 hiw hcol
    have h := hgroup_bound i hi1 hiw hcol
    simp only [G, List.map_cons, List.map_nil, sumNat]
    omega
  constructor
  · -- Case 1: `F.w` odd! For each `i ∈ {1, ..., (w-1)/2}`, EITHER `i` OR `w - i` has colour `p`!
    intro hw_odd
    let pickIdx (i : Nat) : Nat := if (F.a + F.c + i) % 2 = p then i else F.w - i
    let baseI := (List.range ((F.w - 1) / 2)).map (fun t => t + 1)
    let I := baseI.map pickIdx
    have hI_nd : I.Nodup := by
      apply nodup_map_of_inj (nodup_map_of_inj List.nodup_range (fun _ _ _ _ h => by omega))
      intro i₁ h1 i₂ h2 heq
      simp only [List.mem_map, List.mem_range] at h1 h2
      match h1, h2 with
      | ⟨t₁, ht₁, h1'⟩, ⟨t₂, ht₂, h2'⟩ =>
        dsimp only [pickIdx] at heq
        split at heq <;> split at heq <;> omega
    have hI_bnd : ∀ x ∈ I, 1 ≤ x ∧ x < F.w ∧ (F.a + F.c + x) % 2 = p := by
      intro x hx
      simp only [I, baseI, List.mem_map, List.mem_range] at hx
      match hx with
      | ⟨i, ⟨t, ht, hit⟩, hxi⟩ =>
        dsimp only [pickIdx] at hxi
        split at hxi <;> omega
    have hU := hU_le_WF (I.flatMap G)
      (hflat_nd I hI_nd (fun x hx => let h := hI_bnd x hx; ⟨h.1, h.2.1⟩))
      (fun q hq => by
        rw [List.mem_flatMap] at hq
        match hq with
        | ⟨x, hx, hqx⟩ =>
          have h := hI_bnd x hx
          exact hG_in_S x h.1 h.2.1 h.2.2 q hqx)
    rw [hflat_sum] at hU
    have hpm_sym : ∀ i, 1 ≤ i → i < F.w → pairMismatch F (F.w - i) = pairMismatch F i := by
      intro i hi1 hiw
      unfold pairMismatch
      have hww : F.w - (F.w - i) = i := by omega
      rw [hww]
      dsimp only
      have hcomm :
          ((rowBit D (F.c + (F.w - i)) : Int) + (rowBit D (F.c + i) : Int)) -
          ((colBit D (F.a + (F.w - i)) : Int) + (colBit D (F.a + i) : Int)) =
          ((rowBit D (F.c + i) : Int) + (rowBit D (F.c + (F.w - i)) : Int)) -
          ((colBit D (F.a + i) : Int) + (colBit D (F.a + (F.w - i)) : Int)) := by omega
      exact congrArg Int.natAbs hcomm
    have hsum_le : sumNat (baseI.map (pairMismatch F)) ≤
        sumNat (I.map (fun x => sumNat ((G x).map qWaste))) := by
      simp only [I, List.map_map]
      apply sumNat_map_le
      intro i hi
      simp only [baseI, List.mem_map, List.mem_range] at hi
      match hi with
      | ⟨t, ht, hit⟩ =>
        simp only [Function.comp_def]
        have hx := hI_bnd (pickIdx i) (List.mem_map.mpr ⟨i, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, hit⟩, rfl⟩)
        have hge := hG_sum_ge (pickIdx i) hx.1 hx.2.1 hx.2.2
        have hpm_eq : pairMismatch F (pickIdx i) = pairMismatch F i := by
          dsimp only [pickIdx]; split
          · rfl
          · exact hpm_sym i (by omega) (by omega)
        omega
    dsimp only [baseI] at hsum_le
    omega
  · -- Case 2: `F.w` even! For each `i ∈ {1, ..., w/2 - 1}` with `(a+c+i)%2 = p`, BOTH `i` AND `w - i`
    -- are distinct, in `{1, ..., w-1}`, and have colour `p`, contributing `2 * pairMismatch F i`!
    -- And if `(a+c+w/2)%2 = p`, `i = w/2` has colour `p` and `pairMismatch F (w/2) = 2 * midMismatch F`!
    intro hw_ev
    let halfI := ((List.range (F.w / 2 - 1)).map (fun t => t + 1)).filter
      (fun i => decide ((F.a + F.c + i) % 2 = p))
    let midI : List Nat := if (F.a + F.c + F.w / 2) % 2 = p then [F.w / 2] else []
    let I := halfI ++ halfI.map (fun i => F.w - i) ++ midI
    have hhalf_nd : halfI.Nodup :=
      (nodup_map_of_inj List.nodup_range (fun _ _ _ _ h => by omega)).filter _
    have hhalf_bnd : ∀ i ∈ halfI, 1 ≤ i ∧ i < F.w / 2 ∧ (F.a + F.c + i) % 2 = p := by
      intro i hi
      simp only [halfI, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hi
      match hi.1 with
      | ⟨t, ht, hit⟩ => exact ⟨by omega, by omega, hi.2⟩
    have hI_nd : I.Nodup := by
      unfold I
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hhalf_nd, nodup_map_of_inj hhalf_nd (fun i₁ h1 i₂ h2 heq => by
          have := hhalf_bnd i₁ h1; have := hhalf_bnd i₂ h2; omega), ?_⟩,
        by unfold midI; split <;> simp, ?_⟩
      · intro x hx y hy heq; subst heq
        rw [List.mem_map] at hy
        match hy with
        | ⟨i, hi, hix⟩ =>
          have := hhalf_bnd x hx; have := hhalf_bnd i hi; omega
      · intro x hx y hy heq; subst heq
        unfold midI at hy; split at hy
        · simp only [List.mem_singleton] at hy
          rw [List.mem_append, List.mem_map] at hx
          cases hx with
          | inl h1 => have := hhalf_bnd x h1; omega
          | inr h2 => match h2 with | ⟨i, hi, hix⟩ => have := hhalf_bnd i hi; omega
        · cases hy
    have hI_bnd : ∀ x ∈ I, 1 ≤ x ∧ x < F.w ∧ (F.a + F.c + x) % 2 = p := by
      intro x hx
      unfold I at hx
      rw [List.mem_append, List.mem_append, List.mem_map] at hx
      cases hx with
      | inl h1 => cases h1 with
        | inl h2 => have := hhalf_bnd x h2; exact ⟨by omega, by omega, this.2.2⟩
        | inr h2 => match h2 with
          | ⟨i, hi, hix⟩ => have := hhalf_bnd i hi; exact ⟨by omega, by omega, by omega⟩
      | inr hmid =>
        unfold midI at hmid; split at hmid
        · rename_i hcol
          simp only [List.mem_singleton] at hmid
          exact ⟨by omega, by omega, by omega⟩
        · cases hmid
    have hU := hU_le_WF (I.flatMap G)
      (hflat_nd I hI_nd (fun x hx => let h := hI_bnd x hx; ⟨h.1, h.2.1⟩))
      (fun q hq => by
        rw [List.mem_flatMap] at hq
        match hq with
        | ⟨x, hx, hqx⟩ =>
          have h := hI_bnd x hx
          exact hG_in_S x h.1 h.2.1 h.2.2 q hqx)
    rw [hflat_sum] at hU
    have hpm_sym : ∀ i, 1 ≤ i → i < F.w → pairMismatch F (F.w - i) = pairMismatch F i := by
      intro i hi1 hiw
      unfold pairMismatch
      have hww : F.w - (F.w - i) = i := by omega
      rw [hww]
      dsimp only
      have hcomm :
          ((rowBit D (F.c + (F.w - i)) : Int) + (rowBit D (F.c + i) : Int)) -
          ((colBit D (F.a + (F.w - i)) : Int) + (colBit D (F.a + i) : Int)) =
          ((rowBit D (F.c + i) : Int) + (rowBit D (F.c + (F.w - i)) : Int)) -
          ((colBit D (F.a + i) : Int) + (colBit D (F.a + (F.w - i)) : Int)) := by omega
      exact congrArg Int.natAbs hcomm
    have hI_ge : sumNat (I.map (pairMismatch F)) ≤
        sumNat (I.map (fun x => sumNat ((G x).map qWaste))) := by
      apply sumNat_map_le
      intro x hx
      have h := hI_bnd x hx
      exact hG_sum_ge x h.1 h.2.1 h.2.2
    have hI_lhs : sumNat (I.map (pairMismatch F)) =
        2 * (sumNat (halfI.map (pairMismatch F)) +
          if (F.a + F.c + F.w / 2) % 2 = p then midMismatch F else 0) := by
      unfold I
      rw [List.map_append, List.map_append, sumNat_append, sumNat_append]
      have hrev : sumNat ((halfI.map (fun i => F.w - i)).map (pairMismatch F)) =
          sumNat (halfI.map (pairMismatch F)) := by
        rw [List.map_map]
        apply congrArg sumNat; apply List.map_congr_left
        intro i hi; have := hhalf_bnd i hi; exact hpm_sym i (by omega) (by omega)
      have hmid_eq : sumNat (midI.map (pairMismatch F)) =
          2 * (if (F.a + F.c + F.w / 2) % 2 = p then midMismatch F else 0) := by
        unfold midI midMismatch
        split
        · simp only [List.map_cons, List.map_nil, sumNat, Nat.add_zero]
          unfold pairMismatch
          have hw2 : F.w - F.w / 2 = F.w / 2 := by omega
          rw [hw2]
          dsimp only
          have h2x : ((rowBit D (F.c + F.w / 2) : Int) + (rowBit D (F.c + F.w / 2) : Int)) -
              ((colBit D (F.a + F.w / 2) : Int) + (colBit D (F.a + F.w / 2) : Int)) =
              2 * ((rowBit D (F.c + F.w / 2) : Int) - (colBit D (F.a + F.w / 2) : Int)) := by omega
          rw [h2x, Int.natAbs_mul]
          rfl
        · simp [sumNat]
      rw [hrev, hmid_eq]
      omega
    dsimp only [halfI] at hI_lhs
    omega

/-! ### Part 4: Exact computable arithmetic colour-perimeter exclusions (`odd_enc_q59.py` & `even_enc_opt.py`) -/

def cornerCountColor (a b c d p : Nat) : Nat :=
  (if (a + c) % 2 = p then 1 else 0) +
  (if (a + d) % 2 = p then 1 else 0) +
  (if (b + c) % 2 = p then 1 else 0) +
  (if (b + d) % 2 = p then 1 else 0)

def boxCountColor (w h a c d : Nat) (bits : Nat × Nat) (p : Nat) : Nat :=
  if w = h then
    (if (a + c) % 2 = p then bits.1 else 0) +
    (if (a + d) % 2 = p then bits.2 else 0)
  else 0

/-- Exact split existence test for a given `(n, k, z0_list, case, bits)`. -/
def hasSplitForBits (n k : Nat) (z0Vals : List Nat) (ml mr mb mt dR dC dT dS : Nat)
    (bits : Nat × Nat) : Bool :=
  let a := ml
  let b := n - 1 - mr
  let c := mb
  let d := n - 1 - mt
  let w := b - a
  let h := d - c
  let c0 := cornerCountColor a b c d 0
  let c1 := cornerCountColor a b c d 1
  let b0 := boxCountColor w h a c d bits 0
  let b1 := boxCountColor w h a c d bits 1
  let cor0 := if w = h then cornerWasteMin a c d bits 0 else 0
  let cor1 := if w = h then cornerWasteMin a c d bits 1 else 0
  let dTot := 2 * k - dT - dS
  let vTot := 2 * (n - k + dR)
  let hTot := 2 * (n - k + dC)
  let v0Vals := if w % 2 = 1 then [n - k + dR]
    else (List.range (vTot + 1)).filter (fun v0 => decide (c0 ≤ v0 ∧ v0 ≤ vTot - c1 ∧ v0 % 2 = 0))
  let h0Vals := if h % 2 = 1 then [n - k + dC]
    else (List.range (hTot + 1)).filter (fun h0 => decide (c0 ≤ h0 ∧ h0 ≤ hTot - c1 ∧ h0 % 2 = 0))
  z0Vals.any fun z0 =>
    let z1 := k - z0
    (List.range (dT + 1)).any fun dt0 =>
      (List.range (dS + 1)).any fun ds0 =>
        if z0 ≥ dt0 && z1 ≥ dT - dt0 && z0 ≥ ds0 && z1 ≥ dS - ds0 then
          let d0 := (z0 - dt0) + (z0 - ds0)
          let d1 := dTot - d0
          v0Vals.any fun v0 =>
            let v1 := vTot - v0
            let okV := !(w ≥ h) || (d0 + b0 ≥ v0 && d1 + b1 ≥ v1)
            okV && h0Vals.any fun h0 =>
              let h1 := hTot - h0
              let okH := !(h ≥ w) || (d0 + b0 ≥ h0 && d1 + b1 ≥ h1)
              okH && (2 * d0 + c0 ≥ v0 + h0 + cor0) && (2 * d1 + c1 ≥ v1 + h1 + cor1)
        else false

/-- Exact Lean translation of `odd_enc_q59.is_colour_arith_excluded(n, case, orthodox_excluded=True)`
    for `n = 4*m - 1`, `k = 2*m`. -/
def isColourArithExcludedOdd (m ml mr mb mt dR dC dT dS : Nat) : Bool :=
  let n := 4 * m - 1
  let k := 2 * m
  let w := n - 1 - ml - mr
  let h := n - 1 - mb - mt
  let forceEq := (w != h && max w h % 2 == 1) ||
                 (w == h && w % 2 == 1 && dR + dC > 0) ||
                 (dR + dC > 2 || (dR + dC == 2 && dR != dC))
  let z0Vals := if forceEq then [m] else [m - 1, m, m + 1]
  let bitChoices : List (Nat × Nat) := if w = h then [(0, 0), (0, 1), (1, 0), (1, 1)] else [(0, 0)]
  !(bitChoices.any (hasSplitForBits n k z0Vals ml mr mb mt dR dC dT dS))

/-- Exact Lean translation of `even_enc_opt.is_even_arith_excluded(n, case)` for `n = 2*k`. -/
def isEvenArithExcluded (k ml mr mb mt dR dC dT dS : Nat) : Bool :=
  let n := 2 * k
  let w := n - 1 - ml - mr
  let h := n - 1 - mb - mt
  let z0Vals := List.range (k + 1)
  let bitChoices : List (Nat × Nat) := if w = h then [(0, 0), (0, 1), (1, 0), (1, 1)] else [(0, 0)]
  !(bitChoices.any (hasSplitForBits n k z0Vals ml mr mb mt dR dC dT dS))

/-- Core soundness lemma: for ANY `DomSet n k` with frame `F`, if `z₀ ∈ z0Vals`,
    then `hasSplitForBits` returns `true` for the realized box bits! -/
theorem hasSplitForBits_of_domSet {n k : Nat} (hkn : k ≤ n) (D : DomSet n k) (F : Frame D)
    (z0Vals : List Nat) (hz0_mem : (queensOfColor D 0).length ∈ z0Vals) :
    hasSplitForBits n k z0Vals F.ml F.mr F.mb F.mt (dR D) (dC D) (dT D) (dS D)
      (if F.w = F.h then boxBits F else (0, 0)) = true := by
  have hab := F.hab; have hbn := F.hbn; have hcd := F.hcd; have hdn := F.hdn
  have ha_eq : F.ml = F.a := rfl
  have hb_eq : n - 1 - F.mr = F.b := by unfold Frame.mr; omega
  have hc_eq : F.mb = F.c := rfl
  have hd_eq : n - 1 - F.mt = F.d := by unfold Frame.mt; omega
  have hw_eq : F.b - F.a = F.w := rfl
  have hh_eq : F.d - F.c = F.h := rfl
  have hcor_eq : ∀ p, (cornersColor F p).length = cornerCountColor F.a F.b F.c F.d p := by
    intro p
    unfold cornersColor frameCorners cornerCountColor sqColor
    by_cases h1 : (F.a + F.c) % 2 = p <;>
    by_cases h2 : (F.a + F.d) % 2 = p <;>
    by_cases h3 : (F.b + F.c) % 2 = p <;>
    by_cases h4 : (F.b + F.d) % 2 = p <;>
    simp [h1, h2, h3, h4]
  have hbox_eq : ∀ p, (boxDiagsColor F p).length =
      boxCountColor F.w F.h F.a F.c F.d (if F.w = F.h then boxBits F else (0, 0)) p := by
    intro p
    if hsq : F.w = F.h then
      simp only [hsq, ↓reduceIte, boxCountColor, boxBits]
      let lT : List DiagLine :=
        if decide (occT D ((F.c : Int) - (F.a : Int))) && decide ((F.a + F.c) % 2 = p)
        then [Sum.inl ((F.c : Int) - (F.a : Int))] else []
      let lS : List DiagLine :=
        if decide (occS D ((F.a : Int) + (F.d : Int))) && decide ((F.a + F.d) % 2 = p)
        then [Sum.inr ((F.a : Int) + (F.d : Int))] else []
      have hnd_ts : (lT ++ lS).Nodup := by
        rw [List.nodup_append]
        refine ⟨by unfold lT; split <;> simp, by unfold lS; split <;> simp, ?_⟩
        intro x hx y hy heq; subst heq
        unfold lT at hx; unfold lS at hy
        split at hx <;> split at hy <;> simp at hx hy
        subst hx; cases hy
      have heq : (boxDiagsColor F p).length = (lT ++ lS).length := by
        apply nodup_filter_length_eq (((nodup_occDiags D).filter _).filter _) hnd_ts
        intro L
        simp only [occDiags, List.mem_filter, List.mem_append,
          List.mem_map, decide_eq_true_eq, isBoxDiag, hsq, decide_true, Bool.true_and]
        cases L with
        | inl t =>
          simp only [diagLineColor, mem_occTs, lT, lS]
          constructor
          · intro ⟨⟨hmem, hcol⟩, ht⟩
            simp only [decide_eq_true_eq] at ht
            have hT : occT D ((F.c : Int) - (F.a : Int)) := by
              cases hmem with
              | inl h =>
                match h with
                | ⟨t', ht', heq'⟩ =>
                  have : t' = t := Sum.inl.inj heq'; rw [← ht, ← this]; exact ht'
              | inr h =>
                match h with
                | ⟨_, _, heq'⟩ => cases heq'
            have hpc : (F.a + F.c) % 2 = p := by
              have hci := intColor_diagT (F.a, F.c); unfold diagT sqColor at hci; rw [← ht] at hci; omega
            left; simp [hT, hpc, ht]
          · intro h
            cases h with
            | inl h1 =>
              split at h1
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_singleton] at hcond h1
                have ht : t = (F.c : Int) - (F.a : Int) := Sum.inl.inj h1
                refine ⟨⟨Or.inl ⟨t, ht ▸ hcond.1, rfl⟩, ?_⟩, decide_eq_true ht⟩
                have hci := intColor_diagT (F.a, F.c); unfold diagT sqColor at hci; rw [ht, hci]; exact hcond.2
              · cases h1
            | inr h2 => split at h2 <;> simp at h2
        | inr s =>
          simp only [diagLineColor, mem_occSs, lT, lS]
          constructor
          · intro ⟨⟨hmem, hcol⟩, hs⟩
            simp only [decide_eq_true_eq] at hs
            have hS : occS D ((F.a : Int) + (F.d : Int)) := by
              cases hmem with
              | inl h =>
                match h with
                | ⟨_, _, heq'⟩ => cases heq'
              | inr h =>
                match h with
                | ⟨s', hs', heq'⟩ =>
                  have : s' = s := Sum.inr.inj heq'; rw [← hs, ← this]; exact hs'
            have hpd : (F.a + F.d) % 2 = p := by
              have hci := intColor_diagS (F.a, F.d); unfold diagS sqColor at hci; rw [← hs] at hci; omega
            right; simp [hS, hpd, hs]
          · intro h
            cases h with
            | inl h1 => split at h1 <;> simp at h1
            | inr h2 =>
              split at h2
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_singleton] at hcond h2
                have hs : s = (F.a : Int) + (F.d : Int) := Sum.inr.inj h2
                refine ⟨⟨Or.inr ⟨s, hs ▸ hcond.1, rfl⟩, ?_⟩, decide_eq_true hs⟩
                have hci := intColor_diagS (F.a, F.d); unfold diagS sqColor at hci; rw [hs, hci]; exact hcond.2
              · cases h2
      rw [heq, List.length_append]
      unfold lT lS
      by_cases hu : occT D ((F.c : Int) - (F.a : Int)) <;>
      by_cases hv : occS D ((F.a : Int) + (F.d : Int)) <;>
      by_cases hpc : (F.a + F.c) % 2 = p <;>
      by_cases hpd : (F.a + F.d) % 2 = p <;>
      simp [hu, hv, hpc, hpd]
    else
      simp only [hsq, ↓reduceIte, boxCountColor]
      have hnil : boxDiagsColor F p = [] := by
        unfold boxDiagsColor
        rw [List.filter_eq_nil_iff]; intro L _; simp [isBoxDiag, hsq]
      simp [hnil]
  -- Extract the exact witness values `(z0, dt0, ds0, v0, h0)` realized by `D`!
  have ⟨dt0, ds0, hdt, hds, h1, h2, h3, h4, hD0⟩ := occDiagsColor_decomp D
  have hd_sum := occDiagsColor_sum D
  have hd_len := occDiags_length D
  have hz := queensOfColor_sum D
  have heR : (emptyRows D).length = n - k + dR D := by
    have ha := emptyRows_length D; have hb := occRows_le_k D; unfold dR; omega
  have heC : (emptyCols D).length = n - k + dC D := by
    have ha := emptyCols_length D; have hb := occCols_le_k D; unfold dC; omega
  have hleT := occTs_le_k D; have hleS := occSs_le_k D
  have hv_sum := needyVertColor_sum F
  have hh_sum := needyHorizColor_sum F
  have hF0 := identity_F_color F 0; have hF1 := identity_F_color F 1
  have hcor0_le : (if F.w = F.h then cornerWasteMin F.a F.c F.d (if F.w = F.h then boxBits F else (0, 0)) 0 else 0) ≤ WF_color F 0 := by
    by_cases hsq : F.w = F.h
    · simp only [hsq, ↓reduceIte]; exact corner_waste_min_sound F hsq 0
    · simp only [hsq, ↓reduceIte]; omega
  have hcor1_le : (if F.w = F.h then cornerWasteMin F.a F.c F.d (if F.w = F.h then boxBits F else (0, 0)) 1 else 0) ≤ WF_color F 1 := by
    by_cases hsq : F.w = F.h
    · simp only [hsq, ↓reduceIte]; exact corner_waste_min_sound F hsq 1
    · simp only [hsq, ↓reduceIte]; omega
  unfold hasSplitForBits
  dsimp only
  rw [ha_eq, hb_eq, hc_eq, hd_eq, hw_eq, hh_eq]
  rw [List.any_eq_true]
  refine ⟨(queensOfColor D 0).length, hz0_mem, ?_⟩
  rw [List.any_eq_true]
  refine ⟨dt0, List.mem_range.mpr (by omega), ?_⟩
  rw [List.any_eq_true]
  refine ⟨ds0, List.mem_range.mpr (by omega), ?_⟩
  have hcond_d : ((queensOfColor D 0).length ≥ dt0 && k - (queensOfColor D 0).length ≥ dT D - dt0 &&
      (queensOfColor D 0).length ≥ ds0 && k - (queensOfColor D 0).length ≥ dS D - ds0) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hcond_d, ↓reduceIte]
  have hv0_mem : (needyVertColor F 0).length ∈
      (if F.w % 2 = 1 then [n - k + dR D]
       else (List.range (2 * (n - k + dR D) + 1)).filter (fun v0 =>
         decide (cornerCountColor F.a F.b F.c F.d 0 ≤ v0 ∧
                 v0 ≤ 2 * (n - k + dR D) - cornerCountColor F.a F.b F.c F.d 1 ∧
                 v0 % 2 = 0))) := by
    by_cases hw_o : F.w % 2 = 1
    · simp only [hw_o, ↓reduceIte, List.mem_singleton]
      have := needyVertColor_odd_w F hw_o 0 (Or.inl rfl); omega
    · simp only [hw_o, ↓reduceIte, List.mem_filter, List.mem_range, decide_eq_true_eq]
      have ⟨hev, hge, hle⟩ := needyVertColor_even_w F (by omega) 0
      simp only [Nat.sub_zero] at hle
      rw [hcor_eq 0] at hge; rw [hcor_eq 1] at hle
      omega
  have hh0_mem : (needyHorizColor F 0).length ∈
      (if F.h % 2 = 1 then [n - k + dC D]
       else (List.range (2 * (n - k + dC D) + 1)).filter (fun h0 =>
         decide (cornerCountColor F.a F.b F.c F.d 0 ≤ h0 ∧
                 h0 ≤ 2 * (n - k + dC D) - cornerCountColor F.a F.b F.c F.d 1 ∧
                 h0 % 2 = 0))) := by
    by_cases hh_o : F.h % 2 = 1
    · simp only [hh_o, ↓reduceIte, List.mem_singleton]
      have := needyHorizColor_odd_h F hh_o 0 (Or.inl rfl); omega
    · simp only [hh_o, ↓reduceIte, List.mem_filter, List.mem_range, decide_eq_true_eq]
      have ⟨hev, hge, hle⟩ := needyHorizColor_even_h F (by omega) 0
      simp only [Nat.sub_zero] at hle
      rw [hcor_eq 0] at hge; rw [hcor_eq 1] at hle
      omega
  rw [List.any_eq_true]
  refine ⟨(needyVertColor F 0).length, hv0_mem, ?_⟩
  simp only [Bool.and_eq_true]
  constructor
  · by_cases hwh : F.w ≥ F.h
    · simp only [hwh, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
      have hV0 := identity_V_color F hwh 0
      have hV1 := identity_V_color F hwh 1
      rw [hbox_eq 0] at hV0; rw [hbox_eq 1] at hV1
      have hdT_def : dT D = k - (occTs D).length := rfl
      have hdS_def : dS D = k - (occSs D).length := rfl
      omega
    · simp [hwh]
  · rw [List.any_eq_true]
    refine ⟨(needyHorizColor F 0).length, hh0_mem, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hhw : F.h ≥ F.w
      · simp only [hhw, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq]
        have hH0 := identity_H_color F hhw 0
        have hH1 := identity_H_color F hhw 1
        rw [hbox_eq 0] at hH0; rw [hbox_eq 1] at hH1
        have hdT_def : dT D = k - (occTs D).length := rfl
        have hdS_def : dS D = k - (occSs D).length := rfl
        omega
      · simp [hhw]
    · rw [hcor_eq 0] at hF0
      have hdT_def : dT D = k - (occTs D).length := rfl
      have hdS_def : dS D = k - (occSs D).length := rfl
      omega
    · rw [hcor_eq 1] at hF1
      have hdT_def : dT D = k - (occTs D).length := rfl
      have hdS_def : dS D = k - (occSs D).length := rfl
      omega

/-- **Theorem (Priority 2 — Odd Arithmetic Colour-Perimeter Exclusion Soundness):**
    On any odd board `Q_(4m-1)` (`m ≥ 2`), every non-orthodox `2m`-queen dominating set `D`
    with frame `F` survives `isColourArithExcludedOdd` (matching `odd_enc_q59.py:is_colour_arith_excluded`). -/
theorem isColourArithExcludedOdd_sound {m : Nat} (hm : 2 ≤ m)
    (D : DomSet (4 * m - 1) (2 * m)) (F : Frame D) (hno : ¬ isOrthodox D) :
    isColourArithExcludedOdd m F.ml F.mr F.mb F.mt (dR D) (dC D) (dT D) (dS D) = false := by
  have hab := F.hab; have hbn := F.hbn; have hcd := F.hcd; have hdn := F.hdn
  have hw_eq : (4 * m - 1) - 1 - F.ml - F.mr = F.w := by unfold Frame.ml Frame.mr Frame.w; omega
  have hh_eq : (4 * m - 1) - 1 - F.mb - F.mt = F.h := by unfold Frame.mb Frame.mt Frame.h; omega
  have hsp := nonorthodox_color_split hm D hno
  unfold isColourArithExcludedOdd
  dsimp only
  rw [hw_eq, hh_eq]
  rw [Bool.not_eq_false', List.any_eq_true]
  let bits := if F.w = F.h then boxBits F else (0, 0)
  have hbits_mem : bits ∈ (if F.w = F.h then [(0, 0), (0, 1), (1, 0), (1, 1)] else [(0, 0)]) := by
    dsimp only [bits]; split
    · unfold boxBits
      by_cases h1 : occT D ((F.c : Int) - (F.a : Int)) <;>
      by_cases h2 : occS D ((F.a : Int) + (F.d : Int)) <;>
      simp [h1, h2]
    · simp
  refine ⟨bits, hbits_mem, ?_⟩
  apply hasSplitForBits_of_domSet (by omega) D F
  split
  · rename_i hforce
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq,
      List.mem_singleton] at hforce ⊢
    apply forces_equal_colors_opt_sound hm D F
    cases hforce with
    | inl h1 => cases h1 with
      | inl hns => exact Or.inl hns
      | inr hsq => exact Or.inr (Or.inl ⟨hsq.1.1, hsq.1.2, hsq.2⟩)
    | inr hd => exact Or.inr (Or.inr ⟨hno, hd⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- **Theorem (Priority 2 — Even Arithmetic Colour-Perimeter Exclusion Soundness):**
    On any even board `Q_(2k)`, every `k`-queen dominating set `D` with frame `F` (with NO
    orthodox assumption!) survives `isEvenArithExcluded` (matching `even_enc_opt.py:is_even_arith_excluded`). -/
theorem isEvenArithExcluded_sound {k : Nat}
    (D : DomSet (2 * k) k) (F : Frame D) :
    isEvenArithExcluded k F.ml F.mr F.mb F.mt (dR D) (dC D) (dT D) (dS D) = false := by
  have hab := F.hab; have hbn := F.hbn; have hcd := F.hcd; have hdn := F.hdn
  have hw_eq : (2 * k) - 1 - F.ml - F.mr = F.w := by unfold Frame.ml Frame.mr Frame.w; omega
  have hh_eq : (2 * k) - 1 - F.mb - F.mt = F.h := by unfold Frame.mb Frame.mt Frame.h; omega
  have hz := queensOfColor_sum D
  unfold isEvenArithExcluded
  dsimp only
  rw [hw_eq, hh_eq]
  rw [Bool.not_eq_false', List.any_eq_true]
  let bits := if F.w = F.h then boxBits F else (0, 0)
  have hbits_mem : bits ∈ (if F.w = F.h then [(0, 0), (0, 1), (1, 0), (1, 1)] else [(0, 0)]) := by
    dsimp only [bits]; split
    · unfold boxBits
      by_cases h1 : occT D ((F.c : Int) - (F.a : Int)) <;>
      by_cases h2 : occS D ((F.a : Int) + (F.d : Int)) <;>
      simp [h1, h2]
    · simp
  refine ⟨bits, hbits_mem, ?_⟩
  exact hasSplitForBits_of_domSet (by omega) D F (List.range (k + 1)) (List.mem_range.mpr (by omega))

#print axioms line_count_le_one_plus_deficit
#print axioms repeated_lines_le_deficit
#print axioms forces_equal_colors_opt_sound
#print axioms corner_waste_min_sound
#print axioms square_profile_color_sound
#print axioms isColourArithExcludedOdd_sound
#print axioms isEvenArithExcluded_sound

end QueenDom.ColourAndDiagRep
