/-
  Board-level definitions and counting facts shared by the half-board proofs.

  Pure Lean 4 core: no Mathlib, no `sorry`, no `native_decide`.
-/
import HalfBound.GridMean

namespace HalfBound

open QueenDom.BoardCore QueenDom.GridNullstellensatz HalfBound.GridMean

/-! ## Covers, colours, parity classes -/

/-- A half-size cover of the board of order `n`. -/
abbrev HalfCover (n : Nat) := DomSet n (n / 2)

/-- `γ(Q_n) > n/2`: no half-size cover exists. -/
def NoHalfCover (n : Nat) : Prop := HalfCover n → False

def Monochromatic {n k : Nat} (D : DomSet n k) : Prop :=
  ∀ p ∈ D.queens, ∀ q ∈ D.queens, sqColor p = sqColor q

/-- Every half-size cover of `Q_n` is monochromatic. -/
def AllHalfCoversMono (n : Nat) : Prop := ∀ D : HalfCover n, Monochromatic D

/-- Queens of colour `c`. -/
def colQ {n k : Nat} (D : DomSet n k) (c : Nat) : List Coord :=
  D.queens.filter (fun q => sqColor q == c)

def colourCount {n k : Nat} (D : DomSet n k) (c : Nat) : Nat := (colQ D c).length

def EqualColours {n k : Nat} (D : DomSet n k) : Prop :=
  colourCount D 0 = colourCount D 1

/-- Empty columns / rows of parity `p`. -/
def emptyColsPar {n k : Nat} (D : DomSet n k) (p : Nat) : List Nat :=
  (List.range n).filter (fun x => x % 2 == p && D.queens.all (fun q => q.1 != x))
def emptyRowsPar {n k : Nat} (D : DomSet n k) (p : Nat) : List Nat :=
  (List.range n).filter (fun y => y % 2 == p && D.queens.all (fun q => q.2 != y))

/-- Number of coordinates with column parity `p` and row parity `q`. -/
def cnt (l : List Coord) (p q : Nat) : Nat :=
  (l.filter (fun c => c.1 % 2 == p && c.2 % 2 == q)).length
def nCol (l : List Coord) (p : Nat) : Nat := (l.filter (fun c => c.1 % 2 == p)).length
def nRow (l : List Coord) (p : Nat) : Nat := (l.filter (fun c => c.2 % 2 == p)).length

def intList (l : List Nat) : List Int := l.map (fun x : Nat => (x : Int))

/-! ## Counting -/

theorem count_split (l : List Coord) :
    l.length = cnt l 0 0 + cnt l 0 1 + cnt l 1 0 + cnt l 1 1 ∧
    nCol l 0 = cnt l 0 0 + cnt l 0 1 ∧ nCol l 1 = cnt l 1 0 + cnt l 1 1 ∧
    nRow l 0 = cnt l 0 0 + cnt l 1 0 ∧ nRow l 1 = cnt l 0 1 + cnt l 1 1 ∧
    (l.filter (fun q => sqColor q == 0)).length = cnt l 0 0 + cnt l 1 1 ∧
    (l.filter (fun q => sqColor q == 1)).length = cnt l 0 1 + cnt l 1 0 := by
  induction l with
  | nil => simp [cnt, nCol, nRow]
  | cons x xs ih =>
    simp only [cnt, nCol, nRow] at ih ⊢
    simp only [List.filter_cons]
    have h3 : sqColor x = (x.1 % 2 + x.2 % 2) % 2 := Nat.add_mod _ _ _
    rcases Nat.mod_two_eq_zero_or_one x.1 with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one x.2 with h2 | h2 <;>
    · rw [h1, h2] at h3
      simp [h1, h2, h3]
      omega

theorem colourCount_eq (D : DomSet n k) :
    colourCount D 0 = cnt D.queens 0 0 + cnt D.queens 1 1 ∧
    colourCount D 1 = cnt D.queens 0 1 + cnt D.queens 1 0 :=
  ⟨(count_split D.queens).2.2.2.2.2.1, (count_split D.queens).2.2.2.2.2.2⟩

theorem length_range_filter_par (k p : Nat) (hp : p < 2) :
    ((List.range (2 * k)).filter (fun x => x % 2 == p)).length = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.filter_append, List.filter_append, List.length_append, List.length_append, ih]
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
      simp <;> omega

theorem length_filter_and_split {α : Type} (l : List α) (f g : α → Bool) :
    (l.filter (fun x => f x && g x)).length + (l.filter (fun x => f x && !g x)).length =
      (l.filter f).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases f x <;> cases g x <;> simp <;> omega

theorem mem_emptyColsPar {D : DomSet n k} {p x : Nat} :
    x ∈ emptyColsPar D p ↔ x < n ∧ x % 2 = p ∧ ∀ q ∈ D.queens, q.1 ≠ x := by
  simp [emptyColsPar, List.all_eq_true]

theorem mem_emptyRowsPar {D : DomSet n k} {p y : Nat} :
    y ∈ emptyRowsPar D p ↔ y < n ∧ y % 2 = p ∧ ∀ q ∈ D.queens, q.2 ≠ y := by
  simp [emptyRowsPar, List.all_eq_true]

theorem emptyColsPar_nodup (D : DomSet n k) (p : Nat) : (emptyColsPar D p).Nodup :=
  List.nodup_range.filter _
theorem emptyRowsPar_nodup (D : DomSet n k) (p : Nat) : (emptyRowsPar D p).Nodup :=
  List.nodup_range.filter _

/-- Each column of parity `p` is empty or holds a queen of column parity `p`. -/
theorem emptyCols_bound (D : DomSet n k') (hn : n = 2 * k) (p : Nat) (hp : p < 2) :
    k ≤ (emptyColsPar D p).length + nCol D.queens p := by
  have hsplit := length_filter_and_split (List.range n) (fun x => x % 2 == p)
    (fun x => D.queens.all (fun q => q.1 != x))
  have hP : ((List.range n).filter (fun x => x % 2 == p)).length = k := by
    subst hn; exact length_range_filter_par k p hp
  rw [hP] at hsplit
  have hocc : ((List.range n).filter
      (fun x => x % 2 == p && !D.queens.all (fun q => q.1 != x))).length ≤ nCol D.queens p := by
    unfold nCol
    rw [← List.length_map (f := Prod.fst)]
    have hnd : ((List.range n).filter
        (fun x => x % 2 == p && !D.queens.all (fun q => q.1 != x))).Nodup :=
      List.nodup_range.filter _
    apply List.Nodup.length_le_of_subset hnd
    intro x hx
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      List.all_eq_false] at hx
    obtain ⟨_, hxp, q, hq, hqx⟩ := hx
    have hqx' : q.1 = x := by simpa using hqx
    exact List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hqx', hxp]⟩, hqx'⟩
  unfold emptyColsPar
  omega

/-! ## Diagonal coverage of empty grids -/

theorem empty_grid_cover (D : DomSet n k) (i j c : Nat) (hc : (i + j) % 2 = c) :
    ∀ x ∈ emptyColsPar D i, ∀ y ∈ emptyRowsPar D j,
      ∃ q ∈ colQ D c, diagT q = diagT (x, y) ∨ diagS q = diagS (x, y) := by
  intro x hx y hy
  rw [mem_emptyColsPar] at hx
  rw [mem_emptyRowsPar] at hy
  obtain ⟨q, hq, hatt⟩ := D.dominates x hx.1 y hy.1
  have hd : diagT q = diagT (x, y) ∨ diagS q = diagS (x, y) := by
    unfold attacks at hatt
    rcases hatt with h | h | h
    · exact absurd h (hx.2.2 q hq)
    · exact absurd h (hy.2.2 q hq)
    · exact h
  refine ⟨q, List.mem_filter.mpr ⟨hq, ?_⟩, hd⟩
  simp only [sqColor, beq_iff_eq]
  unfold diagT diagS at hd
  simp only at hd
  omega

theorem grid_bound_colour (D : DomSet n k) (i j c : Nat) (hc : (i + j) % 2 = c)
    (hA : emptyColsPar D i ≠ []) (hB : emptyRowsPar D j ≠ []) :
    ((emptyColsPar D i).length + 1) / 2 + ((emptyRowsPar D j).length + 1) / 2 ≤
      colourCount D c + 1 :=
  grid_ceil_bound _ _ _ hA hB (emptyColsPar_nodup D i) (emptyRowsPar_nodup D j)
    (empty_grid_cover D i j c hc)

/-- The grid lemma at equality on an empty parity grid. -/
theorem grid_mean_colour (D : DomSet n k) (i j c a b : Nat) (hc : (i + j) % 2 = c)
    (hAlen : (emptyColsPar D i).length = 2 * a) (ha : 1 ≤ a)
    (hBlen : ((emptyRowsPar D j).length + 1) / 2 = b) (hb : 1 ≤ b)
    (hQ : colourCount D c + 1 = a + b) :
    (colourCount D c : Int) * sumInt (intList (emptyColsPar D i)) = 2 * a * sumU (colQ D c) :=
  grid_mean _ _ _ a b (emptyColsPar_nodup D i) (emptyRowsPar_nodup D j) hAlen ha hBlen hb hQ
    (empty_grid_cover D i j c hc)

/-! ## Parity of sums -/

theorem sumInt_par (l : List Nat) (i : Nat) (h : ∀ x ∈ l, x % 2 = i) :
    sumInt (intList l) % 2 = ((l.length * i : Nat) : Int) % 2 := by
  induction l with
  | nil => simp [intList, sumInt]
  | cons x xs ih =>
    simp only [intList, List.map_cons, sumInt, List.length_cons] at ih ⊢
    have hx := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem sumU_colour_par (l : List Coord) (c d : Nat) (hc : c < 2) (hd : (1 + c) % 2 = d) :
    sumU (l.filter (fun q => sqColor q == c)) % 2 = (cnt l 1 d : Int) % 2 := by
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> subst hd <;>
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    induction l with
    | nil => simp [sumU, sumInt, cnt]
    | cons x xs ih =>
      simp only [sumU, cnt] at ih ⊢
      simp only [List.filter_cons]
      have h3 : sqColor x = (x.1 % 2 + x.2 % 2) % 2 := Nat.add_mod _ _ _
      rcases Nat.mod_two_eq_zero_or_one x.1 with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one x.2 with h2 | h2 <;>
      · rw [h1, h2] at h3
        simp [h1, h2, h3, sumInt] <;> omega

/-! ## Monochromatic covers -/

theorem mono_of_colour_zero (D : DomSet n k) (c : Nat) (hc : c < 2) (h0 : colourCount D c = 0) :
    Monochromatic D := by
  have hall : ∀ q ∈ D.queens, sqColor q ≠ c := by
    intro q hq hqc
    have : q ∈ colQ D c := List.mem_filter.mpr ⟨hq, by simp [hqc]⟩
    unfold colourCount at h0
    rw [List.length_eq_zero_iff] at h0
    rw [h0] at this; cases this
  intro p hp q hq
  have a := hall p hp; have b := hall q hq
  have : sqColor p < 2 := Nat.mod_lt _ (by omega)
  have : sqColor q < 2 := Nat.mod_lt _ (by omega)
  omega

/-! ## Transposition -/

def transpose (D : DomSet n k) : DomSet n k where
  queens := D.queens.map Prod.swap
  nodup := nodup_map_of_inj D.nodup (fun a _ b _ h => by
    have := congrArg Prod.swap h; simpa using this)
  card := by rw [List.length_map, D.card]
  inBounds := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have := D.inBounds p hp
    exact ⟨this.2, this.1⟩
  dominates := by
    intro x hx y hy
    obtain ⟨q, hq, hatt⟩ := D.dominates y hy x hx
    refine ⟨q.swap, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
    unfold attacks diagT diagS at *
    simp only [Prod.fst_swap, Prod.snd_swap] at *
    omega

theorem transpose_emptyCols (D : DomSet n k) (p : Nat) :
    emptyColsPar (transpose D) p = emptyRowsPar D p := by
  simp [emptyColsPar, emptyRowsPar, transpose, List.all_map, Function.comp_def]

theorem transpose_emptyRows (D : DomSet n k) (p : Nat) :
    emptyRowsPar (transpose D) p = emptyColsPar D p := by
  simp [emptyColsPar, emptyRowsPar, transpose, List.all_map, Function.comp_def]

theorem sqColor_swap (q : Coord) : sqColor q.swap = sqColor q := by
  simp [sqColor, Nat.add_comm]

theorem transpose_colourCount (D : DomSet n k) (c : Nat) :
    colourCount (transpose D) c = colourCount D c := by
  simp [colourCount, colQ, transpose, List.filter_map, Function.comp_def, sqColor_swap]

theorem transpose_nCol (D : DomSet n k) (p : Nat) :
    nCol (transpose D).queens p = nRow D.queens p := by
  simp [nCol, nRow, transpose, List.filter_map, Function.comp_def]

theorem transpose_mono (D : DomSet n k) : Monochromatic (transpose D) → Monochromatic D := by
  intro h p hp q hq
  have := h p.swap (List.mem_map.mpr ⟨p, hp, rfl⟩) q.swap (List.mem_map.mpr ⟨q, hq, rfl⟩)
  rwa [sqColor_swap, sqColor_swap] at this

theorem emptyRows_bound (D : DomSet n k') (hn : n = 2 * k) (p : Nat) (hp : p < 2) :
    k ≤ (emptyRowsPar D p).length + nRow D.queens p := by
  have := emptyCols_bound (transpose D) hn p hp
  rwa [transpose_emptyCols, transpose_nCol] at this

/-! ## All four parity classes of empty lines are nonempty -/

private theorem cols_empty_gives_colours (D : DomSet n k) (hn : n = 2 * k) (hk : 1 ≤ k)
    (hmono : ¬ Monochromatic D) (p : Nat) (hp : p < 2) (hnil : emptyColsPar D p = []) :
    (k + 1) / 2 ≤ colourCount D 0 ∧ (k + 1) / 2 ≤ colourCount D 1 := by
  have hcs := count_split D.queens
  have hcard := D.card
  have hcc := colourCount_eq D
  have bc0 := emptyCols_bound D hn 0 (by decide)
  have bc1 := emptyCols_bound D hn 1 (by decide)
  have br0 := emptyRows_bound D hn 0 (by decide)
  have br1 := emptyRows_bound D hn 1 (by decide)
  have hlen0 : (emptyColsPar D p).length = 0 := by rw [hnil]; rfl
  have hrow : ∀ q < 2, emptyRowsPar D q ≠ [] := by
    intro q hq hq0
    have hl : (emptyRowsPar D q).length = 0 := by rw [hq0]; rfl
    apply hmono
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · exact mono_of_colour_zero D 1 (by decide) (by omega)
    · exact mono_of_colour_zero D 0 (by decide) (by omega)
    · exact mono_of_colour_zero D 0 (by decide) (by omega)
    · exact mono_of_colour_zero D 1 (by decide) (by omega)
  obtain ⟨y0, hy0⟩ := List.exists_mem_of_ne_nil _ (hrow 0 (by decide))
  obtain ⟨y1, hy1⟩ := List.exists_mem_of_ne_nil _ (hrow 1 (by decide))
  have hline : ∀ (i y c : Nat), (i + y % 2) % 2 = c → (∀ q ∈ D.queens, q.2 ≠ y) → y < n →
      k ≤ (emptyColsPar D i).length → (k + 1) / 2 ≤ colourCount D c := by
    intro i y c hc hy hyn hlen
    have hne : emptyColsPar D i ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen; omega
    have := grid_ceil_bound (emptyColsPar D i) [y] (colQ D c) hne (by simp)
      (emptyColsPar_nodup D i) (by simp) (by
        intro x hx y' hy'
        rw [List.mem_singleton] at hy'
        rw [hy']
        exact empty_grid_cover D i (y % 2) c hc x hx y
          (mem_emptyRowsPar.mpr ⟨hyn, rfl, hy⟩))
    simp only [List.length_singleton] at this
    unfold colourCount
    omega
  rw [mem_emptyRowsPar] at hy0 hy1
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · exact ⟨hline 1 y1 0 (by omega) hy1.2.2 hy1.1 (by omega),
      hline 1 y0 1 (by omega) hy0.2.2 hy0.1 (by omega)⟩
  · exact ⟨hline 0 y0 0 (by omega) hy0.2.2 hy0.1 (by omega),
      hline 0 y1 1 (by omega) hy1.2.2 hy1.1 (by omega)⟩

/-- If some column parity has no empty column then (for a bichromatic cover)
each colour has at least `⌈k/2⌉` queens. -/
theorem cols_nonempty_or (D : DomSet n k) (hn : n = 2 * k) (hk : 1 ≤ k)
    (hmono : ¬ Monochromatic D) :
    (∀ p < 2, emptyColsPar D p ≠ []) ∨
      ((k + 1) / 2 ≤ colourCount D 0 ∧ (k + 1) / 2 ≤ colourCount D 1) := by
  by_cases h0 : emptyColsPar D 0 = []
  · right; exact cols_empty_gives_colours D hn hk hmono 0 (by decide) h0
  by_cases h1 : emptyColsPar D 1 = []
  · right; exact cols_empty_gives_colours D hn hk hmono 1 (by decide) h1
  left
  intro p hp
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · exact h0
  · exact h1

theorem rows_nonempty_or (D : DomSet n k) (hn : n = 2 * k) (hk : 1 ≤ k)
    (hmono : ¬ Monochromatic D) :
    (∀ p < 2, emptyRowsPar D p ≠ []) ∨
      ((k + 1) / 2 ≤ colourCount D 0 ∧ (k + 1) / 2 ≤ colourCount D 1) := by
  rcases cols_nonempty_or (transpose D) hn hk (fun h => hmono (transpose_mono D h)) with h | h
  · left; intro p hp; rw [← transpose_emptyCols]; exact h p hp
  · right; rw [transpose_colourCount, transpose_colourCount] at h; exact h

theorem colourCount_total (D : DomSet n k) : colourCount D 0 + colourCount D 1 = k := by
  have := count_split D.queens
  have := colourCount_eq D
  have := D.card
  omega

/-! ## Grid parity and column-sum identities -/

/-- On an equality grid `C_i × R_j` of colour `c` with `|C_i| = 2a` equal to
the number of queens of colour `c`, the grid lemma makes the queens' column
sum equal to `ΣC_i`.  Since `|C_i|` is even and its members have one parity,
this sum is even, so an even number of colour-`c` queens stand in odd columns
(those have row parity `d = (1 + c) mod 2`). -/
theorem equality_grid_parity (D : DomSet n k) (i j c d a b : Nat) (hc2 : c < 2)
    (hc : (i + j) % 2 = c) (hd : (1 + c) % 2 = d)
    (hAlen : (emptyColsPar D i).length = 2 * a) (ha : 1 ≤ a)
    (hBlen : ((emptyRowsPar D j).length + 1) / 2 = b) (hb : 1 ≤ b)
    (hQ : colourCount D c = 2 * a) (hQ' : colourCount D c + 1 = a + b) :
    cnt D.queens 1 d % 2 = 0 := by
  have hm := grid_mean_colour D i j c a b hc hAlen ha hBlen hb hQ'
  rw [hQ] at hm
  have e : ((2 * a : Nat) : Int) = 2 * (a : Int) := by omega
  rw [e] at hm
  have hS : sumInt (intList (emptyColsPar D i)) = sumU (colQ D c) :=
    Int.eq_of_mul_eq_mul_left (by omega) hm
  have hp1 := sumInt_par (emptyColsPar D i) i (fun x hx => (mem_emptyColsPar.mp hx).2.1)
  have hp2 := sumU_colour_par D.queens c d hc2 hd
  rw [hAlen] at hp1
  have hev : (2 * a * i) % 2 = 0 := by rw [Nat.mul_assoc]; exact Nat.mul_mod_right 2 _
  unfold colQ at hS
  generalize 2 * a * i = t at hp1 hev
  omega

def occColsL (D : DomSet n k) : List Nat :=
  (List.range n).filter (fun x => !D.queens.all (fun q => q.1 != x))

theorem range_partition (D : DomSet n k) (N : Nat) :
    sumInt (intList (List.range N)) =
      sumInt (intList ((List.range N).filter
        (fun x => x % 2 == 0 && D.queens.all (fun q => q.1 != x)))) +
      sumInt (intList ((List.range N).filter
        (fun x => x % 2 == 1 && D.queens.all (fun q => q.1 != x)))) +
      sumInt (intList ((List.range N).filter (fun x => !D.queens.all (fun q => q.1 != x)))) ∧
    N = ((List.range N).filter
          (fun x => x % 2 == 0 && D.queens.all (fun q => q.1 != x))).length +
        ((List.range N).filter
          (fun x => x % 2 == 1 && D.queens.all (fun q => q.1 != x))).length +
        ((List.range N).filter (fun x => !D.queens.all (fun q => q.1 != x))).length := by
  induction N with
  | zero => simp [intList, sumInt]
  | succ N ih =>
    simp only [List.range_succ, List.filter_append, intList, List.map_append, sumInt_append,
      List.length_append] at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one N with hp | hp <;>
    cases hE : D.queens.all (fun q => q.1 != N) <;>
    simp [hp, hE, sumInt] <;> omega

theorem sumInt_range (N : Nat) : 2 * sumInt (intList (List.range N)) = (N : Int) * ((N : Int) - 1) := by
  induction N with
  | zero => simp [intList, sumInt]
  | succ N ih =>
    simp only [List.range_succ, intList, List.map_append, sumInt_append] at ih ⊢
    simp only [List.map_cons, List.map_nil, sumInt]
    push_cast
    grind

theorem sum_dedup (X : List Nat) (N : Nat) (hX : ∀ x ∈ X, x ≤ N) :
    ∃ w : Int, sumInt (intList X) = sumInt (intList (dedup X)) + w ∧ 0 ≤ w ∧
      w ≤ ((N * (X.length - (dedup X).length) : Nat) : Int) ∧ (dedup X).length ≤ X.length := by
  induction X with
  | nil => exact ⟨0, by simp [dedup, intList, sumInt]⟩
  | cons x xs ih =>
    obtain ⟨w, hw, hw0, hw1, hl⟩ := ih (fun y hy => hX y (List.mem_cons_of_mem x hy))
    have hxN := hX x (List.mem_cons_self ..)
    by_cases hx : x ∈ xs
    · have hd : dedup (x :: xs) = dedup xs := by simp [dedup, hx]
      refine ⟨w + x, ?_, by omega, ?_, ?_⟩
      · rw [hd]; simp only [intList, List.map_cons, sumInt] at hw ⊢; omega
      · rw [hd, List.length_cons, show xs.length + 1 - (dedup xs).length =
          (xs.length - (dedup xs).length) + 1 by omega, Nat.mul_succ]
        push_cast; omega
      · rw [hd, List.length_cons]; omega
    · have hd : dedup (x :: xs) = x :: dedup xs := by simp [dedup, hx]
      refine ⟨w, ?_, hw0, ?_, ?_⟩
      · rw [hd]; simp only [intList, List.map_cons, sumInt] at hw ⊢; omega
      · rw [hd, List.length_cons, List.length_cons,
          show xs.length + 1 - ((dedup xs).length + 1) = xs.length - (dedup xs).length by omega]
        exact hw1
      · rw [hd, List.length_cons, List.length_cons]; omega

theorem dedup_cols_perm (D : DomSet n k) :
    (dedup (D.queens.map Prod.fst)).Perm (occColsL D) := by
  apply nodup_perm_of_equiv (nodup_dedup _) (List.nodup_range.filter _)
  intro x
  rw [mem_dedup]
  simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true',
    List.all_eq_false]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have := D.inBounds q hq
    unfold onBoard at this
    exact ⟨this.1, q, hq, by simp⟩
  · rintro ⟨-, q, hq, hqx⟩
    exact ⟨q, hq, by simpa using hqx⟩

/-- The queens' column sum exceeds the sum of the occupied columns by `w`,
where `0 ≤ w ≤ (n-1)(k - #occupied)`. -/
theorem queen_colsum (D : DomSet n k) (hn : 1 ≤ n) :
    ∃ w : Int, sumU D.queens = sumInt (intList (occColsL D)) + w ∧ 0 ≤ w ∧
      w ≤ (((n - 1) * (k - (occColsL D).length) : Nat) : Int) := by
  let X := D.queens.map Prod.fst
  have hXb : ∀ x ∈ X, x ≤ n - 1 := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    have := D.inBounds q hq
    unfold onBoard at this; omega
  obtain ⟨w, hw, hw0, hw1, -⟩ := sum_dedup X (n - 1) hXb
  have hperm := dedup_cols_perm D
  have hsum : sumInt (intList (dedup X)) = sumInt (intList (occColsL D)) :=
    sumInt_perm (hperm.map _)
  have hlen : (dedup X).length = (occColsL D).length := hperm.length_eq
  have hXl : X.length = k := by simp [X, D.card]
  refine ⟨w, ?_, hw0, ?_⟩
  · have : sumU D.queens = sumInt (intList X) := by
      simp [sumU, intList, X, List.map_map, Function.comp_def]
    rw [this, hw, hsum]
  · rw [← hlen, ← hXl]; exact hw1

theorem sumU_colour_split (l : List Coord) :
    sumU l = sumU (l.filter (fun q => sqColor q == 0)) + sumU (l.filter (fun q => sqColor q == 1)) := by
  induction l with
  | nil => simp [sumU, sumInt]
  | cons x xs ih =>
    simp only [sumU] at ih ⊢
    simp only [List.filter_cons]
    have : sqColor x < 2 := Nat.mod_lt _ (by omega)
    rcases (show sqColor x = 0 ∨ sqColor x = 1 by omega) with h | h <;>
      simp [h, sumInt] <;> omega

theorem nodup_of_dedup_length {α : Type} [DecidableEq α] {l : List α}
    (h : (dedup l).length = l.length) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · have : (dedup (x :: xs)).length = (dedup xs).length := by simp [dedup, hx]
      have hle := dedup_length_le xs
      simp only [List.length_cons] at h
      omega
    · have : (dedup (x :: xs)).length = (dedup xs).length + 1 := by simp [dedup, hx]
      simp only [List.length_cons] at h
      exact List.nodup_cons.mpr ⟨hx, ih (by omega)⟩

/-- On a `2k`-board, if there are exactly `k` empty columns then the `k` queens
occupy `k` distinct columns. -/
theorem nodup_cols_of_empty_half (D : DomSet n k) (hn : n = 2 * k)
    (he : (emptyColsPar D 0).length + (emptyColsPar D 1).length = k) :
    (D.queens.map Prod.fst).Nodup := by
  have ⟨_, hlen⟩ := range_partition D n
  have hperm := dedup_cols_perm D
  apply nodup_of_dedup_length
  have h1 : (dedup (D.queens.map Prod.fst)).length = (occColsL D).length := hperm.length_eq
  have h2 : (D.queens.map Prod.fst).length = k := by rw [List.length_map, D.card]
  have hl0 : (List.range n).filter (fun x => x % 2 == 0 && D.queens.all (fun q => q.1 != x)) =
      emptyColsPar D 0 := rfl
  have hl1 : (List.range n).filter (fun x => x % 2 == 1 && D.queens.all (fun q => q.1 != x)) =
      emptyColsPar D 1 := rfl
  have ho : (List.range n).filter (fun x => !D.queens.all (fun q => q.1 != x)) = occColsL D := rfl
  rw [hl0, hl1, ho] at hlen
  omega

theorem nodup_rows_of_empty_half (D : DomSet n k) (hn : n = 2 * k)
    (he : (emptyRowsPar D 0).length + (emptyRowsPar D 1).length = k) :
    (D.queens.map Prod.snd).Nodup := by
  have h := nodup_cols_of_empty_half (transpose D) hn (by
    rw [transpose_emptyCols, transpose_emptyCols]; exact he)
  simpa [transpose, List.map_map, Function.comp_def] using h

/-- **Lemma `hb:single-repeat-congruence`**: on a `2k`-board with `k` queens,
if there are `k + 1` empty columns (so one occupied column repeats), the empty
columns and the `k` queen column occurrences cannot share a common mean
(`k · ΣE = (k + 1) · ΣQ`). -/
theorem single_repeat_congruence (D : DomSet n k) (hn : n = 2 * k) (hk : 1 ≤ k)
    (he : (emptyColsPar D 0).length + (emptyColsPar D 1).length = k + 1)
    (hmean : (k : Int) * (sumInt (intList (emptyColsPar D 0)) + sumInt (intList (emptyColsPar D 1))) =
      ((k : Int) + 1) * sumU D.queens) : False := by
  obtain ⟨hpart, hlen⟩ := range_partition D n
  have hrange := sumInt_range n
  obtain ⟨w, hw, hw0, hw1⟩ := queen_colsum D (by omega)
  have hl0 : (List.range n).filter (fun x => x % 2 == 0 && D.queens.all (fun q => q.1 != x)) =
      emptyColsPar D 0 := rfl
  have hl1 : (List.range n).filter (fun x => x % 2 == 1 && D.queens.all (fun q => q.1 != x)) =
      emptyColsPar D 1 := rfl
  have ho : (List.range n).filter (fun x => !D.queens.all (fun q => q.1 != x)) = occColsL D := rfl
  rw [hl0, hl1, ho] at hpart hlen
  have hocc : (occColsL D).length = k - 1 := by omega
  rw [show k - (occColsL D).length = 1 by omega, Nat.mul_one] at hw1
  let E : Int := sumInt (intList (emptyColsPar D 0)) + sumInt (intList (emptyColsPar D 1))
  let U : Int := sumU D.queens
  have hE1 : E + sumInt (intList (occColsL D)) = (k : Int) * (2 * (k : Int) - 1) := by
    have : (n : Int) = 2 * (k : Int) := by omega
    rw [this] at hrange
    grind
  have hEU : E + U = (k : Int) * (2 * (k : Int) - 1) + w := by grind
  have hdiv : (k : Int) * (E - U) = U := by grind
  have hsum : E + U = (2 * (k : Int) + 1) * (E - U) := by grind
  have key : w + 1 = (2 * (k : Int) + 1) * (E - U - ((k : Int) - 1)) := by grind
  have hpos : (0 : Int) < 2 * (k : Int) + 1 := by omega
  by_cases hu : E - U - ((k : Int) - 1) ≤ 0
  · have := Int.mul_le_mul_of_nonneg_left hu (Int.le_of_lt hpos)
    rw [Int.mul_zero] at this; omega
  · have h1 : (1 : Int) ≤ E - U - ((k : Int) - 1) := by omega
    have := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hpos)
    rw [Int.mul_one] at this; omega

end HalfBound
