/-
  Core definitions, list combinatorics, and colour-refined frame perimeter
  identities for the Queen's Graph Q_n (pure Lean 4 core, zero external
  dependencies, zero sorry, zero native_decide).

  This module provides the shared foundation for:
    1. CensusTight.lean         (odd_census.py / even_census.py corner-capacity bounds)
    2. ColourAndDiagRep.lean    (odd_diag_repeats.py, colour splits, square profile,
                                 corner waste, arithmetic colour exclusions)
    3. EvenOddlineMoments.lean  (even_oddline_moments.py Prop. 4.1 + Q_66..Q_74 exclusion)
    4. OddOrthodoxComplete.lean (odd_orthodox_moments.py + end-to-end Q_47..Q_67 exclusion)
-/

namespace QueenDom.BoardCore

/-! ### Basic list arithmetic & deduplication -/

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

theorem sumNat_append (l₁ l₂ : List Nat) :
    sumNat (l₁ ++ l₂) = sumNat l₁ + sumNat l₂ := by
  induction l₁ with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.add_assoc]

theorem sumInt_append (l₁ l₂ : List Int) :
    sumInt (l₁ ++ l₂) = sumInt l₁ + sumInt l₂ := by
  induction l₁ with
  | nil => simp [sumInt]
  | cons x xs ih => simp [sumInt, ih, Int.add_assoc]

theorem sumNat_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) :
    sumNat l₁ = sumNat l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumNat, ih]
  | swap x y l => simp [sumNat]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sumInt_perm {l₁ l₂ : List Int} (h : l₁.Perm l₂) :
    sumInt l₁ = sumInt l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [sumInt, ih]
  | swap x y l => simp [sumInt]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sumNat_map_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat (l.map (fun a => f a + g a)) = sumNat (l.map f) + sumNat (l.map g) := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih]; omega

theorem sumInt_map_add {α : Type} (l : List α) (f g : α → Int) :
    sumInt (l.map (fun a => f a + g a)) = sumInt (l.map f) + sumInt (l.map g) := by
  induction l with
  | nil => simp [sumInt]
  | cons x xs ih => simp [sumInt, ih]; omega

theorem sumNat_map_const {α : Type} (l : List α) (c : Nat) :
    sumNat (l.map (fun _ => c)) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih => simp [sumNat, ih, Nat.succ_mul]; omega

theorem sumNat_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    sumNat (l.map f) ≤ sumNat (l.map g) := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun a ha => h a (List.mem_cons_of_mem x ha))
    simp [sumNat]
    omega

theorem sumNat_map_filter_add {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    sumNat ((l.filter p).map f) + sumNat ((l.filter (fun a => !p a)).map f) =
      sumNat (l.map f) := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih =>
    cases hp : p x <;> simp [sumNat, hp] <;> omega

theorem sumNat_map_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumNat (xs.map (fun a => sumNat (ys.map (fun b => f a b)))) =
      sumNat (ys.map (fun b => sumNat (xs.map (fun a => f a b)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumNat]
    induction ys with
    | nil => rfl
    | cons y ys' ihy => simp only [List.map_cons, sumNat, Nat.zero_add]; exact ihy
  | cons x xs' ih =>
    simp only [List.map_cons, sumNat, ih]
    rw [← sumNat_map_add]

theorem sumNat_map_indicator {α : Type} (l : List α) (p : α → Bool) :
    sumNat (l.map (fun a => if p a then 1 else 0)) = (l.filter p).length := by
  induction l with
  | nil => simp [sumNat]
  | cons x xs ih =>
    cases hp : p x <;> simp [sumNat, hp, ih] <;> omega

theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

/-- Deduplicate a list using `DecidableEq`, preserving membership and yielding `Nodup`. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} {l : List α} :
    x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    by_cases hy : y ∈ ys
    · simp only [dedup, hy, ↓reduceIte, ih, List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · intro h; cases h with
        | inl heq => subst heq; exact hy
        | inr hmem => exact hmem
    · simp only [dedup, hy, ↓reduceIte, List.mem_cons, ih]

theorem nodup_dedup {α : Type} [DecidableEq α] (l : List α) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    by_cases hy : y ∈ ys
    · simp only [dedup, hy, ↓reduceIte]; exact ih
    · simp only [dedup, hy, ↓reduceIte, List.nodup_cons]
      exact ⟨fun h => hy (mem_dedup.mp h), ih⟩

theorem dedup_length_le {α : Type} [DecidableEq α] (l : List α) :
    (dedup l).length ≤ l.length := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    by_cases hy : y ∈ ys
    · simp only [dedup, hy, ↓reduceIte, List.length_cons]; omega
    · simp only [dedup, hy, ↓reduceIte, List.length_cons]; omega

theorem dedup_eq_of_nodup {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) :
    dedup l = l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rw [List.nodup_cons] at h
    simp only [dedup, h.1, ↓reduceIte, ih h.2]

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx : x ∈ l₂ := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ y ∈ xs, y ∈ l₂.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hle := ih hnd.2 hsub'
    have her : (l₂.erase x).length + 1 = l₂.length := by
      have hlen := List.length_erase_of_mem hx
      have hpos : 0 < l₂.length := List.length_pos_of_mem hx
      omega
    rw [List.length_cons]
    omega

theorem nodup_perm_of_equiv {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.Perm l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons y ys =>
      have := (heq y).mpr (List.mem_cons_self ..)
      simp at this
  | cons x xs ih =>
    rw [List.nodup_cons] at h1
    have hx2 : x ∈ l₂ := (heq x).mp (List.mem_cons_self ..)
    have hperm_l2 : l₂.Perm (x :: l₂.erase x) := List.perm_cons_erase hx2
    have hnd_er : (l₂.erase x).Nodup := h2.erase x
    have heq' : ∀ y, y ∈ xs ↔ y ∈ l₂.erase x := by
      intro y
      by_cases hyx : y = x
      · subst hyx
        constructor
        · intro h; exact absurd h h1.1
        · intro h
          have hnd_cons := hperm_l2.nodup_iff.mp h2
          rw [List.nodup_cons] at hnd_cons
          exact absurd h hnd_cons.1
      · rw [List.mem_erase_of_ne hyx, ← heq y, List.mem_cons]
        simp [hyx]
    exact (ih h1.2 hnd_er heq').cons x |>.trans hperm_l2.symm

theorem nodup_filter_length_eq {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (heq : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  (nodup_perm_of_equiv h1 h2 heq).length_eq

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    intro hmem
    rw [List.mem_map] at hmem
    match hmem with
    | ⟨y, hy, hfy⟩ =>
      have hxy := hinj y (List.mem_cons_of_mem x hy) x (List.mem_cons_self ..) hfy
      exact hnd.1 (hxy ▸ hy)

theorem sumNat_fibers {α β : Type} [DecidableEq β] (xs : List α) (f : α → β) :
    sumNat ((dedup (xs.map f)).map (fun b => (xs.filter (fun a => decide (f a = b))).length)) =
      xs.length := by
  have hcomm :
      sumNat ((dedup (xs.map f)).map (fun b => (xs.filter (fun a => decide (f a = b))).length)) =
        sumNat (xs.map (fun a => ((dedup (xs.map f)).filter (fun b => decide (f a = b))).length)) := by
    have h1 : ∀ b, (xs.filter (fun a => decide (f a = b))).length =
        sumNat (xs.map (fun a => if decide (f a = b) then 1 else 0)) := fun b =>
      (sumNat_map_indicator xs (fun a => decide (f a = b))).symm
    have h2 : ∀ a, ((dedup (xs.map f)).filter (fun b => decide (f a = b))).length =
        sumNat ((dedup (xs.map f)).map (fun b => if decide (f a = b) then 1 else 0)) := fun a =>
      (sumNat_map_indicator (dedup (xs.map f)) (fun b => decide (f a = b))).symm
    conv => lhs; arg 1; rw [List.map_congr_left (fun b _ => h1 b)]
    rw [sumNat_map_comm]
    conv => rhs; arg 1; rw [List.map_congr_left (fun a _ => h2 a)]
  rw [hcomm]
  have hone : ∀ a ∈ xs, ((dedup (xs.map f)).filter (fun b => decide (f a = b))).length = 1 := by
    intro a ha
    have hmem : f a ∈ dedup (xs.map f) := mem_dedup.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)
    have hnd := (nodup_dedup (xs.map f)).filter (fun b => decide (f a = b))
    have heq : ∀ b, b ∈ (dedup (xs.map f)).filter (fun b => decide (f a = b)) ↔ b ∈ [f a] := by
      intro b
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
      constructor
      · intro ⟨_, h⟩; exact h.symm
      · intro h; subst h; exact ⟨hmem, rfl⟩
    exact nodup_filter_length_eq hnd (by simp) heq
  calc
    sumNat (xs.map (fun a => ((dedup (xs.map f)).filter (fun b => decide (f a = b))).length))
      = sumNat (xs.map (fun _ => 1)) := congrArg sumNat (List.map_congr_left hone)
    _ = xs.length * 1 := sumNat_map_const xs 1
    _ = xs.length := Nat.mul_one _

/-! ### Queen's graph Q_n, dominating sets, line families, and colours -/

abbrev Coord := Nat × Nat

def onBoard (n : Nat) (p : Coord) : Prop := p.1 < n ∧ p.2 < n

def diagT (p : Coord) : Int := (p.2 : Int) - (p.1 : Int)

def diagS (p : Coord) : Int := (p.1 : Int) + (p.2 : Int)

def sqColor (p : Coord) : Nat := (p.1 + p.2) % 2

def intColor (z : Int) : Nat := (z % 2).toNat

theorem intColor_diagT (p : Coord) : intColor (diagT p) = sqColor p := by
  unfold intColor diagT sqColor
  omega

theorem intColor_diagS (p : Coord) : intColor (diagS p) = sqColor p := by
  unfold intColor diagS sqColor
  omega

theorem intColor_lt_two (z : Int) : intColor z = 0 ∨ intColor z = 1 := by
  unfold intColor
  omega

def attacks (q p : Coord) : Prop :=
  q.1 = p.1 ∨ q.2 = p.2 ∨ diagT q = diagT p ∨ diagS q = diagS p

instance (q p : Coord) : Decidable (attacks q p) := by
  unfold attacks; infer_instance

structure DomSet (n k : Nat) where
  queens : List Coord
  nodup : queens.Nodup
  card : queens.length = k
  inBounds : ∀ q ∈ queens, onBoard n q
  dominates : ∀ x < n, ∀ y < n, ∃ q ∈ queens, attacks q (x, y)

def occCol {n k : Nat} (D : DomSet n k) (x : Nat) : Prop := ∃ q ∈ D.queens, q.1 = x
def occRow {n k : Nat} (D : DomSet n k) (y : Nat) : Prop := ∃ q ∈ D.queens, q.2 = y
def occT {n k : Nat} (D : DomSet n k) (t : Int) : Prop := ∃ q ∈ D.queens, diagT q = t
def occS {n k : Nat} (D : DomSet n k) (s : Int) : Prop := ∃ q ∈ D.queens, diagS q = s

instance {n k : Nat} (D : DomSet n k) (x : Nat) : Decidable (occCol D x) := by
  unfold occCol; infer_instance
instance {n k : Nat} (D : DomSet n k) (y : Nat) : Decidable (occRow D y) := by
  unfold occRow; infer_instance
instance {n k : Nat} (D : DomSet n k) (t : Int) : Decidable (occT D t) := by
  unfold occT; infer_instance
instance {n k : Nat} (D : DomSet n k) (s : Int) : Decidable (occS D s) := by
  unfold occS; infer_instance

def occCols {n k : Nat} (D : DomSet n k) : List Nat := dedup (D.queens.map Prod.fst)
def occRows {n k : Nat} (D : DomSet n k) : List Nat := dedup (D.queens.map Prod.snd)
def occTs {n k : Nat} (D : DomSet n k) : List Int := dedup (D.queens.map diagT)
def occSs {n k : Nat} (D : DomSet n k) : List Int := dedup (D.queens.map diagS)

theorem mem_occCols {n k : Nat} (D : DomSet n k) (x : Nat) :
    x ∈ occCols D ↔ occCol D x := by
  simp [occCols, mem_dedup, occCol]

theorem mem_occRows {n k : Nat} (D : DomSet n k) (y : Nat) :
    y ∈ occRows D ↔ occRow D y := by
  simp [occRows, mem_dedup, occRow]

theorem mem_occTs {n k : Nat} (D : DomSet n k) (t : Int) :
    t ∈ occTs D ↔ occT D t := by
  simp [occTs, mem_dedup, occT]

theorem mem_occSs {n k : Nat} (D : DomSet n k) (s : Int) :
    s ∈ occSs D ↔ occS D s := by
  simp [occSs, mem_dedup, occS]

theorem occCols_le_k {n k : Nat} (D : DomSet n k) : (occCols D).length ≤ k := by
  calc (occCols D).length ≤ (D.queens.map Prod.fst).length := dedup_length_le _
    _ = k := by rw [List.length_map, D.card]

theorem occRows_le_k {n k : Nat} (D : DomSet n k) : (occRows D).length ≤ k := by
  calc (occRows D).length ≤ (D.queens.map Prod.snd).length := dedup_length_le _
    _ = k := by rw [List.length_map, D.card]

theorem occTs_le_k {n k : Nat} (D : DomSet n k) : (occTs D).length ≤ k := by
  calc (occTs D).length ≤ (D.queens.map diagT).length := dedup_length_le _
    _ = k := by rw [List.length_map, D.card]

theorem occSs_le_k {n k : Nat} (D : DomSet n k) : (occSs D).length ≤ k := by
  calc (occSs D).length ≤ (D.queens.map diagS).length := dedup_length_le _
    _ = k := by rw [List.length_map, D.card]

def dC {n k : Nat} (D : DomSet n k) : Nat := k - (occCols D).length
def dR {n k : Nat} (D : DomSet n k) : Nat := k - (occRows D).length
def dT {n k : Nat} (D : DomSet n k) : Nat := k - (occTs D).length
def dS {n k : Nat} (D : DomSet n k) : Nat := k - (occSs D).length

def emptyCols {n k : Nat} (D : DomSet n k) : List Nat :=
  (List.range n).filter (fun x => !(decide (occCol D x)))

def emptyRows {n k : Nat} (D : DomSet n k) : List Nat :=
  (List.range n).filter (fun y => !(decide (occRow D y)))

theorem occCols_length_eq_filter {n k : Nat} (D : DomSet n k) :
    (occCols D).length = ((List.range n).filter (fun x => decide (occCol D x))).length := by
  apply nodup_filter_length_eq (nodup_dedup (D.queens.map Prod.fst)) ((List.nodup_range).filter _)
  intro x
  rw [show dedup (D.queens.map Prod.fst) = occCols D from rfl, mem_occCols]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    match h with
    | ⟨q, hq, hqx⟩ =>
      exact ⟨hqx ▸ (D.inBounds q hq).1, ⟨q, hq, hqx⟩⟩
  · intro ⟨_, h⟩; exact h

theorem occRows_length_eq_filter {n k : Nat} (D : DomSet n k) :
    (occRows D).length = ((List.range n).filter (fun y => decide (occRow D y))).length := by
  apply nodup_filter_length_eq (nodup_dedup (D.queens.map Prod.snd)) ((List.nodup_range).filter _)
  intro y
  rw [show dedup (D.queens.map Prod.snd) = occRows D from rfl, mem_occRows]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h
    match h with
    | ⟨q, hq, hqy⟩ =>
      exact ⟨hqy ▸ (D.inBounds q hq).2, ⟨q, hq, hqy⟩⟩
  · intro ⟨_, h⟩; exact h

theorem emptyCols_length {n k : Nat} (D : DomSet n k) :
    (emptyCols D).length + (occCols D).length = n := by
  unfold emptyCols
  rw [occCols_length_eq_filter]
  have h := length_filter_add_not (List.range n) (fun x => decide (occCol D x))
  rw [List.length_range] at h
  omega

theorem emptyRows_length {n k : Nat} (D : DomSet n k) :
    (emptyRows D).length + (occRows D).length = n := by
  unfold emptyRows
  rw [occRows_length_eq_filter]
  have h := length_filter_add_not (List.range n) (fun y => decide (occRow D y))
  rw [List.length_range] at h
  omega

/-- Every square `(x, y)` in an empty column and empty row must be covered by an
    occupied difference diagonal or occupied sum diagonal. -/
theorem empty_intersection_diag_covered {n k : Nat} (D : DomSet n k)
    {x y : Nat} (hx : x < n) (hy : y < n) (hcx : ¬ occCol D x) (hry : ¬ occRow D y) :
    occT D (diagT (x, y)) ∨ occS D (diagS (x, y)) := by
  match D.dominates x hx y hy with
  | ⟨q, hq, hatt⟩ =>
    cases hatt with
    | inl h1 => exact absurd ⟨q, hq, h1⟩ hcx
    | inr h2 =>
      cases h2 with
      | inl h3 => exact absurd ⟨q, hq, h3⟩ hry
      | inr h4 =>
        cases h4 with
        | inl h5 => exact Or.inl ⟨q, hq, h5⟩
        | inr h6 => exact Or.inr ⟨q, hq, h6⟩

/-! ### Diagonal lines tagged as `Sum Int Int` (`.inl t` = T-diag, `.inr s` = S-diag) -/

abbrev DiagLine := Int ⊕ Int

def diagLineColor : DiagLine → Nat
  | .inl t => intColor t
  | .inr s => intColor s

def onDiagLine (L : DiagLine) (p : Coord) : Bool :=
  match L with
  | .inl t => decide (diagT p = t)
  | .inr s => decide (diagS p = s)

theorem onDiagLine_inl (t : Int) (p : Coord) :
    onDiagLine (.inl t) p = true ↔ diagT p = t := by
  simp [onDiagLine]

theorem onDiagLine_inr (s : Int) (p : Coord) :
    onDiagLine (.inr s) p = true ↔ diagS p = s := by
  simp [onDiagLine]

theorem decide_sqColor_eq_one (q : Coord) :
    decide (sqColor q = 1) = !(decide (sqColor q = 0)) := by
  unfold sqColor
  if h : (q.1 + q.2) % 2 = 0 then
    simp [h]
  else
    have h1 : (q.1 + q.2) % 2 = 1 := by omega
    simp [h1]

theorem decide_diagLineColor_eq_one (L : DiagLine) :
    decide (diagLineColor L = 1) = !(decide (diagLineColor L = 0)) := by
  cases L with
  | inl t =>
    simp only [diagLineColor]
    cases intColor_lt_two t with
    | inl h0 => simp [h0]
    | inr h1 => simp [h1]
  | inr s =>
    simp only [diagLineColor]
    cases intColor_lt_two s with
    | inl h0 => simp [h0]
    | inr h1 => simp [h1]

def occDiags {n k : Nat} (D : DomSet n k) : List DiagLine :=
  (occTs D).map Sum.inl ++ (occSs D).map Sum.inr

theorem nodup_occDiags {n k : Nat} (D : DomSet n k) : (occDiags D).Nodup := by
  unfold occDiags
  rw [List.nodup_append]
  refine ⟨nodup_map_of_inj (nodup_dedup _) (fun _ _ _ _ h => Sum.inl.inj h),
          nodup_map_of_inj (nodup_dedup _) (fun _ _ _ _ h => Sum.inr.inj h), ?_⟩
  intro x hx y hy
  rw [List.mem_map] at hx hy
  match hx, hy with
  | ⟨_, _, h1⟩, ⟨_, _, h2⟩ =>
    subst h1; subst h2
    intro heq; cases heq

theorem occDiags_length {n k : Nat} (D : DomSet n k) :
    (occDiags D).length = (occTs D).length + (occSs D).length := by
  simp [occDiags]

def occDiagsColor {n k : Nat} (D : DomSet n k) (p : Nat) : List DiagLine :=
  (occDiags D).filter (fun L => decide (diagLineColor L = p))

theorem occDiagsColor_sum {n k : Nat} (D : DomSet n k) :
    (occDiagsColor D 0).length + (occDiagsColor D 1).length = (occDiags D).length := by
  unfold occDiagsColor
  have h1 : (occDiags D).filter (fun L => decide (diagLineColor L = 1)) =
      (occDiags D).filter (fun L => !(decide (diagLineColor L = 0))) := by
    apply List.filter_congr
    intro L _
    cases L with
    | inl t =>
      have hc := intColor_lt_two t
      simp only [diagLineColor]
      cases hc with
      | inl h0 => simp [h0]
      | inr h1 => simp [h1]
    | inr s =>
      have hc := intColor_lt_two s
      simp only [diagLineColor]
      cases hc with
      | inl h0 => simp [h0]
      | inr h1 => simp [h1]
  rw [h1]
  exact length_filter_add_not (occDiags D) (fun L => decide (diagLineColor L = 0))

/-! ### Frame of a dominating set & perimeter double-counting -/

structure Frame {n k : Nat} (D : DomSet n k) where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  hab : a < b
  hbn : b < n
  hcd : c < d
  hdn : d < n
  empty_a : ¬ occCol D a
  empty_b : ¬ occCol D b
  empty_c : ¬ occRow D c
  empty_d : ¬ occRow D d
  occ_left : ∀ x < a, occCol D x
  occ_right : ∀ x, b < x → x < n → occCol D x
  occ_bottom : ∀ y < c, occRow D y
  occ_top : ∀ y, d < y → y < n → occRow D y

def Frame.ml {n k : Nat} {D : DomSet n k} (F : Frame D) : Nat := F.a
def Frame.mr {n k : Nat} {D : DomSet n k} (F : Frame D) : Nat := n - 1 - F.b
def Frame.mb {n k : Nat} {D : DomSet n k} (F : Frame D) : Nat := F.c
def Frame.mt {n k : Nat} {D : DomSet n k} (F : Frame D) : Nat := n - 1 - F.d
def Frame.w {n k : Nat} {D : DomSet n k} (F : Frame D) : Nat := F.b - F.a
def Frame.h {n k : Nat} {D : DomSet n k} (F : Frame D) : Nat := F.d - F.c

/-- Every empty column lies in `[a, b]`. -/
theorem Frame.emptyCol_bounds {n k : Nat} {D : DomSet n k} (F : Frame D)
    {x : Nat} (hx : x ∈ emptyCols D) : F.a ≤ x ∧ x ≤ F.b := by
  simp only [emptyCols, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not] at hx
  constructor
  · if hlt : x < F.a then exact absurd (F.occ_left x hlt) hx.2 else omega
  · if hgt : F.b < x then exact absurd (F.occ_right x hgt hx.1) hx.2 else omega

/-- Every empty row lies in `[c, d]`. -/
theorem Frame.emptyRow_bounds {n k : Nat} {D : DomSet n k} (F : Frame D)
    {y : Nat} (hy : y ∈ emptyRows D) : F.c ≤ y ∧ y ≤ F.d := by
  simp only [emptyRows, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not] at hy
  constructor
  · if hlt : y < F.c then exact absurd (F.occ_bottom y hlt) hy.2 else omega
  · if hgt : F.d < y then exact absurd (F.occ_top y hgt hy.1) hy.2 else omega

/-- Closed range `[lo, hi]` as a Nodup list of Nats. -/
def closedRange (lo hi : Nat) : List Nat :=
  (List.range (hi + 1 - lo)).map (fun i => lo + i)

theorem mem_closedRange {lo hi x : Nat} (hle : lo ≤ hi) :
    x ∈ closedRange lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  unfold closedRange
  rw [List.mem_map]
  constructor
  · intro ⟨i, hi_mem, heq⟩
    rw [List.mem_range] at hi_mem
    omega
  · intro ⟨h1, h2⟩
    exact ⟨x - lo, List.mem_range.mpr (by omega), by omega⟩

theorem nodup_closedRange (lo hi : Nat) : (closedRange lo hi).Nodup := by
  unfold closedRange
  exact nodup_map_of_inj List.nodup_range (fun _ _ _ _ h => by omega)

/-- The four sides of the frame rectangle (with corners deduplicated on `frameBoundary`). -/
def vertSides {n k : Nat} {D : DomSet n k} (F : Frame D) : List Coord :=
  (closedRange F.c F.d).map (fun y => (F.a, y)) ++
  (closedRange F.c F.d).map (fun y => (F.b, y))

def horizSides {n k : Nat} {D : DomSet n k} (F : Frame D) : List Coord :=
  (closedRange F.a F.b).map (fun x => (x, F.c)) ++
  (closedRange F.a F.b).map (fun x => (x, F.d))

def frameCorners {n k : Nat} {D : DomSet n k} (F : Frame D) : List Coord :=
  [(F.a, F.c), (F.a, F.d), (F.b, F.c), (F.b, F.d)]

def frameBoundary {n k : Nat} {D : DomSet n k} (F : Frame D) : List Coord :=
  dedup (vertSides F ++ horizSides F)

theorem nodup_vertSides {n k : Nat} {D : DomSet n k} (F : Frame D) :
    (vertSides F).Nodup := by
  unfold vertSides
  rw [List.nodup_append]
  have hab := F.hab
  refine ⟨nodup_map_of_inj (nodup_closedRange _ _) (fun _ _ _ _ h => by injection h),
          nodup_map_of_inj (nodup_closedRange _ _) (fun _ _ _ _ h => by injection h), ?_⟩
  intro p hp q hq heq
  rw [List.mem_map] at hp hq
  match hp, hq with
  | ⟨_, _, h1⟩, ⟨_, _, h2⟩ =>
    subst h1; subst h2
    injection heq with hx _
    omega

theorem nodup_horizSides {n k : Nat} {D : DomSet n k} (F : Frame D) :
    (horizSides F).Nodup := by
  unfold horizSides
  rw [List.nodup_append]
  have hcd := F.hcd
  refine ⟨nodup_map_of_inj (nodup_closedRange _ _) (fun _ _ _ _ h => by injection h),
          nodup_map_of_inj (nodup_closedRange _ _) (fun _ _ _ _ h => by injection h), ?_⟩
  intro p hp q hq heq
  rw [List.mem_map] at hp hq
  match hp, hq with
  | ⟨_, _, h1⟩, ⟨_, _, h2⟩ =>
    subst h1; subst h2
    injection heq with _ hy
    omega

theorem nodup_frameCorners {n k : Nat} {D : DomSet n k} (F : Frame D) :
    (frameCorners F).Nodup := by
  have hab := F.hab
  have hcd := F.hcd
  unfold frameCorners
  simp [List.nodup_cons, Prod.mk.injEq, Nat.ne_of_lt hab, Nat.ne_of_lt hcd]

theorem mem_vertSides {n k : Nat} {D : DomSet n k} (F : Frame D) (p : Coord) :
    p ∈ vertSides F ↔ (p.1 = F.a ∨ p.1 = F.b) ∧ F.c ≤ p.2 ∧ p.2 ≤ F.d := by
  unfold vertSides
  rw [List.mem_append, List.mem_map, List.mem_map]
  have hcd : F.c ≤ F.d := Nat.le_of_lt F.hcd
  constructor
  · intro h
    cases h with
    | inl h1 =>
      match h1 with
      | ⟨y, hy, heq⟩ =>
        have hb := (mem_closedRange hcd).mp hy
        subst heq; exact ⟨Or.inl rfl, hb⟩
    | inr h2 =>
      match h2 with
      | ⟨y, hy, heq⟩ =>
        have hb := (mem_closedRange hcd).mp hy
        subst heq; exact ⟨Or.inr rfl, hb⟩
  · intro ⟨hx, hy1, hy2⟩
    have hy := (mem_closedRange hcd).mpr ⟨hy1, hy2⟩
    cases hx with
    | inl ha => exact Or.inl ⟨p.2, hy, Prod.ext ha.symm rfl⟩
    | inr hb => exact Or.inr ⟨p.2, hy, Prod.ext hb.symm rfl⟩

theorem mem_horizSides {n k : Nat} {D : DomSet n k} (F : Frame D) (p : Coord) :
    p ∈ horizSides F ↔ F.a ≤ p.1 ∧ p.1 ≤ F.b ∧ (p.2 = F.c ∨ p.2 = F.d) := by
  unfold horizSides
  rw [List.mem_append, List.mem_map, List.mem_map]
  have hab : F.a ≤ F.b := Nat.le_of_lt F.hab
  constructor
  · intro h
    cases h with
    | inl h1 =>
      match h1 with
      | ⟨x, hx, heq⟩ =>
        have hb := (mem_closedRange hab).mp hx
        subst heq; exact ⟨hb.1, hb.2, Or.inl rfl⟩
    | inr h2 =>
      match h2 with
      | ⟨x, hx, heq⟩ =>
        have hb := (mem_closedRange hab).mp hx
        subst heq; exact ⟨hb.1, hb.2, Or.inr rfl⟩
  · intro ⟨hx1, hx2, hy⟩
    have hx := (mem_closedRange hab).mpr ⟨hx1, hx2⟩
    cases hy with
    | inl hc => exact Or.inl ⟨p.1, hx, Prod.ext rfl hc.symm⟩
    | inr hd => exact Or.inr ⟨p.1, hx, Prod.ext rfl hd.symm⟩

theorem mem_frameBoundary {n k : Nat} {D : DomSet n k} (F : Frame D) (p : Coord) :
    p ∈ frameBoundary F ↔
      F.a ≤ p.1 ∧ p.1 ≤ F.b ∧ F.c ≤ p.2 ∧ p.2 ≤ F.d ∧
      (p.1 = F.a ∨ p.1 = F.b ∨ p.2 = F.c ∨ p.2 = F.d) := by
  unfold frameBoundary
  rw [mem_dedup, List.mem_append, mem_vertSides, mem_horizSides]
  have hab := F.hab
  have hcd := F.hcd
  constructor
  · intro h
    cases h with
    | inl hv =>
      match hv with
      | ⟨hx, hy1, hy2⟩ =>
        cases hx with
        | inl ha => exact ⟨by omega, by omega, hy1, hy2, Or.inl ha⟩
        | inr hb => exact ⟨by omega, by omega, hy1, hy2, Or.inr (Or.inl hb)⟩
    | inr hh =>
      match hh with
      | ⟨hx1, hx2, hy⟩ =>
        cases hy with
        | inl hc => exact ⟨hx1, hx2, by omega, by omega, Or.inr (Or.inr (Or.inl hc))⟩
        | inr hd => exact ⟨hx1, hx2, by omega, by omega, Or.inr (Or.inr (Or.inr hd))⟩
  · intro ⟨hx1, hx2, hy1, hy2, hside⟩
    cases hside with
    | inl ha => exact Or.inl ⟨Or.inl ha, hy1, hy2⟩
    | inr h2 =>
      cases h2 with
      | inl hb => exact Or.inl ⟨Or.inr hb, hy1, hy2⟩
      | inr h3 => exact Or.inr ⟨hx1, hx2, h3⟩

/-! ### Geometric hit-count bounds for a diagonal line on the frame rectangle -/

/-- Any diagonal line hits the frame boundary in at most 2 points. -/
theorem diagLine_hits_boundary_le_two {n k : Nat} {D : DomSet n k} (F : Frame D) (L : DiagLine) :
    ((frameBoundary F).filter (onDiagLine L)).length ≤ 2 := by
  -- Every point `(x, y)` on `L ∩ frameBoundary F` has its x-coordinate uniquely determining `y`,
  -- AND lies in `{min_x, max_x}` of `L ∩ [a, b] × [c, d]`:
  -- specifically, for `.inl t` (`y = x + t`), `x` must equal `max a (c - t)` or `min b (d - t)`!
  -- For `.inr s` (`y = s - x`), `x` must equal `max a (s - d)` or `min b (s - c)`!
  have hab := F.hab
  have hcd := F.hcd
  cases L with
  | inl t =>
    let x₁ : Int := max (F.a : Int) ((F.c : Int) - t)
    let x₂ : Int := min (F.b : Int) ((F.d : Int) - t)
    have hsub : ∀ p ∈ (frameBoundary F).filter (onDiagLine (.inl t)),
        p ∈ [(x₁.toNat, (x₁ + t).toNat), (x₂.toNat, (x₂ + t).toNat)] := by
      intro p hp
      simp only [List.mem_filter, mem_frameBoundary, onDiagLine_inl, diagT] at hp
      match hp with
      | ⟨⟨hx1, hx2, hy1, hy2, hside⟩, ht⟩ =>
        have hcases : (p.1 : Int) = x₁ ∨ (p.1 : Int) = x₂ := by
          cases hside with
          | inl ha => left; omega
          | inr h2 =>
            cases h2 with
            | inl hb => right; omega
            | inr h3 =>
              cases h3 with
              | inl hc => left; omega
              | inr hd => right; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        cases hcases with
        | inl h1 => left; exact Prod.ext (by omega) (by omega)
        | inr h2 => right; exact Prod.ext (by omega) (by omega)
    exact nodup_length_le_of_subset ((nodup_dedup _).filter _) hsub
  | inr s =>
    let x₁ : Int := max (F.a : Int) (s - (F.d : Int))
    let x₂ : Int := min (F.b : Int) (s - (F.c : Int))
    have hsub : ∀ p ∈ (frameBoundary F).filter (onDiagLine (.inr s)),
        p ∈ [(x₁.toNat, (s - x₁).toNat), (x₂.toNat, (s - x₂).toNat)] := by
      intro p hp
      simp only [List.mem_filter, mem_frameBoundary, onDiagLine_inr, diagS] at hp
      match hp with
      | ⟨⟨hx1, hx2, hy1, hy2, hside⟩, hs⟩ =>
        have hcases : (p.1 : Int) = x₁ ∨ (p.1 : Int) = x₂ := by
          cases hside with
          | inl ha => left; omega
          | inr h2 =>
            cases h2 with
            | inl hb => right; omega
            | inr h3 =>
              cases h3 with
              | inl hc => right; omega
              | inr hd => left; omega
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        cases hcases with
        | inl h1 => left; exact Prod.ext (by omega) (by omega)
        | inr h2 => right; exact Prod.ext (by omega) (by omega)
    exact nodup_length_le_of_subset ((nodup_dedup _).filter _) hsub

/-- Whether `L` is one of the two corner-to-corner box diagonals on a square frame (`w = h`). -/
def isBoxDiag {n k : Nat} {D : DomSet n k} (F : Frame D) (L : DiagLine) : Bool :=
  decide (F.w = F.h) &&
    match L with
    | .inl t => decide (t = (F.c : Int) - (F.a : Int))
    | .inr s => decide (s = (F.a : Int) + (F.d : Int))

/-- When `w ≥ h`, every diagonal hits `vertSides F` in at most `1 + [isBoxDiag F L]` points. -/
theorem diagLine_hits_vertSides_le {n k : Nat} {D : DomSet n k} (F : Frame D)
    (hwh : F.h ≤ F.w) (L : DiagLine) :
    ((vertSides F).filter (onDiagLine L)).length ≤ 1 + if isBoxDiag F L then 1 else 0 := by
  have hab := F.hab
  have hcd := F.hcd
  have hw : F.w = F.b - F.a := rfl
  have hh : F.h = F.d - F.c := rfl
  -- At most 2 points in `vertSides F` (one on col a, one on col b).
  -- If BOTH hit, then `w = h` and `L` must be the corresponding box diagonal!
  cases L with
  | inl t =>
    have hsub2 : ∀ p ∈ (vertSides F).filter (onDiagLine (.inl t)),
        p ∈ [(F.a, ((F.a : Int) + t).toNat), (F.b, ((F.b : Int) + t).toNat)] := by
      intro p hp
      simp only [List.mem_filter, mem_vertSides, onDiagLine_inl, diagT] at hp
      match hp with
      | ⟨⟨hx, _, _⟩, ht⟩ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        cases hx with
        | inl ha => left; exact Prod.ext ha (by omega)
        | inr hb => right; exact Prod.ext hb (by omega)
    if hbox : isBoxDiag F (.inl t) then
      simp only [hbox, ↓reduceIte]
      exact nodup_length_le_of_subset ((nodup_vertSides F).filter _) hsub2
    else
      simp only [hbox, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      if hA : ∃ y, (F.a, y) ∈ (vertSides F).filter (onDiagLine (.inl t)) then
        match hA with
        | ⟨yA, hyA⟩ =>
          have hsub1 : ∀ p ∈ (vertSides F).filter (onDiagLine (.inl t)), p ∈ [(F.a, yA)] := by
            intro p hp
            simp only [List.mem_filter, mem_vertSides, onDiagLine_inl, diagT] at hyA hp
            simp only [List.mem_singleton]
            match hp.1.1 with
            | Or.inl ha => exact Prod.ext ha (by omega)
            | Or.inr hb =>
              exfalso
              have heq_wh : F.w = F.h := by omega
              have ht_eq : t = (F.c : Int) - (F.a : Int) := by omega
              have : isBoxDiag F (.inl t) = true := by
                simp [isBoxDiag, heq_wh, ht_eq]
              exact hbox this
          exact nodup_length_le_of_subset ((nodup_vertSides F).filter _) hsub1
      else
        have hsub1 : ∀ p ∈ (vertSides F).filter (onDiagLine (.inl t)),
            p ∈ [(F.b, ((F.b : Int) + t).toNat)] := by
          intro p hp
          simp only [List.mem_filter, mem_vertSides, onDiagLine_inl, diagT] at hp
          simp only [List.mem_singleton]
          match hp.1.1 with
          | Or.inl ha =>
            exfalso
            have hpA : (F.a, p.2) ∈ (vertSides F).filter (onDiagLine (.inl t)) := by
              simp only [List.mem_filter, mem_vertSides, onDiagLine_inl, diagT]
              exact ⟨⟨Or.inl trivial, hp.1.2⟩, by omega⟩
            exact hA ⟨p.2, hpA⟩
          | Or.inr hb => exact Prod.ext hb (by omega)
        exact nodup_length_le_of_subset ((nodup_vertSides F).filter _) hsub1
  | inr s =>
    have hsub2 : ∀ p ∈ (vertSides F).filter (onDiagLine (.inr s)),
        p ∈ [(F.a, (s - (F.a : Int)).toNat), (F.b, (s - (F.b : Int)).toNat)] := by
      intro p hp
      simp only [List.mem_filter, mem_vertSides, onDiagLine_inr, diagS] at hp
      match hp with
      | ⟨⟨hx, _, _⟩, hs⟩ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        cases hx with
        | inl ha => left; exact Prod.ext ha (by omega)
        | inr hb => right; exact Prod.ext hb (by omega)
    if hbox : isBoxDiag F (.inr s) then
      simp only [hbox, ↓reduceIte]
      exact nodup_length_le_of_subset ((nodup_vertSides F).filter _) hsub2
    else
      simp only [hbox, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      if hA : ∃ y, (F.a, y) ∈ (vertSides F).filter (onDiagLine (.inr s)) then
        match hA with
        | ⟨yA, hyA⟩ =>
          have hsub1 : ∀ p ∈ (vertSides F).filter (onDiagLine (.inr s)), p ∈ [(F.a, yA)] := by
            intro p hp
            simp only [List.mem_filter, mem_vertSides, onDiagLine_inr, diagS] at hyA hp
            simp only [List.mem_singleton]
            match hp.1.1 with
            | Or.inl ha => exact Prod.ext ha (by omega)
            | Or.inr hb =>
              exfalso
              have heq_wh : F.w = F.h := by omega
              have hs_eq : s = (F.a : Int) + (F.d : Int) := by omega
              have : isBoxDiag F (.inr s) = true := by
                simp [isBoxDiag, heq_wh, hs_eq]
              exact hbox this
          exact nodup_length_le_of_subset ((nodup_vertSides F).filter _) hsub1
      else
        have hsub1 : ∀ p ∈ (vertSides F).filter (onDiagLine (.inr s)),
            p ∈ [(F.b, (s - (F.b : Int)).toNat)] := by
          intro p hp
          simp only [List.mem_filter, mem_vertSides, onDiagLine_inr, diagS] at hp
          simp only [List.mem_singleton]
          match hp.1.1 with
          | Or.inl ha =>
            exfalso
            have hpA : (F.a, p.2) ∈ (vertSides F).filter (onDiagLine (.inr s)) := by
              simp only [List.mem_filter, mem_vertSides, onDiagLine_inr, diagS]
              exact ⟨⟨Or.inl trivial, hp.1.2⟩, by omega⟩
            exact hA ⟨p.2, hpA⟩
          | Or.inr hb => exact Prod.ext hb (by omega)
        exact nodup_length_le_of_subset ((nodup_vertSides F).filter _) hsub1

/-- Symmetric bound: when `h ≥ w`, every diagonal hits `horizSides F` in at most `1 + [isBoxDiag F L]` points. -/
theorem diagLine_hits_horizSides_le {n k : Nat} {D : DomSet n k} (F : Frame D)
    (hhw : F.w ≤ F.h) (L : DiagLine) :
    ((horizSides F).filter (onDiagLine L)).length ≤ 1 + if isBoxDiag F L then 1 else 0 := by
  have hab := F.hab
  have hcd := F.hcd
  have hw : F.w = F.b - F.a := rfl
  have hh : F.h = F.d - F.c := rfl
  cases L with
  | inl t =>
    have hsub2 : ∀ p ∈ (horizSides F).filter (onDiagLine (.inl t)),
        p ∈ [(((F.c : Int) - t).toNat, F.c), (((F.d : Int) - t).toNat, F.d)] := by
      intro p hp
      simp only [List.mem_filter, mem_horizSides, onDiagLine_inl, diagT] at hp
      match hp with
      | ⟨⟨_, _, hy⟩, ht⟩ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        cases hy with
        | inl hc => left; exact Prod.ext (by omega) hc
        | inr hd => right; exact Prod.ext (by omega) hd
    if hbox : isBoxDiag F (.inl t) then
      simp only [hbox, ↓reduceIte]
      exact nodup_length_le_of_subset ((nodup_horizSides F).filter _) hsub2
    else
      simp only [hbox, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      if hC : ∃ x, (x, F.c) ∈ (horizSides F).filter (onDiagLine (.inl t)) then
        match hC with
        | ⟨xC, hxC⟩ =>
          have hsub1 : ∀ p ∈ (horizSides F).filter (onDiagLine (.inl t)), p ∈ [(xC, F.c)] := by
            intro p hp
            simp only [List.mem_filter, mem_horizSides, onDiagLine_inl, diagT] at hxC hp
            simp only [List.mem_singleton]
            match hp.1.2.2 with
            | Or.inl hc => exact Prod.ext (by omega) hc
            | Or.inr hd =>
              exfalso
              have heq_wh : F.w = F.h := by omega
              have ht_eq : t = (F.c : Int) - (F.a : Int) := by omega
              have : isBoxDiag F (.inl t) = true := by
                simp [isBoxDiag, heq_wh, ht_eq]
              exact hbox this
          exact nodup_length_le_of_subset ((nodup_horizSides F).filter _) hsub1
      else
        have hsub1 : ∀ p ∈ (horizSides F).filter (onDiagLine (.inl t)),
            p ∈ [(((F.d : Int) - t).toNat, F.d)] := by
          intro p hp
          simp only [List.mem_filter, mem_horizSides, onDiagLine_inl, diagT] at hp
          simp only [List.mem_singleton]
          match hp.1.2.2 with
          | Or.inl hc =>
            exfalso
            have hpC : (p.1, F.c) ∈ (horizSides F).filter (onDiagLine (.inl t)) := by
              simp only [List.mem_filter, mem_horizSides, onDiagLine_inl, diagT]
              exact ⟨⟨hp.1.1, hp.1.2.1, Or.inl trivial⟩, by omega⟩
            exact hC ⟨p.1, hpC⟩
          | Or.inr hd => exact Prod.ext (by omega) hd
        exact nodup_length_le_of_subset ((nodup_horizSides F).filter _) hsub1
  | inr s =>
    have hsub2 : ∀ p ∈ (horizSides F).filter (onDiagLine (.inr s)),
        p ∈ [((s - (F.c : Int)).toNat, F.c), ((s - (F.d : Int)).toNat, F.d)] := by
      intro p hp
      simp only [List.mem_filter, mem_horizSides, onDiagLine_inr, diagS] at hp
      match hp with
      | ⟨⟨_, _, hy⟩, hs⟩ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        cases hy with
        | inl hc => left; exact Prod.ext (by omega) hc
        | inr hd => right; exact Prod.ext (by omega) hd
    if hbox : isBoxDiag F (.inr s) then
      simp only [hbox, ↓reduceIte]
      exact nodup_length_le_of_subset ((nodup_horizSides F).filter _) hsub2
    else
      simp only [hbox, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      if hC : ∃ x, (x, F.c) ∈ (horizSides F).filter (onDiagLine (.inr s)) then
        match hC with
        | ⟨xC, hxC⟩ =>
          have hsub1 : ∀ p ∈ (horizSides F).filter (onDiagLine (.inr s)), p ∈ [(xC, F.c)] := by
            intro p hp
            simp only [List.mem_filter, mem_horizSides, onDiagLine_inr, diagS] at hxC hp
            simp only [List.mem_singleton]
            match hp.1.2.2 with
            | Or.inl hc => exact Prod.ext (by omega) hc
            | Or.inr hd =>
              exfalso
              have heq_wh : F.w = F.h := by omega
              have hs_eq : s = (F.a : Int) + (F.d : Int) := by omega
              have : isBoxDiag F (.inr s) = true := by
                simp [isBoxDiag, heq_wh, hs_eq]
              exact hbox this
          exact nodup_length_le_of_subset ((nodup_horizSides F).filter _) hsub1
      else
        have hsub1 : ∀ p ∈ (horizSides F).filter (onDiagLine (.inr s)),
            p ∈ [((s - (F.d : Int)).toNat, F.d)] := by
          intro p hp
          simp only [List.mem_filter, mem_horizSides, onDiagLine_inr, diagS] at hp
          simp only [List.mem_singleton]
          match hp.1.2.2 with
          | Or.inl hc =>
            exfalso
            have hpC : (p.1, F.c) ∈ (horizSides F).filter (onDiagLine (.inr s)) := by
              simp only [List.mem_filter, mem_horizSides, onDiagLine_inr, diagS]
              exact ⟨⟨hp.1.1, hp.1.2.1, Or.inl trivial⟩, by omega⟩
            exact hC ⟨p.1, hpC⟩
          | Or.inr hd => exact Prod.ext (by omega) hd
        exact nodup_length_le_of_subset ((nodup_horizSides F).filter _) hsub1

/-! ### Colour-refined needy target sets and exact waste identities `(F_p)`, `(V_p)`, `(H_p)` -/

/-- A square `(x, y)` is needy if both its column and its row are empty. -/
def isNeedy {n k : Nat} (D : DomSet n k) (p : Coord) : Bool :=
  !(decide (occCol D p.1)) && !(decide (occRow D p.2))

/-- Generic colour-refined double-counting identity on any Nodup set `S` of board squares
    of colour `p`, given a per-diagonal capacity `cap L` satisfying `hits(L, S) ≤ cap L`. -/
def diagWasteOn {n k : Nat} (D : DomSet n k) (S : List Coord) (p : Nat)
    (cap : DiagLine → Nat) : Nat :=
  sumNat ((occDiagsColor D p).map (fun L => cap L - (S.filter (onDiagLine L)).length)) +
  sumNat ((S.filter (fun q => !isNeedy D q)).map (fun q =>
    ((occDiagsColor D p).filter (fun L => onDiagLine L q)).length)) +
  sumNat ((S.filter (isNeedy D)).map (fun q =>
    ((occDiagsColor D p).filter (fun L => onDiagLine L q)).length - 1))

theorem diag_double_count_color {n k : Nat} (D : DomSet n k) (S : List Coord) (p : Nat)
    (hS_in : ∀ q ∈ S, onBoard n q ∧ sqColor q = p)
    (cap : DiagLine → Nat)
    (hcap : ∀ L ∈ occDiagsColor D p, (S.filter (onDiagLine L)).length ≤ cap L) :
    sumNat ((occDiagsColor D p).map cap) =
      (S.filter (isNeedy D)).length + diagWasteOn D S p cap := by
  let Ls := occDiagsColor D p
  -- Total incidences `I = ∑_{L ∈ Ls} hits(L, S) = ∑_{q ∈ S} hits(q, Ls)`
  have hI_comm :
      sumNat (Ls.map (fun L => (S.filter (onDiagLine L)).length)) =
        sumNat (S.map (fun q => (Ls.filter (fun L => onDiagLine L q)).length)) := by
    have h1 : ∀ L, (S.filter (onDiagLine L)).length =
        sumNat (S.map (fun q => if onDiagLine L q then 1 else 0)) := fun L =>
      (sumNat_map_indicator S (onDiagLine L)).symm
    have h2 : ∀ q, (Ls.filter (fun L => onDiagLine L q)).length =
        sumNat (Ls.map (fun L => if onDiagLine L q then 1 else 0)) := fun q =>
      (sumNat_map_indicator Ls (fun L => onDiagLine L q)).symm
    conv => lhs; arg 1; rw [List.map_congr_left (fun L _ => h1 L)]
    rw [sumNat_map_comm]
    conv => rhs; arg 1; rw [List.map_congr_left (fun q _ => h2 q)]
  -- Split LHS: `∑ cap L = ∑ hits(L, S) + ∑ (cap L - hits(L, S))`
  have hL_split :
      sumNat (Ls.map cap) =
        sumNat (Ls.map (fun L => (S.filter (onDiagLine L)).length)) +
        sumNat (Ls.map (fun L => cap L - (S.filter (onDiagLine L)).length)) := by
    rw [← sumNat_map_add]
    apply congrArg sumNat
    apply List.map_congr_left
    intro L hL
    have hle := hcap L hL
    omega
  -- Every needy square `q ∈ S` is hit by at least 1 diagonal in `Ls`
  have hneedy_hit : ∀ q ∈ S.filter (isNeedy D),
      1 ≤ (Ls.filter (fun L => onDiagLine L q)).length := by
    intro q hq
    simp only [List.mem_filter, isNeedy, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hq
    have ⟨⟨hx, hy⟩, hcol⟩ := hS_in q hq.1
    have hcov := empty_intersection_diag_covered D hx hy hq.2.1 hq.2.2
    cases hcov with
    | inl hT =>
      have hmem : Sum.inl (diagT q) ∈ Ls.filter (fun L => onDiagLine L q) := by
        simp only [Ls, occDiagsColor, occDiags, List.mem_filter, List.mem_append, List.mem_map,
          decide_eq_true_eq, diagLineColor, intColor_diagT, hcol, onDiagLine_inl, and_true]
        exact Or.inl ⟨diagT q, (mem_occTs D _).mpr hT, rfl⟩
      exact List.length_pos_of_mem hmem
    | inr hS' =>
      have hmem : Sum.inr (diagS q) ∈ Ls.filter (fun L => onDiagLine L q) := by
        simp only [Ls, occDiagsColor, occDiags, List.mem_filter, List.mem_append, List.mem_map,
          decide_eq_true_eq, diagLineColor, intColor_diagS, hcol, onDiagLine_inr, and_true]
        exact Or.inr ⟨diagS q, (mem_occSs D _).mpr hS', rfl⟩
      exact List.length_pos_of_mem hmem
  -- Split RHS `∑_{q ∈ S} deg(q)` into needy and non-needy
  have hR_split :
      sumNat (S.map (fun q => (Ls.filter (fun L => onDiagLine L q)).length)) =
        (S.filter (isNeedy D)).length +
        sumNat ((S.filter (fun q => !isNeedy D q)).map (fun q =>
          (Ls.filter (fun L => onDiagLine L q)).length)) +
        sumNat ((S.filter (isNeedy D)).map (fun q =>
          (Ls.filter (fun L => onDiagLine L q)).length - 1)) := by
    have hpart := sumNat_map_filter_add S (isNeedy D)
      (fun q => (Ls.filter (fun L => onDiagLine L q)).length)
    have hneedy_eq :
        sumNat ((S.filter (isNeedy D)).map (fun q => (Ls.filter (fun L => onDiagLine L q)).length)) =
          (S.filter (isNeedy D)).length +
          sumNat ((S.filter (isNeedy D)).map (fun q => (Ls.filter (fun L => onDiagLine L q)).length - 1)) := by
      have h1 : (S.filter (isNeedy D)).length =
          sumNat ((S.filter (isNeedy D)).map (fun _ => 1)) := by
        rw [sumNat_map_const, Nat.mul_one]
      rw [h1, ← sumNat_map_add]
      apply congrArg sumNat
      apply List.map_congr_left
      intro q hq
      have hge := hneedy_hit q hq
      omega
    omega
  unfold diagWasteOn
  change sumNat (Ls.map cap) =
      (S.filter (isNeedy D)).length +
      (sumNat (Ls.map (fun L => cap L - (S.filter (onDiagLine L)).length)) +
       sumNat ((S.filter (fun q => !isNeedy D q)).map (fun q => (Ls.filter (fun L => onDiagLine L q)).length)) +
       sumNat ((S.filter (isNeedy D)).map (fun q => (Ls.filter (fun L => onDiagLine L q)).length - 1)))
  omega

/-- Target counts of colour `p` on the frame boundary, vertical sides, horizontal sides, and corners. -/
def needyVertColor {n k : Nat} {D : DomSet n k} (F : Frame D) (p : Nat) : List Coord :=
  ((vertSides F).filter (fun q => decide (sqColor q = p))).filter (isNeedy D)

def needyHorizColor {n k : Nat} {D : DomSet n k} (F : Frame D) (p : Nat) : List Coord :=
  ((horizSides F).filter (fun q => decide (sqColor q = p))).filter (isNeedy D)

def cornersColor {n k : Nat} {D : DomSet n k} (F : Frame D) (p : Nat) : List Coord :=
  (frameCorners F).filter (fun q => decide (sqColor q = p))

def needyBoundaryColor {n k : Nat} {D : DomSet n k} (F : Frame D) (p : Nat) : List Coord :=
  ((frameBoundary F).filter (fun q => decide (sqColor q = p))).filter (isNeedy D)

def boxDiagsColor {n k : Nat} {D : DomSet n k} (F : Frame D) (p : Nat) : List DiagLine :=
  (occDiagsColor D p).filter (isBoxDiag F)

/-- Exact inclusion-exclusion on needy boundary squares of colour `p`:
    `|needyBoundary_p| + |corners_p| = |needyVert_p| + |needyHoriz_p|`. -/
theorem needyBoundaryColor_ie {n k : Nat} {D : DomSet n k} (F : Frame D) (p : Nat) :
    (needyBoundaryColor F p).length + (cornersColor F p).length =
      (needyVertColor F p).length + (needyHorizColor F p).length := by
  -- Every corner is needy (since `a, b` are empty cols and `c, d` are empty rows),
  -- and `needyVertColor ∩ needyHorizColor = cornersColor`, while their union is `needyBoundaryColor`.
  let V := needyVertColor F p
  let H := needyHorizColor F p
  let C := cornersColor F p
  let B := needyBoundaryColor F p
  have hV_nd : V.Nodup := ((nodup_vertSides F).filter _).filter _
  have hH_nd : H.Nodup := ((nodup_horizSides F).filter _).filter _
  have hC_nd : C.Nodup := (nodup_frameCorners F).filter _
  have hB_nd : B.Nodup := ((nodup_dedup _).filter _).filter _
  -- Partition `H` into `H ∩ V` (= `C`) and `H \ V`, so `|B| = |V| + |H \ V|` and `|H| = |C| + |H \ V|`.
  let H_in := H.filter (fun q => decide (q ∈ V))
  let H_out := H.filter (fun q => !(decide (q ∈ V)))
  have hH_split : H_in.length + H_out.length = H.length :=
    length_filter_add_not H (fun q => decide (q ∈ V))
  have hHin_eq_C : H_in.length = C.length := by
    apply nodup_filter_length_eq (hH_nd.filter _) hC_nd
    intro q
    simp only [H, V, C, needyHorizColor, needyVertColor, cornersColor, frameCorners,
      List.mem_filter, mem_horizSides, mem_vertSides, decide_eq_true_eq, isNeedy,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_cons,
      List.not_mem_nil, or_false]
    have hab := F.hab
    have hcd := F.hcd
    have ea := F.empty_a; have eb := F.empty_b; have ec := F.empty_c; have ed := F.empty_d
    constructor
    · intro ⟨⟨⟨⟨_, _, hy⟩, hcol⟩, _⟩, ⟨⟨hx, _, _⟩, _⟩, _⟩
      refine ⟨?_, hcol⟩
      cases hx with
      | inl ha => cases hy with
        | inl hc => exact Or.inl (Prod.ext ha hc)
        | inr hd => exact Or.inr (Or.inl (Prod.ext ha hd))
      | inr hb => cases hy with
        | inl hc => exact Or.inr (Or.inr (Or.inl (Prod.ext hb hc)))
        | inr hd => exact Or.inr (Or.inr (Or.inr (Prod.ext hb hd)))
    · intro ⟨hcor, hcol⟩
      match hcor with
      | Or.inl h => subst h; exact ⟨⟨⟨⟨by omega, by omega, Or.inl rfl⟩, hcol⟩, ea, ec⟩, ⟨⟨Or.inl rfl, by omega, by omega⟩, hcol⟩, ea, ec⟩
      | Or.inr (Or.inl h) => subst h; exact ⟨⟨⟨⟨by omega, by omega, Or.inr rfl⟩, hcol⟩, ea, ed⟩, ⟨⟨Or.inl rfl, by omega, by omega⟩, hcol⟩, ea, ed⟩
      | Or.inr (Or.inr (Or.inl h)) => subst h; exact ⟨⟨⟨⟨by omega, by omega, Or.inl rfl⟩, hcol⟩, eb, ec⟩, ⟨⟨Or.inr rfl, by omega, by omega⟩, hcol⟩, eb, ec⟩
      | Or.inr (Or.inr (Or.inr h)) => subst h; exact ⟨⟨⟨⟨by omega, by omega, Or.inr rfl⟩, hcol⟩, eb, ed⟩, ⟨⟨Or.inr rfl, by omega, by omega⟩, hcol⟩, eb, ed⟩
  have hB_eq : B.length = (V ++ H_out).length := by
    have hVH_nd : (V ++ H_out).Nodup := by
      rw [List.nodup_append]
      refine ⟨hV_nd, hH_nd.filter _, ?_⟩
      intro x hx y hy heq
      subst heq
      simp only [H_out, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hy
      exact hy.2 hx
    apply nodup_filter_length_eq hB_nd hVH_nd
    intro q
    simp only [B, V, H_out, H, needyBoundaryColor, needyVertColor, needyHorizColor,
      List.mem_append, List.mem_filter, mem_frameBoundary, mem_vertSides, mem_horizSides,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    have hab := F.hab
    have hcd := F.hcd
    constructor
    · intro ⟨⟨⟨hx1, hx2, hy1, hy2, hside⟩, hcol⟩, hneedy⟩
      cases hside with
      | inl ha => exact Or.inl ⟨⟨⟨Or.inl ha, hy1, hy2⟩, hcol⟩, hneedy⟩
      | inr h2 =>
        cases h2 with
        | inl hb => exact Or.inl ⟨⟨⟨Or.inr hb, hy1, hy2⟩, hcol⟩, hneedy⟩
        | inr h3 =>
          by_cases hqV : q.1 = F.a ∨ q.1 = F.b
          · exact Or.inl ⟨⟨⟨hqV, hy1, hy2⟩, hcol⟩, hneedy⟩
          · exact Or.inr ⟨⟨⟨⟨hx1, hx2, h3⟩, hcol⟩, hneedy⟩, fun h => hqV h.1.1.1⟩
    · intro h
      cases h with
      | inl hv =>
        match hv with
        | ⟨⟨⟨hx, hy1, hy2⟩, hcol⟩, hneedy⟩ =>
          cases hx with
          | inl ha => exact ⟨⟨⟨by omega, by omega, hy1, hy2, Or.inl ha⟩, hcol⟩, hneedy⟩
          | inr hb => exact ⟨⟨⟨by omega, by omega, hy1, hy2, Or.inr (Or.inl hb)⟩, hcol⟩, hneedy⟩
      | inr hh =>
        match hh with
        | ⟨⟨⟨⟨hx1, hx2, hy⟩, hcol⟩, hneedy⟩, _⟩ =>
          cases hy with
          | inl hc => exact ⟨⟨⟨hx1, hx2, by omega, by omega, Or.inr (Or.inr (Or.inl hc))⟩, hcol⟩, hneedy⟩
          | inr hd => exact ⟨⟨⟨hx1, hx2, by omega, by omega, Or.inr (Or.inr (Or.inr hd))⟩, hcol⟩, hneedy⟩
  rw [List.length_append] at hB_eq
  dsimp only [V, H, C, B] at hH_split hHin_eq_C hB_eq
  omega

/-- Colour-specific boundary waste `W_F(p)`. -/
def WF_color {n k : Nat} {D : DomSet n k} (F : Frame D) (p : Nat) : Nat :=
  diagWasteOn D ((frameBoundary F).filter (fun q => decide (sqColor q = p))) p (fun _ => 2)

/-- Colour-specific vertical-side waste `W_V(p)` (used when `w ≥ h`). -/
def WV_color {n k : Nat} {D : DomSet n k} (F : Frame D) (p : Nat) : Nat :=
  diagWasteOn D ((vertSides F).filter (fun q => decide (sqColor q = p))) p
    (fun L => 1 + if isBoxDiag F L then 1 else 0)

/-- Colour-specific horizontal-side waste `W_H(p)` (used when `h ≥ w`). -/
def WH_color {n k : Nat} {D : DomSet n k} (F : Frame D) (p : Nat) : Nat :=
  diagWasteOn D ((horizSides F).filter (fun q => decide (sqColor q = p))) p
    (fun L => 1 + if isBoxDiag F L then 1 else 0)

/-- **Exact Colour-Refined Identity `(F_p)`:**
    `2 * |occDiags_p| + |corners_p| = |needyVert_p| + |needyHoriz_p| + W_F(p)`. -/
theorem identity_F_color {n k : Nat} {D : DomSet n k} (F : Frame D) (p : Nat) :
    2 * (occDiagsColor D p).length + (cornersColor F p).length =
      (needyVertColor F p).length + (needyHorizColor F p).length + WF_color F p := by
  let S := (frameBoundary F).filter (fun q => decide (sqColor q = p))
  have hS_in : ∀ q ∈ S, onBoard n q ∧ sqColor q = p := by
    intro q hq
    simp only [S, List.mem_filter, mem_frameBoundary, decide_eq_true_eq] at hq
    have hbn := F.hbn; have hdn := F.hdn
    exact ⟨⟨by omega, by omega⟩, hq.2⟩
  have hcap : ∀ L ∈ occDiagsColor D p, (S.filter (onDiagLine L)).length ≤ 2 := by
    intro L _
    have hsub : ∀ q ∈ S.filter (onDiagLine L), q ∈ (frameBoundary F).filter (onDiagLine L) := by
      intro q hq
      simp only [S, List.mem_filter] at hq ⊢
      exact ⟨hq.1.1, hq.2⟩
    exact Nat.le_trans
      (nodup_length_le_of_subset (((nodup_dedup _).filter _).filter _) hsub)
      (diagLine_hits_boundary_le_two F L)
  have hdc := diag_double_count_color D S p hS_in (fun _ => 2) hcap
  rw [sumNat_map_const] at hdc
  have hie := needyBoundaryColor_ie F p
  dsimp only [S] at hdc
  unfold WF_color needyBoundaryColor at *
  omega

/-- **Exact Colour-Refined Identity `(V_p)` (when `w ≥ h`):**
    `|occDiags_p| + |boxDiags_p| = |needyVert_p| + W_V(p)`. -/
theorem identity_V_color {n k : Nat} {D : DomSet n k} (F : Frame D)
    (hwh : F.h ≤ F.w) (p : Nat) :
    (occDiagsColor D p).length + (boxDiagsColor F p).length =
      (needyVertColor F p).length + WV_color F p := by
  let S := (vertSides F).filter (fun q => decide (sqColor q = p))
  have hS_in : ∀ q ∈ S, onBoard n q ∧ sqColor q = p := by
    intro q hq
    simp only [S, List.mem_filter, mem_vertSides, decide_eq_true_eq] at hq
    have hab := F.hab; have hbn := F.hbn; have hdn := F.hdn
    exact ⟨⟨by cases hq.1.1 with | inl h => omega | inr h => omega, by omega⟩, hq.2⟩
  have hcap : ∀ L ∈ occDiagsColor D p,
      (S.filter (onDiagLine L)).length ≤ 1 + if isBoxDiag F L then 1 else 0 := by
    intro L _
    have hsub : ∀ q ∈ S.filter (onDiagLine L), q ∈ (vertSides F).filter (onDiagLine L) := by
      intro q hq
      simp only [S, List.mem_filter] at hq ⊢
      exact ⟨hq.1.1, hq.2⟩
    exact Nat.le_trans
      (nodup_length_le_of_subset (((nodup_vertSides F).filter _).filter _) hsub)
      (diagLine_hits_vertSides_le F hwh L)
  have hdc := diag_double_count_color D S p hS_in
    (fun L => 1 + if isBoxDiag F L then 1 else 0) hcap
  have hsum : sumNat ((occDiagsColor D p).map (fun L => 1 + if isBoxDiag F L then 1 else 0)) =
      (occDiagsColor D p).length + (boxDiagsColor F p).length := by
    rw [sumNat_map_add, sumNat_map_const, Nat.mul_one, sumNat_map_indicator]
    rfl
  rw [hsum] at hdc
  exact hdc

/-- **Exact Colour-Refined Identity `(H_p)` (when `h ≥ w`):**
    `|occDiags_p| + |boxDiags_p| = |needyHoriz_p| + W_H(p)`. -/
theorem identity_H_color {n k : Nat} {D : DomSet n k} (F : Frame D)
    (hhw : F.w ≤ F.h) (p : Nat) :
    (occDiagsColor D p).length + (boxDiagsColor F p).length =
      (needyHorizColor F p).length + WH_color F p := by
  let S := (horizSides F).filter (fun q => decide (sqColor q = p))
  have hS_in : ∀ q ∈ S, onBoard n q ∧ sqColor q = p := by
    intro q hq
    simp only [S, List.mem_filter, mem_horizSides, decide_eq_true_eq] at hq
    have hcd := F.hcd; have hbn := F.hbn; have hdn := F.hdn
    exact ⟨⟨by omega, by cases hq.1.2.2 with | inl h => omega | inr h => omega⟩, hq.2⟩
  have hcap : ∀ L ∈ occDiagsColor D p,
      (S.filter (onDiagLine L)).length ≤ 1 + if isBoxDiag F L then 1 else 0 := by
    intro L _
    have hsub : ∀ q ∈ S.filter (onDiagLine L), q ∈ (horizSides F).filter (onDiagLine L) := by
      intro q hq
      simp only [S, List.mem_filter] at hq ⊢
      exact ⟨hq.1.1, hq.2⟩
    exact Nat.le_trans
      (nodup_length_le_of_subset (((nodup_horizSides F).filter _).filter _) hsub)
      (diagLine_hits_horizSides_le F hhw L)
  have hdc := diag_double_count_color D S p hS_in
    (fun L => 1 + if isBoxDiag F L then 1 else 0) hcap
  have hsum : sumNat ((occDiagsColor D p).map (fun L => 1 + if isBoxDiag F L then 1 else 0)) =
      (occDiagsColor D p).length + (boxDiagsColor F p).length := by
    rw [sumNat_map_add, sumNat_map_const, Nat.mul_one, sumNat_map_indicator]
    rfl
  rw [hsum] at hdc
  exact hdc

/-! ### Total (colour-summed) perimeter counts and identities `(F)`, `(V)`, `(H)` -/

theorem needyVertColor_sum {n k : Nat} {D : DomSet n k} (F : Frame D) :
    (needyVertColor F 0).length + (needyVertColor F 1).length = 2 * (emptyRows D).length := by
  -- Every empty row `y ∈ emptyRows D` lies in `[c, d]` and gives two distinct needy points `(a, y), (b, y)`.
  let allV := (vertSides F).filter (isNeedy D)
  have hsplit : (needyVertColor F 0).length + (needyVertColor F 1).length = allV.length := by
    have hswap : ∀ p, (needyVertColor F p).length =
        (allV.filter (fun q => decide (sqColor q = p))).length := by
      intro p
      apply nodup_filter_length_eq (((nodup_vertSides F).filter _).filter _)
        (((nodup_vertSides F).filter _).filter _)
      intro q; simp [List.mem_filter, and_comm]
    rw [hswap 0, hswap 1]
    have h1 : allV.filter (fun q => decide (sqColor q = 1)) =
        allV.filter (fun q => !(decide (sqColor q = 0))) :=
      List.filter_congr (fun q _ => decide_sqColor_eq_one q)
    rw [h1]
    exact length_filter_add_not allV (fun q => decide (sqColor q = 0))
  rw [hsplit]
  let pairs := (emptyRows D).map (fun y => (F.a, y)) ++ (emptyRows D).map (fun y => (F.b, y))
  have hp_nd : pairs.Nodup := by
    have hnd_er : (emptyRows D).Nodup := List.nodup_range.filter _
    have hab := F.hab
    unfold pairs
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj hnd_er (fun _ _ _ _ h => by injection h),
            nodup_map_of_inj hnd_er (fun _ _ _ _ h => by injection h), ?_⟩
    intro p hp q hq heq
    rw [List.mem_map] at hp hq
    match hp, hq with
    | ⟨_, _, h1⟩, ⟨_, _, h2⟩ => subst h1; subst h2; injection heq with hx _; omega
  have heq : allV.length = pairs.length := by
    apply nodup_filter_length_eq ((nodup_vertSides F).filter _) hp_nd
    intro q
    simp only [pairs, List.mem_filter, List.mem_append, List.mem_map, mem_vertSides,
      isNeedy, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, emptyRows,
      List.mem_range]
    have ea := F.empty_a; have eb := F.empty_b; have hdn := F.hdn
    constructor
    · intro ⟨⟨hx, hy1, hy2⟩, _, hrow⟩
      cases hx with
      | inl ha => exact Or.inl ⟨q.2, ⟨by omega, hrow⟩, Prod.ext ha.symm rfl⟩
      | inr hb => exact Or.inr ⟨q.2, ⟨by omega, hrow⟩, Prod.ext hb.symm rfl⟩
    · intro h
      cases h with
      | inl h1 =>
        match h1 with
        | ⟨y, ⟨hyn, hrow⟩, heq⟩ =>
          have hy_mem : y ∈ emptyRows D := by
            simp only [emptyRows, List.mem_filter, List.mem_range, Bool.not_eq_true',
              decide_eq_false_iff_not]
            exact ⟨hyn, hrow⟩
          have hb := F.emptyRow_bounds hy_mem
          subst heq; exact ⟨⟨Or.inl rfl, hb⟩, ea, hrow⟩
      | inr h2 =>
        match h2 with
        | ⟨y, ⟨hyn, hrow⟩, heq⟩ =>
          have hy_mem : y ∈ emptyRows D := by
            simp only [emptyRows, List.mem_filter, List.mem_range, Bool.not_eq_true',
              decide_eq_false_iff_not]
            exact ⟨hyn, hrow⟩
          have hb := F.emptyRow_bounds hy_mem
          subst heq; exact ⟨⟨Or.inr rfl, hb⟩, eb, hrow⟩
  rw [heq]
  simp [pairs]; omega

theorem needyHorizColor_sum {n k : Nat} {D : DomSet n k} (F : Frame D) :
    (needyHorizColor F 0).length + (needyHorizColor F 1).length = 2 * (emptyCols D).length := by
  let allH := (horizSides F).filter (isNeedy D)
  have hsplit : (needyHorizColor F 0).length + (needyHorizColor F 1).length = allH.length := by
    have hswap : ∀ p, (needyHorizColor F p).length =
        (allH.filter (fun q => decide (sqColor q = p))).length := by
      intro p
      apply nodup_filter_length_eq (((nodup_horizSides F).filter _).filter _)
        (((nodup_horizSides F).filter _).filter _)
      intro q; simp [List.mem_filter, and_comm]
    rw [hswap 0, hswap 1]
    have h1 : allH.filter (fun q => decide (sqColor q = 1)) =
        allH.filter (fun q => !(decide (sqColor q = 0))) :=
      List.filter_congr (fun q _ => decide_sqColor_eq_one q)
    rw [h1]
    exact length_filter_add_not allH (fun q => decide (sqColor q = 0))
  rw [hsplit]
  let pairs := (emptyCols D).map (fun x => (x, F.c)) ++ (emptyCols D).map (fun x => (x, F.d))
  have hp_nd : pairs.Nodup := by
    have hnd_ec : (emptyCols D).Nodup := List.nodup_range.filter _
    have hcd := F.hcd
    unfold pairs
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj hnd_ec (fun _ _ _ _ h => by injection h),
            nodup_map_of_inj hnd_ec (fun _ _ _ _ h => by injection h), ?_⟩
    intro p hp q hq heq
    rw [List.mem_map] at hp hq
    match hp, hq with
    | ⟨_, _, h1⟩, ⟨_, _, h2⟩ => subst h1; subst h2; injection heq with _ hy; omega
  have heq : allH.length = pairs.length := by
    apply nodup_filter_length_eq ((nodup_horizSides F).filter _) hp_nd
    intro q
    simp only [pairs, List.mem_filter, List.mem_append, List.mem_map, mem_horizSides,
      isNeedy, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, emptyCols,
      List.mem_range]
    have ec := F.empty_c; have ed := F.empty_d; have hbn := F.hbn
    constructor
    · intro ⟨⟨hx1, hx2, hy⟩, hcol, _⟩
      cases hy with
      | inl hc => exact Or.inl ⟨q.1, ⟨by omega, hcol⟩, Prod.ext rfl hc.symm⟩
      | inr hd => exact Or.inr ⟨q.1, ⟨by omega, hcol⟩, Prod.ext rfl hd.symm⟩
    · intro h
      cases h with
      | inl h1 =>
        match h1 with
        | ⟨x, ⟨hxn, hcol⟩, heq⟩ =>
          have hx_mem : x ∈ emptyCols D := by
            simp only [emptyCols, List.mem_filter, List.mem_range, Bool.not_eq_true',
              decide_eq_false_iff_not]
            exact ⟨hxn, hcol⟩
          have hb := F.emptyCol_bounds hx_mem
          subst heq; exact ⟨⟨hb.1, hb.2, Or.inl rfl⟩, hcol, ec⟩
      | inr h2 =>
        match h2 with
        | ⟨x, ⟨hxn, hcol⟩, heq⟩ =>
          have hx_mem : x ∈ emptyCols D := by
            simp only [emptyCols, List.mem_filter, List.mem_range, Bool.not_eq_true',
              decide_eq_false_iff_not]
            exact ⟨hxn, hcol⟩
          have hb := F.emptyCol_bounds hx_mem
          subst heq; exact ⟨⟨hb.1, hb.2, Or.inr rfl⟩, hcol, ed⟩
  rw [heq]
  simp [pairs]; omega

theorem cornersColor_sum {n k : Nat} {D : DomSet n k} (F : Frame D) :
    (cornersColor F 0).length + (cornersColor F 1).length = 4 := by
  unfold cornersColor
  have h1 : (frameCorners F).filter (fun q => decide (sqColor q = 1)) =
      (frameCorners F).filter (fun q => !(decide (sqColor q = 0))) :=
    List.filter_congr (fun q _ => decide_sqColor_eq_one q)
  rw [h1, length_filter_add_not]
  rfl

theorem boxDiagsColor_sum_le {n k : Nat} {D : DomSet n k} (F : Frame D) :
    (boxDiagsColor F 0).length + (boxDiagsColor F 1).length ≤ if F.w = F.h then 2 else 0 := by
  have hsplit : (boxDiagsColor F 0).length + (boxDiagsColor F 1).length =
      ((occDiags D).filter (isBoxDiag F)).length := by
    have hswap : ∀ p, (boxDiagsColor F p).length =
        (((occDiags D).filter (isBoxDiag F)).filter (fun L => decide (diagLineColor L = p))).length := by
      intro p
      apply nodup_filter_length_eq (((nodup_occDiags D).filter _).filter _)
        (((nodup_occDiags D).filter _).filter _)
      intro L; simp [List.mem_filter, and_comm]
    rw [hswap 0, hswap 1]
    have h1 : ((occDiags D).filter (isBoxDiag F)).filter (fun L => decide (diagLineColor L = 1)) =
        ((occDiags D).filter (isBoxDiag F)).filter (fun L => !(decide (diagLineColor L = 0))) :=
      List.filter_congr (fun L _ => decide_diagLineColor_eq_one L)
    rw [h1]
    exact length_filter_add_not _ _
  rw [hsplit]
  if hwh : F.w = F.h then
    simp only [hwh, ↓reduceIte]
    have hsub : ∀ L ∈ (occDiags D).filter (isBoxDiag F),
        L ∈ [Sum.inl ((F.c : Int) - (F.a : Int)), Sum.inr ((F.a : Int) + (F.d : Int))] := by
      intro L hL
      simp only [List.mem_filter, isBoxDiag, hwh, decide_true, Bool.true_and] at hL
      cases L with
      | inl t => simp only [decide_eq_true_eq] at hL; simp [hL.2]
      | inr s => simp only [decide_eq_true_eq] at hL; simp [hL.2]
    exact nodup_length_le_of_subset ((nodup_occDiags D).filter _) hsub
  else
    simp only [hwh, ↓reduceIte]
    have hnil : (occDiags D).filter (isBoxDiag F) = [] := by
      rw [List.filter_eq_nil_iff]
      intro L _
      simp [isBoxDiag, hwh]
    simp [hnil]

/-- Total boundary waste `WF`, vertical waste `WV`, horizontal waste `WH`. -/
def WF_total {n k : Nat} {D : DomSet n k} (F : Frame D) : Nat := WF_color F 0 + WF_color F 1
def WV_total {n k : Nat} {D : DomSet n k} (F : Frame D) : Nat := WV_color F 0 + WV_color F 1
def WH_total {n k : Nat} {D : DomSet n k} (F : Frame D) : Nat := WH_color F 0 + WH_color F 1

/-- **Total Frame Identity `(F)`** for ANY `(n, k)` dominating set with frame `F`:
    `2*(2k - dT - dS) + 4 = 2*(n - k + dR) + 2*(n - k + dC) + WF_total F`. -/
theorem identity_F_total {n k : Nat} {D : DomSet n k} (F : Frame D) :
    2 * (occDiags D).length + 4 =
      2 * (emptyRows D).length + 2 * (emptyCols D).length + WF_total F := by
  have h0 := identity_F_color F 0
  have h1 := identity_F_color F 1
  have hd := occDiagsColor_sum D
  have hv := needyVertColor_sum F
  have hh := needyHorizColor_sum F
  have hc := cornersColor_sum F
  unfold WF_total
  omega

/-- **Total Vertical Identity `(V)`** (when `w ≥ h`):
    `|occDiags| + |boxDiags| = 2*(emptyRows) + WV_total F`. -/
theorem identity_V_total {n k : Nat} {D : DomSet n k} (F : Frame D) (hwh : F.h ≤ F.w) :
    (occDiags D).length + (boxDiagsColor F 0).length + (boxDiagsColor F 1).length =
      2 * (emptyRows D).length + WV_total F := by
  have h0 := identity_V_color F hwh 0
  have h1 := identity_V_color F hwh 1
  have hd := occDiagsColor_sum D
  have hv := needyVertColor_sum F
  unfold WV_total
  omega

/-- **Total Horizontal Identity `(H)`** (when `h ≥ w`):
    `|occDiags| + |boxDiags| = 2*(emptyCols) + WH_total F`. -/
theorem identity_H_total {n k : Nat} {D : DomSet n k} (F : Frame D) (hhw : F.w ≤ F.h) :
    (occDiags D).length + (boxDiagsColor F 0).length + (boxDiagsColor F 1).length =
      2 * (emptyCols D).length + WH_total F := by
  have h0 := identity_H_color F hhw 0
  have h1 := identity_H_color F hhw 1
  have hd := occDiagsColor_sum D
  have hh := needyHorizColor_sum F
  unfold WH_total
  omega

/-- Exact closed forms of `WF_total`, `WV_total`, `WH_total` in terms of deficits. -/
theorem WF_total_odd {k : Nat} {D : DomSet (2 * k - 1) k} (F : Frame D) (hk : 1 ≤ k) :
    WF_total F + 2 * (dR D + dC D + dT D + dS D) = 8 := by
  have hF := identity_F_total F
  have heR := emptyRows_length D
  have heC := emptyCols_length D
  have hD := occDiags_length D
  have hleR := occRows_le_k D
  have hleC := occCols_le_k D
  have hleT := occTs_le_k D
  have hleS := occSs_le_k D
  unfold dR dC dT dS
  omega

theorem WF_total_even {k : Nat} {D : DomSet (2 * k) k} (F : Frame D) :
    WF_total F + 2 * (dR D + dC D + dT D + dS D) = 4 := by
  have hF := identity_F_total F
  have heR := emptyRows_length D
  have heC := emptyCols_length D
  have hD := occDiags_length D
  have hleR := occRows_le_k D
  have hleC := occCols_le_k D
  have hleT := occTs_le_k D
  have hleS := occSs_le_k D
  unfold dR dC dT dS
  omega

theorem WV_total_odd_le {k : Nat} {D : DomSet (2 * k - 1) k} (F : Frame D)
    (hk : 1 ≤ k) (hwh : F.h ≤ F.w) :
    WV_total F + dT D + dS D + 2 * dR D ≤ 2 + if F.w = F.h then 2 else 0 := by
  have hV := identity_V_total F hwh
  have heR := emptyRows_length D
  have hD := occDiags_length D
  have hb := boxDiagsColor_sum_le F
  have hleR := occRows_le_k D
  have hleT := occTs_le_k D
  have hleS := occSs_le_k D
  unfold dR dT dS
  omega

theorem WH_total_odd_le {k : Nat} {D : DomSet (2 * k - 1) k} (F : Frame D)
    (hk : 1 ≤ k) (hhw : F.w ≤ F.h) :
    WH_total F + dT D + dS D + 2 * dC D ≤ 2 + if F.w = F.h then 2 else 0 := by
  have hH := identity_H_total F hhw
  have heC := emptyCols_length D
  have hD := occDiags_length D
  have hb := boxDiagsColor_sum_le F
  have hleC := occCols_le_k D
  have hleT := occTs_le_k D
  have hleS := occSs_le_k D
  unfold dC dT dS
  omega

theorem WV_total_even_le {k : Nat} {D : DomSet (2 * k) k} (F : Frame D) (hwh : F.h ≤ F.w) :
    WV_total F + dT D + dS D + 2 * dR D ≤ if F.w = F.h then 2 else 0 := by
  have hV := identity_V_total F hwh
  have heR := emptyRows_length D
  have hD := occDiags_length D
  have hb := boxDiagsColor_sum_le F
  have hleR := occRows_le_k D
  have hleT := occTs_le_k D
  have hleS := occSs_le_k D
  unfold dR dT dS
  omega

theorem WH_total_even_le {k : Nat} {D : DomSet (2 * k) k} (F : Frame D) (hhw : F.w ≤ F.h) :
    WH_total F + dT D + dS D + 2 * dC D ≤ if F.w = F.h then 2 else 0 := by
  have hH := identity_H_total F hhw
  have heC := emptyCols_length D
  have hD := occDiags_length D
  have hb := boxDiagsColor_sum_le F
  have hleC := occCols_le_k D
  have hleT := occTs_le_k D
  have hleS := occSs_le_k D
  unfold dC dT dS
  omega

end QueenDom.BoardCore
