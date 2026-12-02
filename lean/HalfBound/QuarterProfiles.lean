import HalfBound.Board
import HalfBound.Boundary
import HalfBound.Moments

/-!
# Empty-Line Profiles and Moments for `n = 4m` (`Lemma~\ref{lem:quarter-profiles}`)

Formalizes Section 7 §§1–2 (`paper/half-bound/balanced-colours.tex`, `Lemma~\ref{lem:quarter-profiles}`):
for `n = 4m` with `m ≥ 3` odd and a balanced half-size cover `D : DomSet (4 * m) (2 * m)`
(`EqualColours D`), up to interchanging axes (`transpose`) and column parities (`reflectX`):
1. The empty row parity classes have sizes `(m, m)` and the empty column parity classes have
   sizes `(m + 1, m - 1 + e)` with `e ∈ {0, 1, 2}`.
2. Every occupied row contains one queen, and all occupied difference and sum diagonals
   contain one queen each (`Nodup`).
3. Both colours share the same integer mean column coordinate `t` (also the mean of `C₀`).
4. The mean row coordinate of all queens (and of all empty rows) is the board midpoint `(4m - 1)/2`.
5. Equation `(eq:hb:balanced-colours:1)` holds for each colour, and reflecting the odd empty rows
   about the board midpoint gives a set with the same first and second power sums as the even
   empty rows.
-/

namespace HalfBound.QuarterProfiles

open QueenDom.BoardCore
open QueenDom.GridNullstellensatz
open HalfBound.GridMean
open HalfBound
open HalfBound.Boundary
open HalfBound.Moments

/-! ## Column reflection symmetry `reflectX` -/

/-- Reflect columns of a dominating set on `Q_n` via `(x, y) ↦ (n - 1 - x, y)`. -/
def reflectX {n k : Nat} (D : DomSet n k) : DomSet n k where
  queens := D.queens.map (fun q => (n - 1 - q.1, q.2))
  nodup := nodup_map_of_inj D.nodup (fun a ha b hb h => by
    obtain ⟨h1x, _⟩ := D.inBounds a ha
    obtain ⟨h2x, _⟩ := D.inBounds b hb
    have hinj := Prod.mk.inj h
    exact Prod.ext (by omega) hinj.2)
  card := by rw [List.length_map]; exact D.card
  inBounds := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hpx, hpy⟩ := D.inBounds p hp
    exact ⟨by omega, hpy⟩
  dominates := by
    intro a ha b hb
    obtain ⟨p, hp, hatt⟩ := D.dominates (n - 1 - a) (by omega) b hb
    refine ⟨(n - 1 - p.1, p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    obtain ⟨hpx, hpy⟩ := D.inBounds p hp
    unfold attacks diagT diagS at hatt ⊢
    simp only at hatt ⊢
    omega

theorem reflectX_emptyCols {n k : Nat} (hn : n % 2 = 0) (D : DomSet n k) (p : Nat) (hp : p < 2) :
    (emptyColsPar (reflectX D) p).length = (emptyColsPar D (1 - p)).length := by
  have hperm : (emptyColsPar (reflectX D) p).Perm
      ((emptyColsPar D (1 - p)).map (fun x => n - 1 - x)) := by
    have hnd1 : (emptyColsPar (reflectX D) p).Nodup := emptyColsPar_nodup _ _
    have hnd2 : ((emptyColsPar D (1 - p)).map (fun x => n - 1 - x)).Nodup := by
      have hnd := emptyColsPar_nodup D (1 - p)
      have hlt : ∀ x ∈ emptyColsPar D (1 - p), x < n := fun x hx => (mem_emptyColsPar.mp hx).1
      exact nodup_map_of_inj hnd (fun a ha b hb h => by
        have := hlt a ha; have := hlt b hb; omega)
    have hsub : ∀ {l₁ l₂ : List Nat}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.Perm l₂ := by
      intro l₁ l₂ h1 h2 hiff
      induction l₁ generalizing l₂ with
      | nil =>
        cases l₂ with
        | nil => exact List.Perm.nil
        | cons y _ => exact absurd ((hiff y).mpr (List.mem_cons_self ..)) List.not_mem_nil
      | cons x xs ih =>
        rw [List.nodup_cons] at h1
        have hx2 : x ∈ l₂ := (hiff x).mp (List.mem_cons_self ..)
        have hp2 := List.perm_cons_erase hx2
        have hnd' : (l₂.erase x).Nodup := (List.nodup_cons.mp (hp2.nodup_iff.mp h2)).2
        refine (List.Perm.cons x (ih h1.2 hnd' (fun z => ?_))).trans hp2.symm
        constructor
        · intro hz
          have hne : z ≠ x := fun h => h1.1 (h ▸ hz)
          have hz2 : z ∈ l₂ := (hiff z).mp (List.mem_cons_of_mem _ hz)
          exact (List.mem_cons.mp (hp2.mem_iff.mp hz2)).resolve_left hne
        · intro hz
          have hz2 : z ∈ l₂ := hp2.mem_iff.mpr (List.mem_cons_of_mem _ hz)
          have hne : z ≠ x := fun h => (List.nodup_cons.mp (hp2.nodup_iff.mp h2)).1 (h ▸ hz)
          exact (List.mem_cons.mp ((hiff z).mpr hz2)).resolve_left hne
    apply hsub hnd1 hnd2
    intro x
    rw [mem_emptyColsPar, List.mem_map]
    constructor
    · rintro ⟨hx, hxpar, hall⟩
      refine ⟨n - 1 - x, ?_, by omega⟩
      rw [mem_emptyColsPar]
      refine ⟨by omega, by omega, fun q hq => ?_⟩
      obtain ⟨hqx, _⟩ := D.inBounds q hq
      have hne := hall (n - 1 - q.1, q.2) (List.mem_map.mpr ⟨q, hq, rfl⟩)
      simp only at hne; omega
    · rintro ⟨y, hy, rfl⟩
      rw [mem_emptyColsPar] at hy
      refine ⟨by omega, by omega, fun q hq => ?_⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      obtain ⟨hrx, _⟩ := D.inBounds r hr
      have hne := hy.2.2 r hr
      simp only; omega
  rw [hperm.length_eq, List.length_map]

theorem reflectX_emptyRows {n k : Nat} (D : DomSet n k) (p : Nat) :
    emptyRowsPar (reflectX D) p = emptyRowsPar D p := by
  unfold emptyRowsPar reflectX
  congr 1; funext y
  have h : (D.queens.map (fun q => (n - 1 - q.1, q.2))).all (fun q => q.2 != y) =
      D.queens.all (fun q => q.2 != y) := by
    rw [List.all_map]; rfl
  rw [h]

theorem reflectX_colourCount {n k : Nat} (hn : n % 2 = 0) (D : DomSet n k) (c : Nat) (hc : c < 2) :
    colourCount (reflectX D) c = colourCount D (1 - c) := by
  unfold colourCount colQ reflectX
  simp only [List.filter_map, List.length_map]
  congr 1
  have hflt : ∀ l : List Coord, (∀ q ∈ l, q.1 < n) →
      l.filter (fun q => (sqColor (n - 1 - q.1, q.2) == c)) =
      l.filter (fun q => (sqColor q == (1 - c))) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons q qs ih =>
      have hqb := hl q (List.mem_cons_self ..)
      have heq : (sqColor (n - 1 - q.1, q.2) == c) = (sqColor q == 1 - c) := by
        unfold sqColor
        by_cases h1 : (n - 1 - q.1 + q.2) % 2 = c
        · have h2 : (q.1 + q.2) % 2 = 1 - c := by omega
          simp only [h1, h2, beq_self_eq_true]
        · have h2 : (q.1 + q.2) % 2 ≠ 1 - c := by omega
          rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
      simp only [List.filter_cons, heq, ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))]
  exact hflt D.queens (fun q hq => (D.inBounds q hq).1)

theorem reflectX_equalColours {n k : Nat} (hn : n % 2 = 0) (D : DomSet n k)
    (heq : EqualColours D) : EqualColours (reflectX D) := by
  unfold EqualColours at heq ⊢
  rw [reflectX_colourCount hn D 0 (by omega), reflectX_colourCount hn D 1 (by omega)]
  exact heq.symm

theorem transpose_equalColours {n k : Nat} (D : DomSet n k)
    (heq : EqualColours D) : EqualColours (transpose D) := by
  unfold EqualColours at heq ⊢
  rw [transpose_colourCount, transpose_colourCount]
  exact heq

/-! ## Auxiliary helpers for full empty lists and integer conversion -/

/-- All empty columns on `Q_n`. -/
def emptyColsAll {n k : Nat} (D : DomSet n k) : List Nat :=
  (List.range n).filter (fun x => D.queens.all (fun q => q.1 != x))

/-- All empty rows on `Q_n`. -/
def emptyRowsAll {n k : Nat} (D : DomSet n k) : List Nat :=
  (List.range n).filter (fun y => D.queens.all (fun q => q.2 != y))

private theorem emptyColsAll_perm_par {n k : Nat} (D : DomSet n k) :
    (emptyColsAll D).Perm (emptyColsPar D 0 ++ emptyColsPar D 1) := by
  have hsub : ∀ l : List Nat,
      (l.filter (fun x => D.queens.all (fun q => q.1 != x))).Perm
      (l.filter (fun x => (x % 2 == 0) && D.queens.all (fun q => q.1 != x)) ++
       l.filter (fun x => (x % 2 == 1) && D.queens.all (fun q => q.1 != x))) := by
    intro l
    induction l with
    | nil => exact List.Perm.nil
    | cons a as ih =>
      simp only [List.filter_cons]
      by_cases hp : D.queens.all (fun q => q.1 != a) = true
      · simp only [hp, Bool.and_true, ↓reduceIte]
        by_cases hev : a % 2 = 0
        · have h0 : (a % 2 == 0) = true := by simp [hev]
          have h1 : (a % 2 == 1) = false := by simp; omega
          simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, List.cons_append]
          exact List.Perm.cons a ih
        · have h0 : (a % 2 == 0) = false := by simp; omega
          have h1 : (a % 2 == 1) = true := by simp; omega
          simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
          exact (List.Perm.cons a ih).trans List.perm_middle.symm
      · have hpf : D.queens.all (fun q => q.1 != a) = false := by cases h : D.queens.all (fun q => q.1 != a) <;> simp_all
        simp only [hpf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
  exact hsub (List.range n)

private theorem emptyRowsAll_perm_par {n k : Nat} (D : DomSet n k) :
    (emptyRowsAll D).Perm (emptyRowsPar D 0 ++ emptyRowsPar D 1) := by
  have h := emptyColsAll_perm_par (transpose D)
  have h1 : emptyColsAll (transpose D) = emptyRowsAll D := by
    unfold emptyColsAll emptyRowsAll transpose
    congr 1; funext y; rw [List.all_map]; rfl
  rw [h1, transpose_emptyCols, transpose_emptyCols] at h
  exact h

private theorem emptyColsAll_nodup {n k : Nat} (D : DomSet n k) : (emptyColsAll D).Nodup :=
  List.nodup_range.filter _

private theorem emptyRowsAll_nodup {n k : Nat} (D : DomSet n k) : (emptyRowsAll D).Nodup :=
  List.nodup_range.filter _

private theorem emptyColsAll_length_eq {n k : Nat} (D : DomSet n k) :
    (emptyColsAll D).length = (emptyColsPar D 0).length + (emptyColsPar D 1).length := by
  rw [(emptyColsAll_perm_par D).length_eq, List.length_append]

private theorem emptyRowsAll_length_eq {n k : Nat} (D : DomSet n k) :
    (emptyRowsAll D).length = (emptyRowsPar D 0).length + (emptyRowsPar D 1).length := by
  rw [(emptyRowsAll_perm_par D).length_eq, List.length_append]

private theorem emptyColsAll_cover {n k : Nat} (D : DomSet n k) :
    ∀ a ∈ emptyColsAll D, ∀ b ∈ emptyRowsAll D,
      ∃ q ∈ D.queens, (q.2 : Int) - (q.1 : Int) = (b : Int) - (a : Int) ∨
                      (q.1 : Int) + (q.2 : Int) = (a : Int) + (b : Int) := by
  intro a ha b hb
  rw [emptyColsAll, List.mem_filter, List.mem_range, List.all_eq_true] at ha
  rw [emptyRowsAll, List.mem_filter, List.mem_range, List.all_eq_true] at hb
  obtain ⟨q, hq, hatt⟩ := D.dominates a ha.1 b hb.1
  refine ⟨q, hq, ?_⟩
  have hna : q.1 ≠ a := by have := ha.2 q hq; simp at this; exact this
  have hnb : q.2 ≠ b := by have := hb.2 q hq; simp at this; exact this
  unfold attacks diagT diagS at hatt
  rcases hatt with h | h | h | h
  · exact absurd h hna
  · exact absurd h hnb
  · left; omega
  · right; omega

private theorem nodup_intList {l : List Nat} (hnd : l.Nodup) : (intList l).Nodup := by
  unfold intList
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2⟩
    obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hm
    have : y = x := by omega
    exact hnd.1 (this ▸ hy)

private theorem sumInt_perm_qp {l₁ l₂ : List Int} (hp : l₁.Perm l₂) : sumInt l₁ = sumInt l₂ := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [sumInt, ih]
  | swap a b l => simp [sumInt]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem range_sum_cols {n k : Nat} (D : DomSet n k)
    (hnd : (D.queens.map Prod.fst).Nodup) :
    sumInt (intList (emptyColsAll D)) + sumU D.queens = sumInt (intList (List.range n)) := by
  have hpart := (range_partition D n).1
  have hpar := sumInt_perm_qp ((emptyColsAll_perm_par D).map (fun x : Nat => (x : Int)))
  rw [List.map_append, sumInt_append] at hpar
  have hocc : (occColsL D).Perm (D.queens.map Prod.fst) := by
    have hp := (dedup_cols_perm D).symm
    have heq : dedup (D.queens.map Prod.fst) = D.queens.map Prod.fst := by
      have hsub : ∀ {l : List Nat}, l.Nodup → dedup l = l := by
        intro l h; induction l with
        | nil => rfl
        | cons x xs ih =>
          rw [List.nodup_cons] at h
          simp only [dedup, h.1, ↓reduceIte, ih h.2]
      exact hsub hnd
    rwa [heq] at hp
  have hsum_occ := sumInt_perm_qp (hocc.map (fun x : Nat => (x : Int)))
  have hsu : sumInt ((D.queens.map Prod.fst).map (fun x : Nat => (x : Int))) = sumU D.queens := by
    unfold sumU; rw [List.map_map]; rfl
  change sumInt (intList (emptyColsAll D)) = sumInt (intList (emptyColsPar D 0)) + sumInt (intList (emptyColsPar D 1)) at hpar
  change sumInt (intList (occColsL D)) = sumInt ((D.queens.map Prod.fst).map (fun x : Nat => (x : Int))) at hsum_occ
  change sumInt (intList (List.range n)) =
    sumInt (intList (emptyColsPar D 0)) + sumInt (intList (emptyColsPar D 1)) + sumInt (intList (occColsL D)) at hpart
  rw [hsu] at hsum_occ
  omega

private theorem range_sum_rows {n k : Nat} (D : DomSet n k)
    (hnd : (D.queens.map Prod.snd).Nodup) :
    sumInt (intList (emptyRowsAll D)) + sumV D.queens = sumInt (intList (List.range n)) := by
  have hndT : ((transpose D).queens.map Prod.fst).Nodup := by
    unfold transpose; rw [List.map_map]; exact hnd
  have h := range_sum_cols (transpose D) hndT
  have he : emptyColsAll (transpose D) = emptyRowsAll D := by
    unfold emptyColsAll emptyRowsAll transpose; congr 1; funext y; rw [List.all_map]; rfl
  have hv : sumU (transpose D).queens = sumV D.queens := by
    unfold sumU sumV transpose; rw [List.map_map]; rfl
  rwa [he, hv] at h

/-- Parity of `nCol l 1 + nRow l 1` equals parity of `(l.filter (sqColor · == 1)).length`. -/
private theorem nCol_add_nRow_parity (l : List Coord) :
    (nCol l 1 + nRow l 1) % 2 = (l.filter (fun q => sqColor q == 1)).length % 2 := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    unfold nCol nRow sqColor at ih ⊢
    simp only [List.filter_cons]
    by_cases hx : q.1 % 2 = 1 <;> by_cases hy : q.2 % 2 = 1
    · have hc : (q.1 + q.2) % 2 = 0 := by omega
      simp [hx, hy, hc]; omega
    · have hc : (q.1 + q.2) % 2 = 1 := by omega
      have hy0 : q.2 % 2 ≠ 1 := hy
      simp [hx, hy0, hc]; omega
    · have hc : (q.1 + q.2) % 2 = 1 := by omega
      have hx0 : q.1 % 2 ≠ 1 := hx
      simp [hx0, hy, hc]; omega
    · have hc : (q.1 + q.2) % 2 = 0 := by omega
      have hx0 : q.1 % 2 ≠ 1 := hx
      have hy0 : q.2 % 2 ≠ 1 := hy
      simp [hx0, hy0, hc]; omega

/-! ## Tiny standalone algebraic helpers (zero local quantifiers) -/

private theorem half_sum_le_succ (x a b m : Nat) (hodd : m % 2 = 1)
    (hab : 2 * m ≤ a + b)
    (h1 : (x + 1) / 2 + (a + 1) / 2 ≤ m + 1)
    (h2 : (x + 1) / 2 + (b + 1) / 2 ≤ m + 1) : x ≤ m + 1 := by omega

private theorem alg_coprime_mean (m S v : Int) (h : (m + 1) * v = m * S) :
    v = m * (S - v) ∧ S = (m + 1) * (S - v) := by grind

private theorem alg_4m_mul (m s : Int) : 2 * (2 * m * s) = m * (4 * s) := by grind

private theorem alg_neg_sq (x : Int) : (-x) ^ 2 = x ^ 2 := by grind

private theorem alg_two_t_mul (m t : Int) : 2 * t * ((m + 1) * t) = 2 * ((m + 1) * t * t) := by grind

private theorem alg_sq_shift_id (m w t sqTail : Int) :
    (m + 1) * (m * t - ((m + 1) * t - w)) ^ 2 + m * sqTail - ((m + 1) * t - w) ^ 2 =
    m * (sqTail + w * w - (m + 1) * t * t) := by grind

private theorem alg_sq_ref_var (m B s1 sq1 : Int) :
    m * (m * B * B - 2 * B * s1 + sq1) - (m * B - s1) ^ 2 = m * sq1 - s1 ^ 2 := by grind

private theorem alg_sumSq_shift (L : List Int) (c : Int) :
    sumSq (L.map (fun z => z - c)) = sumSq L - 2 * c * sumInt L + (L.length : Int) * c * c := by
  induction L with
  | nil => simp [sumSq, sumInt]
  | cons z zs ih => simp only [sumSq, List.map_cons, sumInt, List.length_cons] at ih ⊢; rw [ih]; push_cast; grind

private theorem alg_sumInt_ref (L : List Int) (B : Int) :
    sumInt (L.map (fun r => B - r)) = (L.length : Int) * B - sumInt L := by
  induction L with
  | nil => simp [sumInt]
  | cons r rs ih => simp only [List.map_cons, sumInt, List.length_cons, ih]; push_cast; grind

private theorem alg_sumSq_ref (L : List Int) (B : Int) :
    sumSq (L.map (fun r => B - r)) = (L.length : Int) * B * B - 2 * B * sumInt L + sumSq L := by
  induction L with
  | nil => simp [sumSq, sumInt]
  | cons r rs ih => simp only [sumSq, List.map_cons, sumInt, List.length_cons] at ih ⊢; rw [ih]; push_cast; grind

/-! ## Step 1: All four parity empty-line classes are nonempty -/

theorem empty_par_nonempty {m : Nat} (hm3 : 3 ≤ m)
    (D : DomSet (4 * m) (2 * m)) (heq : EqualColours D) :
    emptyColsPar D 0 ≠ [] ∧ emptyColsPar D 1 ≠ [] ∧
    emptyRowsPar D 0 ≠ [] ∧ emptyRowsPar D 1 ≠ [] := by
  have hc_tot := colourCount_total D
  have hc0 : colourCount D 0 = m := by unfold EqualColours at heq; omega
  have hc1 : colourCount D 1 = m := by unfold EqualColours at heq; omega
  have hcb0 := emptyCols_bound D (k := 2 * m) (by omega) 0 (by omega)
  have hcb1 := emptyCols_bound D (k := 2 * m) (by omega) 1 (by omega)
  have hrb0 := emptyRows_bound D (k := 2 * m) (by omega) 0 (by omega)
  have hrb1 := emptyRows_bound D (k := 2 * m) (by omega) 1 (by omega)
  have hcs := count_split D.queens
  have hlen : D.queens.length = 2 * m := D.card
  -- Helper: if `emptyColsPar D p = []`, then the opposite parity has `2 * m` empty columns,
  -- forcing both row classes to have size ≤ 2, contradicting `R0.length + R1.length ≥ 2 * m ≥ 6`.
  have hcol_ne : ∀ (E : DomSet (4 * m) (2 * m)), EqualColours E → ∀ p < 2, emptyColsPar E p ≠ [] := by
    intro E hE p hp hemp
    have hEc_tot := colourCount_total E
    have hEc0 : colourCount E 0 = m := by unfold EqualColours at hE; omega
    have hEc1 : colourCount E 1 = m := by unfold EqualColours at hE; omega
    have hEcb0 := emptyCols_bound E (k := 2 * m) (by omega) 0 (by omega)
    have hEcb1 := emptyCols_bound E (k := 2 * m) (by omega) 1 (by omega)
    have hErb0 := emptyRows_bound E (k := 2 * m) (by omega) 0 (by omega)
    have hErb1 := emptyRows_bound E (k := 2 * m) (by omega) 1 (by omega)
    have hEcs := count_split E.queens
    have hElen : E.queens.length = 2 * m := E.card
    have hlen_p : (emptyColsPar E p).length = 0 := by rw [hemp]; rfl
    have hopp : (emptyColsPar E (1 - p)).length ≥ 2 * m := by
      have : p = 0 ∨ p = 1 := by omega
      rcases this with rfl | rfl
      · simp only [Nat.sub_zero]; omega
      · simp only [Nat.sub_self]; omega
    have hopp_ne : emptyColsPar E (1 - p) ≠ [] := by
      intro h; rw [h] at hopp; simp at hopp; omega
    have hr_le : ∀ j < 2, (emptyRowsPar E j).length ≤ 2 := by
      intro j hj
      by_cases hre : emptyRowsPar E j = []
      · rw [hre]; simp
      · have hgb := grid_bound_colour E (1 - p) j ((1 - p + j) % 2) rfl hopp_ne hre
        have hcc : colourCount E ((1 - p + j) % 2) = m := by
          have : (1 - p + j) % 2 = 0 ∨ (1 - p + j) % 2 = 1 := by omega
          rcases this with h | h <;> rw [h] <;> assumption
        rw [hcc] at hgb; omega
    have hr0 := hr_le 0 (by omega)
    have hr1 := hr_le 1 (by omega)
    omega
  refine ⟨hcol_ne D heq 0 (by omega), hcol_ne D heq 1 (by omega), ?_, ?_⟩
  · have h := hcol_ne (transpose D) (transpose_equalColours D heq) 0 (by omega)
    rwa [transpose_emptyCols] at h
  · have h := hcol_ne (transpose D) (transpose_equalColours D heq) 1 (by omega)
    rwa [transpose_emptyCols] at h

/-! ## Step 2: Orientation and empty-line sizes `(m+1, m-1+e)` and `(m, m)` -/

/-- Canonical empty-line profile of `Lemma~\ref{lem:quarter-profiles}`. -/
structure HasQuarterProfile {m : Nat} (D : DomSet (4 * m) (2 * m)) : Prop where
  c0_len : (emptyColsPar D 0).length = m + 1
  c1_lo : m - 1 ≤ (emptyColsPar D 1).length
  c1_hi : (emptyColsPar D 1).length ≤ m + 1
  r0_len : (emptyRowsPar D 0).length = m
  r1_len : (emptyRowsPar D 1).length = m

/-- Up to applying `transpose` and `reflectX`, every balanced half-size cover on `Q_{4m}`
(`m ≥ 3` odd) attains `HasQuarterProfile`. -/
theorem orient_quarter {m : Nat} (hm3 : 3 ≤ m) (hm_odd : m % 2 = 1)
    (D : DomSet (4 * m) (2 * m)) (heq : EqualColours D) :
    HasQuarterProfile D ∨ HasQuarterProfile (reflectX D) ∨
    HasQuarterProfile (transpose D) ∨ HasQuarterProfile (reflectX (transpose D)) := by
  -- Helper: given an oriented `E` with `|C_all| ≥ |R_all|` and `|C0| ≥ |C1|` (both attained via `transpose`/`reflectX`),
  -- prove `HasQuarterProfile E`!
  have hmain : ∀ (E : DomSet (4 * m) (2 * m)), EqualColours E →
      (emptyRowsAll E).length ≤ (emptyColsAll E).length →
      (emptyColsPar E 1).length ≤ (emptyColsPar E 0).length →
      ((emptyColsAll E).length = 2 * m → (emptyColsPar E 0).length = m + 1) →
      HasQuarterProfile E := by
    intro E hE hCR hC01 hEqCase
    have hEc_tot := colourCount_total E
    have hc0 : colourCount E 0 = m := by unfold EqualColours at hE; omega
    have hc1 : colourCount E 1 = m := by unfold EqualColours at hE; omega
    obtain ⟨hC0ne, hC1ne, hR0ne, hR1ne⟩ := empty_par_nonempty hm3 E hE
    have hcb0 := emptyCols_bound E (k := 2 * m) (by omega) 0 (by omega)
    have hcb1 := emptyCols_bound E (k := 2 * m) (by omega) 1 (by omega)
    have hrb0 := emptyRows_bound E (k := 2 * m) (by omega) 0 (by omega)
    have hrb1 := emptyRows_bound E (k := 2 * m) (by omega) 1 (by omega)
    have hcs := count_split E.queens
    have hlen : E.queens.length = 2 * m := E.card
    have hCall_len := emptyColsAll_length_eq E
    have hRall_len := emptyRowsAll_length_eq E
    -- Full grid bound: `C_all.length ≤ 2*m + 2`, `R_all.length = 2*m`!
    have hCall_ne : emptyColsAll E ≠ [] := by
      intro h; rw [h] at hCall_len; simp at hCall_len; omega
    have hRall_ne : emptyRowsAll E ≠ [] := by
      intro h; rw [h] at hRall_len; simp at hRall_len; omega
    have hfull := grid_ceil_bound (emptyColsAll E) (emptyRowsAll E) E.queens
      hCall_ne hRall_ne (emptyColsAll_nodup E) (emptyRowsAll_nodup E) (emptyColsAll_cover E)
    rw [hlen] at hfull
    have hRall_eq : (emptyRowsAll E).length = 2 * m := by omega
    have hCall_hi : (emptyColsAll E).length ≤ 2 * m + 2 := by omega
    -- Parity grid bounds: every class has size `≤ m + 1`!
    have hgb00 := grid_bound_colour E 0 0 0 rfl hC0ne hR0ne
    have hgb01 := grid_bound_colour E 0 1 1 rfl hC0ne hR1ne
    have hgb10 := grid_bound_colour E 1 0 1 rfl hC1ne hR0ne
    have hgb11 := grid_bound_colour E 1 1 0 rfl hC1ne hR1ne
    rw [hc0] at hgb00 hgb11
    rw [hc1] at hgb01 hgb10
    have hC0_le : (emptyColsPar E 0).length ≤ m + 1 :=
      half_sum_le_succ _ _ _ m hm_odd (by omega) hgb00 hgb01
    have hC1_le : (emptyColsPar E 1).length ≤ m + 1 :=
      half_sum_le_succ _ _ _ m hm_odd (by omega) hgb10 hgb11
    have hR0_le : (emptyRowsPar E 0).length ≤ m + 1 :=
      half_sum_le_succ (emptyRowsPar E 0).length (emptyColsPar E 0).length (emptyColsPar E 1).length m hm_odd
        (by omega) (by rw [Nat.add_comm]; exact hgb00) (by rw [Nat.add_comm]; exact hgb10)
    have hR1_le : (emptyRowsPar E 1).length ≤ m + 1 :=
      half_sum_le_succ (emptyRowsPar E 1).length (emptyColsPar E 0).length (emptyColsPar E 1).length m hm_odd
        (by omega) (by rw [Nat.add_comm]; exact hgb01) (by rw [Nat.add_comm]; exact hgb11)
    clear hgb00 hgb01 hgb10 hgb11 hfull
    have hC0_eq : (emptyColsPar E 0).length = m + 1 := by
      by_cases h2m : (emptyColsAll E).length = 2 * m
      · exact hEqCase h2m
      · omega
    have hC1_lo : m - 1 ≤ (emptyColsPar E 1).length := by omega
    -- Now prove `R0.length = m ∧ R1.length = m`!
    have hR_eq : (emptyRowsPar E 0).length = m ∧ (emptyRowsPar E 1).length = m := by
      by_cases h2m : (emptyColsAll E).length = 2 * m
      · -- No repeated columns or rows: `C1.length = m - 1`, so parity forces `R1.length` odd (`m`)!
        have hC1_eq : (emptyColsPar E 1).length = m - 1 := by omega
        have hndC : (E.queens.map Prod.fst).Nodup := nodup_cols_of_empty_half E (k := 2 * m) (by omega)
          (by rw [← hCall_len]; exact h2m)
        have hndR : (E.queens.map Prod.snd).Nodup := nodup_rows_of_empty_half E (k := 2 * m) (by omega)
          (by rw [← hRall_len]; exact hRall_eq)
        -- With `Nodup` on columns, `nCol E.queens 0 + (emptyColsPar E 0).length = 2*m` and likewise for `1`, rows!
        have hnC0 : nCol E.queens 0 + (emptyColsPar E 0).length = 2 * m := by omega
        have hnC1 : nCol E.queens 1 + (emptyColsPar E 1).length = 2 * m := by omega
        have hnR0 : nRow E.queens 0 + (emptyRowsPar E 0).length = 2 * m := by omega
        have hnR1 : nRow E.queens 1 + (emptyRowsPar E 1).length = 2 * m := by omega
        have hpar := nCol_add_nRow_parity E.queens
        have hcol1 : (E.queens.filter (fun q => sqColor q == 1)).length = m := hc1
        rw [hcol1] at hpar
        omega
      · -- Excess empty columns (`2*m + 1` or `2*m + 2`): `C1.length ≥ m`.
        -- Suppose some `R_j.length = m + 1`: then row mean is an integer `s`, contradicting midpoint `(4m - 1)/2`!
        have hC1_ge : m ≤ (emptyColsPar E 1).length := by omega
        have hR_not : ∀ j < 2, (emptyRowsPar E j).length ≠ m + 1 := by
          intro j hj hRj
          have hgm0 := grid_mean_colour (transpose E) j 0 (j % 2) ((m + 1) / 2) ((m + 1) / 2)
            (by omega)
            (by rw [transpose_emptyCols, hRj]; omega) (by omega)
            (by rw [transpose_emptyRows, hC0_eq]; omega) (by omega)
            (by rw [transpose_colourCount]; have : j % 2 = 0 ∨ j % 2 = 1 := by omega
                rcases this with h | h <;> rw [h] <;> omega)
          have hgm1 := grid_mean_colour (transpose E) j 1 ((j + 1) % 2) ((m + 1) / 2) ((m + 1) / 2)
            (by omega)
            (by rw [transpose_emptyCols, hRj]; omega) (by omega)
            (by rw [transpose_emptyRows]; omega) (by omega)
            (by rw [transpose_colourCount]; have : (j + 1) % 2 = 0 ∨ (j + 1) % 2 = 1 := by omega
                rcases this with h | h <;> rw [h] <;> omega)
          -- Rewrite `transpose` sums back to `sumV` of `E`!
          have hS : sumInt (intList (emptyColsPar (transpose E) j)) = sumInt (intList (emptyRowsPar E j)) := by
            rw [transpose_emptyCols]
          have hU_sum : ∀ c, sumU (colQ (transpose E) c) = sumV (colQ E c) := by
            intro c; unfold sumU sumV colQ transpose
            rw [List.filter_map, List.map_map]; congr 1
            simp only [Function.comp_def, sqColor_swap]; rfl
          rw [hS, hU_sum] at hgm0
          rw [hS, hU_sum] at hgm1
          have htotV : sumV (colQ E (j % 2)) + sumV (colQ E ((j + 1) % 2)) = sumV E.queens := by
            have hs := sumU_colour_split (transpose E).queens
            have hT : sumU (transpose E).queens = sumV E.queens := by
              unfold sumU sumV transpose; rw [List.map_map]; rfl
            have hT0 : sumU ((transpose E).queens.filter (fun q => sqColor q == 0)) = sumV (colQ E 0) := hU_sum 0
            have hT1 : sumU ((transpose E).queens.filter (fun q => sqColor q == 1)) = sumV (colQ E 1) := hU_sum 1
            rw [hT, hT0, hT1] at hs
            have hj01 : j = 0 ∨ j = 1 := by omega
            rcases hj01 with rfl | rfl <;> (simp only [Nat.zero_mod, Nat.zero_add, Nat.mod_self, Nat.one_mod]; omega)
          -- From `(m + 1) * v0 = m * S` and `(m + 1) * v1 = m * S`, `v0 = v1 = m * (S - v0)`, so `sumV E.queens = 2 * m * s`!
          have hcol_c0 : colourCount (transpose E) (j % 2) = m := by
            rw [transpose_colourCount]; have : j = 0 ∨ j = 1 := by omega
            rcases this with rfl | rfl <;> assumption
          have hcol_c1 : colourCount (transpose E) ((j + 1) % 2) = m := by
            rw [transpose_colourCount]; have : j = 0 ∨ j = 1 := by omega
            rcases this with rfl | rfl <;> assumption
          have h2a : (2 : Int) * (((m + 1) / 2 : Nat) : Int) = ((m + 1 : Nat) : Int) := by omega
          rw [hcol_c0, h2a] at hgm0
          rw [hcol_c1, h2a] at hgm1
          let S_j := sumInt (intList (emptyRowsPar E j))
          let v0 := sumV (colQ E (j % 2))
          let v1 := sumV (colQ E ((j + 1) % 2))
          let sInt : Int := S_j - v0
          have hv0 : v0 = (m : Int) * sInt := by
            have h0 : ((m + 1 : Nat) : Int) * v0 = (m : Int) * S_j := hgm0.symm
            push_cast at h0; exact (alg_coprime_mean (m : Int) S_j v0 h0).1
          have hv1 : v1 = (m : Int) * sInt := by
            have h1 : ((m + 1 : Nat) : Int) * v1 = (m : Int) * S_j := hgm1.symm
            have h0 : ((m + 1 : Nat) : Int) * v0 = (m : Int) * S_j := hgm0.symm
            have hveq : ((m + 1 : Nat) : Int) * (v1 - v0) = 0 := by rw [Int.mul_sub]; omega
            rcases Int.mul_eq_zero.mp hveq with hm0 | hdiff
            · omega
            · omega
          have hV_even : sumV E.queens = 2 * (m : Int) * sInt := by
            have hsum : v0 + v1 = sumV E.queens := htotV
            rw [← hsum, hv0, hv1, Int.mul_assoc]; omega
          -- Meanwhile, full grid equality on `(emptyRowsAll E) × (emptyColsAll E)` gives `sumV E.queens = m * (4*m - 1)` (ODD)!
          have hfull_m := grid_mean (emptyRowsAll E) (emptyColsAll E) (transpose E).queens m (m + 1)
            (emptyRowsAll_nodup E) (emptyColsAll_nodup E)
            (by omega) (by omega) (by omega) (by omega)
            (by unfold transpose; rw [List.length_map, hlen]; omega)
            (by intro a ha b hb
                obtain ⟨q, hq, hcov⟩ := emptyColsAll_cover E b hb a ha
                refine ⟨q.swap, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
                simp only [Prod.swap, diagT, diagS]
                rcases hcov with h | h
                · left; omega
                · right; omega)
          have hUT : sumU (transpose E).queens = sumV E.queens := by
            unfold sumU sumV transpose; rw [List.map_map]; rfl
          have h2m_cast : (2 : Int) * (m : Int) = ((2 * m : Nat) : Int) := by push_cast; omega
          have hTlen : (transpose E).queens.length = 2 * m := by unfold transpose; rw [List.length_map, hlen]
          rw [hUT, hTlen, h2m_cast] at hfull_m
          change ((2 * m : Nat) : Int) * sumInt (intList (emptyRowsAll E)) =
            ((2 * m : Nat) : Int) * sumV E.queens at hfull_m
          have hV_eq_R : sumV E.queens = sumInt (intList (emptyRowsAll E)) := by
            have h0 : ((2 * m : Nat) : Int) * (sumV E.queens - sumInt (intList (emptyRowsAll E))) = 0 := by
              rw [Int.mul_sub]; omega
            rcases Int.mul_eq_zero.mp h0 with hm0 | hd
            · omega
            · omega
          have hndR : (E.queens.map Prod.snd).Nodup := nodup_rows_of_empty_half E (k := 2 * m) (by omega)
            (by rw [← hRall_len]; exact hRall_eq)
          have hsumR := range_sum_rows E hndR
          have hrg := sumInt_range (4 * m)
          have hV_odd : 2 * sumV E.queens = ((2 * m : Nat) : Int) * ((4 * m - 1 : Nat) : Int) := by
            have h1 : 2 * (sumInt (intList (emptyRowsAll E)) + sumV E.queens) = ((4 * m : Nat) : Int) * (((4 * m : Nat) : Int) - 1) := by
              rw [hsumR]; exact hrg
            have h2 : ((4 * m : Nat) : Int) * (((4 * m : Nat) : Int) - 1) =
                2 * (((2 * m : Nat) : Int) * ((4 * m - 1 : Nat) : Int)) := by
              have e1 : ((4 * m : Nat) : Int) = 2 * ((2 * m : Nat) : Int) := by push_cast; omega
              have e2 : ((4 * m : Nat) : Int) - 1 = ((4 * m - 1 : Nat) : Int) := by omega
              rw [e2, e1, Int.mul_assoc]
            rw [← hV_eq_R, h2] at h1; omega
          -- Contradiction: `2 * (2 * m * sInt) = 2 * m * (4 * m - 1)` ⇒ `2 * sInt = 4 * m - 1`!
          rw [hV_even] at hV_odd
          have hcon : (m : Int) * (4 * sInt - 2 * ((4 * m - 1 : Nat) : Int)) = 0 := by
            have e1 : 2 * (2 * (m : Int) * sInt) = (m : Int) * (4 * sInt) := alg_4m_mul (m : Int) sInt
            have e2 : ((2 * m : Nat) : Int) * ((4 * m - 1 : Nat) : Int) = (m : Int) * (2 * ((4 * m - 1 : Nat) : Int)) := by
              have : ((2 * m : Nat) : Int) = (m : Int) * 2 := by push_cast; omega
              rw [this, Int.mul_assoc]
            rw [Int.mul_sub, ← e1, ← e2, hV_odd]; omega
          rcases Int.mul_eq_zero.mp hcon with hm0 | hpar
          · omega
          · omega
        have h0 := hR_not 0 (by omega)
        have h1 := hR_not 1 (by omega)
        omega
    exact ⟨hC0_eq, hC1_lo, hC1_le, hR_eq.1, hR_eq.2⟩
  -- Now orient `D` using `transpose` and `reflectX`!
  have hD_tot := colourCount_total D
  have hDc0 : colourCount D 0 = m := by unfold EqualColours at heq; omega
  have hDc1 : colourCount D 1 = m := by unfold EqualColours at heq; omega
  have hD_Call := emptyColsAll_length_eq D
  have hD_Rall := emptyRowsAll_length_eq D
  have hcb0 := emptyCols_bound D (k := 2 * m) (by omega) 0 (by omega)
  have hcb1 := emptyCols_bound D (k := 2 * m) (by omega) 1 (by omega)
  have hrb0 := emptyRows_bound D (k := 2 * m) (by omega) 0 (by omega)
  have hrb1 := emptyRows_bound D (k := 2 * m) (by omega) 1 (by omega)
  have hcs := count_split D.queens
  have hlen : D.queens.length = 2 * m := D.card
  obtain ⟨hC0ne, hC1ne, hR0ne, hR1ne⟩ := empty_par_nonempty hm3 D heq
  have hgb00 := grid_bound_colour D 0 0 0 rfl hC0ne hR0ne
  have hgb01 := grid_bound_colour D 0 1 1 rfl hC0ne hR1ne
  have hgb10 := grid_bound_colour D 1 0 1 rfl hC1ne hR0ne
  have hgb11 := grid_bound_colour D 1 1 0 rfl hC1ne hR1ne
  rw [hDc0] at hgb00 hgb11; rw [hDc1] at hgb01 hgb10
  have hC0_le : (emptyColsPar D 0).length ≤ m + 1 :=
    half_sum_le_succ _ _ _ m hm_odd (by omega) hgb00 hgb01
  have hC1_le : (emptyColsPar D 1).length ≤ m + 1 :=
    half_sum_le_succ _ _ _ m hm_odd (by omega) hgb10 hgb11
  have hR0_le : (emptyRowsPar D 0).length ≤ m + 1 :=
    half_sum_le_succ (emptyRowsPar D 0).length (emptyColsPar D 0).length (emptyColsPar D 1).length m hm_odd
      (by omega) (by rw [Nat.add_comm]; exact hgb00) (by rw [Nat.add_comm]; exact hgb10)
  have hR1_le : (emptyRowsPar D 1).length ≤ m + 1 :=
    half_sum_le_succ (emptyRowsPar D 1).length (emptyColsPar D 0).length (emptyColsPar D 1).length m hm_odd
      (by omega) (by rw [Nat.add_comm]; exact hgb01) (by rw [Nat.add_comm]; exact hgb11)
  clear hgb00 hgb01 hgb10 hgb11
  by_cases hgtC : (emptyRowsAll D).length < (emptyColsAll D).length
  · by_cases hC01 : (emptyColsPar D 1).length ≤ (emptyColsPar D 0).length
    · exact Or.inl (hmain D heq (by omega) hC01 (by omega))
    · refine Or.inr (Or.inl (hmain (reflectX D) (reflectX_equalColours (by omega) D heq) ?_ ?_ ?_))
      · rw [emptyColsAll_length_eq, emptyRowsAll_length_eq,
            reflectX_emptyCols (by omega) D 0 (by omega), reflectX_emptyCols (by omega) D 1 (by omega),
            reflectX_emptyRows, reflectX_emptyRows]; simp only [Nat.sub_zero, Nat.sub_self]; omega
      · rw [reflectX_emptyCols (by omega) D 0 (by omega), reflectX_emptyCols (by omega) D 1 (by omega)]
        simp only [Nat.sub_zero, Nat.sub_self]; omega
      · rw [emptyColsAll_length_eq, reflectX_emptyCols (by omega) D 0 (by omega),
            reflectX_emptyCols (by omega) D 1 (by omega)]; simp only [Nat.sub_zero, Nat.sub_self]; omega
  · by_cases hgtR : (emptyColsAll D).length < (emptyRowsAll D).length
    · by_cases hR01 : (emptyRowsPar D 1).length ≤ (emptyRowsPar D 0).length
      · refine Or.inr (Or.inr (Or.inl (hmain (transpose D) (transpose_equalColours D heq) ?_ ?_ ?_)))
        · rw [emptyColsAll_length_eq, emptyRowsAll_length_eq,
              transpose_emptyCols, transpose_emptyCols, transpose_emptyRows, transpose_emptyRows]; omega
        · rw [transpose_emptyCols, transpose_emptyCols]; exact hR01
        · rw [emptyColsAll_length_eq, transpose_emptyCols, transpose_emptyCols]; omega
      · refine Or.inr (Or.inr (Or.inr (hmain (reflectX (transpose D))
          (reflectX_equalColours (by omega) _ (transpose_equalColours D heq)) ?_ ?_ ?_)))
        · rw [emptyColsAll_length_eq, emptyRowsAll_length_eq,
              reflectX_emptyCols (by omega) _ 0 (by omega), reflectX_emptyCols (by omega) _ 1 (by omega),
              reflectX_emptyRows, reflectX_emptyRows,
              transpose_emptyCols, transpose_emptyCols, transpose_emptyRows, transpose_emptyRows]
          simp only [Nat.sub_zero, Nat.sub_self]; omega
        · rw [reflectX_emptyCols (by omega) _ 0 (by omega), reflectX_emptyCols (by omega) _ 1 (by omega),
              transpose_emptyCols, transpose_emptyCols]; simp only [Nat.sub_zero, Nat.sub_self]; omega
        · rw [emptyColsAll_length_eq, reflectX_emptyCols (by omega) _ 0 (by omega),
              reflectX_emptyCols (by omega) _ 1 (by omega),
              transpose_emptyCols, transpose_emptyCols]; simp only [Nat.sub_zero, Nat.sub_self]; omega
    · -- Equal total empty lengths: both equal `2 * m`!
      have hCall_ne : emptyColsAll D ≠ [] := by intro h; rw [h] at hD_Call; simp at hD_Call; omega
      have hRall_ne : emptyRowsAll D ≠ [] := by intro h; rw [h] at hD_Rall; simp at hD_Rall; omega
      have hfull := grid_ceil_bound (emptyColsAll D) (emptyRowsAll D) D.queens
        hCall_ne hRall_ne (emptyColsAll_nodup D) (emptyRowsAll_nodup D) (emptyColsAll_cover D)
      rw [hlen] at hfull
      have hC2m : (emptyColsAll D).length = 2 * m := by omega
      have hR2m : (emptyRowsAll D).length = 2 * m := by omega
      -- By parity (`nCol 1 + nRow 1 ≡ m ≡ 1`), one of `C0, C1, R0, R1` has size `m + 1`!
      have hpar := nCol_add_nRow_parity D.queens
      have hcol1 : (D.queens.filter (fun q => sqColor q == 1)).length = m := hDc1
      rw [hcol1] at hpar
      have hhas : (emptyColsPar D 0).length = m + 1 ∨ (emptyColsPar D 1).length = m + 1 ∨
                  (emptyRowsPar D 0).length = m + 1 ∨ (emptyRowsPar D 1).length = m + 1 := by omega
      rcases hhas with h | h | h | h
      · exact Or.inl (hmain D heq (by omega) (by omega) (fun _ => h))
      · refine Or.inr (Or.inl (hmain (reflectX D) (reflectX_equalColours (by omega) D heq) ?_ ?_ ?_))
        · rw [emptyColsAll_length_eq, emptyRowsAll_length_eq,
              reflectX_emptyCols (by omega) D 0 (by omega), reflectX_emptyCols (by omega) D 1 (by omega),
              reflectX_emptyRows, reflectX_emptyRows]; simp only [Nat.sub_zero, Nat.sub_self]; omega
        · rw [reflectX_emptyCols (by omega) D 0 (by omega), reflectX_emptyCols (by omega) D 1 (by omega)]
          simp only [Nat.sub_zero, Nat.sub_self]; omega
        · intro _; rw [reflectX_emptyCols (by omega) D 0 (by omega)]; exact h
      · refine Or.inr (Or.inr (Or.inl (hmain (transpose D) (transpose_equalColours D heq) ?_ ?_ ?_)))
        · rw [emptyColsAll_length_eq, emptyRowsAll_length_eq,
              transpose_emptyCols, transpose_emptyCols, transpose_emptyRows, transpose_emptyRows]; omega
        · rw [transpose_emptyCols, transpose_emptyCols]; omega
        · intro _; rw [transpose_emptyCols]; exact h
      · refine Or.inr (Or.inr (Or.inr (hmain (reflectX (transpose D))
          (reflectX_equalColours (by omega) _ (transpose_equalColours D heq)) ?_ ?_ ?_)))
        · rw [emptyColsAll_length_eq, emptyRowsAll_length_eq,
              reflectX_emptyCols (by omega) _ 0 (by omega), reflectX_emptyCols (by omega) _ 1 (by omega),
              reflectX_emptyRows, reflectX_emptyRows,
              transpose_emptyCols, transpose_emptyCols, transpose_emptyRows, transpose_emptyRows]
          simp only [Nat.sub_zero, Nat.sub_self]; omega
        · rw [reflectX_emptyCols (by omega) _ 0 (by omega), reflectX_emptyCols (by omega) _ 1 (by omega),
              transpose_emptyCols, transpose_emptyCols]; simp only [Nat.sub_zero, Nat.sub_self]; omega
        · intro _; rw [reflectX_emptyCols (by omega) _ 0 (by omega), transpose_emptyCols]; exact h

/-! ## Step 3: Diagonal distinctness on an `(m+1) × m` grid covered by `m` queens -/

private theorem min_max_mem (L : List Nat) (hne : L ≠ []) :
    ∃ a b, a ∈ L ∧ b ∈ L ∧ (∀ x ∈ L, a ≤ x ∧ x ≤ b) := by
  induction L with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, x, List.mem_cons_self .., List.mem_cons_self .., fun z hz => by simp at hz; omega⟩
    | cons y ys =>
      obtain ⟨a, b, ha, hb, hbd⟩ := ih (by simp)
      refine ⟨min x a, max x b, ?_, ?_, ?_⟩
      · by_cases h : x ≤ a
        · rw [Nat.min_eq_left h]; exact List.mem_cons_self ..
        · rw [Nat.min_eq_right (by omega)]; exact List.mem_cons_of_mem _ ha
      · by_cases h : b ≤ x
        · rw [Nat.max_eq_left h]; exact List.mem_cons_self ..
        · rw [Nat.max_eq_right (by omega)]; exact List.mem_cons_of_mem _ hb
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzs
        · omega
        · have := hbd z hzs; omega

private theorem rect_diagonals_nodup (C R : List Nat) (Q : List Coord) (m : Nat) (hm3 : 3 ≤ m)
    (hCnd : C.Nodup) (hRnd : R.Nodup)
    (hClen : C.length = m + 1) (hRlen : R.length = m) (hQlen : Q.length = m)
    (hcov : ∀ x ∈ C, ∀ y ∈ R, ∃ q ∈ Q, (q.2 : Int) - (q.1 : Int) = (y : Int) - (x : Int) ∨
                                       (q.1 : Int) + (q.2 : Int) = (x : Int) + (y : Int)) :
    (Q.map (fun q => (q.2 : Int) - (q.1 : Int))).Nodup ∧
    (Q.map (fun q => (q.1 : Int) + (q.2 : Int))).Nodup := by
  let Ds := dedup (Q.map (fun q => (q.2 : Int) - (q.1 : Int)))
  let Ss := dedup (Q.map (fun q => (q.1 : Int) + (q.2 : Int)))
  have hDle : Ds.length ≤ m := by
    have := dedup_length_le (Q.map (fun q => (q.2 : Int) - (q.1 : Int)))
    rw [List.length_map, hQlen] at this; exact this
  have hSle : Ss.length ≤ m := by
    have := dedup_length_le (Q.map (fun q => (q.1 : Int) + (q.2 : Int)))
    rw [List.length_map, hQlen] at this; exact this
  have hCne : C ≠ [] := by intro h; rw [h] at hClen; simp at hClen
  have hRne : R ≠ [] := by intro h; rw [h] at hRlen; simp at hRlen; omega
  obtain ⟨cMin, cMax, hcMin, hcMax, hcB⟩ := min_max_mem C hCne
  obtain ⟨rMin, rMax, hrMin, hrMax, hrB⟩ := min_max_mem R hRne
  have hc_lt : cMin < cMax := by
    refine Classical.byContradiction fun hge => ?_
    have heq : cMin = cMax := by have := (hcB cMax hcMax).1; omega
    have hall : ∀ x ∈ C, x = cMin := fun x hx => by have := hcB x hx; omega
    cases C with
    | nil => exact hCne rfl
    | cons a as =>
      cases as with
      | nil => simp at hClen; omega
      | cons b bs =>
        rw [List.nodup_cons] at hCnd
        have ha := hall a (List.mem_cons_self ..)
        have hb := hall b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact hCnd.1 (by rw [ha, ← hb]; exact List.mem_cons_self ..)
  have hr_lt : rMin < rMax := by
    refine Classical.byContradiction fun hge => ?_
    have heq : rMin = rMax := by have := (hrB rMax hrMax).1; omega
    have hall : ∀ y ∈ R, y = rMin := fun y hy => by have := hrB y hy; omega
    cases R with
    | nil => exact hRne rfl
    | cons a as =>
      cases as with
      | nil => simp at hRlen; omega
      | cons b bs =>
        rw [List.nodup_cons] at hRnd
        have ha := hall a (List.mem_cons_self ..)
        have hb := hall b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact hRnd.1 (by rw [ha, ← hb]; exact List.mem_cons_self ..)
  have hcovDS : ∀ x ∈ C, ∀ y ∈ R, ((y : Int) - (x : Int)) ∈ Ds ∨ ((x : Int) + (y : Int)) ∈ Ss := by
    intro x hx y hy
    obtain ⟨q, hq, h | h⟩ := hcov x hx y hy
    · left; exact mem_dedup.mpr (List.mem_map.mpr ⟨q, hq, h⟩)
    · right; exact mem_dedup.mpr (List.mem_map.mpr ⟨q, hq, h⟩)
  -- Helper: a `Nodup` list `T` of targets in `C × R` where each diff/sum hits at most 1 gives `T.length ≤ Ds.length + Ss.length`.
  have hbound_T : ∀ (T : List (Nat × Nat)), T.Nodup →
      (∀ p ∈ T, p.1 ∈ C ∧ p.2 ∈ R) →
      (∀ p ∈ T, ∀ q ∈ T, (p.2 : Int) - (p.1 : Int) = (q.2 : Int) - (q.1 : Int) → p = q) →
      (∀ p ∈ T, ∀ q ∈ T, (p.1 : Int) + (p.2 : Int) = (q.1 : Int) + (q.2 : Int) → p = q) →
      T.length ≤ Ds.length + Ss.length := by
    intro T hTnd hTin hD1 hS1
    exact cover_card_le T Ds Ss
      (fun p d => (p.2 : Int) - (p.1 : Int) = d)
      (fun p s => (p.1 : Int) + (p.2 : Int) = s)
      hTnd
      (fun p hp => by
        obtain ⟨hx, hy⟩ := hTin p hp
        rcases hcovDS p.1 hx p.2 hy with hd | hs
        · left; exact ⟨_, hd, rfl⟩
        · right; exact ⟨_, hs, rfl⟩)
      (fun _ _ p1 hp1 p2 hp2 h1 h2 => hD1 p1 hp1 p2 hp2 (h1.trans h2.symm))
      (fun _ _ p1 hp1 p2 hp2 h1 h2 => hS1 p1 hp1 p2 hp2 (h1.trans h2.symm))
  have hnodup_map_pair : ∀ (L : List Nat) (f : Nat → Nat × Nat), L.Nodup →
      (∀ a b, f a = f b → a = b) → (L.map f).Nodup := by
    intro L f hnd hinj
    induction L with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2⟩
      obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hm
      exact hnd.1 (hinj b a hbeq ▸ hb)
  have hnodup_app : ∀ (A B : List (Nat × Nat)), A.Nodup → B.Nodup →
      (∀ p ∈ A, p ∉ B) → (A ++ B).Nodup := by
    intro A B hA hB hdisj
    induction A with
    | nil => exact hB
    | cons a as ih =>
      rw [List.nodup_cons] at hA
      rw [List.cons_append, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hA.2 (fun p hp => hdisj p (List.mem_cons_of_mem _ hp))⟩
      rcases List.mem_append.mp hm with h1 | h2
      · exact hA.1 h1
      · exact hdisj a (List.mem_cons_self ..) h2
  -- Now prove `2 * m ≤ Ds.length + Ss.length` by comparing spans `cMax - cMin` vs `rMax - rMin`!
  have hge2m : 2 * m ≤ Ds.length + Ss.length := by
    by_cases h1 : cMax - cMin < rMax - rMin
    · -- Extreme rows have `2*(m+1)` targets, each line hits at most 1 ⇒ contradiction!
      let T := C.map (fun x => (x, rMin)) ++ C.map (fun x => (x, rMax))
      have hTnd : T.Nodup := hnodup_app _ _
        (hnodup_map_pair C _ hCnd (fun a b h => (Prod.mk.inj h).1))
        (hnodup_map_pair C _ hCnd (fun a b h => (Prod.mk.inj h).1))
        (fun p hp1 hp2 => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
          obtain ⟨_, _, heq⟩ := List.mem_map.mp hp2
          have := (Prod.mk.inj heq).2; omega)
      have hbd := hbound_T T hTnd
        (fun p hp => by
          rcases List.mem_append.mp hp with h | h <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
          · exact ⟨hx, hrMin⟩
          · exact ⟨hx, hrMax⟩)
        (fun p hp q hq hd => by
          rcases List.mem_append.mp hp with hp' | hp' <;> rcases List.mem_append.mp hq with hq' | hq' <;>
          obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hp' <;> obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hq'
          · simp only at hd ⊢; exact Prod.ext (by omega) rfl
          · have := hcB x1 hx1; have := hcB x2 hx2; simp only at hd; omega
          · have := hcB x1 hx1; have := hcB x2 hx2; simp only at hd; omega
          · simp only at hd ⊢; exact Prod.ext (by omega) rfl)
        (fun p hp q hq hs => by
          rcases List.mem_append.mp hp with hp' | hp' <;> rcases List.mem_append.mp hq with hq' | hq' <;>
          obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hp' <;> obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hq'
          · simp only at hs ⊢; exact Prod.ext (by omega) rfl
          · have := hcB x1 hx1; have := hcB x2 hx2; simp only at hs; omega
          · have := hcB x1 hx1; have := hcB x2 hx2; simp only at hs; omega
          · simp only at hs ⊢; exact Prod.ext (by omega) rfl)
      have hTlen : T.length = 2 * (m + 1) := by simp [T, hClen]; omega
      omega
    · by_cases h2 : rMax - rMin < cMax - cMin
      · -- Extreme columns have `2*m` targets, each line hits at most 1!
        let T := R.map (fun y => (cMin, y)) ++ R.map (fun y => (cMax, y))
        have hTnd : T.Nodup := hnodup_app _ _
          (hnodup_map_pair R _ hRnd (fun a b h => (Prod.mk.inj h).2))
          (hnodup_map_pair R _ hRnd (fun a b h => (Prod.mk.inj h).2))
          (fun p hp1 hp2 => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
            obtain ⟨_, _, heq⟩ := List.mem_map.mp hp2
            have := (Prod.mk.inj heq).1; omega)
        have hbd := hbound_T T hTnd
          (fun p hp => by
            rcases List.mem_append.mp hp with h | h <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
            · exact ⟨hcMin, hy⟩
            · exact ⟨hcMax, hy⟩)
          (fun p hp q hq hd => by
            rcases List.mem_append.mp hp with hp' | hp' <;> rcases List.mem_append.mp hq with hq' | hq' <;>
            obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hp' <;> obtain ⟨y2, hy2, rfl⟩ := List.mem_map.mp hq'
            · simp only at hd ⊢; exact Prod.ext rfl (by omega)
            · have := hrB y1 hy1; have := hrB y2 hy2; simp only at hd; omega
            · have := hrB y1 hy1; have := hrB y2 hy2; simp only at hd; omega
            · simp only at hd ⊢; exact Prod.ext rfl (by omega))
          (fun p hp q hq hs => by
            rcases List.mem_append.mp hp with hp' | hp' <;> rcases List.mem_append.mp hq with hq' | hq' <;>
            obtain ⟨y1, hy1, rfl⟩ := List.mem_map.mp hp' <;> obtain ⟨y2, hy2, rfl⟩ := List.mem_map.mp hq'
            · simp only at hs ⊢; exact Prod.ext rfl (by omega)
            · have := hrB y1 hy1; have := hrB y2 hy2; simp only at hs; omega
            · have := hrB y1 hy1; have := hrB y2 hy2; simp only at hs; omega
            · simp only at hs ⊢; exact Prod.ext rfl (by omega))
        have hTlen : T.length = 2 * m := by simp [T, hRlen]; omega
        omega
      · -- Equal spans (`cMax - cMin = rMax - rMin`): remove `(cMin, rMin)` and `(cMax, rMin)` → `2*m` targets!
        have heq_sp : cMax - cMin = rMax - rMin := by omega
        let Cmid := C.filter (fun x => x != cMin && x != cMax)
        have hCmid_len : Cmid.length = m - 1 := by
          have hp1 := List.perm_cons_erase hcMin
          have hcMax1 : cMax ∈ C.erase cMin := (List.mem_cons.mp (hp1.mem_iff.mp hcMax)).resolve_left (by omega)
          have hp2 := hp1.trans (List.Perm.cons cMin (List.perm_cons_erase hcMax1))
          have hnd2 := hp2.nodup_iff.mp hCnd
          rw [List.nodup_cons] at hnd2
          have hnd3 := hnd2.2
          rw [List.nodup_cons] at hnd3
          have hperm_mid : Cmid.Perm ((C.erase cMin).erase cMax) := by
            have hflt := hp2.filter (fun x => x != cMin && x != cMax)
            have h1 : (cMin != cMin && cMin != cMax) = false := by simp
            have h2 : (cMax != cMin && cMax != cMax) = false := by simp
            have hrest : ((C.erase cMin).erase cMax).filter (fun x => x != cMin && x != cMax) =
                (C.erase cMin).erase cMax := by
              rw [List.filter_eq_self]
              intro x hx
              have hne1 : x ≠ cMin := fun h => hnd2.1 (List.mem_cons_of_mem _ (h ▸ hx))
              have hne2 : x ≠ cMax := fun h => hnd3.1 (h ▸ hx)
              simp [hne1, hne2]
            simp only [List.filter_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, hrest] at hflt
            exact hflt
          rw [hperm_mid.length_eq]
          have hlen2 := hp2.length_eq
          simp only [List.length_cons] at hlen2; omega
        let T := Cmid.map (fun x => (x, rMin)) ++ C.map (fun x => (x, rMax))
        have hTnd : T.Nodup := hnodup_app _ _
          (hnodup_map_pair Cmid _ (hCnd.filter _) (fun a b h => (Prod.mk.inj h).1))
          (hnodup_map_pair C _ hCnd (fun a b h => (Prod.mk.inj h).1))
          (fun p hp1 hp2 => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
            obtain ⟨_, _, heq⟩ := List.mem_map.mp hp2
            have := (Prod.mk.inj heq).2; omega)
        have hbd := hbound_T T hTnd
          (fun p hp => by
            rcases List.mem_append.mp hp with h | h <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
            · exact ⟨(List.mem_filter.mp hx).1, hrMin⟩
            · exact ⟨hx, hrMax⟩)
          (fun p hp q hq hd => by
            rcases List.mem_append.mp hp with hp' | hp' <;> rcases List.mem_append.mp hq with hq' | hq' <;>
            obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hp' <;> obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hq'
            · simp only at hd ⊢; exact Prod.ext (by omega) rfl
            · have h1 := List.mem_filter.mp hx1; simp only [Bool.and_eq_true, bne_iff_ne] at h1
              have := hcB x1 h1.1; have := hcB x2 hx2; simp only at hd; omega
            · have h2 := List.mem_filter.mp hx2; simp only [Bool.and_eq_true, bne_iff_ne] at h2
              have := hcB x1 hx1; have := hcB x2 h2.1; simp only at hd; omega
            · simp only at hd ⊢; exact Prod.ext (by omega) rfl)
          (fun p hp q hq hs => by
            rcases List.mem_append.mp hp with hp' | hp' <;> rcases List.mem_append.mp hq with hq' | hq' <;>
            obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hp' <;> obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hq'
            · simp only at hs ⊢; exact Prod.ext (by omega) rfl
            · have h1 := List.mem_filter.mp hx1; simp only [Bool.and_eq_true, bne_iff_ne] at h1
              have := hcB x1 h1.1; have := hcB x2 hx2; simp only at hs; omega
            · have h2 := List.mem_filter.mp hx2; simp only [Bool.and_eq_true, bne_iff_ne] at h2
              have := hcB x1 hx1; have := hcB x2 h2.1; simp only at hs; omega
            · simp only at hs ⊢; exact Prod.ext (by omega) rfl)
        have hTlen : T.length = 2 * m := by simp [T, hCmid_len, hClen]; omega
        omega
  have hDeq : Ds.length = (Q.map (fun q => (q.2 : Int) - (q.1 : Int))).length := by
    rw [List.length_map, hQlen]; omega
  have hSeq : Ss.length = (Q.map (fun q => (q.1 : Int) + (q.2 : Int))).length := by
    rw [List.length_map, hQlen]; omega
  exact ⟨nodup_of_dedup_length hDeq, nodup_of_dedup_length hSeq⟩

/-! ## Step 4: Main Theorem (`Lemma~\ref{lem:quarter-profiles}`) -/

private theorem perm_colQ_split {n k : Nat} (D : DomSet n k) :
    D.queens.Perm (colQ D 0 ++ colQ D 1) := by
  unfold colQ
  have h : ∀ l : List Coord,
      l.Perm (l.filter (fun q => sqColor q == 0) ++ l.filter (fun q => sqColor q == 1)) := by
    intro l; induction l with
    | nil => exact List.Perm.nil
    | cons q qs ih =>
      simp only [List.filter_cons]
      have hsc : sqColor q = 0 ∨ sqColor q = 1 := by unfold sqColor; omega
      rcases hsc with h0 | h1
      · simp only [h0, beq_self_eq_true, ↓reduceIte, show (0 == 1) = false by rfl, Bool.false_eq_true, List.cons_append]
        exact List.Perm.cons q ih
      · simp only [h1, beq_self_eq_true, ↓reduceIte, show (1 == 0) = false by rfl, Bool.false_eq_true]
        exact (List.Perm.cons q ih).trans List.perm_middle.symm
  exact h D.queens

private theorem nodup_append_disj {α : Type} {A B : List α} (hA : A.Nodup) (hB : B.Nodup)
    (hdisj : ∀ x ∈ A, x ∉ B) : (A ++ B).Nodup := by
  induction A with
  | nil => exact hB
  | cons a as ih =>
    rw [List.nodup_cons] at hA; rw [List.cons_append, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hA.2 (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩
    rcases List.mem_append.mp hm with h1 | h2
    · exact hA.1 h1
    · exact hdisj a (List.mem_cons_self ..) h2

private theorem toIntCoords_sumFst (Q : List Coord) :
    sumFst (Q.map (fun q => ((q.1 : Int), (q.2 : Int)))) = sumU Q := by
  unfold sumFst sumU; rw [List.map_map]; rfl

private theorem toIntCoords_sumSnd (Q : List Coord) :
    sumSnd (Q.map (fun q => ((q.1 : Int), (q.2 : Int)))) = sumV Q := by
  unfold sumSnd sumV; rw [List.map_map]; rfl

/-- **Full moment and profile conclusions of `Lemma~\ref{lem:quarter-profiles}`**
for an oriented balanced half-size cover `D : DomSet (4 * m) (2 * m)` (`m ≥ 3` odd). -/
theorem quarter_profiles_oriented {m : Nat} (hm3 : 3 ≤ m) (hm_odd : m % 2 = 1)
    (D : DomSet (4 * m) (2 * m)) (heq : EqualColours D) (hP : HasQuarterProfile D) :
    -- (1) Singly occupied rows & distinct diagonals
    (D.queens.map Prod.snd).Nodup ∧
    (D.queens.map (fun q => (q.2 : Int) - (q.1 : Int))).Nodup ∧
    (D.queens.map (fun q => (q.1 : Int) + (q.2 : Int))).Nodup ∧
    -- (2) Common integer column mean `t` and moment identity `(eq:hb:balanced-colours:1)`
    (∃ t : Int,
      sumInt (intList (emptyColsPar D 0)) = ((m + 1 : Nat) : Int) * t ∧
      sumU (colQ D 0) = (m : Int) * t ∧
      sumU (colQ D 1) = (m : Int) * t ∧
      (∀ j : Nat, j < 2 →
        let Rj := intList (emptyRowsPar D j)
        let Sj := sumInt Rj
        let Vj := sumV (colQ D j)
        ((m + 1 : Nat) : Int) * (Vj - Sj) ^ 2 + (m : Int) * sumSq Rj - Sj ^ 2 =
          (m : Int) * sumSq ((intList (emptyColsPar D 0)).map (fun c => c - t)))) ∧
    -- (3) Row midpoint identity
    2 * sumV D.queens = ((2 * m : Nat) : Int) * ((4 * m - 1 : Nat) : Int) ∧
    -- (4) Reflected odd empty rows match even empty rows in first and second power sums
    (let R0 := intList (emptyRowsPar D 0)
     let R1ref := (intList (emptyRowsPar D 1)).map (fun r => ((4 * m - 1 : Nat) : Int) - r)
     sumInt R1ref = sumInt R0 ∧ sumSq R1ref = sumSq R0) := by
  have hc_tot := colourCount_total D
  have hc0 : colourCount D 0 = m := by unfold EqualColours at heq; omega
  have hc1 : colourCount D 1 = m := by unfold EqualColours at heq; omega
  have hC0len := hP.c0_len
  have hC1lo := hP.c1_lo
  have hC1hi := hP.c1_hi
  have hR0len := hP.r0_len
  have hR1len := hP.r1_len
  have hC0ne : emptyColsPar D 0 ≠ [] := by intro h; rw [h] at hC0len; simp at hC0len
  have hR0ne : emptyRowsPar D 0 ≠ [] := by intro h; rw [h] at hR0len; simp at hR0len; omega
  have hR1ne : emptyRowsPar D 1 ≠ [] := by intro h; rw [h] at hR1len; simp at hR1len; omega
  -- (1a) Singly occupied rows
  have hndRows : (D.queens.map Prod.snd).Nodup :=
    nodup_rows_of_empty_half D (k := 2 * m) (by omega) (by omega)
  -- (1b) Distinct difference and sum diagonals (each colour on `C₀ × R_j`, opposite parities!)
  have hdiag0 := rect_diagonals_nodup (emptyColsPar D 0) (emptyRowsPar D 0) (colQ D 0) m hm3
    (emptyColsPar_nodup D 0) (emptyRowsPar_nodup D 0) hC0len hR0len hc0
    (empty_grid_cover D 0 0 0 rfl)
  have hdiag1 := rect_diagonals_nodup (emptyColsPar D 0) (emptyRowsPar D 1) (colQ D 1) m hm3
    (emptyColsPar_nodup D 0) (emptyRowsPar_nodup D 1) hC0len hR1len hc1
    (empty_grid_cover D 0 1 1 rfl)
  have hpQ := perm_colQ_split D
  have hndDiff : (D.queens.map (fun q => (q.2 : Int) - (q.1 : Int))).Nodup := by
    rw [(hpQ.map (fun q => (q.2 : Int) - (q.1 : Int))).nodup_iff, List.map_append]
    apply nodup_append_disj hdiag0.1 hdiag1.1
    intro d hd0 hd1
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hd0
    obtain ⟨q1, hq1, hqeq⟩ := List.mem_map.mp hd1
    have h0 := of_decide_eq_true (List.mem_filter.mp hq0).2
    have h1 := of_decide_eq_true (List.mem_filter.mp hq1).2
    unfold sqColor at h0 h1; omega
  have hndSum : (D.queens.map (fun q => (q.1 : Int) + (q.2 : Int))).Nodup := by
    rw [(hpQ.map (fun q => (q.1 : Int) + (q.2 : Int))).nodup_iff, List.map_append]
    apply nodup_append_disj hdiag0.2 hdiag1.2
    intro s hs0 hs1
    obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hs0
    obtain ⟨q1, hq1, hqeq⟩ := List.mem_map.mp hs1
    have h0 := of_decide_eq_true (List.mem_filter.mp hq0).2
    have h1 := of_decide_eq_true (List.mem_filter.mp hq1).2
    unfold sqColor at h0 h1; omega
  -- (2a) Common integer column mean `t`
  have hgm0 := grid_mean_colour D 0 0 0 ((m + 1) / 2) ((m + 1) / 2) rfl
    (by omega) (by omega) (by omega) (by omega) (by rw [hc0]; omega)
  have hgm1 := grid_mean_colour D 0 1 1 ((m + 1) / 2) ((m + 1) / 2) rfl
    (by omega) (by omega) (by omega) (by omega) (by rw [hc1]; omega)
  have h2a_q : (2 : Int) * (((m + 1) / 2 : Nat) : Int) = ((m + 1 : Nat) : Int) := by omega
  rw [hc0, h2a_q] at hgm0
  rw [hc1, h2a_q] at hgm1
  let t : Int := sumInt (intList (emptyColsPar D 0)) - sumU (colQ D 0)
  have htU0 : sumU (colQ D 0) = (m : Int) * t := by
    have h0 : ((m : Int) + 1) * sumU (colQ D 0) = (m : Int) * sumInt (intList (emptyColsPar D 0)) := by
      have h' := hgm0.symm; push_cast at h'; exact h'
    exact (alg_coprime_mean (m : Int) _ _ h0).1
  have htC0 : sumInt (intList (emptyColsPar D 0)) = ((m + 1 : Nat) : Int) * t := by
    have h0 : ((m : Int) + 1) * sumU (colQ D 0) = (m : Int) * sumInt (intList (emptyColsPar D 0)) := by
      have h' := hgm0.symm; push_cast at h'; exact h'
    push_cast; exact (alg_coprime_mean (m : Int) _ _ h0).2
  have htU1 : sumU (colQ D 1) = (m : Int) * t := by
    have hdiff : ((m + 1 : Nat) : Int) * (sumU (colQ D 1) - sumU (colQ D 0)) = 0 := by rw [Int.mul_sub]; omega
    rcases Int.mul_eq_zero.mp hdiff with h0 | h1
    · omega
    · omega
  -- (2b) Zero covariance per colour via `rect_zero_cov`, hence zero covariance on the full placement!
  have hcov_zero : ∀ j < 2,
      sumProd ((colQ D j).map (fun q => ((q.1 : Int), (q.2 : Int)))) = t * sumV (colQ D j) := by
    intro j hj
    let Rj := emptyRowsPar D j
    have hj01 : j = 0 ∨ j = 1 := by omega
    have hRjlen : Rj.length = m := by rcases hj01 with rfl | rfl <;> assumption
    have hRjne : Rj ≠ [] := by intro h; rw [h] at hRjlen; simp at hRjlen; omega
    let Rtail := Rj.tail
    have hRtail_len : Rtail.length = m - 1 := by cases h : Rj with | nil => exact absurd h hRjne | cons _ _ => simp [Rtail, h] at hRjlen ⊢; omega
    have hRtail_nd : Rtail.Nodup := by
      have hnd := emptyRowsPar_nodup D j
      cases h : Rj with
      | nil => exact absurd h hRjne
      | cons _ _ =>
        dsimp only [Rj] at h; rw [h, List.nodup_cons] at hnd
        dsimp only [Rtail, Rj]; rw [h]; exact hnd.2
    have hRtail_sub : ∀ y ∈ Rtail, y ∈ Rj := by
      intro y hy; cases h : Rj with | nil => exact absurd h hRjne | cons _ _ => simp [Rtail, h] at hy; exact h ▸ List.mem_cons_of_mem _ hy
    let QI := (colQ D j).map (fun q => ((q.1 : Int), (q.2 : Int)))
    have hQI_len : QI.length = m := by
      rw [List.length_map]; change colourCount D j = m
      rcases hj01 with rfl | rfl <;> assumption
    have hUj : sumU (colQ D j) = (m : Int) * t := by
      rcases hj01 with rfl | rfl <;> assumption
    have hmean_j : (m : Int) * sumInt (intList (emptyColsPar D 0)) = ((m + 1 : Nat) : Int) * sumFst QI := by
      rw [toIntCoords_sumFst, htC0, hUj, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (m : Int) ((m + 1 : Nat) : Int)]
    have hrz := rect_zero_cov (intList (emptyColsPar D 0)) (intList Rtail) QI m hm_odd hm3
      (nodup_intList (emptyColsPar_nodup D 0)) (nodup_intList hRtail_nd)
      (by simp [intList, hC0len]) (by simp [intList, hRtail_len]) hQI_len hmean_j
      (by intro x hx y hy
          obtain ⟨xn, hxn, rfl⟩ := List.mem_map.mp hx
          obtain ⟨yn, hyn, rfl⟩ := List.mem_map.mp hy
          obtain ⟨q, hq, hcovq⟩ := empty_grid_cover D 0 j j (by omega) xn hxn yn (hRtail_sub yn hyn)
          exact ⟨((q.1 : Int), (q.2 : Int)), List.mem_map.mpr ⟨q, hq, rfl⟩, hcovq⟩)
    rw [toIntCoords_sumFst, toIntCoords_sumSnd, hUj, Int.mul_assoc] at hrz
    have hfac : (m : Int) * (sumProd QI - t * sumV (colQ D j)) = 0 := by rw [Int.mul_sub]; omega
    rcases Int.mul_eq_zero.mp hfac with hm0 | hdiff
    · omega
    · dsimp only [QI] at hdiff; omega
  -- (3) Row midpoint identity `2 * sumV D.queens = (2 * m) * (4 * m - 1)`!
  have hsumR_all := range_sum_rows D hndRows
  have hrg := sumInt_range (4 * m)
  have hRall_len : (emptyRowsAll D).length = 2 * m := by rw [emptyRowsAll_length_eq]; omega
  have hCall_len : (emptyColsAll D).length = (emptyColsPar D 0).length + (emptyColsPar D 1).length :=
    emptyColsAll_length_eq D
  have hV_mid : 2 * sumV D.queens = ((2 * m : Nat) : Int) * ((4 * m - 1 : Nat) : Int) := by
    by_cases he0 : (emptyColsAll D).length = 2 * m
    · -- `e = 0`: apply `square_moments_even` to `emptyColsAll D × emptyRowsAll D`!
      have hndCols : (D.queens.map Prod.fst).Nodup :=
        nodup_cols_of_empty_half D (k := 2 * m) (by omega) (by rw [← hCall_len]; exact he0)
      have hsumC_all := range_sum_cols D hndCols
      let QallI := D.queens.map (fun q => ((q.1 : Int), (q.2 : Int)))
      have hsme := square_moments_even (intList (emptyColsAll D)) (intList (emptyRowsAll D)) QallI
        (nodup_intList (emptyColsAll_nodup D)) (nodup_intList (emptyRowsAll_nodup D))
        (by simp [intList, he0, hRall_len]) (by simp [intList, he0, QallI, D.card])
        (by simp [intList, he0]) (by simp [intList, he0]; omega)
        (by intro x hx y hy
            obtain ⟨xn, hxn, rfl⟩ := List.mem_map.mp hx
            obtain ⟨yn, hyn, rfl⟩ := List.mem_map.mp hy
            obtain ⟨q, hq, hcovq⟩ := emptyColsAll_cover D xn hxn yn hyn
            exact ⟨((q.1 : Int), (q.2 : Int)), List.mem_map.mpr ⟨q, hq, rfl⟩, hcovq⟩)
      dsimp only at hsme
      rw [toIntCoords_sumFst, toIntCoords_sumSnd, show (intList (emptyColsAll D)).length = 2 * m by simp [intList, he0]] at hsme
      -- Full zero covariance: `sumProd QallI = t * sumV D.queens` and `sumU D.queens = 2 * m * t`!
      have hU_all : sumU D.queens = ((2 * m : Nat) : Int) * t := by
        have hsp := sumU_colour_split D.queens
        change sumU D.queens = sumU (colQ D 0) + sumU (colQ D 1) at hsp
        rw [htU0, htU1] at hsp
        have e : ((2 * m : Nat) : Int) * t = (m : Int) * t + (m : Int) * t := by push_cast; rw [Int.mul_assoc]; omega
        omega
      have hV_all : sumV (colQ D 0) + sumV (colQ D 1) = sumV D.queens := by
        have h := sumInt_perm_qp (hpQ.map (fun q => (q.2 : Int)))
        rw [List.map_append, sumInt_append] at h
        exact h.symm
      have hJ_all : sumProd QallI = t * sumV D.queens := by
        have h := sumInt_perm_qp (hpQ.map (fun q => (q.1 : Int) * (q.2 : Int)))
        rw [List.map_append, sumInt_append] at h
        have hJ0 := hcov_zero 0 (by omega)
        have hJ1 := hcov_zero 1 (by omega)
        unfold sumProd at hJ0 hJ1 ⊢
        simp only [QallI, List.map_map, Function.comp_def] at hJ0 hJ1 ⊢
        rw [h, hJ0, hJ1, ← Int.mul_add, hV_all]
      rw [hJ_all, hU_all] at hsme
      have hlhs0 : ((2 * m : Nat) : Int) * (t * sumV D.queens) - ((2 * m : Nat) : Int) * t * sumV D.queens = 0 := by
        rw [Int.mul_assoc]; omega
      rw [hlhs0] at hsme
      have hmul0 : (((2 * m : Nat) : Int) - 1) *
          ((sumInt (intList (emptyColsAll D)) - ((2 * m : Nat) : Int) * t) *
           (sumInt (intList (emptyRowsAll D)) - sumV D.queens)) = 0 := by
        rw [← Int.mul_assoc]; exact hsme.symm
      rcases Int.mul_eq_zero.mp hmul0 with h2m1 | hprod
      · omega
      · rcases Int.mul_eq_zero.mp hprod with hC_eq | hR_eq
        · -- Impossible: `sumInt emptyColsAll = 2*m*t = sumU` implies `2*(2*m*t) = 2*m*(4*m-1)`!
          have h1 : 2 * (sumInt (intList (emptyColsAll D)) + sumU D.queens) = ((4 * m : Nat) : Int) * (((4 * m : Nat) : Int) - 1) := by
            rw [hsumC_all]; exact hrg
          have h2 : ((4 * m : Nat) : Int) * (((4 * m : Nat) : Int) - 1) =
              2 * (((2 * m : Nat) : Int) * ((4 * m - 1 : Nat) : Int)) := by
            have e1 : ((4 * m : Nat) : Int) = 2 * ((2 * m : Nat) : Int) := by push_cast; omega
            have e2 : ((4 * m : Nat) : Int) - 1 = ((4 * m - 1 : Nat) : Int) := by omega
            rw [e2, e1, Int.mul_assoc]
          have h3 : 2 * (((2 * m : Nat) : Int) * t) = ((2 * m : Nat) : Int) * ((4 * m - 1 : Nat) : Int) := by
            rw [h2, hU_all] at h1; omega
          have hcon : ((2 * m : Nat) : Int) * (2 * t - ((4 * m - 1 : Nat) : Int)) = 0 := by
            rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm ((2 * m : Nat) : Int) 2, Int.mul_assoc]; omega
          rcases Int.mul_eq_zero.mp hcon with hm0 | hpar
          · omega
          · omega
        · have h1 : 2 * (sumInt (intList (emptyRowsAll D)) + sumV D.queens) = ((4 * m : Nat) : Int) * (((4 * m : Nat) : Int) - 1) := by
            rw [hsumR_all]; exact hrg
          have h2 : ((4 * m : Nat) : Int) * (((4 * m : Nat) : Int) - 1) =
              2 * (((2 * m : Nat) : Int) * ((4 * m - 1 : Nat) : Int)) := by
            have e1 : ((4 * m : Nat) : Int) = 2 * ((2 * m : Nat) : Int) := by push_cast; omega
            have e2 : ((4 * m : Nat) : Int) - 1 = ((4 * m - 1 : Nat) : Int) := by omega
            rw [e2, e1, Int.mul_assoc]
          rw [h2] at h1; omega
    · -- `e ∈ {1, 2}`: `grid_mean` on `emptyRowsAll D × emptyColsAll D`!
      have hCall_ne : emptyColsAll D ≠ [] := by intro h; rw [h] at hCall_len; simp at hCall_len; omega
      have hRall_ne : emptyRowsAll D ≠ [] := by intro h; rw [h] at hRall_len; simp at hRall_len; omega
      have hfull_m := grid_mean (emptyRowsAll D) (emptyColsAll D) (transpose D).queens m (m + 1)
        (emptyRowsAll_nodup D) (emptyColsAll_nodup D)
        (by omega) (by omega) (by omega) (by omega) (by unfold transpose; rw [List.length_map, D.card]; omega)
        (by intro a ha b hb
            obtain ⟨q, hq, hcov⟩ := emptyColsAll_cover D b hb a ha
            refine ⟨q.swap, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
            simp only [Prod.swap, diagT, diagS]
            rcases hcov with h | h
            · left; omega
            · right; omega)
      have hUT : sumU (transpose D).queens = sumV D.queens := by
        unfold sumU sumV transpose; rw [List.map_map]; rfl
      have h2m_cast : (2 : Int) * (m : Int) = ((2 * m : Nat) : Int) := by push_cast; omega
      have hTlen : (transpose D).queens.length = 2 * m := by unfold transpose; rw [List.length_map, D.card]
      rw [hUT, hTlen, h2m_cast] at hfull_m
      change ((2 * m : Nat) : Int) * sumInt (intList (emptyRowsAll D)) =
        ((2 * m : Nat) : Int) * sumV D.queens at hfull_m
      have hV_eq_R : sumV D.queens = sumInt (intList (emptyRowsAll D)) := by
        have h0 : ((2 * m : Nat) : Int) * (sumV D.queens - sumInt (intList (emptyRowsAll D))) = 0 := by
          rw [Int.mul_sub]; omega
        rcases Int.mul_eq_zero.mp h0 with hm0 | hd
        · omega
        · omega
      have h1 : 2 * (sumInt (intList (emptyRowsAll D)) + sumV D.queens) = ((4 * m : Nat) : Int) * (((4 * m : Nat) : Int) - 1) := by
        rw [hsumR_all]; exact hrg
      have h2 : ((4 * m : Nat) : Int) * (((4 * m : Nat) : Int) - 1) =
          2 * (((2 * m : Nat) : Int) * ((4 * m - 1 : Nat) : Int)) := by
        have e1 : ((4 * m : Nat) : Int) = 2 * ((2 * m : Nat) : Int) := by push_cast; omega
        have e2 : ((4 * m : Nat) : Int) - 1 = ((4 * m - 1 : Nat) : Int) := by omega
        rw [e2, e1, Int.mul_assoc]
      rw [h2, ← hV_eq_R] at h1; omega
  -- (2c) Equation `(eq:hb:balanced-colours:1)` for both colours `j = 0, 1` via `square_moments_odd`!
  have hmom_j : ∀ j : Nat, j < 2 →
      let Rj := intList (emptyRowsPar D j)
      let Sj := sumInt Rj
      let Vj := sumV (colQ D j)
      ((m + 1 : Nat) : Int) * (Vj - Sj) ^ 2 + (m : Int) * sumSq Rj - Sj ^ 2 =
        (m : Int) * sumSq ((intList (emptyColsPar D 0)).map (fun c => c - t)) := by
    intro j hj
    dsimp only
    cases hC0eq : emptyColsPar D 0 with
    | nil => exact absurd hC0eq hC0ne
    | cons w C0tail =>
      have hC0nd := emptyColsPar_nodup D 0
      rw [hC0eq, List.nodup_cons] at hC0nd
      have hC0t_len : C0tail.length = m := by rw [hC0eq] at hC0len; simp at hC0len; exact hC0len
      have hj01 : j = 0 ∨ j = 1 := by omega
      have hRj_len : (emptyRowsPar D j).length = m := by rcases hj01 with rfl | rfl <;> assumption
      let QI := (colQ D j).map (fun q => ((q.1 : Int), (q.2 : Int)))
      have hQI_len : QI.length = m := by
        rw [List.length_map]; change colourCount D j = m
        rcases hj01 with rfl | rfl <;> assumption
      have hsmo := square_moments_odd (intList C0tail) (intList (emptyRowsPar D j)) QI
        (nodup_intList hC0nd.2) (nodup_intList (emptyRowsPar_nodup D j))
        (by simp [intList, hC0t_len, hRj_len]) (by simp [intList, hC0t_len, hQI_len])
        (by simp [intList, hC0t_len, hm_odd])
        (by intro x hx y hy
            obtain ⟨xn, hxn, rfl⟩ := List.mem_map.mp hx
            obtain ⟨yn, hyn, rfl⟩ := List.mem_map.mp hy
            have hxn0 : xn ∈ emptyColsPar D 0 := hC0eq ▸ List.mem_cons_of_mem _ hxn
            obtain ⟨q, hq, hcovq⟩ := empty_grid_cover D 0 j j (by omega) xn hxn0 yn hyn
            exact ⟨((q.1 : Int), (q.2 : Int)), List.mem_map.mpr ⟨q, hq, rfl⟩, hcovq⟩)
      dsimp only at hsmo
      rw [toIntCoords_sumFst, toIntCoords_sumSnd, show (intList C0tail).length = m by simp [intList, hC0t_len]] at hsmo
      have hUj : sumU (colQ D j) = (m : Int) * t := by rcases hj01 with rfl | rfl <;> assumption
      rw [hUj] at hsmo
      have hsum_t : sumInt (intList C0tail) = ((m + 1 : Nat) : Int) * t - (w : Int) := by
        rw [hC0eq] at htC0; simp only [intList, List.map_cons, sumInt] at htC0 ⊢; omega
      have hsq_C0 : sumSq ((intList (w :: C0tail)).map (fun c => c - t)) =
          sumSq (intList C0tail) + (w : Int) * (w : Int) - ((m + 1 : Nat) : Int) * t * t := by
        rw [alg_sumSq_shift]
        have hlen' : (intList (w :: C0tail)).length = m + 1 := by simp [intList, hC0t_len]
        have hsum' : sumInt (intList (w :: C0tail)) = ((m + 1 : Nat) : Int) * t := by rw [← hC0eq]; exact htC0
        have hsq' : sumSq (intList (w :: C0tail)) = (w : Int) * (w : Int) + sumSq (intList C0tail) := by
          simp [intList, sumSq, sumInt]
        rw [hlen', hsum', hsq']
        have e1 : 2 * t * (((m + 1 : Nat) : Int) * t) = 2 * (((m + 1 : Nat) : Int) * t * t) := by
          push_cast; exact alg_two_t_mul (m : Int) t
        omega
      rw [hsq_C0]
      push_cast
      rw [← hsmo, hsum_t]
      push_cast
      exact alg_sq_shift_id (m : Int) (w : Int) t (sumSq (intList C0tail))
  -- (4) Reflected odd empty rows match even empty rows in first and second power sums!
  have href :
      let R0 := intList (emptyRowsPar D 0)
      let R1ref := (intList (emptyRowsPar D 1)).map (fun r => ((4 * m - 1 : Nat) : Int) - r)
      sumInt R1ref = sumInt R0 ∧ sumSq R1ref = sumSq R0 := by
    dsimp only
    let R0 := intList (emptyRowsPar D 0)
    let R1 := intList (emptyRowsPar D 1)
    let B : Int := ((4 * m - 1 : Nat) : Int)
    have hS01 : sumInt R0 + sumInt R1 = (m : Int) * B := by
      have hp := emptyRowsAll_perm_par D
      have hsum_eq := sumInt_perm_qp (hp.map (fun y : Nat => (y : Int)))
      rw [List.map_append, sumInt_append] at hsum_eq
      have h1 : 2 * (sumInt (intList (emptyRowsAll D)) + sumV D.queens) = ((4 * m : Nat) : Int) * (((4 * m : Nat) : Int) - 1) := by
        rw [hsumR_all]; exact hrg
      have h2 : ((4 * m : Nat) : Int) * (((4 * m : Nat) : Int) - 1) =
          4 * ((m : Int) * B) := by
        have e1 : ((4 * m : Nat) : Int) = 4 * (m : Int) := by push_cast; omega
        have e2 : ((4 * m : Nat) : Int) - 1 = B := by simp only [B]; omega
        rw [e2, e1, Int.mul_assoc]
      have h3 : ((2 * m : Nat) : Int) * ((4 * m - 1 : Nat) : Int) = 2 * ((m : Int) * B) := by
        have e1 : ((2 * m : Nat) : Int) = 2 * (m : Int) := by push_cast; omega
        rw [e1, Int.mul_assoc]
      rw [h2] at h1; rw [h3] at hV_mid
      have h4 : sumInt (intList (emptyRowsAll D)) = (m : Int) * B := by omega
      change sumInt (intList (emptyRowsAll D)) = sumInt R0 + sumInt R1 at hsum_eq
      rw [← h4]; exact hsum_eq.symm
    have hV01 : sumV (colQ D 0) + sumV (colQ D 1) = (m : Int) * B := by
      have h := sumInt_perm_qp (hpQ.map (fun q => (q.2 : Int)))
      rw [List.map_append, sumInt_append] at h
      have hV_eq : sumV (colQ D 0) + sumV (colQ D 1) = sumV D.queens := h.symm
      have h3 : ((2 * m : Nat) : Int) * ((4 * m - 1 : Nat) : Int) = 2 * ((m : Int) * B) := by
        have e1 : ((2 * m : Nat) : Int) = 2 * (m : Int) := by push_cast; omega
        rw [e1, Int.mul_assoc]
      rw [h3] at hV_mid; omega
    have hR1_len : R1.length = m := by simp [R1, intList, hR1len]
    have hsum_eq : sumInt (R1.map (fun r => B - r)) = sumInt R0 := by
      rw [alg_sumInt_ref, hR1_len]; omega
    have hm0 := hmom_j 0 (by omega)
    have hm1 := hmom_j 1 (by omega)
    dsimp only at hm0 hm1
    have hvar_eq : (m : Int) * sumSq R0 - (sumInt R0) ^ 2 = (m : Int) * sumSq R1 - (sumInt R1) ^ 2 := by
      have hsq_diff : (sumV (colQ D 0) - sumInt R0) ^ 2 = (sumV (colQ D 1) - sumInt R1) ^ 2 := by
        have hneg : sumV (colQ D 0) - sumInt R0 = -(sumV (colQ D 1) - sumInt R1) := by omega
        rw [hneg]; exact alg_neg_sq _
      change ((m + 1 : Nat) : Int) * (sumV (colQ D 0) - sumInt R0) ^ 2 + (m : Int) * sumSq R0 - (sumInt R0) ^ 2 = _ at hm0
      change ((m + 1 : Nat) : Int) * (sumV (colQ D 1) - sumInt R1) ^ 2 + (m : Int) * sumSq R1 - (sumInt R1) ^ 2 = _ at hm1
      rw [hsq_diff] at hm0; omega
    have hsq_eq : sumSq (R1.map (fun r => B - r)) = sumSq R0 := by
      rw [alg_sumSq_ref, hR1_len]
      have hvar_ref : (m : Int) * ((m : Int) * B * B - 2 * B * sumInt R1 + sumSq R1) - (sumInt R0) ^ 2 =
          (m : Int) * sumSq R1 - (sumInt R1) ^ 2 := by
        have h0 : sumInt R0 = (m : Int) * B - sumInt R1 := by omega
        rw [h0]; exact alg_sq_ref_var (m : Int) B (sumInt R1) (sumSq R1)
      have hmul : (m : Int) * (((m : Int) * B * B - 2 * B * sumInt R1 + sumSq R1) - sumSq R0) = 0 := by
        rw [Int.mul_sub]; omega
      rcases Int.mul_eq_zero.mp hmul with hm0' | hdiff
      · omega
      · omega
    exact ⟨hsum_eq, hsq_eq⟩
  exact ⟨hndRows, hndDiff, hndSum, ⟨t, htC0, htU0, htU1, hmom_j⟩, hV_mid, href⟩

/-- **Combined `Lemma~\ref{lem:quarter-profiles}`**:
for `n = 4m` (`m ≥ 3` odd) and any balanced half-size cover `D : DomSet (4 * m) (2 * m)`,
there is an orientation `D'` (among `D`, `reflectX D`, `transpose D`, `reflectX (transpose D)`)
satisfying `HasQuarterProfile D'` and all conclusions of `quarter_profiles_oriented`. -/
theorem quarter_profiles {m : Nat} (hm3 : 3 ≤ m) (hm_odd : m % 2 = 1)
    (D : DomSet (4 * m) (2 * m)) (heq : EqualColours D) :
    ∃ D' : DomSet (4 * m) (2 * m),
      EqualColours D' ∧
      HasQuarterProfile D' ∧
      (D'.queens.map Prod.snd).Nodup ∧
      (D'.queens.map (fun q => (q.2 : Int) - (q.1 : Int))).Nodup ∧
      (D'.queens.map (fun q => (q.1 : Int) + (q.2 : Int))).Nodup ∧
      (∃ t : Int,
        sumInt (intList (emptyColsPar D' 0)) = ((m + 1 : Nat) : Int) * t ∧
        sumU (colQ D' 0) = (m : Int) * t ∧
        sumU (colQ D' 1) = (m : Int) * t) ∧
      2 * sumV D'.queens = ((2 * m : Nat) : Int) * ((4 * m - 1 : Nat) : Int) ∧
      (let R0 := intList (emptyRowsPar D' 0)
       let R1ref := (intList (emptyRowsPar D' 1)).map (fun r => ((4 * m - 1 : Nat) : Int) - r)
       sumInt R1ref = sumInt R0 ∧ sumSq R1ref = sumSq R0) := by
  have hpack : ∀ (E : DomSet (4 * m) (2 * m)), EqualColours E → HasQuarterProfile E →
      ∃ D' : DomSet (4 * m) (2 * m),
        EqualColours D' ∧ HasQuarterProfile D' ∧
        (D'.queens.map Prod.snd).Nodup ∧
        (D'.queens.map (fun q => (q.2 : Int) - (q.1 : Int))).Nodup ∧
        (D'.queens.map (fun q => (q.1 : Int) + (q.2 : Int))).Nodup ∧
        (∃ t : Int,
          sumInt (intList (emptyColsPar D' 0)) = ((m + 1 : Nat) : Int) * t ∧
          sumU (colQ D' 0) = (m : Int) * t ∧
          sumU (colQ D' 1) = (m : Int) * t) ∧
        2 * sumV D'.queens = ((2 * m : Nat) : Int) * ((4 * m - 1 : Nat) : Int) ∧
        (let R0 := intList (emptyRowsPar D' 0)
         let R1ref := (intList (emptyRowsPar D' 1)).map (fun r => ((4 * m - 1 : Nat) : Int) - r)
         sumInt R1ref = sumInt R0 ∧ sumSq R1ref = sumSq R0) := by
    intro E hE hP
    obtain ⟨h1, h2, h3, ⟨t, ht1, ht2, ht3, _⟩, h5, h6⟩ := quarter_profiles_oriented hm3 hm_odd E hE hP
    exact ⟨E, hE, hP, h1, h2, h3, ⟨t, ht1, ht2, ht3⟩, h5, h6⟩
  rcases orient_quarter hm3 hm_odd D heq with h | h | h | h
  · exact hpack D heq h
  · exact hpack (reflectX D) (reflectX_equalColours (by omega) D heq) h
  · exact hpack (transpose D) (transpose_equalColours D heq) h
  · exact hpack (reflectX (transpose D)) (reflectX_equalColours (by omega) _ (transpose_equalColours D heq)) h

end HalfBound.QuarterProfiles
