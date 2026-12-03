/-
  Case skeleton for "Dominating n × n chessboards with n/2 queens"
  (paper/queen-domination-half-bound.tex).

  Pure Lean 4 core: no Mathlib, no `sorry`, no `native_decide`, no new axioms.

  What this file checks
  ---------------------
  The paper's three main theorems (`thm:mono`, `thm:weakley`, `thm:classification`)
  are assembled from
    * the results of the individual sections (structure `Internal`),
    * results quoted from the literature (structure `External`), and
    * section results already proved in Lean:
        - `HalfBound.cover{6,10,12,18,30,130}` (SmallCovers.lean)
        - `HalfBound.cover238`          (Section `sec:construction`, Cover238.lean)
        - `HalfBound.SequenceWitnesses.indep_covers_50` & `cover{201,225,229,233}_odd`
                                        (Section `sec:sequence`, SequenceWitnesses.lean)
        - `HalfBound.MonoFinite.mono_finite_elim`
                                        (Section `sec:weights`, MonoWeight.lean,
                                         Q870Dual.lean, MonoFinite.lean)
        - `HalfBound.Binomial.*`, `HalfBound.Moments.*`, `HalfBound.Boundary.*`
                                        (Section 4 toolbox)
        - `HalfBound.Q30Deficit.*`      (Section `sec:thirty` deficits & span)
        - `HalfBound.unequal_split`     (Lemma `hb:unequal-split`,   UnequalSplit.lean)
        - `HalfBound.odd_10_mod_16`     (Section `odd:profiles`,     OddTen.lean)
        - `HalfBound.QuarterProfiles.quarter_profiles`
                                        (Lemma `lem:quarter-profiles`, QuarterProfiles.lean)
        - `HalfBound.EvenSquareVariance.even_square_variance`
                                        (Lemma `lem:even-square-variance`, EvenSquareVariance.lean)
        - `HalfBound.orthodox_half_mono` (Section `sec:weights`,     below)
      resting on `HalfBound.GridMean.grid_mean` (Lemma `hb:grid-bound`) and
      `HalfBound.single_repeat_congruence` (Lemma `hb:single-repeat-congruence`).
  The fields of `Internal` and `External` are not proved here: each is the
  precise statement that the corresponding part of the paper (or the cited
  source) is relied on to supply.  In particular, `mono_classification`
  (Theorem `thm:mono`) requires no `Internal` fields at all; `weakley_conjecture_4`
  and `classification` are assembled from `External` and `Internal` by Lean.

  So Lean verifies that the case split is exhaustive: every even order and
  every bichromatic half-size cover falls into a case that some field or
  proved theorem handles, with matching hypotheses (congruence class,
  threshold, colour counts, axis profile, ...).  `#print axioms` at the end
  shows the only axioms used are Lean's standard ones; every remaining
  mathematical assumption is an explicit field.

  Conventions follow `QueenDom/BoardCore.lean`: squares are (column,row)
  pairs of naturals, labels `y - x` and `x + y`, colour `(x + y) % 2`.
-/
import HalfBound.UnequalSplit
import HalfBound.OddTen
import HalfBound.Cover238
import HalfBound.SmallCovers
import HalfBound.Binomial
import HalfBound.Moments
import HalfBound.Boundary
import HalfBound.Q30Deficit
import HalfBound.MonoFinite
import HalfBound.EvenSquareVariance
import HalfBound.QuarterProfiles
import HalfBound.SequenceWitnesses

namespace HalfBound

open QueenDom.BoardCore HalfBound.GridMean

/-! ## Further definitions (shared ones are in `Board.lean`) -/

/-- Orthodox: every row of some parity and every column of some parity
is occupied. -/
def Orthodox {n k : Nat} (D : DomSet n k) : Prop :=
  ∃ pr pc : Nat, pr < 2 ∧ pc < 2 ∧
    (∀ y < n, y % 2 = pr → ∃ q ∈ D.queens, q.2 = y) ∧
    (∀ x < n, x % 2 = pc → ∃ q ∈ D.queens, q.1 = x)

/-- Profile of Lemma `lem:even-quarter-profile` (`n = 4m`, `m` even): each parity
has `m` empty columns and `m` empty rows, and occupied lines are distinct. -/
def EvenQuarterProfile {n k : Nat} (D : DomSet n k) (m : Nat) : Prop :=
  (∀ p < 2, (emptyColsPar D p).length = m ∧ (emptyRowsPar D p).length = m) ∧
  (D.queens.map Prod.fst).Nodup ∧ (D.queens.map Prod.snd).Nodup

/-- `a` and `b` of Section `sec:all-eight`: sum of empty even lines minus sum
of empty odd lines, on the column and row axis respectively. -/
def axisA {n k : Nat} (D : DomSet n k) : Int :=
  sumInt (intList (emptyColsPar D 0)) - sumInt (intList (emptyColsPar D 1))
def axisB {n k : Nat} (D : DomSet n k) : Int :=
  sumInt (intList (emptyRowsPar D 0)) - sumInt (intList (emptyRowsPar D 1))

/-- Colour `c` is *matched* (Section `sec:all-eight`): the sum of its queens'
columns equals the sum of one empty column parity class.  Both have `m`
elements there, so this says the means agree, i.e. its parameter is `±1`. -/
def Matched {n k : Nat} (D : DomSet n k) (c : Nat) : Prop :=
  ∃ p < 2, sumU (colQ D c) = sumInt (intList (emptyColsPar D p))

/-- The equality orders of Theorem `thm:classification`. -/
def eqOrders : List Nat := [2, 4, 6, 10, 12, 18, 30, 130, 238]

/-! ## Results quoted from the literature -/

structure External : Prop where
  /-- Weakley 2022, discussion before Conjecture 4: computer search shows every
  half-size cover is monochromatic for `4 < n ≤ 24`.  Used at 6, 12, 18. -/
  weakley_search : ∀ n, n % 2 = 0 → 4 < n → n ≤ 24 → AllHalfCoversMono n
  /-- Weakley 2022, Proposition 21: `γ(Q_8) = 5`, `γ(Q_16) = 9`
  (Theorem `thm:all-eight`). -/
  weakley_p21_8_16 : NoHalfCover 8 ∧ NoHalfCover 16
  /-- Weakley 2022, Proposition 13: a monochromatic half-size cover on an even
  board is orthodox (Section `sec:weights`). -/
  weakley_p13 : ∀ n, n % 2 = 0 → ∀ D : HalfCover n, Monochromatic D → Orthodox D
  /-- Weakley 2022, Theorem 17: for positive `n` with `4 ∣ n` an orthodox half-size cover
  occurs only at `n = 4, 12` (Section `sec:weights`). -/
  weakley_t17 : ∀ n, 0 < n → n % 4 = 0 → ∀ D : HalfCover n, Orthodox D → n = 4 ∨ n = 12
  /-- Weakley 2022, Theorem 18: for `n ≡ 2 (mod 4)`, `n ≥ 6`, an orthodox
  half-size cover yields shifted coordinates `Q` realizing Weakley's profile
  `WeakleyProfile (n / 2) e d Q`, with `IndependentI Q → Independent D`
  (Section `sec:weights`). -/
  weakley_t18 : ∀ n, n % 4 = 2 → 6 ≤ n → ∀ D : HalfCover n, Orthodox D →
    ∃ e d Q, MonoWeight.WeakleyProfile (n / 2) e d Q ∧
      (MonoFinite.IndependentI Q → Independent D)
  /-- Weakley 2022, Proposition 19: `Q_38` has no independent monochromatic half-size cover
  (Section `sec:weights`). -/
  weakley_p19 : ∀ D : HalfCover 38, Monochromatic D → ¬ Independent D
  /-- Kong, arXiv:2609.01513v2, Theorem 2.3: for `n ≥ 400001` an orthodox
  cover has more than `n/2` queens (Section `sec:weights`).  Needed only for
  `n ≡ 2 (mod 4)`. -/
  kong_thm_2_3 : ∀ n, n % 4 = 2 → 400001 ≤ n → ∀ D : HalfCover n, Orthodox D → False
  /-- Neuhaus 2009, Satz 4.25: for `n ≡ 6 (mod 8)`, `n ≥ 96`, a half-size
  cover is orthodox (Sections `sec:six`, `sec:completion`). -/
  neuhaus_satz_4_25 : ∀ n, n % 8 = 6 → 96 ≤ n → ∀ D : HalfCover n, Orthodox D
  /-- Known domination numbers exceeding `n/2` at orders `≡ 6 (mod 8)` below
  78 (Section `sec:completion`): 14, 22 [Weakley P21]; 38 [Neuhaus, Hint];
  46 [Davies46]; 54, 62 [Chan]; 70 [Dubiel, Davies74]. -/
  gamma_six_small : ∀ n ∈ [14, 22, 38, 46, 54, 62, 70], NoHalfCover n
  /-- Known domination numbers at orders `≡ 4 (mod 8)` used in Section
  `sec:quarters-body` and Appendix `hb:unequal-colours`:
  20, 36 [Neuhaus]; 52 [Chan]. -/
  gamma_four_small : ∀ n ∈ [20, 36, 52], NoHalfCover n
  /-- Order 34 (Section `sec:odd-body`): `γ(Q_34) = 18` [Hint; Davies46, Theorem 1.4]. -/
  gamma_34 : NoHalfCover 34

/-! ## Results proved in the paper's own sections -/

structure Internal : Prop where
  /-- Section `sec:thirty`: SAT/DRAT certificate, every half-size cover of
  `Q_30` is monochromatic. -/
  q30_mono : AllHalfCoversMono 30
  /-- Section `sec:gaps`: no nonorthodox half-size cover at 78, 86, 94. -/
  gaps_orthodox : ∀ n ∈ [78, 86, 94], ∀ D : HalfCover n, Orthodox D
  /-- Section `hb:odd-case-ledger`, odd `l`: `n = 16l + 2 ≡ 18 (mod 32)`,
  `l ≥ 3`. -/
  odd_18_mod_32 : ∀ n, n % 32 = 18 → 50 ≤ n → AllHalfCoversMono n
  /-- Sections `hb:odd-case-ledger` and `hb:remaining-odd-half`:
  `n ≡ 2 (mod 32)` with `m ≥ 16`, i.e. `n ≥ 66`. -/
  odd_2_mod_32 : ∀ n, n % 32 = 2 → 66 ≤ n → AllHalfCoversMono n
  /-- Lemma `lem:quarter-count` with Appendix `hb:unequal-colours`:
  for `n = 8h + 4`, `h` even, `h ≥ 8`, the colours of a bichromatic
  half-size cover are equal in number. -/
  unequal_excluded : ∀ n h, n = 8 * h + 4 → h % 2 = 0 → 8 ≤ h →
    ∀ D : HalfCover n, ¬ Monochromatic D → EqualColours D
  /-- Theorem `thm:odd-quarter`, case `m ≡ 3 (mod 4)`, `m ≥ 7`
  (Appendices `hb:sharp-squares` and `hb:wide-frames`; `m = 3` uses
  `External.weakley_search`). -/
  odd_quarter_3 : ∀ n m, n = 4 * m → m % 4 = 3 → 7 ≤ m →
    ∀ D : HalfCover n, EqualColours D → Monochromatic D
  /-- Theorem `thm:odd-quarter`, case `m ≡ 1 (mod 4)`, `m ≥ 17`
  (Appendix `hb:odd-quarter-frames`). -/
  odd_quarter_1 : ∀ n m, n = 4 * m → m % 4 = 1 → 17 ≤ m →
    ∀ D : HalfCover n, EqualColours D → Monochromatic D
  /-- Lemma `lem:even-quarter-profile` (with Appendix `hb:eight-unequal`):
  `n = 4m`, `m` even, `m ≥ 6`. -/
  even_quarter_profile : ∀ n m, n = 4 * m → m % 2 = 0 → 6 ≤ m →
    ∀ D : HalfCover n, ¬ Monochromatic D → EqualColours D → EvenQuarterProfile D m
  /-- `8 ∣ n`, exactly one of `a, b` zero (`hb:eight-balanced`). -/
  eight_one_zero : ∀ n m, n = 4 * m → m % 2 = 0 → 6 ≤ m →
    ∀ D : HalfCover n, ¬ Monochromatic D → EvenQuarterProfile D m →
    (axisA D = 0 ∧ axisB D ≠ 0 ∨ axisA D ≠ 0 ∧ axisB D = 0) → False
  /-- `8 ∣ n`, `a = b = 0` (`hb:centred-even-square`, colour sharing both means). -/
  eight_both_zero : ∀ n m, n = 4 * m → m % 2 = 0 → 6 ≤ m →
    ∀ D : HalfCover n, ¬ Monochromatic D → EvenQuarterProfile D m →
    axisA D = 0 → axisB D = 0 → False
  /-- `8 ∣ n`, `ab ≠ 0`, neither colour matched
  (`hb:even-square-variance`, `hb:eight-means`, `hb:eight-symmetric-rectangle`,
  `hb:odd-eighth-orders`). -/
  eight_neither : ∀ n m, n = 4 * m → m % 2 = 0 → 6 ≤ m →
    ∀ D : HalfCover n, ¬ Monochromatic D → EvenQuarterProfile D m →
    axisA D ≠ 0 → axisB D ≠ 0 → ¬ Matched D 0 → ¬ Matched D 1 → False
  /-- `8 ∣ n`, `ab ≠ 0`, both colours matched
  (`hb:centred-even-square:complementary-matched-axes`). -/
  eight_both : ∀ n m, n = 4 * m → m % 2 = 0 → 6 ≤ m →
    ∀ D : HalfCover n, ¬ Monochromatic D → EvenQuarterProfile D m →
    axisA D ≠ 0 → axisB D ≠ 0 → Matched D 0 → Matched D 1 → False
  /-- `8 ∣ n`, `ab ≠ 0`, exactly one colour matched
  (`hb:aligned-anti-reflection`, `hb:aligned-frame`). -/
  eight_exactly_one : ∀ n m, n = 4 * m → m % 2 = 0 → 6 ≤ m →
    ∀ D : HalfCover n, ¬ Monochromatic D → EvenQuarterProfile D m →
    axisA D ≠ 0 → axisB D ≠ 0 → (Matched D 0 ↔ ¬ Matched D 1) → False

/-! ## Proved here: an orthodox half-size cover is monochromatic -/

/-- If every one of the `n/2` lines of parity `p` (via `line`) is occupied by
one of the `n/2` queens, then every queen lies on a line of parity `p`. -/
theorem all_par_of_cover {n : Nat} (hn : n % 2 = 0) (Q : List Coord)
    (hlen : Q.length = n / 2) (line : Coord → Nat) (p : Nat) (hp : p < 2)
    (hocc : ∀ z < n, z % 2 = p → ∃ q ∈ Q, line q = z) :
    ∀ q ∈ Q, line q % 2 = p := by
  have hsub : List.range (n / 2) ⊆
      (Q.filter (fun q => line q % 2 == p)).map (fun q => line q / 2) := by
    intro j hj
    have hj' : j < n / 2 := List.mem_range.mp hj
    obtain ⟨q, hq, hz⟩ := hocc (2 * j + p) (by omega) (by omega)
    refine List.mem_map.mpr ⟨q, ?_, ?_⟩
    · exact List.mem_filter.mpr ⟨hq, by simp [hz]; omega⟩
    · omega
  have h1 := List.nodup_range.length_le_of_subset hsub
  simp only [List.length_range, List.length_map] at h1
  have h2 : (Q.filter (fun q => line q % 2 == p)).length = Q.length := by
    have := List.length_filter_le (fun q => line q % 2 == p) Q
    omega
  have h3 := List.length_filter_eq_length_iff.mp h2
  intro q hq
  have := h3 q hq
  simpa using this

theorem orthodox_half_mono {n : Nat} (hn : n % 2 = 0) (D : HalfCover n)
    (h : Orthodox D) : Monochromatic D := by
  obtain ⟨pr, pc, hpr, hpc, hrows, hcols⟩ := h
  have hR := all_par_of_cover hn D.queens D.card Prod.snd pr hpr hrows
  have hC := all_par_of_cover hn D.queens D.card Prod.fst pc hpc hcols
  intro p hp q hq
  have a := hR p hp; have b := hC p hp; have c := hR q hq; have d := hC q hq
  unfold sqColor
  omega

/-! ## The two small equality orders, checked by evaluation -/

def cover2 : HalfCover 2 where
  queens := [(0, 0)]
  nodup := by decide
  card := by decide
  inBounds := by unfold onBoard; decide
  dominates := by decide

theorem cover2_mono : Monochromatic cover2 := by unfold Monochromatic; decide

/-- Monochromatic half-size cover of `Q_4`. -/
def cover4_mono : HalfCover 4 where
  queens := [(0, 0), (2, 2)]
  nodup := by decide
  card := by decide
  inBounds := by unfold onBoard; decide
  dominates := by decide

theorem cover4_mono_isMono : Monochromatic cover4_mono := by unfold Monochromatic; decide

/-- Bichromatic half-size cover of `Q_4` (the necessity of `n > 4` in
Theorem `thm:weakley`). -/
def cover4_bichromatic : HalfCover 4 where
  queens := [(1, 1), (2, 1)]
  nodup := by decide
  card := by decide
  inBounds := by unfold onBoard; decide
  dominates := by decide

theorem not_allHalfCoversMono_4 : ¬ AllHalfCoversMono 4 := by
  intro h
  have := h cover4_bichromatic (1, 1) (by simp [cover4_bichromatic])
    (2, 1) (by simp [cover4_bichromatic])
  simp [sqColor] at this

/-! ## Assembly -/

theorem mono_of_none {n : Nat} (h : NoHalfCover n) : AllHalfCoversMono n :=
  fun D => (h D).elim

/-- **Monochromatic equality orders** (Theorem `thm:mono`): a positive even
board admits a monochromatic half-size cover exactly at the nine orders in
`eqOrders`.  Proved directly from `External` and the mechanized finite
elimination (`HalfBound.MonoFinite.mono_finite_elim`) plus the nine explicit
covers (`SmallCovers.lean`, `Cover238.lean`, `cover2`, `cover4_mono`), with
zero `Internal` assumptions. -/
theorem mono_classification (E : External) :
    ∀ n, n % 2 = 0 → 0 < n → ((∃ D : HalfCover n, Monochromatic D) ↔ n ∈ eqOrders) := by
  intro n hev hpos
  constructor
  · rintro ⟨D, hmono⟩
    have hO := E.weakley_p13 n hev D hmono
    by_cases h4' : n % 4 = 0
    · rcases E.weakley_t17 n hpos h4' D hO with rfl | rfl <;> simp [eqOrders]
    by_cases h2 : n = 2
    · subst h2; simp [eqOrders]
    by_cases hk : n ≤ 400000
    · obtain ⟨e, d, Q, hP, hInd⟩ := E.weakley_t18 n (by omega) (by omega) D hO
      rcases MonoFinite.mono_finite_elim n e d (by omega) (by omega) hk Q hP with hmem | ⟨rfl, hIQ⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [eqOrders]
      · exact (E.weakley_p19 D hmono (hInd hIQ)).elim
    · exact (E.kong_thm_2_3 n (by omega) (by omega) D hO).elim
  · intro hmem
    simp only [eqOrders, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h <;> subst h
    · exact ⟨cover2, cover2_mono⟩
    · exact ⟨cover4_mono, cover4_mono_isMono⟩
    · exact ⟨cover6, cover6_mono⟩
    · exact ⟨cover10, cover10_mono⟩
    · exact ⟨cover12, cover12_mono⟩
    · exact ⟨cover18, cover18_mono⟩
    · exact ⟨cover30, cover30_mono⟩
    · exact ⟨cover130, cover130_mono⟩
    · exact ⟨cover238, cover238_mono⟩

/-- **Weakley's Conjecture 4** (Theorem `thm:weakley`), from the section
results and the cited literature. -/
theorem weakley_conjecture_4 (E : External) (I : Internal) :
    ∀ n, n % 2 = 0 → 4 < n → AllHalfCoversMono n := by
  intro n hev h4 D
  have h8 : n % 8 = 0 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 6 := by omega
  rcases h8 with h8 | h8 | h8 | h8
  · -- 8 ∣ n
    by_cases hs : n = 8 ∨ n = 16
    · rcases hs with rfl | rfl
      · exact mono_of_none E.weakley_p21_8_16.1 D
      · exact mono_of_none E.weakley_p21_8_16.2 D
    refine Classical.byContradiction fun hb => ?_
    have hm := (show n = 4 * (n / 4) by omega)
    have hmev : (n / 4) % 2 = 0 := by omega
    have hm6 : 6 ≤ n / 4 := by omega
    have heq : EqualColours D := Classical.byContradiction fun hne => by
      have := (unequal_split n (n / 4) hm D hb hne).1
      omega
    have hP := I.even_quarter_profile n (n / 4) hm hmev hm6 D hb heq
    by_cases ha : axisA D = 0 <;> by_cases hb' : axisB D = 0
    · exact I.eight_both_zero n (n / 4) hm hmev hm6 D hb hP ha hb'
    · exact I.eight_one_zero n (n / 4) hm hmev hm6 D hb hP (Or.inl ⟨ha, hb'⟩)
    · exact I.eight_one_zero n (n / 4) hm hmev hm6 D hb hP (Or.inr ⟨ha, hb'⟩)
    · by_cases m0 : Matched D 0 <;> by_cases m1 : Matched D 1
      · exact I.eight_both n (n / 4) hm hmev hm6 D hb hP ha hb' m0 m1
      · exact I.eight_exactly_one n (n / 4) hm hmev hm6 D hb hP ha hb'
          ⟨fun _ => m1, fun _ => m0⟩
      · exact I.eight_exactly_one n (n / 4) hm hmev hm6 D hb hP ha hb'
          ⟨fun h => (m0 h).elim, fun h => (h m1).elim⟩
      · exact I.eight_neither n (n / 4) hm hmev hm6 D hb hP ha hb' m0 m1
  · -- n ≡ 2 (mod 8)
    have hc : n % 16 = 10 ∨ n % 32 = 18 ∨ n % 32 = 2 := by omega
    rcases hc with hc | hc | hc
    · exact odd_10_mod_16 n hc D
    · by_cases hb : 50 ≤ n
      · exact I.odd_18_mod_32 n hc hb D
      · exact E.weakley_search n hev h4 (by omega) D
    · by_cases hb : 66 ≤ n
      · exact I.odd_2_mod_32 n hc hb D
      · have : n = 34 := by omega
        subst this
        exact mono_of_none E.gamma_34 D
  · -- n ≡ 4 (mod 8): n = 4m, m odd, m ≥ 3
    have hm := (show n = 4 * (n / 4) by omega)
    have small : ∀ k, n = k → k ∈ [20, 36, 52] → Monochromatic D := by
      intro k hk hmem; subst hk; exact mono_of_none (E.gamma_four_small _ hmem) D
    refine Classical.byContradiction fun hb => ?_
    have heq : EqualColours D := Classical.byContradiction fun hne => by
      have h1 := (unequal_split n (n / 4) hm D hb hne).1
      -- m = 2h + 1 with h even
      by_cases h8' : 8 ≤ (n / 4 - 1) / 2
      · exact hne (I.unequal_excluded n ((n / 4 - 1) / 2) (by omega) (by omega) h8' D hb)
      · have : n = 20 ∨ n = 36 ∨ n = 52 := by omega
        rcases this with h | h | h
        · exact hb (small 20 h (by simp))
        · exact hb (small 36 h (by simp))
        · exact hb (small 52 h (by simp))
    have hq : (n / 4) % 4 = 3 ∨ (n / 4) % 4 = 1 := by omega
    rcases hq with hq | hq
    · by_cases h7 : 7 ≤ n / 4
      · exact hb (I.odd_quarter_3 n (n / 4) hm hq h7 D heq)
      · have : n = 12 := by omega
        subst this
        exact hb (E.weakley_search 12 rfl h4 (by decide) D)
    · by_cases h17 : 17 ≤ n / 4
      · exact hb (I.odd_quarter_1 n (n / 4) hm hq h17 D heq)
      · have : n = 20 ∨ n = 36 ∨ n = 52 := by omega
        rcases this with h | h | h
        · exact hb (small 20 h (by simp))
        · exact hb (small 36 h (by simp))
        · exact hb (small 52 h (by simp))
  · -- n ≡ 6 (mod 8)
    by_cases h96 : 96 ≤ n
    · exact orthodox_half_mono hev D (E.neuhaus_satz_4_25 n h8 h96 D)
    have hl : n = 6 ∨ n = 14 ∨ n = 22 ∨ n = 30 ∨ n = 38 ∨ n = 46 ∨ n = 54 ∨
        n = 62 ∨ n = 70 ∨ n = 78 ∨ n = 86 ∨ n = 94 := by omega
    rcases hl with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
    · exact E.weakley_search 6 rfl h4 (by decide) D
    · exact mono_of_none (E.gamma_six_small 14 (by simp)) D
    · exact mono_of_none (E.gamma_six_small 22 (by simp)) D
    · exact I.q30_mono D
    · exact mono_of_none (E.gamma_six_small 38 (by simp)) D
    · exact mono_of_none (E.gamma_six_small 46 (by simp)) D
    · exact mono_of_none (E.gamma_six_small 54 (by simp)) D
    · exact mono_of_none (E.gamma_six_small 62 (by simp)) D
    · exact mono_of_none (E.gamma_six_small 70 (by simp)) D
    · exact orthodox_half_mono rfl D (I.gaps_orthodox 78 (by simp) D)
    · exact orthodox_half_mono rfl D (I.gaps_orthodox 86 (by simp) D)
    · exact orthodox_half_mono rfl D (I.gaps_orthodox 94 (by simp) D)

/-- **Equality orders** (Theorem `thm:classification`): for positive even `n`,
`γ(Q_n) = n/2` exactly at 2, 4, 6, 10, 12, 18, 30, 130, 238. -/
theorem classification (E : External) (I : Internal) :
    ∀ n, n % 2 = 0 → 0 < n → (Nonempty (HalfCover n) ↔ n ∈ eqOrders) := by
  intro n hev hpos
  constructor
  · rintro ⟨D⟩
    by_cases h4 : 4 < n
    · exact (mono_classification E n hev hpos).mp ⟨D, weakley_conjecture_4 E I n hev h4 D⟩
    · have : n = 2 ∨ n = 4 := by omega
      rcases this with rfl | rfl <;> simp [eqOrders]
  · intro hmem
    obtain ⟨D, -⟩ := (mono_classification E n hev hpos).mpr hmem
    exact ⟨D⟩

/-- **Independent upper-bound coverage through `n = 240`** (Corollary `cor:finite`):
the 50 repository independent placements (`SequenceWitnesses.indep_covers_50`),
`cover238_indep`, the 9 published Neuhaus/Kong adaptations, and Weakley's bounds
through `120` exhaust every even `n ≤ 240` outside `{2, 10}` with zero gaps. -/
theorem indep_upper_240
    (hW120 : ∀ n, n % 2 = 0 → 0 < n → n ≤ 120 → n ≠ 2 → n ≠ 10 →
      ∃ D : DomSet n (n / 2 + 1), Independent D)
    (hNK : ∀ n ∈ [140, 144, 146, 160, 162, 176, 178, 220, 222],
      ∃ D : DomSet n (n / 2 + 1), Independent D) :
    ∀ n, n % 2 = 0 → 0 < n → n ≤ 240 → n ≠ 2 → n ≠ 10 →
      ∃ D : DomSet n (n / 2 + 1), Independent D := by
  intro n hev hpos h240 hne2 hne10
  by_cases h120 : n ≤ 120
  · exact hW120 n hev hpos h120 hne2 hne10
  by_cases h238 : n = 238
  · subst h238; exact ⟨cover238_indep, cover238_indep_independent⟩
  by_cases hnk : n ∈ [140, 144, 146, 160, 162, 176, 178, 220, 222]
  · exact hNK n hnk
  have h50 : n ∈ SequenceWitnesses.indep50Orders := by
    have hall : (List.range 60).all (fun j =>
        let m := 122 + 2 * j
        m == 238 ||
        [140, 144, 146, 160, 162, 176, 178, 220, 222].any (· == m) ||
        SequenceWitnesses.indep50Orders.any (· == m)) = true := by decide
    have hmem := List.all_eq_true.mp hall ((n - 122) / 2) (List.mem_range.mpr (by omega))
    have hmeq : 122 + 2 * ((n - 122) / 2) = n := by omega
    simp only [hmeq, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hmem
    rcases hmem with (h1 | ⟨x, hx, hxe⟩) | ⟨x, hx, hxe⟩
    · exact absurd h1 h238
    · exact absurd (hxe ▸ hx) hnk
    · exact hxe ▸ hx
  exact SequenceWitnesses.indep_covers_50 n h50

end HalfBound

#print axioms HalfBound.GridMean.grid_mean
#print axioms HalfBound.single_repeat_congruence
#print axioms HalfBound.unequal_split
#print axioms HalfBound.odd_10_mod_16
#print axioms HalfBound.cover6_mono
#print axioms HalfBound.cover10_mono
#print axioms HalfBound.cover12_mono
#print axioms HalfBound.cover18_mono
#print axioms HalfBound.cover30_mono
#print axioms HalfBound.cover130_mono
#print axioms HalfBound.cover238
#print axioms HalfBound.cover238_mono
#print axioms HalfBound.cover238_indep
#print axioms HalfBound.cover238_indep_independent
#print axioms HalfBound.cover237
#print axioms HalfBound.cover239
#print axioms HalfBound.Binomial.binomial_duality
#print axioms HalfBound.Binomial.perimeter_tight_eq
#print axioms HalfBound.Moments.square_moments_odd
#print axioms HalfBound.Moments.square_moments_even
#print axioms HalfBound.Moments.rect_zero_cov
#print axioms HalfBound.Boundary.radius_boundary
#print axioms HalfBound.Boundary.two_radius_symmetry
#print axioms HalfBound.Boundary.zero_in_hull
#print axioms HalfBound.Q30Deficit.deficit_not_0200
#print axioms HalfBound.Q30Deficit.deficit_not_2000
#print axioms HalfBound.Q30Deficit.deficit_not_0011
#print axioms HalfBound.Q30Deficit.deficit_not_0100
#print axioms HalfBound.Q30Deficit.deficit_not_1000
#print axioms HalfBound.Q30Deficit.longer_span_mod4
#print axioms HalfBound.Q870Dual.q870_excludes
#print axioms HalfBound.MonoFinite.mono_finite_elim
#print axioms HalfBound.EvenSquareVariance.even_square_variance
#print axioms HalfBound.QuarterProfiles.quarter_profiles
#print axioms HalfBound.SequenceWitnesses.indep_covers_50
#print axioms HalfBound.SequenceWitnesses.cover201_odd
#print axioms HalfBound.SequenceWitnesses.cover225_odd
#print axioms HalfBound.SequenceWitnesses.cover229_odd
#print axioms HalfBound.SequenceWitnesses.cover233_odd
#print axioms HalfBound.indep_upper_240
#print axioms HalfBound.not_allHalfCoversMono_4
#print axioms HalfBound.orthodox_half_mono
#print axioms HalfBound.mono_classification
#print axioms HalfBound.weakley_conjecture_4
#print axioms HalfBound.classification
