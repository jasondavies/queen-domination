/-
  Independent `(n/2 + 1)`-queen covers for all 50 repository even orders in
  `[122, 240] \ {140, 144, 146, 160, 162, 176, 178, 220, 222, 238}`, together
  with the four odd-order optimal covers for `Q_201`, `Q_225`, `Q_229`, `Q_233`.

  Every even placement occupies all `n/2` even columns and all `n/2` even rows
  plus one odd-odd queen `(ox, oy)`, and its diagonal labels contain four
  contiguous mod-4 progressions. Every odd-odd square with x ≠ ox and y ≠ oy
  has its difference or sum in the corresponding progression.
  Together with `cover238_indep` (`Cover238.lean`), the nine published
  Neuhaus/Kong adaptations (`140, 144, 146, 160, 162, 176, 178, 220, 222`),
  and Weakley's bounds through `120`, this verifies `i(Q_n) ≤ n/2 + 1`
  (and hence `γ(Q_n) ≤ n/2 + 1`) at every even `n ≤ 240`.

  Pure Lean 4 core: no Mathlib, no `sorry`, no `native_decide`.
-/
import HalfBound.Cover238

namespace HalfBound.SequenceWitnesses

open QueenDom.BoardCore
open HalfBound

/-! ## Common list & band verification helpers -/

private def prog4Band (lo hi : Int) : List Int :=
  (List.range (((hi - lo) / 4).toNat + 1)).map (fun i : Nat => lo + 4 * (i : Int))

private theorem mem_prog4Band (lo hi z : Int)
    (hle : lo ≤ hi) (hlo : lo ≤ z) (hhi : z ≤ hi) (hmod : (z - lo) % 4 = 0) :
    z ∈ prog4Band lo hi :=
  List.mem_map.mpr ⟨((z - lo) / 4).toNat, List.mem_range.mpr (by omega), by omega⟩

private theorem out_mod4 (z lo hi r : Int)
    (hlo : lo % 4 = r) (hhi : hi % 4 = r) (hz : z % 4 = r)
    (hout : ¬ (lo ≤ z ∧ z ≤ hi)) : z ≤ lo - 4 ∨ hi + 4 ≤ z := by omega

private def isNodupBool {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.any (· == x) && isNodupBool xs

private theorem nodup_of_isNodupBool {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, isNodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [isNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_isNodupBool h.2⟩
    intro hmem
    have : xs.any (· == x) = true := List.any_eq_true.mpr ⟨x, hmem, beq_self_eq_true x⟩
    rw [this] at h
    cases h.1

private theorem inj_of_nodup_map {α β : Type} {l : List α} {f : α → β}
    (h : (l.map f).Nodup) : ∀ p ∈ l, ∀ q ∈ l, f p = f q → p = q := by
  induction l with
  | nil => intro p hp; cases hp
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at h
    intro p hp q hq hf
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd (hf ▸ List.mem_map.mpr ⟨q, hq', rfl⟩) h.1
    · exact absurd (hf.symm ▸ List.mem_map.mpr ⟨p, hp', rfl⟩) h.1
    · exact ih h.2 p hp' q hq' hf

private theorem exists_of_all_any_int (L : List Int) (Q : List Coord) (f : Coord → Int)
    (h : L.all (fun z => (Q.map f).any (· == z)) = true) {z : Int} (hz : z ∈ L) :
    ∃ q ∈ Q, f q = z := by
  obtain ⟨v, hv, hveq⟩ := List.any_eq_true.mp (List.all_eq_true.mp h z hz)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  exact ⟨q, hq, beq_iff_eq.mp hveq⟩

/-! ## Independent even `(n/2 + 1)`-queen cover builder -/

structure IndepSpec where
  n : Nat
  ox : Nat
  oy : Nat
  rows : List Nat
  tLo0 : Int
  tHi0 : Int
  sLo0 : Int
  sHi0 : Int
  tLo2 : Int
  tHi2 : Int
  sLo2 : Int
  sHi2 : Int

def IndepSpec.queens (s : IndepSpec) : List Coord :=
  (s.ox, s.oy) :: (List.range s.rows.length).zipWith (fun i r => (2 * i, r)) s.rows

private def cornerOk (n ox oy : Nat) (tlo thi slo shi : Int) : Bool :=
  let m : Int := (n : Int) - 1
  let c1 := decide (tlo + slo - 8 < 2) ||
    (decide (tlo + slo - 8 = 2) && (decide (oy = 1) || (decide (slo - 5 = (ox : Int)) && decide (5 - tlo = (ox : Int)))))
  let c2 := decide (shi - tlo + 8 > 2 * m) ||
    (decide (shi - tlo + 8 = 2 * m) && (decide (ox = n - 1) || (decide (shi + 4 - m = (oy : Int)) && decide (tlo - 4 + m = (oy : Int)))))
  let c3 := decide (slo - thi - 8 < 2) ||
    (decide (slo - thi - 8 = 2) && (decide (ox = 1) || (decide (slo - 5 = (oy : Int)) && decide (thi + 5 = (oy : Int)))))
  let c4 := decide (thi + shi + 8 > 2 * m) ||
    (decide (thi + shi + 8 = 2 * m) && (decide (oy = n - 1) || (decide (shi + 4 - m = (ox : Int)) && decide (m - thi - 4 = (ox : Int)))))
  c1 && c2 && c3 && c4

private theorem cornerOk_elim (n ox oy x y : Nat) (tlo thi slo shi : Int) (r : Int)
    (hx : x < n) (hy : y < n) (hx1 : x % 2 = 1) (hy1 : y % 2 = 1)
    (hnx : x ≠ ox) (hny : y ≠ oy)
    (htlo_m : tlo % 4 = r) (hthi_m : thi % 4 = r)
    (hslo_m : slo % 4 = (2 - r) % 4) (hshi_m : shi % 4 = (2 - r) % 4)
    (hr : r = 0 ∨ r = 2)
    (ht_m : ((y : Int) - (x : Int)) % 4 = r)
    (ht_out : ¬ (tlo ≤ (y : Int) - (x : Int) ∧ (y : Int) - (x : Int) ≤ thi))
    (hs_out : ¬ (slo ≤ (x : Int) + (y : Int) ∧ (x : Int) + (y : Int) ≤ shi))
    (hok : cornerOk n ox oy tlo thi slo shi = true) : False := by
  have hs_m : ((x : Int) + (y : Int)) % 4 = (2 - r) % 4 := by
    rcases hr with rfl | rfl <;> omega
  have ht_cases := out_mod4 ((y : Int) - (x : Int)) tlo thi r htlo_m hthi_m ht_m ht_out
  have hs_cases := out_mod4 ((x : Int) + (y : Int)) slo shi ((2 - r) % 4) hslo_m hshi_m hs_m hs_out
  have hxge : 1 ≤ x := by omega
  have hyge : 1 ≤ y := by omega
  clear hx1 hy1 htlo_m hthi_m hslo_m hshi_m hr ht_m hs_m ht_out hs_out
  unfold cornerOk at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩ := hok
  rcases ht_cases with htl | hth <;> rcases hs_cases with hsl | hsh
  · rcases hc1 with h | ⟨heq, h | ⟨h1, h2⟩⟩ <;> omega
  · rcases hc2 with h | ⟨heq, h | ⟨h1, h2⟩⟩ <;> omega
  · rcases hc3 with h | ⟨heq, h | ⟨h1, h2⟩⟩ <;> omega
  · rcases hc4 with h | ⟨heq, h | ⟨h1, h2⟩⟩ <;> omega

def checkIndepSpec (s : IndepSpec) : Bool :=
  let k := s.n / 2
  let Q := s.queens
  let ds := Q.map diagT
  let ss := Q.map diagS
  decide (s.n % 2 = 0 ∧ s.rows.length = k ∧
          s.ox < s.n ∧ s.oy < s.n ∧ s.ox % 2 = 1 ∧ s.oy % 2 = 1 ∧
          s.tLo0 ≤ s.tHi0 ∧ s.tLo0 % 4 = 0 ∧ s.tHi0 % 4 = 0 ∧
          s.sLo0 ≤ s.sHi0 ∧ s.sLo0 % 4 = 2 ∧ s.sHi0 % 4 = 2 ∧
          s.tLo2 ≤ s.tHi2 ∧ s.tLo2 % 4 = 2 ∧ s.tHi2 % 4 = 2 ∧
          s.sLo2 ≤ s.sHi2 ∧ s.sLo2 % 4 = 0 ∧ s.sHi2 % 4 = 0) &&
  s.rows.all (fun r => decide (r < s.n)) &&
  (List.range k).all (fun j => s.rows.any (· == 2 * j)) &&
  isNodupBool s.rows &&
  isNodupBool ds &&
  isNodupBool ss &&
  (prog4Band s.tLo0 s.tHi0).all (fun t => ds.any (· == t)) &&
  (prog4Band s.sLo0 s.sHi0).all (fun u => ss.any (· == u)) &&
  (prog4Band s.tLo2 s.tHi2).all (fun t => ds.any (· == t)) &&
  (prog4Band s.sLo2 s.sHi2).all (fun u => ss.any (· == u)) &&
  cornerOk s.n s.ox s.oy s.tLo0 s.tHi0 s.sLo0 s.sHi0 &&
  cornerOk s.n s.ox s.oy s.tLo2 s.tHi2 s.sLo2 s.sHi2

private theorem zipWith_mem_of_get {l : List Nat} {j : Nat} (hj : j < l.length) :
    (2 * j, l[j]) ∈ (List.range l.length).zipWith (fun i r => (2 * i, r)) l := by
  have hlen : ((List.range l.length).zipWith (fun i r => (2 * i, r)) l).length = l.length := by
    rw [List.length_zipWith, List.length_range, Nat.min_self]
  have hget : ((List.range l.length).zipWith (fun i r => (2 * i, r)) l)[j]'(by omega) = (2 * j, l[j]) := by
    rw [List.getElem_zipWith, List.getElem_range]
  rw [← hget]
  exact List.getElem_mem (by omega)

private theorem zipWith_map_fst (l : List Nat) :
    ((List.range l.length).zipWith (fun i r => (2 * i, r)) l).map Prod.fst =
    (List.range l.length).map (2 * ·) := by
  apply List.ext_getElem
  · simp [List.length_zipWith]
  · intro i h1 h2
    simp [List.getElem_zipWith]

private theorem zipWith_map_snd (l : List Nat) :
    ((List.range l.length).zipWith (fun i r => (2 * i, r)) l).map Prod.snd = l := by
  apply List.ext_getElem
  · simp [List.length_zipWith]
  · intro i h1 h2
    simp [List.getElem_zipWith]

private theorem nodup_range_two (k : Nat) : ((List.range k).map (2 * ·)).Nodup := by
  have h : ∀ l : List Nat, l.Nodup → (l.map (2 * ·)).Nodup := by
    intro l hnd
    induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2⟩
      obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hm
      have : b = a := by omega
      exact hnd.1 (this ▸ hb)
  exact h (List.range k) List.nodup_range

theorem mkIndepCover (s : IndepSpec) (h : checkIndepSpec s = true) :
    ∃ D : DomSet s.n (s.n / 2 + 1), Independent D := by
  unfold checkIndepSpec at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, hRowsBnd⟩, hRowsCov⟩, hRowsNd⟩, hDsNd⟩, hSsNd⟩,
           hT0⟩, hS0⟩, hT2⟩, hS2⟩, hC0⟩, hC2⟩ := h
  obtain ⟨hnEv, hLen, hox, hoy, hox1, hoy1,
          ht0le, ht0m0, ht0m1, hs0le, hs0m0, hs0m1,
          ht2le, ht2m0, ht2m1, hs2le, hs2m0, hs2m1⟩ := hA
  have hFstNd : (s.queens.map Prod.fst).Nodup := by
    unfold IndepSpec.queens
    rw [List.map_cons, zipWith_map_fst, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_range_two _⟩
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
    omega
  have hSndNd : (s.queens.map Prod.snd).Nodup := by
    unfold IndepSpec.queens
    rw [List.map_cons, zipWith_map_snd, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_of_isNodupBool hRowsNd⟩
    have hsub : (List.range (s.n / 2)).map (2 * ·) ⊆ s.rows := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      obtain ⟨r, hr, hreq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hRowsCov j hj)
      rwa [beq_iff_eq.mp hreq] at hr
    have hnd1 := nodup_range_two (s.n / 2)
    have hnotmem : s.oy ∉ (List.range (s.n / 2)).map (2 * ·) := by
      intro h2
      obtain ⟨j, _, hj⟩ := List.mem_map.mp h2
      omega
    have hsub' : (s.oy :: (List.range (s.n / 2)).map (2 * ·)) ⊆ s.rows := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hm
      · exact hsub hz'
    have hnd' : (s.oy :: (List.range (s.n / 2)).map (2 * ·)).Nodup := List.nodup_cons.mpr ⟨hnotmem, hnd1⟩
    have hle := hnd'.length_le_of_subset hsub'
    simp only [List.length_cons, List.length_map, List.length_range] at hle
    omega
  have hQNd : s.queens.Nodup := by
    have hsub : ∀ l : List Coord, (l.map Prod.fst).Nodup → l.Nodup := by
      intro l hl; induction l with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        rw [List.map_cons, List.nodup_cons] at hl
        exact List.nodup_cons.mpr ⟨fun hm => hl.1 (List.mem_map.mpr ⟨a, hm, rfl⟩), ih hl.2⟩
    exact hsub _ hFstNd
  have hQCard : s.queens.length = s.n / 2 + 1 := by
    unfold IndepSpec.queens
    rw [List.length_cons, List.length_zipWith, List.length_range, Nat.min_self, hLen]
  have hQInBnd : ∀ q ∈ s.queens, onBoard s.n q := by
    intro q hq
    unfold IndepSpec.queens at hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨hox, hoy⟩
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hq'
      have hlen' : ((List.range s.rows.length).zipWith (fun i r => (2 * i, r)) s.rows).length = s.rows.length := by
        rw [List.length_zipWith, List.length_range, Nat.min_self]
      have hi' : i < s.rows.length := by omega
      have hqeq : q = (2 * i, s.rows[i]) := by
        rw [← hget, List.getElem_zipWith, List.getElem_range]
      rw [hqeq]
      have hr : s.rows[i] < s.n := of_decide_eq_true (List.all_eq_true.mp hRowsBnd _ (List.getElem_mem hi'))
      exact ⟨by omega, hr⟩
  have hQDom : ∀ x < s.n, ∀ y < s.n, ∃ q ∈ s.queens, attacks q (x, y) := by
    intro x hx y hy
    by_cases hx0 : x % 2 = 0
    · have hj : x / 2 < s.rows.length := by omega
      refine ⟨(2 * (x / 2), s.rows[x / 2]), List.mem_cons_of_mem _ (zipWith_mem_of_get hj), ?_⟩
      left; dsimp only; omega
    by_cases hy0 : y % 2 = 0
    · obtain ⟨r, hr, hreq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hRowsCov (y / 2) (List.mem_range.mpr (by omega)))
      have hry : r = y := by have := beq_iff_eq.mp hreq; omega
      obtain ⟨i, hi, higet⟩ := List.mem_iff_getElem.mp hr
      refine ⟨(2 * i, s.rows[i]), List.mem_cons_of_mem _ (zipWith_mem_of_get hi), ?_⟩
      right; left; dsimp only; omega
    by_cases hxo : x = s.ox
    · exact ⟨(s.ox, s.oy), List.mem_cons_self .., Or.inl hxo.symm⟩
    by_cases hyo : y = s.oy
    · exact ⟨(s.ox, s.oy), List.mem_cons_self .., Or.inr (Or.inl hyo.symm)⟩
    have ht_ev : ((y : Int) - (x : Int)) % 4 = 0 ∨ ((y : Int) - (x : Int)) % 4 = 2 := by omega
    rcases ht_ev with hm0 | hm2
    · by_cases ht : s.tLo0 ≤ (y : Int) - (x : Int) ∧ (y : Int) - (x : Int) ≤ s.tHi0
      · obtain ⟨q, hq, hqt⟩ := exists_of_all_any_int _ s.queens diagT hT0
          (mem_prog4Band s.tLo0 s.tHi0 ((y : Int) - (x : Int)) ht0le ht.1 ht.2 (by omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inl hqt))⟩
      by_cases hs : s.sLo0 ≤ (x : Int) + (y : Int) ∧ (x : Int) + (y : Int) ≤ s.sHi0
      · obtain ⟨q, hq, hqs⟩ := exists_of_all_any_int _ s.queens diagS hS0
          (mem_prog4Band s.sLo0 s.sHi0 ((x : Int) + (y : Int)) hs0le hs.1 hs.2 (by omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inr hqs))⟩
      exact (cornerOk_elim s.n s.ox s.oy x y s.tLo0 s.tHi0 s.sLo0 s.sHi0 0
        hx hy (by omega) (by omega) hxo hyo ht0m0 ht0m1 (by omega) (by omega)
        (Or.inl rfl) hm0 ht hs hC0).elim
    · by_cases ht : s.tLo2 ≤ (y : Int) - (x : Int) ∧ (y : Int) - (x : Int) ≤ s.tHi2
      · obtain ⟨q, hq, hqt⟩ := exists_of_all_any_int _ s.queens diagT hT2
          (mem_prog4Band s.tLo2 s.tHi2 ((y : Int) - (x : Int)) ht2le ht.1 ht.2 (by omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inl hqt))⟩
      by_cases hs : s.sLo2 ≤ (x : Int) + (y : Int) ∧ (x : Int) + (y : Int) ≤ s.sHi2
      · obtain ⟨q, hq, hqs⟩ := exists_of_all_any_int _ s.queens diagS hS2
          (mem_prog4Band s.sLo2 s.sHi2 ((x : Int) + (y : Int)) hs2le hs.1 hs.2 (by omega))
        exact ⟨q, hq, Or.inr (Or.inr (Or.inr hqs))⟩
      exact (cornerOk_elim s.n s.ox s.oy x y s.tLo2 s.tHi2 s.sLo2 s.sHi2 2
        hx hy (by omega) (by omega) hxo hyo ht2m0 ht2m1 (by omega) (by omega)
        (Or.inr rfl) hm2 ht hs hC2).elim
  let D : DomSet s.n (s.n / 2 + 1) :=
    { queens := s.queens, nodup := hQNd, card := hQCard, inBounds := hQInBnd, dominates := hQDom }
  refine ⟨D, ?_⟩
  intro p hp q hq hne hatt
  rcases hatt with h | h | h | h
  · exact hne (inj_of_nodup_map hFstNd p hp q hq h)
  · exact hne (inj_of_nodup_map hSndNd p hp q hq h)
  · exact hne (inj_of_nodup_map (nodup_of_isNodupBool hDsNd) p hp q hq h)
  · exact hne (inj_of_nodup_map (nodup_of_isNodupBool hSsNd) p hp q hq h)

/-! ## Odd-order optimal cover builder (`Q_201`, `Q_225`, `Q_229`, `Q_233`) -/

structure OddSpec where
  m : Nat
  queens : List Coord
  tLo0 : Int
  tHi0 : Int
  sLo0 : Int
  sHi0 : Int
  tLo2 : Int
  tHi2 : Int
  sLo2 : Int
  sHi2 : Int

def checkOddSpec (s : OddSpec) : Bool :=
  let k := (s.m + 1) / 2
  let M : Int := (s.m : Int) - 2
  let ds := s.queens.map diagT
  let ss := s.queens.map diagS
  decide (s.m % 2 = 1 ∧ 3 ≤ s.m ∧ s.queens.length = k ∧
          s.tLo0 ≤ s.tHi0 ∧ s.tLo0 % 4 = 0 ∧ s.tHi0 % 4 = 0 ∧
          s.sLo0 ≤ s.sHi0 ∧ s.sLo0 % 4 = 2 ∧ s.sHi0 % 4 = 2 ∧
          s.tLo2 ≤ s.tHi2 ∧ s.tLo2 % 4 = 2 ∧ s.tHi2 % 4 = 2 ∧
          s.sLo2 ≤ s.sHi2 ∧ s.sLo2 % 4 = 0 ∧ s.sHi2 % 4 = 0 ∧
          s.tLo0 + s.sLo0 - 8 < 2 ∧ s.sHi0 - s.tLo0 + 8 > 2 * M ∧
          s.sLo0 - s.tHi0 - 8 < 2 ∧ s.tHi0 + s.sHi0 + 8 > 2 * M ∧
          s.tLo2 + s.sLo2 - 8 < 2 ∧ s.sHi2 - s.tLo2 + 8 > 2 * M ∧
          s.sLo2 - s.tHi2 - 8 < 2 ∧ s.tHi2 + s.sHi2 + 8 > 2 * M) &&
  isNodupBool s.queens &&
  s.queens.all (fun q => decide (q.1 < s.m ∧ q.2 < s.m)) &&
  (List.range k).all (fun j => s.queens.any (fun q => q.1 == 2 * j)) &&
  (List.range k).all (fun j => s.queens.any (fun q => q.2 == 2 * j)) &&
  (prog4Band s.tLo0 s.tHi0).all (fun t => ds.any (· == t)) &&
  (prog4Band s.sLo0 s.sHi0).all (fun u => ss.any (· == u)) &&
  (prog4Band s.tLo2 s.tHi2).all (fun t => ds.any (· == t)) &&
  (prog4Band s.sLo2 s.sHi2).all (fun u => ss.any (· == u))

theorem mkOddCover (s : OddSpec) (h : checkOddSpec s = true) :
    Nonempty (DomSet s.m ((s.m + 1) / 2)) := by
  unfold checkOddSpec at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hA, hNd⟩, hBnd⟩, hCols⟩, hRows⟩, hT0⟩, hS0⟩, hT2⟩, hS2⟩ := h
  obtain ⟨hmOdd, hm3, hLen,
          ht0le, ht0m0, ht0m1, hs0le, hs0m0, hs0m1,
          ht2le, ht2m0, ht2m1, hs2le, hs2m0, hs2m1,
          hc01, hc02, hc03, hc04, hc21, hc22, hc23, hc24⟩ := hA
  refine ⟨{
    queens := s.queens
    nodup := nodup_of_isNodupBool hNd
    card := hLen
    inBounds := fun q hq => by
      unfold onBoard
      exact of_decide_eq_true (List.all_eq_true.mp hBnd q hq)
    dominates := by
      intro x hx y hy
      by_cases hx0 : x % 2 = 0
      · obtain ⟨q, hq, hqx⟩ := List.any_eq_true.mp (List.all_eq_true.mp hCols (x / 2) (List.mem_range.mpr (by omega)))
        exact ⟨q, hq, Or.inl (by have := beq_iff_eq.mp hqx; omega)⟩
      by_cases hy0 : y % 2 = 0
      · obtain ⟨q, hq, hqy⟩ := List.any_eq_true.mp (List.all_eq_true.mp hRows (y / 2) (List.mem_range.mpr (by omega)))
        exact ⟨q, hq, Or.inr (Or.inl (by have := beq_iff_eq.mp hqy; omega))⟩
      have ht_ev : ((y : Int) - (x : Int)) % 4 = 0 ∨ ((y : Int) - (x : Int)) % 4 = 2 := by omega
      rcases ht_ev with hm0 | hm2
      · by_cases ht : s.tLo0 ≤ (y : Int) - (x : Int) ∧ (y : Int) - (x : Int) ≤ s.tHi0
        · obtain ⟨q, hq, hqt⟩ := exists_of_all_any_int _ s.queens diagT hT0
            (mem_prog4Band s.tLo0 s.tHi0 ((y : Int) - (x : Int)) ht0le ht.1 ht.2 (by omega))
          exact ⟨q, hq, Or.inr (Or.inr (Or.inl hqt))⟩
        · have ht_out := out_mod4 ((y : Int) - (x : Int)) s.tLo0 s.tHi0 0 ht0m0 ht0m1 hm0 ht
          obtain ⟨q, hq, hqs⟩ := exists_of_all_any_int _ s.queens diagS hS0
            (mem_prog4Band s.sLo0 s.sHi0 ((x : Int) + (y : Int)) hs0le (by omega) (by omega) (by omega))
          exact ⟨q, hq, Or.inr (Or.inr (Or.inr hqs))⟩
      · by_cases ht : s.tLo2 ≤ (y : Int) - (x : Int) ∧ (y : Int) - (x : Int) ≤ s.tHi2
        · obtain ⟨q, hq, hqt⟩ := exists_of_all_any_int _ s.queens diagT hT2
            (mem_prog4Band s.tLo2 s.tHi2 ((y : Int) - (x : Int)) ht2le ht.1 ht.2 (by omega))
          exact ⟨q, hq, Or.inr (Or.inr (Or.inl hqt))⟩
        · have ht_out := out_mod4 ((y : Int) - (x : Int)) s.tLo2 s.tHi2 2 ht2m0 ht2m1 hm2 ht
          obtain ⟨q, hq, hqs⟩ := exists_of_all_any_int _ s.queens diagS hS2
            (mem_prog4Band s.sLo2 s.sHi2 ((x : Int) + (y : Int)) hs2le (by omega) (by omega) (by omega))
          exact ⟨q, hq, Or.inr (Or.inr (Or.inr hqs))⟩
  }⟩

/-! ## The 50 independent even placements (`122 ≤ n ≤ 240`) -/

private def indepChunk0 : List IndepSpec := [
  ⟨122, 121, 121, [80, 26, 32, 114, 24, 54, 48, 62, 88, 38, 116, 78, 100, 86, 112, 118, 16, 98, 8, 14, 0, 110, 66, 60, 50, 44, 20, 106, 74, 10, 42, 72, 104, 52, 46, 76, 70, 64, 12, 18, 4, 40, 92, 6, 120, 94, 34, 22, 108, 30, 96, 90, 84, 2, 56, 102, 68, 58, 28, 82, 36], (-88), 88, 94, 146, (-22), 22, 28, 212⟩,
  ⟨124, 123, 123, [22, 38, 122, 90, 40, 74, 80, 94, 60, 34, 96, 110, 116, 18, 8, 2, 56, 30, 24, 86, 16, 102, 70, 118, 58, 106, 46, 14, 54, 44, 112, 10, 78, 68, 108, 76, 50, 64, 4, 52, 20, 100, 36, 98, 92, 72, 120, 114, 104, 6, 12, 26, 88, 62, 28, 42, 48, 82, 32, 0, 84, 66], (-92), 92, 98, 146, (-26), 26, 32, 212⟩,
  ⟨126, 125, 125, [46, 76, 30, 88, 22, 72, 42, 84, 54, 6, 106, 116, 26, 32, 38, 12, 110, 124, 2, 86, 90, 20, 68, 100, 114, 58, 96, 74, 60, 16, 44, 120, 80, 108, 64, 50, 62, 66, 10, 24, 56, 104, 34, 28, 122, 0, 14, 112, 4, 92, 98, 8, 18, 118, 70, 40, 82, 52, 102, 36, 94, 48, 78], (-24), 24, 30, 218, (-94), 94, 100, 148⟩,
  ⟨128, 127, 127, [40, 82, 30, 26, 122, 106, 84, 66, 108, 94, 88, 54, 36, 10, 64, 22, 120, 98, 12, 34, 124, 14, 0, 102, 58, 110, 16, 48, 8, 56, 74, 80, 46, 52, 70, 118, 78, 96, 50, 68, 24, 126, 112, 2, 92, 114, 28, 6, 104, 76, 116, 90, 72, 38, 32, 18, 60, 42, 20, 4, 100, 62, 44, 86], (-96), 96, 102, 150, (-26), 26, 32, 220⟩,
  ⟨130, 129, 129, [86, 92, 124, 52, 46, 104, 38, 88, 58, 28, 98, 16, 126, 4, 14, 32, 102, 0, 94, 120, 106, 64, 56, 62, 18, 54, 60, 78, 118, 108, 80, 116, 6, 12, 48, 20, 10, 50, 68, 74, 110, 66, 72, 34, 22, 8, 44, 128, 26, 96, 114, 84, 122, 112, 30, 100, 70, 40, 90, 24, 82, 76, 2, 36, 42], (-24), 24, 30, 226, (-94), 94, 100, 156⟩
]

private def indepChunk1 : List IndepSpec := [
  ⟨132, 131, 131, [8, 42, 104, 90, 76, 2, 100, 34, 64, 70, 36, 46, 12, 98, 24, 126, 108, 6, 92, 130, 120, 102, 20, 14, 78, 56, 62, 18, 82, 122, 16, 80, 86, 44, 50, 114, 58, 48, 112, 68, 74, 52, 116, 84, 28, 10, 0, 38, 124, 22, 4, 106, 32, 118, 110, 94, 60, 128, 96, 30, 72, 54, 40, 26, 88, 66], (-100), 100, 106, 154, (-30), 30, 36, 224⟩,
  ⟨134, 133, 133, [42, 104, 30, 76, 46, 64, 34, 16, 22, 48, 106, 40, 32, 108, 94, 120, 130, 44, 50, 132, 114, 8, 122, 62, 72, 82, 96, 4, 118, 54, 80, 74, 6, 112, 126, 58, 52, 78, 14, 128, 66, 36, 60, 70, 10, 124, 18, 0, 20, 88, 2, 12, 38, 24, 100, 92, 26, 84, 110, 116, 98, 68, 86, 56, 102, 28, 90], (-24), 24, 30, 234, (-102), 102, 108, 156⟩,
  ⟨136, 1, 1, [18, 102, 88, 38, 80, 90, 104, 110, 68, 94, 12, 34, 28, 70, 132, 118, 4, 98, 92, 22, 0, 6, 20, 26, 50, 72, 78, 60, 86, 126, 8, 14, 124, 52, 82, 10, 120, 84, 58, 48, 74, 56, 62, 76, 108, 114, 128, 134, 112, 42, 36, 130, 16, 2, 64, 106, 100, 122, 40, 116, 24, 30, 44, 54, 96, 46, 32, 66], (-104), 104, 114, 162, (-30), 30, 32, 236⟩,
  ⟨138, 137, 137, [100, 30, 40, 78, 48, 62, 24, 34, 80, 114, 104, 46, 92, 118, 12, 108, 136, 26, 116, 96, 42, 38, 120, 134, 4, 76, 70, 64, 8, 52, 82, 122, 50, 10, 36, 126, 86, 14, 54, 84, 128, 72, 66, 60, 132, 2, 16, 98, 94, 130, 20, 110, 68, 6, 124, 18, 44, 90, 32, 22, 56, 102, 112, 74, 88, 58, 28, 106, 0], (-104), 104, 110, 162, (-26), 26, 32, 240⟩,
  ⟨142, 31, 31, [12, 104, 94, 40, 30, 56, 66, 88, 102, 98, 62, 116, 10, 16, 126, 50, 138, 112, 18, 120, 34, 108, 6, 44, 22, 90, 114, 4, 80, 54, 68, 132, 92, 82, 26, 128, 42, 58, 48, 8, 72, 86, 60, 136, 76, 70, 118, 96, 134, 32, 106, 20, 122, 28, 2, 140, 14, 124, 130, 24, 0, 64, 38, 52, 74, 84, 110, 100, 46, 36, 78], (-28), 28, 34, 250, (-106), 106, 112, 168⟩
]

private def indepChunk2 : List IndepSpec := [
  ⟨148, 147, 147, [110, 24, 50, 32, 38, 124, 66, 76, 34, 68, 94, 12, 122, 128, 98, 44, 118, 140, 30, 4, 42, 120, 126, 74, 138, 144, 10, 16, 92, 0, 64, 40, 88, 132, 60, 90, 84, 62, 56, 86, 14, 58, 100, 82, 146, 54, 130, 136, 2, 8, 72, 20, 26, 104, 142, 116, 6, 28, 102, 48, 18, 106, 134, 52, 78, 112, 70, 80, 22, 108, 114, 96, 46, 36], (-28), 28, 34, 258, (-114), 114, 120, 172⟩,
  ⟨150, 149, 149, [146, 116, 42, 104, 50, 24, 122, 68, 62, 120, 30, 108, 74, 100, 10, 112, 34, 56, 6, 32, 110, 148, 18, 136, 126, 144, 2, 20, 84, 78, 72, 66, 88, 58, 52, 132, 14, 140, 134, 16, 96, 90, 60, 82, 76, 70, 64, 128, 102, 4, 22, 12, 130, 0, 8, 38, 142, 92, 114, 36, 138, 48, 54, 40, 118, 28, 86, 46, 26, 124, 98, 44, 106, 80, 94], (-28), 28, 34, 262, (-110), 114, 116, 180⟩,
  ⟨152, 1, 1, [50, 40, 58, 30, 102, 44, 22, 80, 148, 64, 26, 52, 122, 140, 114, 108, 54, 144, 34, 20, 146, 132, 126, 72, 150, 82, 38, 12, 32, 66, 134, 120, 76, 136, 88, 8, 56, 78, 104, 94, 142, 62, 14, 74, 60, 16, 84, 90, 138, 112, 68, 0, 46, 24, 18, 4, 130, 116, 6, 96, 42, 36, 10, 28, 98, 124, 86, 2, 70, 128, 106, 48, 118, 92, 110, 100], (-32), 32, 42, 266, (-114), 114, 124, 184⟩,
  ⟨154, 153, 153, [36, 58, 100, 34, 48, 78, 72, 102, 114, 26, 32, 98, 76, 142, 136, 46, 30, 146, 108, 42, 132, 22, 148, 2, 24, 18, 152, 84, 140, 64, 82, 112, 144, 92, 86, 56, 62, 138, 124, 14, 90, 96, 66, 60, 8, 38, 70, 88, 12, 68, 52, 134, 128, 150, 4, 130, 20, 110, 44, 6, 122, 106, 16, 10, 28, 54, 120, 126, 40, 50, 80, 74, 104, 118, 0, 94, 116], (-116), 116, 122, 182, (-30), 30, 36, 268⟩,
  ⟨156, 155, 155, [110, 52, 62, 142, 50, 24, 126, 48, 78, 72, 122, 112, 130, 96, 10, 128, 114, 8, 154, 36, 46, 4, 34, 132, 2, 20, 30, 148, 84, 136, 68, 74, 60, 140, 88, 56, 138, 90, 100, 54, 64, 16, 116, 66, 14, 94, 80, 86, 18, 70, 6, 124, 134, 152, 22, 120, 150, 108, 118, 0, 146, 40, 26, 144, 58, 98, 42, 32, 82, 76, 106, 28, 38, 104, 12, 92, 102, 44], (-32), 32, 34, 270, (-118), 118, 124, 184⟩
]

private def indepChunk3 : List IndepSpec := [
  ⟨158, 157, 157, [50, 104, 34, 48, 12, 76, 66, 128, 30, 44, 38, 132, 114, 100, 134, 148, 92, 40, 58, 84, 2, 124, 46, 36, 146, 16, 136, 74, 142, 152, 130, 70, 6, 90, 96, 102, 88, 62, 138, 156, 18, 94, 68, 54, 60, 20, 150, 86, 72, 4, 14, 82, 26, 140, 10, 120, 110, 32, 154, 64, 98, 116, 78, 8, 22, 56, 42, 24, 118, 112, 126, 28, 0, 80, 144, 108, 122, 52, 106], (-32), 32, 38, 274, (-118), 118, 124, 188⟩,
  ⟨164, 163, 163, [122, 16, 50, 124, 102, 36, 70, 128, 86, 96, 106, 4, 26, 152, 110, 104, 142, 132, 42, 48, 130, 0, 146, 24, 14, 156, 22, 82, 2, 8, 46, 94, 84, 28, 72, 62, 108, 98, 88, 12, 18, 144, 150, 74, 64, 54, 100, 90, 134, 78, 68, 118, 154, 160, 80, 140, 6, 148, 138, 44, 162, 32, 114, 120, 30, 20, 116, 52, 10, 136, 158, 56, 66, 76, 34, 92, 126, 60, 38, 112, 58, 40], (-36), 36, 42, 282, (-126), 126, 132, 192⟩,
  ⟨166, 165, 165, [46, 128, 34, 44, 50, 80, 24, 92, 78, 104, 42, 96, 18, 52, 126, 132, 138, 152, 158, 48, 58, 28, 134, 156, 142, 164, 2, 20, 54, 106, 76, 4, 124, 94, 14, 62, 154, 98, 108, 74, 100, 148, 64, 90, 56, 66, 10, 102, 150, 70, 82, 160, 88, 40, 110, 144, 162, 0, 22, 8, 30, 136, 16, 116, 6, 12, 26, 32, 38, 112, 146, 68, 122, 60, 86, 72, 140, 84, 114, 120, 130, 36, 118], (-32), 32, 38, 290, (-126), 126, 132, 196⟩,
  ⟨168, 167, 167, [116, 4, 60, 54, 44, 70, 136, 126, 68, 26, 88, 34, 144, 118, 92, 46, 16, 138, 164, 58, 0, 114, 152, 42, 24, 18, 128, 154, 86, 146, 162, 158, 36, 84, 102, 76, 156, 100, 62, 56, 160, 72, 94, 6, 110, 104, 66, 10, 90, 64, 82, 130, 8, 150, 20, 80, 12, 38, 148, 142, 124, 14, 52, 166, 108, 2, 28, 32, 134, 74, 48, 22, 132, 78, 140, 98, 40, 30, 96, 122, 112, 106, 120, 50], (-128), 128, 134, 198, (-34), 34, 40, 292⟩,
  ⟨170, 169, 169, [122, 88, 58, 40, 134, 60, 54, 84, 26, 20, 82, 52, 62, 158, 124, 144, 126, 48, 18, 12, 130, 98, 50, 164, 154, 28, 6, 136, 166, 160, 138, 94, 68, 78, 92, 168, 64, 132, 96, 152, 146, 66, 112, 102, 22, 16, 72, 36, 104, 70, 76, 90, 100, 74, 30, 8, 2, 32, 162, 140, 14, 4, 118, 56, 38, 156, 150, 120, 42, 24, 10, 44, 106, 116, 86, 148, 142, 0, 114, 108, 34, 128, 110, 80, 46], (-32), 32, 38, 298, (-130), 126, 132, 204⟩
]

private def indepChunk4 : List IndepSpec := [
  ⟨172, 171, 171, [10, 54, 132, 114, 140, 102, 32, 46, 112, 134, 88, 94, 28, 50, 0, 130, 144, 122, 64, 158, 52, 166, 128, 2, 152, 34, 44, 14, 8, 22, 86, 100, 78, 6, 98, 146, 16, 108, 74, 60, 160, 104, 20, 150, 66, 80, 110, 96, 62, 154, 24, 72, 164, 92, 70, 84, 106, 162, 156, 126, 136, 18, 168, 42, 4, 118, 12, 170, 48, 26, 40, 148, 120, 142, 76, 82, 36, 58, 124, 138, 68, 30, 56, 38, 116, 90], (-132), 132, 138, 202, (-38), 38, 44, 296⟩,
  ⟨174, 173, 173, [58, 112, 50, 32, 38, 52, 110, 104, 78, 84, 126, 136, 146, 152, 42, 48, 162, 56, 170, 4, 34, 40, 54, 164, 142, 0, 64, 118, 158, 144, 6, 24, 80, 98, 150, 90, 76, 102, 128, 156, 72, 106, 154, 160, 18, 66, 100, 16, 86, 70, 96, 82, 22, 74, 92, 148, 166, 28, 14, 44, 108, 172, 30, 8, 12, 132, 138, 168, 2, 116, 10, 124, 130, 20, 26, 36, 46, 88, 94, 68, 62, 120, 134, 140, 122, 60, 114], (-32), 32, 38, 306, (-134), 134, 140, 204⟩,
  ⟨180, 179, 179, [26, 42, 140, 118, 178, 54, 48, 146, 132, 98, 92, 106, 144, 150, 104, 134, 120, 50, 12, 18, 96, 142, 172, 154, 56, 2, 40, 22, 52, 30, 8, 158, 94, 100, 4, 10, 164, 68, 20, 116, 70, 64, 16, 88, 66, 112, 90, 162, 114, 108, 62, 76, 110, 14, 168, 174, 78, 84, 102, 170, 148, 126, 156, 138, 176, 122, 24, 6, 36, 152, 160, 166, 128, 58, 44, 74, 28, 34, 72, 86, 80, 46, 32, 130, 124, 0, 60, 38, 136, 82], (-136), 136, 142, 218, (-38), 38, 44, 312⟩,
  ⟨182, 181, 181, [42, 174, 74, 140, 66, 60, 46, 136, 90, 36, 82, 100, 22, 92, 54, 156, 18, 56, 148, 48, 154, 128, 50, 16, 178, 168, 146, 152, 10, 122, 142, 172, 166, 86, 76, 102, 84, 180, 72, 62, 116, 110, 30, 176, 112, 20, 68, 4, 150, 70, 64, 118, 108, 32, 96, 78, 104, 94, 14, 8, 38, 160, 170, 28, 34, 12, 2, 164, 130, 52, 26, 132, 106, 124, 162, 24, 126, 88, 158, 80, 98, 144, 58, 44, 134, 120, 114, 40, 6, 0, 138], (-36), 36, 42, 318, (-134), 134, 140, 220⟩,
  ⟨184, 183, 183, [22, 64, 50, 40, 110, 116, 38, 88, 130, 76, 86, 160, 150, 168, 34, 60, 126, 36, 46, 128, 174, 0, 166, 156, 30, 180, 134, 4, 42, 176, 120, 24, 10, 98, 154, 78, 170, 102, 92, 82, 58, 70, 108, 164, 68, 20, 162, 114, 18, 74, 112, 138, 100, 90, 80, 12, 104, 28, 84, 172, 158, 62, 6, 140, 178, 48, 2, 152, 26, 16, 182, 8, 54, 136, 146, 56, 122, 148, 14, 32, 124, 96, 106, 52, 94, 144, 66, 72, 142, 132, 118, 44], (-36), 36, 42, 322, (-142), 142, 148, 216⟩
]

private def indepChunk5 : List IndepSpec := [
  ⟨186, 185, 185, [166, 132, 118, 140, 58, 48, 82, 32, 142, 92, 122, 20, 38, 88, 70, 56, 130, 116, 154, 16, 10, 36, 108, 184, 134, 150, 162, 144, 46, 180, 14, 28, 6, 90, 80, 74, 100, 8, 182, 172, 26, 160, 120, 106, 72, 98, 124, 86, 112, 78, 64, 24, 158, 12, 76, 176, 84, 110, 104, 94, 178, 156, 170, 4, 138, 40, 22, 60, 50, 0, 34, 148, 174, 168, 30, 68, 54, 128, 114, 96, 146, 164, 62, 2, 42, 152, 102, 136, 126, 44, 66, 52, 18], (-36), 36, 42, 326, (-138), 138, 144, 224⟩,
  ⟨188, 187, 187, [120, 54, 60, 66, 144, 134, 128, 2, 92, 98, 108, 150, 136, 170, 160, 46, 124, 130, 30, 10, 48, 182, 8, 146, 44, 154, 28, 72, 12, 38, 0, 22, 172, 34, 82, 112, 106, 96, 86, 76, 118, 166, 156, 18, 24, 116, 122, 64, 70, 162, 168, 84, 20, 68, 110, 100, 90, 80, 74, 104, 152, 14, 164, 6, 148, 174, 180, 158, 32, 142, 40, 178, 4, 138, 176, 102, 56, 62, 140, 26, 16, 50, 36, 78, 88, 94, 184, 58, 52, 42, 186, 126, 132, 114], (-144), 144, 150, 222, (-42), 42, 48, 324⟩,
  ⟨190, 189, 189, [58, 140, 126, 148, 74, 156, 138, 184, 146, 128, 154, 104, 18, 112, 38, 16, 82, 152, 66, 132, 142, 8, 134, 64, 6, 28, 166, 52, 30, 12, 88, 0, 26, 144, 174, 86, 2, 20, 108, 98, 178, 70, 120, 78, 92, 164, 116, 4, 72, 24, 96, 110, 68, 118, 10, 90, 80, 168, 186, 102, 14, 94, 162, 188, 32, 176, 158, 136, 22, 160, 182, 124, 44, 180, 46, 56, 122, 36, 106, 172, 150, 76, 170, 84, 34, 60, 42, 54, 50, 100, 114, 40, 62, 48, 130], (-36), 36, 42, 334, (-142), 146, 148, 228⟩
]

private def indepChunk6 : List IndepSpec := [
  ⟨192, 191, 191, [30, 44, 126, 140, 54, 152, 184, 112, 34, 120, 82, 96, 130, 32, 174, 68, 42, 124, 58, 168, 150, 28, 46, 164, 134, 188, 178, 0, 138, 24, 154, 4, 14, 180, 88, 40, 104, 48, 92, 8, 84, 118, 76, 20, 100, 62, 116, 172, 18, 74, 128, 90, 170, 114, 72, 106, 182, 98, 142, 86, 160, 102, 10, 176, 186, 36, 166, 52, 190, 12, 2, 56, 26, 144, 162, 110, 22, 132, 66, 148, 122, 16, 158, 60, 94, 108, 70, 156, 78, 6, 38, 136, 50, 64, 146, 80], (-40), 40, 46, 334, (-146), 146, 152, 228⟩,
  ⟨194, 93, 101, [0, 64, 58, 48, 66, 148, 138, 36, 144, 96, 162, 132, 22, 52, 174, 80, 102, 68, 54, 124, 134, 28, 14, 152, 38, 44, 170, 188, 154, 160, 190, 184, 18, 86, 30, 106, 186, 90, 50, 110, 76, 122, 112, 142, 178, 78, 26, 12, 120, 74, 182, 168, 116, 16, 100, 82, 72, 118, 84, 192, 104, 8, 88, 164, 108, 176, 10, 4, 34, 40, 6, 24, 150, 156, 42, 180, 166, 60, 70, 140, 126, 92, 114, 20, 94, 172, 62, 32, 98, 2, 158, 56, 46, 128, 146, 136, 130], (-40), 40, 46, 342, (-146), 146, 152, 236⟩,
  ⟨196, 195, 195, [132, 40, 64, 54, 152, 46, 32, 134, 128, 110, 104, 98, 48, 166, 68, 58, 180, 186, 44, 142, 164, 10, 172, 2, 36, 102, 56, 38, 144, 194, 4, 170, 160, 182, 168, 6, 106, 124, 94, 26, 86, 80, 16, 72, 118, 112, 20, 120, 176, 18, 74, 174, 82, 76, 122, 178, 114, 108, 78, 100, 70, 88, 188, 116, 12, 34, 24, 190, 0, 50, 156, 138, 154, 158, 192, 22, 184, 30, 52, 150, 8, 14, 136, 126, 28, 146, 96, 90, 84, 66, 60, 162, 148, 42, 140, 130, 92, 62], (-152), 152, 158, 230, (-38), 38, 44, 344⟩
]

private def indepChunk7 : List IndepSpec := [
  ⟨198, 197, 197, [146, 56, 130, 80, 94, 144, 62, 30, 114, 28, 170, 104, 162, 96, 138, 48, 78, 164, 142, 158, 10, 20, 46, 136, 6, 44, 18, 196, 42, 160, 174, 180, 2, 188, 132, 12, 98, 106, 84, 40, 108, 86, 72, 122, 128, 24, 14, 70, 76, 192, 120, 126, 182, 172, 68, 74, 124, 110, 88, 156, 112, 90, 38, 184, 102, 8, 194, 16, 22, 36, 154, 0, 178, 152, 190, 60, 150, 176, 186, 64, 54, 32, 118, 148, 58, 100, 34, 92, 26, 168, 82, 166, 134, 52, 4, 116, 66, 140, 50], (-40), 40, 46, 346, (-150), 150, 156, 236⟩,
  ⟨200, 199, 199, [154, 72, 34, 48, 82, 136, 38, 128, 102, 152, 66, 24, 42, 168, 130, 180, 98, 164, 146, 158, 178, 188, 58, 80, 142, 12, 170, 60, 2, 36, 50, 184, 6, 16, 166, 8, 104, 90, 112, 106, 88, 122, 54, 74, 84, 172, 198, 4, 120, 176, 22, 78, 194, 0, 26, 114, 124, 134, 76, 110, 92, 86, 108, 94, 190, 32, 182, 192, 14, 148, 162, 196, 138, 28, 186, 56, 118, 140, 10, 20, 40, 52, 144, 100, 18, 68, 30, 156, 174, 132, 46, 96, 70, 160, 62, 116, 150, 64, 126, 44], (-40), 40, 46, 350, (-154), 154, 160, 236⟩,
  ⟨202, 201, 201, [200, 66, 132, 50, 148, 8, 164, 138, 48, 162, 112, 98, 64, 146, 24, 86, 16, 58, 72, 154, 100, 190, 140, 158, 56, 30, 160, 186, 44, 194, 0, 34, 12, 18, 168, 2, 94, 84, 110, 96, 118, 124, 172, 92, 74, 170, 196, 178, 122, 26, 130, 174, 78, 22, 4, 80, 126, 108, 28, 76, 82, 104, 90, 116, 106, 198, 32, 182, 188, 166, 70, 6, 156, 14, 40, 20, 144, 42, 60, 10, 180, 46, 128, 142, 184, 114, 176, 54, 136, 102, 88, 38, 152, 62, 36, 192, 52, 150, 68, 134, 120], (-152), 152, 158, 242, (-42), 42, 48, 352⟩
]

private def indepChunk8 : List IndepSpec := [
  ⟨204, 203, 203, [140, 130, 194, 138, 60, 158, 168, 56, 136, 82, 96, 166, 28, 50, 100, 134, 24, 74, 52, 58, 192, 6, 156, 14, 148, 98, 40, 26, 164, 154, 4, 186, 180, 202, 160, 2, 12, 30, 110, 116, 32, 108, 90, 170, 78, 88, 70, 76, 184, 84, 20, 182, 118, 18, 126, 132, 114, 124, 146, 112, 94, 80, 86, 92, 172, 190, 200, 42, 0, 22, 16, 198, 48, 38, 176, 162, 122, 54, 188, 46, 196, 10, 144, 150, 128, 178, 68, 102, 152, 174, 36, 106, 120, 66, 104, 34, 44, 142, 64, 8, 72, 62], (-156), 156, 162, 242, (-42), 42, 48, 356⟩,
  ⟨206, 205, 205, [150, 52, 62, 140, 134, 156, 46, 32, 138, 92, 58, 100, 110, 72, 42, 128, 186, 176, 126, 12, 198, 160, 164, 184, 38, 144, 10, 168, 50, 56, 30, 142, 170, 82, 14, 200, 2, 98, 116, 16, 22, 114, 96, 196, 80, 86, 26, 130, 68, 180, 120, 204, 84, 24, 136, 74, 178, 118, 124, 8, 108, 90, 102, 188, 88, 106, 202, 4, 190, 122, 34, 40, 174, 148, 154, 36, 194, 60, 166, 20, 182, 44, 6, 192, 78, 28, 18, 76, 162, 132, 94, 104, 146, 112, 66, 172, 158, 48, 70, 64, 0, 152, 54], (-40), 40, 46, 362, (-158), 158, 164, 244⟩,
  ⟨208, 207, 207, [72, 150, 46, 138, 48, 54, 156, 166, 108, 102, 32, 74, 184, 176, 64, 58, 28, 42, 136, 62, 196, 106, 168, 66, 0, 146, 172, 194, 24, 170, 44, 6, 124, 154, 204, 186, 180, 202, 8, 116, 86, 96, 114, 88, 192, 80, 16, 34, 130, 18, 122, 128, 78, 84, 188, 76, 94, 190, 126, 14, 118, 92, 110, 120, 90, 198, 4, 26, 20, 2, 52, 160, 200, 162, 36, 182, 12, 112, 60, 206, 140, 38, 100, 10, 144, 70, 164, 178, 148, 142, 30, 22, 132, 174, 104, 98, 40, 50, 152, 158, 68, 82, 56, 134], (-160), 160, 166, 246, (-42), 42, 48, 364⟩
]

private def indepChunk9 : List IndepSpec := [
  ⟨210, 209, 209, [4, 136, 150, 84, 50, 152, 160, 172, 70, 104, 126, 28, 54, 108, 42, 64, 78, 184, 26, 16, 142, 116, 198, 164, 146, 52, 14, 148, 170, 40, 190, 106, 174, 8, 206, 196, 46, 114, 6, 98, 128, 32, 22, 208, 112, 74, 120, 86, 30, 188, 132, 90, 140, 118, 76, 20, 178, 122, 88, 134, 96, 48, 186, 176, 92, 110, 202, 94, 162, 12, 2, 200, 34, 102, 18, 168, 38, 60, 194, 156, 62, 44, 10, 80, 66, 192, 182, 24, 130, 144, 166, 100, 154, 180, 82, 68, 138, 36, 0, 56, 158, 124, 58, 72, 204], (-44), 48, 50, 366, (-158), 158, 164, 252⟩,
  ⟨212, 211, 211, [50, 144, 62, 136, 70, 32, 200, 44, 110, 88, 142, 112, 58, 132, 146, 108, 178, 20, 162, 36, 198, 192, 206, 40, 182, 164, 150, 8, 210, 168, 34, 52, 26, 204, 2, 172, 30, 56, 22, 94, 104, 118, 96, 90, 80, 134, 124, 72, 14, 24, 128, 16, 84, 126, 194, 82, 186, 196, 156, 86, 76, 130, 120, 114, 92, 106, 116, 188, 154, 180, 38, 208, 6, 184, 158, 176, 42, 0, 202, 60, 46, 28, 170, 4, 18, 12, 174, 48, 190, 138, 102, 64, 78, 152, 98, 68, 122, 100, 166, 10, 54, 140, 74, 148, 66, 160], (-44), 44, 50, 370, (-162), 162, 168, 252⟩,
  ⟨214, 121, 213, [70, 140, 58, 132, 170, 56, 62, 40, 174, 32, 94, 112, 102, 64, 90, 176, 14, 152, 158, 68, 46, 208, 138, 12, 178, 52, 162, 66, 210, 164, 194, 212, 206, 44, 10, 28, 186, 8, 116, 16, 182, 126, 104, 114, 92, 188, 128, 78, 88, 130, 76, 20, 190, 106, 22, 192, 136, 82, 124, 134, 84, 24, 120, 98, 108, 86, 30, 122, 96, 204, 26, 184, 202, 168, 6, 0, 18, 48, 2, 148, 50, 160, 34, 200, 74, 4, 166, 144, 54, 60, 198, 36, 146, 196, 110, 100, 118, 180, 38, 172, 150, 156, 42, 80, 154, 72, 142], (-44), 44, 46, 382, (-166), 166, 172, 256⟩
]

private def indepChunk10 : List IndepSpec := [
  ⟨216, 215, 215, [10, 70, 206, 158, 48, 58, 72, 134, 140, 46, 112, 78, 164, 114, 108, 146, 160, 198, 192, 186, 172, 178, 64, 14, 4, 102, 60, 214, 32, 202, 44, 66, 52, 30, 176, 6, 20, 174, 180, 2, 118, 104, 98, 120, 90, 84, 204, 190, 138, 26, 126, 18, 86, 152, 62, 128, 196, 88, 188, 76, 24, 92, 130, 124, 94, 116, 110, 96, 212, 34, 40, 132, 208, 38, 184, 162, 148, 170, 12, 182, 0, 154, 194, 210, 200, 150, 36, 42, 28, 22, 16, 54, 68, 106, 100, 50, 136, 82, 168, 74, 80, 142, 156, 166, 56, 8, 144, 122], (-164), 164, 170, 258, (-46), 46, 52, 376⟩,
  ⟨218, 217, 217, [66, 136, 78, 152, 146, 40, 58, 156, 182, 168, 90, 112, 186, 32, 8, 144, 118, 92, 154, 16, 122, 56, 18, 172, 206, 68, 50, 178, 210, 180, 170, 52, 162, 12, 26, 102, 2, 126, 14, 28, 42, 4, 128, 216, 96, 106, 194, 130, 84, 192, 140, 74, 100, 82, 214, 134, 116, 142, 76, 24, 132, 86, 22, 110, 120, 0, 88, 212, 174, 188, 202, 108, 38, 114, 190, 204, 54, 164, 46, 36, 6, 196, 166, 148, 10, 44, 198, 160, 94, 200, 62, 124, 98, 72, 208, 184, 30, 104, 20, 48, 34, 60, 158, 176, 70, 64, 138, 80, 150], (-44), 44, 50, 382, (-166), 166, 172, 260⟩
]

private def indepChunk11 : List IndepSpec := [
  ⟨224, 223, 223, [168, 150, 64, 212, 76, 170, 144, 46, 172, 82, 66, 34, 120, 110, 80, 174, 204, 162, 148, 190, 24, 70, 8, 166, 68, 42, 108, 218, 164, 62, 184, 14, 40, 22, 28, 210, 0, 178, 192, 2, 216, 116, 94, 104, 126, 92, 36, 100, 138, 186, 86, 202, 134, 26, 16, 132, 90, 206, 196, 88, 20, 136, 98, 84, 122, 156, 130, 96, 118, 128, 106, 6, 220, 30, 44, 222, 12, 194, 200, 182, 208, 38, 160, 58, 4, 124, 180, 154, 56, 214, 152, 198, 32, 74, 60, 18, 48, 142, 112, 102, 188, 114, 140, 50, 176, 78, 52, 146, 10, 158, 72, 54], (-172), 172, 178, 266, (-46), 46, 52, 392⟩,
  ⟨226, 199, 1, [2, 60, 74, 84, 46, 76, 178, 168, 158, 124, 106, 96, 186, 108, 28, 164, 146, 172, 182, 64, 190, 212, 66, 220, 34, 8, 18, 184, 10, 56, 70, 12, 222, 72, 38, 52, 198, 176, 22, 16, 128, 200, 206, 110, 132, 126, 112, 134, 88, 82, 194, 90, 202, 196, 104, 78, 140, 224, 148, 122, 30, 24, 136, 32, 144, 138, 92, 114, 100, 94, 116, 20, 26, 98, 210, 204, 50, 0, 174, 188, 154, 4, 214, 156, 58, 216, 42, 208, 218, 192, 6, 160, 14, 36, 162, 44, 54, 80, 62, 170, 118, 40, 130, 120, 102, 68, 86, 48, 150, 180, 142, 152, 166], (-48), 48, 54, 398, (-174), 174, 180, 272⟩
]

private def indepChunk12 : List IndepSpec := [
  ⟨228, 227, 227, [18, 74, 168, 138, 72, 150, 80, 42, 108, 54, 44, 166, 176, 114, 196, 178, 84, 78, 16, 70, 56, 214, 40, 174, 224, 38, 160, 164, 64, 218, 0, 6, 104, 222, 180, 190, 32, 26, 192, 158, 216, 116, 98, 124, 212, 194, 94, 100, 106, 140, 130, 202, 28, 22, 82, 206, 134, 92, 20, 144, 204, 198, 24, 96, 86, 120, 126, 132, 90, 14, 102, 128, 110, 10, 68, 34, 200, 136, 36, 46, 4, 208, 220, 226, 8, 162, 62, 66, 188, 2, 52, 186, 12, 170, 156, 210, 148, 142, 48, 30, 112, 50, 60, 182, 172, 118, 184, 146, 76, 154, 88, 58, 152, 122], (-176), 176, 182, 270, (-46), 46, 52, 400⟩,
  ⟨230, 229, 229, [56, 86, 92, 74, 44, 186, 72, 138, 148, 50, 140, 170, 152, 118, 62, 194, 28, 114, 208, 78, 52, 158, 68, 206, 174, 218, 24, 162, 48, 6, 40, 46, 220, 210, 168, 164, 0, 226, 212, 124, 192, 108, 224, 38, 106, 128, 94, 116, 32, 84, 130, 96, 146, 30, 12, 214, 102, 26, 126, 14, 216, 198, 82, 132, 98, 144, 196, 112, 134, 100, 122, 190, 64, 120, 36, 104, 16, 2, 228, 202, 60, 18, 8, 182, 188, 222, 180, 66, 204, 10, 136, 22, 160, 70, 176, 150, 20, 54, 200, 34, 166, 110, 76, 58, 88, 178, 80, 90, 156, 42, 184, 154, 4, 142, 172], (-176), 176, 182, 274, (-46), 46, 52, 404⟩
]

private def indepChunk13 : List IndepSpec := [
  ⟨232, 231, 231, [34, 182, 148, 154, 72, 166, 60, 54, 184, 70, 112, 174, 100, 122, 152, 114, 24, 210, 16, 202, 68, 74, 164, 178, 36, 14, 8, 58, 40, 230, 128, 38, 168, 226, 180, 186, 200, 2, 150, 218, 188, 22, 220, 6, 32, 120, 94, 104, 142, 30, 106, 144, 90, 84, 134, 92, 212, 26, 204, 18, 138, 96, 146, 140, 86, 124, 98, 88, 126, 136, 110, 198, 224, 10, 208, 42, 12, 80, 228, 196, 44, 50, 4, 62, 192, 132, 0, 190, 172, 222, 216, 194, 52, 66, 156, 162, 28, 214, 20, 206, 116, 78, 108, 130, 56, 118, 160, 46, 176, 170, 64, 158, 76, 82, 48, 102], (-180), 180, 186, 274, (-46), 46, 52, 408⟩,
  ⟨234, 57, 233, [158, 64, 78, 156, 174, 60, 46, 176, 224, 196, 118, 128, 106, 120, 182, 144, 62, 28, 20, 164, 178, 152, 162, 192, 6, 180, 66, 188, 230, 32, 14, 232, 42, 48, 30, 72, 194, 4, 10, 220, 22, 130, 124, 98, 34, 110, 96, 16, 132, 88, 92, 146, 206, 138, 18, 24, 84, 90, 116, 142, 148, 208, 214, 94, 26, 86, 140, 150, 100, 216, 136, 122, 198, 134, 108, 102, 210, 12, 222, 228, 38, 160, 202, 184, 190, 0, 218, 200, 2, 44, 166, 52, 226, 40, 70, 80, 54, 68, 82, 204, 170, 212, 50, 112, 126, 104, 114, 36, 8, 56, 186, 172, 58, 76, 154, 168, 74], (-48), 48, 54, 414, (-178), 178, 184, 284⟩
]

private def indepChunk14 : List IndepSpec := [
  ⟨236, 235, 235, [18, 60, 178, 148, 166, 76, 190, 136, 50, 88, 34, 48, 74, 140, 66, 116, 26, 144, 154, 172, 70, 188, 226, 196, 202, 156, 30, 180, 218, 224, 162, 52, 234, 64, 6, 198, 54, 28, 2, 176, 112, 40, 222, 4, 100, 220, 132, 110, 42, 20, 96, 150, 128, 114, 152, 130, 22, 142, 210, 24, 92, 212, 104, 82, 120, 106, 84, 138, 214, 192, 124, 102, 14, 134, 230, 12, 194, 122, 58, 232, 206, 126, 36, 228, 170, 0, 182, 72, 10, 16, 216, 204, 78, 32, 38, 8, 46, 164, 62, 80, 90, 208, 118, 168, 94, 160, 186, 200, 146, 184, 98, 44, 158, 68, 86, 56, 174, 108], (-48), 48, 54, 414, (-182), 182, 188, 280⟩,
  ⟨240, 239, 239, [30, 84, 186, 56, 166, 160, 114, 80, 62, 136, 82, 184, 194, 28, 118, 208, 126, 24, 174, 204, 162, 48, 66, 180, 234, 16, 90, 200, 74, 232, 170, 8, 50, 196, 168, 224, 46, 0, 202, 20, 2, 40, 226, 134, 18, 122, 86, 130, 100, 106, 128, 142, 88, 94, 206, 216, 26, 228, 92, 98, 140, 146, 10, 212, 22, 32, 144, 150, 96, 110, 132, 138, 108, 190, 116, 220, 104, 12, 198, 236, 218, 36, 238, 192, 14, 70, 42, 188, 230, 68, 6, 164, 38, 148, 222, 4, 58, 172, 152, 76, 34, 64, 214, 112, 178, 120, 210, 44, 54, 156, 102, 176, 158, 124, 78, 72, 182, 52, 154, 60], (-48), 48, 54, 422, (-186), 186, 192, 284⟩
]

set_option maxRecDepth 2000 in
private theorem indepChunk0_ok : indepChunk0.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk1_ok : indepChunk1.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk2_ok : indepChunk2.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk3_ok : indepChunk3.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk4_ok : indepChunk4.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk5_ok : indepChunk5.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk6_ok : indepChunk6.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk7_ok : indepChunk7.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk8_ok : indepChunk8.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk9_ok : indepChunk9.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk10_ok : indepChunk10.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk11_ok : indepChunk11.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk12_ok : indepChunk12.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk13_ok : indepChunk13.all checkIndepSpec = true := by decide
set_option maxRecDepth 2000 in
private theorem indepChunk14_ok : indepChunk14.all checkIndepSpec = true := by decide

def indep50Specs : List IndepSpec :=
  indepChunk0 ++ indepChunk1 ++ indepChunk2 ++ indepChunk3 ++ indepChunk4 ++ indepChunk5 ++ indepChunk6 ++ indepChunk7 ++ indepChunk8 ++ indepChunk9 ++ indepChunk10 ++ indepChunk11 ++ indepChunk12 ++ indepChunk13 ++ indepChunk14

/-- The 50 even orders in `[122, 240]` certified here (all even orders in
`[122, 240]` except the 10 published/Neuhaus/Kong/238 orders). -/
def indep50Orders : List Nat :=
  [122, 124, 126, 128, 130, 132, 134, 136, 138, 142,
   148, 150, 152, 154, 156, 158, 164, 166, 168, 170,
   172, 174, 180, 182, 184, 186, 188, 190, 192, 194,
   196, 198, 200, 202, 204, 206, 208, 210, 212, 214,
   216, 218, 224, 226, 228, 230, 232, 234, 236, 240]

private theorem indep50Specs_ok : indep50Specs.all checkIndepSpec = true := by
  simp only [indep50Specs, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨indepChunk0_ok, indepChunk1_ok⟩, indepChunk2_ok⟩, indepChunk3_ok⟩, indepChunk4_ok⟩, indepChunk5_ok⟩, indepChunk6_ok⟩, indepChunk7_ok⟩, indepChunk8_ok⟩, indepChunk9_ok⟩, indepChunk10_ok⟩, indepChunk11_ok⟩, indepChunk12_ok⟩, indepChunk13_ok⟩, indepChunk14_ok⟩

private theorem indep50Orders_eq : indep50Specs.map IndepSpec.n = indep50Orders := by decide

/-- Every order `n ∈ indep50Orders` admits an independent `(n/2 + 1)`-queen cover. -/
theorem indep_covers_50 :
    ∀ n ∈ indep50Orders, ∃ D : DomSet n (n / 2 + 1), Independent D := by
  intro n hn
  rw [← indep50Orders_eq] at hn
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
  exact mkIndepCover s (List.all_eq_true.mp indep50Specs_ok s hs)

/-! ## Four odd-order optimal covers (`Q_201`, `Q_225`, `Q_229`, `Q_233`) -/

private def oddSpec201 : OddSpec :=
  ⟨201, [(0, 150), (2, 140), (4, 54), (6, 48), (8, 154), (10, 84), (12, 126), (14, 52), (16, 98), (18, 24), (20, 30), (22, 108), (24, 94), (26, 160), (28, 130), (30, 56), (32, 158), (34, 132), (36, 166), (38, 8), (40, 58), (42, 64), (44, 162), (46, 200), (48, 14), (50, 172), (52, 174), (54, 164), (56, 198), (58, 44), (60, 62), (62, 168), (64, 10), (66, 4), (68, 22), (70, 12), (72, 6), (74, 134), (76, 112), (78, 90), (80, 104), (82, 114), (84, 80), (86, 180), (88, 72), (90, 82), (92, 182), (94, 16), (96, 124), (98, 78), (100, 100), (102, 122), (104, 76), (106, 184), (108, 18), (110, 118), (112, 128), (114, 20), (116, 120), (118, 86), (120, 96), (122, 110), (124, 88), (126, 66), (128, 194), (130, 188), (132, 178), (134, 196), (136, 190), (138, 32), (140, 138), (142, 156), (144, 2), (146, 36), (148, 26), (150, 28), (152, 186), (154, 0), (156, 38), (158, 136), (160, 142), (162, 192), (164, 34), (166, 68), (168, 42), (170, 144), (172, 70), (174, 40), (176, 106), (178, 92), (180, 170), (182, 176), (184, 102), (186, 148), (188, 74), (190, 116), (192, 46), (194, 152), (196, 146), (198, 60), (200, 50)], (-36), 36, 42, 358, (-154), 154, 160, 240⟩

private def oddSpec225 : OddSpec :=
  ⟨225, [(0, 64), (2, 82), (4, 164), (6, 150), (8, 156), (10, 186), (12, 48), (14, 16), (16, 144), (18, 182), (20, 116), (22, 70), (24, 148), (26, 118), (28, 72), (30, 146), (32, 92), (34, 170), (36, 44), (38, 190), (40, 208), (42, 10), (44, 24), (46, 166), (48, 220), (50, 62), (52, 56), (54, 210), (56, 0), (58, 158), (60, 36), (62, 194), (64, 12), (66, 50), (68, 172), (70, 2), (72, 32), (74, 46), (76, 184), (78, 218), (80, 8), (82, 120), (84, 102), (86, 96), (88, 110), (90, 124), (92, 138), (94, 206), (96, 126), (98, 140), (100, 94), (102, 88), (104, 28), (106, 22), (108, 134), (110, 198), (112, 112), (114, 26), (116, 90), (118, 202), (120, 196), (122, 136), (124, 130), (126, 84), (128, 98), (130, 18), (132, 86), (134, 100), (136, 114), (138, 128), (140, 122), (142, 104), (144, 216), (146, 6), (148, 40), (150, 178), (152, 192), (154, 222), (156, 52), (158, 174), (160, 212), (162, 30), (164, 188), (166, 66), (168, 224), (170, 14), (172, 168), (174, 162), (176, 4), (178, 58), (180, 200), (182, 214), (184, 20), (186, 34), (188, 180), (190, 54), (192, 132), (194, 78), (196, 152), (198, 106), (200, 76), (202, 154), (204, 108), (206, 204), (208, 80), (210, 42), (212, 176), (214, 38), (216, 68), (218, 74), (220, 60), (222, 142), (224, 160)], (-176), 176, 182, 266, (-46), 46, 52, 396⟩

private def oddSpec229 : OddSpec :=
  ⟨229, [(0, 80), (2, 46), (4, 56), (6, 82), (8, 76), (10, 58), (12, 156), (14, 186), (16, 192), (18, 54), (20, 84), (22, 110), (24, 116), (26, 154), (28, 132), (30, 62), (32, 180), (34, 188), (36, 168), (38, 202), (40, 196), (42, 150), (44, 68), (46, 6), (48, 8), (50, 218), (52, 64), (54, 178), (56, 216), (58, 66), (60, 4), (62, 34), (64, 44), (66, 70), (68, 52), (70, 190), (72, 212), (74, 2), (76, 228), (78, 214), (80, 20), (82, 198), (84, 106), (86, 128), (88, 98), (90, 108), (92, 126), (94, 88), (96, 134), (98, 210), (100, 200), (102, 104), (104, 90), (106, 22), (108, 204), (110, 136), (112, 142), (114, 114), (116, 86), (118, 92), (120, 24), (122, 206), (124, 138), (126, 124), (128, 28), (130, 18), (132, 94), (134, 140), (136, 102), (138, 120), (140, 130), (142, 100), (144, 122), (146, 30), (148, 208), (150, 14), (152, 0), (154, 226), (156, 16), (158, 38), (160, 176), (162, 158), (164, 184), (166, 194), (168, 224), (170, 162), (172, 12), (174, 50), (176, 164), (178, 10), (180, 220), (182, 222), (184, 160), (186, 78), (188, 32), (190, 26), (192, 60), (194, 40), (196, 48), (198, 166), (200, 96), (202, 74), (204, 112), (206, 118), (208, 144), (210, 174), (212, 36), (214, 42), (216, 72), (218, 170), (220, 152), (222, 146), (224, 172), (226, 182), (228, 148)], (-176), 176, 182, 274, (-42), 42, 48, 408⟩

private def oddSpec233 : OddSpec :=
  ⟨233, [(0, 162), (2, 168), (4, 90), (6, 52), (8, 216), (10, 72), (12, 154), (14, 36), (16, 186), (18, 96), (20, 138), (22, 80), (24, 126), (26, 108), (28, 58), (30, 32), (32, 178), (34, 188), (36, 194), (38, 28), (40, 166), (42, 76), (44, 26), (46, 84), (48, 74), (50, 228), (52, 2), (54, 164), (56, 50), (58, 232), (60, 30), (62, 212), (64, 10), (66, 172), (68, 198), (70, 56), (72, 6), (74, 208), (76, 120), (78, 192), (80, 170), (82, 102), (84, 14), (86, 224), (88, 104), (90, 48), (92, 18), (94, 118), (96, 190), (98, 220), (100, 88), (102, 134), (104, 140), (106, 110), (108, 100), (110, 150), (112, 210), (114, 86), (116, 116), (118, 146), (120, 22), (122, 82), (124, 132), (126, 122), (128, 92), (130, 98), (132, 144), (134, 12), (136, 42), (138, 114), (140, 214), (142, 184), (144, 128), (146, 8), (148, 218), (150, 130), (152, 62), (154, 40), (156, 112), (158, 24), (160, 226), (162, 176), (164, 34), (166, 60), (168, 222), (170, 20), (172, 202), (174, 0), (176, 182), (178, 68), (180, 230), (182, 4), (184, 158), (186, 148), (188, 206), (190, 156), (192, 66), (194, 204), (196, 38), (198, 44), (200, 54), (202, 200), (204, 174), (206, 124), (208, 106), (210, 152), (212, 94), (214, 136), (216, 46), (218, 196), (220, 78), (222, 160), (224, 16), (226, 180), (228, 142), (230, 64), (232, 70)], (-44), 44, 50, 414, (-178), 178, 184, 280⟩

set_option maxRecDepth 2000 in
private theorem oddSpec201_ok : checkOddSpec oddSpec201 = true := by decide
theorem cover201_odd : Nonempty (DomSet 201 101) := mkOddCover oddSpec201 oddSpec201_ok

set_option maxRecDepth 2000 in
private theorem oddSpec225_ok : checkOddSpec oddSpec225 = true := by decide
theorem cover225_odd : Nonempty (DomSet 225 113) := mkOddCover oddSpec225 oddSpec225_ok

set_option maxRecDepth 2000 in
private theorem oddSpec229_ok : checkOddSpec oddSpec229 = true := by decide
theorem cover229_odd : Nonempty (DomSet 229 115) := mkOddCover oddSpec229 oddSpec229_ok

set_option maxRecDepth 2000 in
private theorem oddSpec233_ok : checkOddSpec oddSpec233 = true := by decide
theorem cover233_odd : Nonempty (DomSet 233 117) := mkOddCover oddSpec233 oddSpec233_ok

end HalfBound.SequenceWitnesses
