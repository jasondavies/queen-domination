/-
  QueenDom/OddOrthodoxPureCheckers.lean

  Formal verification (pure Lean 4 core, zero Mathlib, zero `sorry`, zero `native_decide`)
  of Priority 4 (Part 2):
    Executable moment checkers and complete soundness proofs for the three pure
    (zero-hole) orthodox profiles on `Q_(4m-1)`:
      1. `EE` (`eeExcluded_sound` for general `m ≥ 2`, plus `no_ee_q67_of_check`
         composing directly with `QueenDom.Q67Orthodox.no_q67_ee_candidate`),
      2. `OO_0` (`oo0Excluded_sound`),
      3. `EO_0` (`eo0Excluded_sound`).
-/

import QueenDom.BoardCore
import QueenDom.EvenOddlineMoments
import QueenDom.Q67Orthodox
import QueenDom.OddOrthodoxProfiles
import QueenDom.OddOrthodoxArith

namespace QueenDom.OddOrthodoxPureCheckers

open QueenDom.BoardCore
open QueenDom.EvenOddlineMoments
open QueenDom.OddOrthodoxProfiles
open QueenDom.OddOrthodoxArith

/-! ### Shared coordinate-moment helpers for `evenIdx m` and `oddIdx m` -/

theorem map_evenIdx_shift_perm (m : Nat) (hm : 1 ≤ m) :
    ((evenIdx m).map (fun (x : Nat) => (x : Int) - ((2 * m - 1 : Nat) : Int))).Perm
      (symList ((2 * m - 1 : Nat) : Int)) := by
  apply nodup_perm_of_equiv
  · exact nodup_map_of_inj (nodup_evenIdx m) (fun _ _ _ _ h => by omega)
  · exact nodup_symList _
  · intro z
    simp only [List.mem_map, mem_evenIdx_iff, symList]
    have hnn : ¬(((2 * m - 1 : Nat) : Int) < 0) := by omega
    simp only [hnn, ↓reduceIte, Int.toNat_natCast, mem_symListNat_iff]
    constructor
    · intro ⟨x, ⟨hx1, hx2⟩, hxz⟩; omega
    · intro ⟨hab, hpar⟩
      refine ⟨(z + ((2 * m - 1 : Nat) : Int)).toNat, ⟨by omega, by omega⟩, by omega⟩

theorem map_oddIdx_shift_perm (m : Nat) (hm : 1 ≤ m) :
    ((oddIdx m).map (fun (x : Nat) => (x : Int) - ((2 * m - 1 : Nat) : Int))).Perm
      (symList ((2 * m - 2 : Nat) : Int)) := by
  apply nodup_perm_of_equiv
  · exact nodup_map_of_inj (nodup_oddIdx m) (fun _ _ _ _ h => by omega)
  · exact nodup_symList _
  · intro z
    simp only [List.mem_map, mem_oddIdx_iff, symList]
    have hnn : ¬(((2 * m - 2 : Nat) : Int) < 0) := by omega
    simp only [hnn, ↓reduceIte, Int.toNat_natCast, mem_symListNat_iff]
    constructor
    · intro ⟨x, ⟨hx1, hx2⟩, hxz⟩; omega
    · intro ⟨hab, hpar⟩
      refine ⟨(z + ((2 * m - 1 : Nat) : Int)).toNat, ⟨by omega, by omega⟩, by omega⟩

theorem sumInt_evenIdx_shift (m : Nat) (hm : 1 ≤ m) :
    sumInt ((evenIdx m).map (fun (x : Nat) => (x : Int) - ((2 * m - 1 : Nat) : Int))) = 0 := by
  rw [sumInt_perm (map_evenIdx_shift_perm m hm), sumInt_symList]

theorem sumInt_oddIdx_shift (m : Nat) (hm : 1 ≤ m) :
    sumInt ((oddIdx m).map (fun (x : Nat) => (x : Int) - ((2 * m - 1 : Nat) : Int))) = 0 := by
  rw [sumInt_perm (map_oddIdx_shift_perm m hm), sumInt_symList]

theorem sumSqN_evenIdx_shift (m : Nat) (hm : 1 ≤ m) :
    sumSqN ((evenIdx m).map (fun (x : Nat) => (x : Int) - ((2 * m - 1 : Nat) : Int))) =
      symSumSqN ((2 * m - 1 : Nat) : Int) := by
  rw [sumSqN_perm (map_evenIdx_shift_perm m hm), sumSqN_symList]

theorem sumSqN_oddIdx_shift (m : Nat) (hm : 1 ≤ m) :
    sumSqN ((oddIdx m).map (fun (x : Nat) => (x : Int) - ((2 * m - 1 : Nat) : Int))) =
      symSumSqN ((2 * m - 2 : Nat) : Int) := by
  rw [sumSqN_perm (map_oddIdx_shift_perm m hm), sumSqN_symList]

/-- Diagonal-moment identity for shifted unscaled coordinates `(x - u, y - u)`. -/
theorem unscaled_diag_moments (u : Int) (qs : List Coord) :
    sumInt (qs.map (fun q => (q.2 : Int) - (q.1 : Int))) =
      sumInt (qs.map (fun q => (q.2 : Int) - u)) - sumInt (qs.map (fun q => (q.1 : Int) - u)) ∧
    sumInt (qs.map (fun q => (q.1 : Int) + (q.2 : Int) - 2 * u)) =
      sumInt (qs.map (fun q => (q.1 : Int) - u)) + sumInt (qs.map (fun q => (q.2 : Int) - u)) ∧
    sumSqN (qs.map (fun q => (q.2 : Int) - (q.1 : Int))) +
    sumSqN (qs.map (fun q => (q.1 : Int) + (q.2 : Int) - 2 * u)) =
      2 * sumSqN (qs.map (fun q => (q.1 : Int) - u)) +
      2 * sumSqN (qs.map (fun q => (q.2 : Int) - u)) := by
  induction qs with
  | nil => simp [sumInt, sumSqN, sumNat]
  | cons q t ih =>
    simp only [List.map_cons, sumInt, sumSqN, sumNat] at ih ⊢
    have ha := int_natAbs_sq ((q.1 : Int) - u)
    have hb := int_natAbs_sq ((q.2 : Int) - u)
    have hd := int_natAbs_sq ((q.2 : Int) - (q.1 : Int))
    have hs := int_natAbs_sq ((q.1 : Int) + (q.2 : Int) - 2 * u)
    have hid := sq_diag_identity ((q.1 : Int) - u) ((q.2 : Int) - u)
    have h1 : ((q.2 : Int) - u) - ((q.1 : Int) - u) = (q.2 : Int) - (q.1 : Int) := by omega
    have h2 : ((q.1 : Int) - u) + ((q.2 : Int) - u) = (q.1 : Int) + (q.2 : Int) - 2 * u := by omega
    rw [h1, h2] at hid
    refine ⟨by omega, by omega, by omega⟩

/-- Diagonal-moment identity for halved coordinates `(x - y)/2` and `(x + y - 2u)/2`
    whenever `x, y` have the same parity for every queen in `qs`. -/
theorem scaled_diag_moments (u : Int) (qs : List Coord)
    (hpar : ∀ q ∈ qs, (q.1 : Int) % 2 = (q.2 : Int) % 2) :
    2 * sumInt (qs.map (fun q => ((q.1 : Int) - (q.2 : Int)) / 2)) =
      sumInt (qs.map (fun q => (q.1 : Int) - u)) - sumInt (qs.map (fun q => (q.2 : Int) - u)) ∧
    2 * sumInt (qs.map (fun q => ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)) =
      sumInt (qs.map (fun q => (q.1 : Int) - u)) + sumInt (qs.map (fun q => (q.2 : Int) - u)) ∧
    2 * (sumSqN (qs.map (fun q => ((q.1 : Int) - (q.2 : Int)) / 2)) +
         sumSqN (qs.map (fun q => ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2))) =
      sumSqN (qs.map (fun q => (q.1 : Int) - u)) +
      sumSqN (qs.map (fun q => (q.2 : Int) - u)) := by
  induction qs with
  | nil => simp [sumInt, sumSqN, sumNat]
  | cons q t ih =>
    have hq := hpar q (List.mem_cons_self ..)
    have ih' := ih (fun p hp => hpar p (List.mem_cons_of_mem q hp))
    simp only [List.map_cons, sumInt, sumSqN, sumNat] at ih' ⊢
    let d : Int := ((q.1 : Int) - (q.2 : Int)) / 2
    let s : Int := ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2
    have hd2 : 2 * d = (q.1 : Int) - (q.2 : Int) := by dsimp only [d]; omega
    have hs2 : 2 * s = (q.1 : Int) + (q.2 : Int) - 2 * u := by dsimp only [s]; omega
    have h4d : 4 * (d * d) = (2 * d) * (2 * d) := by grind
    have h4s : 4 * (s * s) = (2 * s) * (2 * s) := by grind
    have hid := sq_diag_identity ((q.2 : Int) - u) ((q.1 : Int) - u)
    have h1 : ((q.1 : Int) - u) - ((q.2 : Int) - u) = 2 * d := by omega
    have h2 : ((q.2 : Int) - u) + ((q.1 : Int) - u) = 2 * s := by omega
    rw [h1, h2] at hid
    have ha := int_natAbs_sq ((q.1 : Int) - u)
    have hb := int_natAbs_sq ((q.2 : Int) - u)
    have hda := int_natAbs_sq d
    have hsa := int_natAbs_sq s
    dsimp only [d, s] at h4d h4s hid hda hsa hd2 hs2
    refine ⟨by omega, by omega, by omega⟩

/-- Helper: counting filter lengths when `f q ≠ g q` (opposite booleans) for all `q ∈ qs`. -/
theorem filter_map_add_eq_length {α β γ : Type} (qs : List α) (f : α → β) (g : α → γ)
    (pf : β → Bool) (pg : γ → Bool)
    (hcompl : ∀ q ∈ qs, pf (f q) = !(pg (g q))) :
    ((qs.map f).filter pf).length + ((qs.map g).filter pg).length = qs.length := by
  induction qs with
  | nil => rfl
  | cons q t ih =>
    have hq := hcompl q (List.mem_cons_self ..)
    have ih' := ih (fun p hp => hcompl p (List.mem_cons_of_mem q hp))
    simp only [List.map_cons, List.filter_cons, List.length_cons]
    cases hg : pg (g q) <;> simp [hq, hg] <;> omega

/-! ### Profile 1: `EE` checker & soundness (general `m` and `Q_67` bridge) -/

def eeRad0 (m : Nat) : List Nat :=
  (List.range (m + 1)).map (fun i => 2 * i)

def eeRad1 (m : Nat) : List Nat :=
  (List.range m).map (fun i => 2 * i + 1)

def eeExcluded (m : Nat) : Bool :=
  let k := 2 * m
  let ext := 2 * m - 1
  let targetSq := symSumSqN (ext : Int)
  (eeRad0 m).all fun r0 =>
    let dMax0 := maxWithPar ((r0 : Int) - 1) 0
    let sMax0 := maxWithPar (((2 * m - 2 : Nat) : Int) - (r0 : Int)) 0
    let nd0 := symCountN dMax0
    let ns0 := symCountN sMax0
    if nd0 + ns0 > k then true
    else
      let sl0 := k - nd0 - ns0
      let sq0 := symSumSqN dMax0 + symSumSqN sMax0
      (eeRad1 m).all fun r1 =>
        let dMax1 := maxWithPar ((r1 : Int) - 1) 1
        let sMax1 := maxWithPar (((2 * m - 2 : Nat) : Int) - (r1 : Int)) 1
        let nd1 := symCountN dMax1
        let ns1 := symCountN sMax1
        if nd1 + ns1 > k || nd0 + nd1 > k || ns0 + ns1 > k then true
        else
          let sl1 := k - nd1 - ns1
          let sqSum := sq0 + symSumSqN dMax1 + symSumSqN sMax1
          if sqSum > targetSq then true
          else
            let remD := k - nd0 - nd1
            let remS := k - ns0 - ns1
            let need2 := targetSq - sqSum
            if need2 > (remD + remS) * (ext * ext) then true
            else
              (List.range (min sl0 remD + 1)).all fun rD0 =>
                let rS0 := sl0 - rD0
                let rD1 := remD - rD0
                let rS1 := remS - rS0
                if rD1 + rS1 != sl1 || rS0 > remS then true
                else if rD1 % 2 != 0 || rS1 % 2 != 0 then true
                else
                  let pD := List.replicate rD0 0 ++ List.replicate rD1 1
                  let pS := List.replicate rS0 0 ++ List.replicate rS1 1
                  !existsPairVecN ext remD 0 need2 remS 0 pD pS

/-- Exact `Q_67` `EE` candidate checker: verifies every moment-compatible `EE` multiset pair
    on `Q_67` (`m = 17`) is a permutation of `(q67D0, q67S0)` or `(q67S0, q67D0)`. -/
def eeQ67OnlyCandidates : Bool :=
  let m : Nat := 17
  let k : Nat := 34
  let ext : Nat := 33
  let targetSq := symSumSqN (ext : Int)
  (eeRad0 m).all fun r0 =>
    let dMax0 := maxWithPar ((r0 : Int) - 1) 0
    let sMax0 := maxWithPar (((2 * m - 2 : Nat) : Int) - (r0 : Int)) 0
    let nd0 := symCountN dMax0
    let ns0 := symCountN sMax0
    if nd0 + ns0 > k then true
    else
      let sl0 := k - nd0 - ns0
      let sq0 := symSumSqN dMax0 + symSumSqN sMax0
      (eeRad1 m).all fun r1 =>
        let dMax1 := maxWithPar ((r1 : Int) - 1) 1
        let sMax1 := maxWithPar (((2 * m - 2 : Nat) : Int) - (r1 : Int)) 1
        let nd1 := symCountN dMax1
        let ns1 := symCountN sMax1
        if nd1 + ns1 > k || nd0 + nd1 > k || ns0 + ns1 > k then true
        else
          let sl1 := k - nd1 - ns1
          let sqSum := sq0 + symSumSqN dMax1 + symSumSqN sMax1
          if sqSum > targetSq then true
          else
            let remD := k - nd0 - nd1
            let remS := k - ns0 - ns1
            let need2 := targetSq - sqSum
            if need2 > (remD + remS) * (ext * ext) then true
            else
              let dBase := symList dMax0 ++ symList dMax1
              let sBase := symList sMax0 ++ symList sMax1
              let okPair (dEx sEx : List Int) : Bool :=
                let ds := sortInt (dEx ++ dBase)
                let ss := sortInt (sEx ++ sBase)
                (ds == Q67Orthodox.q67D0 && ss == Q67Orthodox.q67S0) ||
                (ds == Q67Orthodox.q67S0 && ss == Q67Orthodox.q67D0)
              (List.range (min sl0 remD + 1)).all fun rD0 =>
                let rS0 := sl0 - rD0
                let rD1 := remD - rD0
                let rS1 := remS - rS0
                if rD1 + rS1 != sl1 || rS0 > remS then true
                else if rD1 % 2 != 0 || rS1 % 2 != 0 then true
                else
                  let pD := List.replicate rD0 0 ++ List.replicate rD1 1
                  let pS := List.replicate rS0 0 ++ List.replicate rS1 1
                  !existsBadPairVec ext okPair ([] : List Int) remD (0 : Int) need2 remS (0 : Int) pD pS

/-- Shared structural extraction for any `EE` cover on `Q_(4m-1)` (`m ≥ 2`). -/
theorem ee_extract {m : Nat} (hm : 2 ≤ m)
    (D : DomSet (4 * m - 1) (2 * m))
    (hX : (D.queens.map Prod.fst).Perm (evenIdx m))
    (hY : (D.queens.map Prod.snd).Perm (evenIdx m)) :
    let u : Int := ((2 * m - 1 : Nat) : Int)
    let T := D.queens.map (fun q => ((q.1 : Int) - (q.2 : Int)) / 2)
    let S := D.queens.map (fun q => ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)
    ∃ r0 ∈ eeRad0 m, ∃ r1 ∈ eeRad1 m,
      let dMax0 := maxWithPar ((r0 : Int) - 1) 0
      let sMax0 := maxWithPar (((2 * m - 2 : Nat) : Int) - (r0 : Int)) 0
      let dMax1 := maxWithPar ((r1 : Int) - 1) 1
      let sMax1 := maxWithPar (((2 * m - 2 : Nat) : Int) - (r1 : Int)) 1
      ∃ dEx0 dEx1 sEx0 sEx1 : List Int,
        T.Perm ((symList dMax0 ++ symList dMax1) ++ (dEx0 ++ dEx1)) ∧
        S.Perm ((symList sMax0 ++ symList sMax1) ++ (sEx0 ++ sEx1)) ∧
        symCountN dMax0 + symCountN sMax0 + dEx0.length + sEx0.length = 2 * m ∧
        symCountN dMax1 + symCountN sMax1 + dEx1.length + sEx1.length = 2 * m ∧
        (∀ x ∈ dEx0, x.natAbs ≤ 2 * m - 1 ∧ x.natAbs % 2 = 0) ∧
        (∀ x ∈ dEx1, x.natAbs ≤ 2 * m - 1 ∧ x.natAbs % 2 = 1) ∧
        (∀ y ∈ sEx0, y.natAbs ≤ 2 * m - 1 ∧ y.natAbs % 2 = 0) ∧
        (∀ y ∈ sEx1, y.natAbs ≤ 2 * m - 1 ∧ y.natAbs % 2 = 1) ∧
        sumInt (dEx0 ++ dEx1) = 0 ∧
        sumInt (sEx0 ++ sEx1) = 0 ∧
        symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1 +
          sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) = symSumSqN ((2 * m - 1 : Nat) : Int) := by
  let u : Int := ((2 * m - 1 : Nat) : Int)
  let T := D.queens.map (fun q => ((q.1 : Int) - (q.2 : Int)) / 2)
  let S := D.queens.map (fun q => ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)
  have hq_ev : ∀ q ∈ D.queens, q.1 < 4 * m - 1 ∧ q.1 % 2 = 0 ∧ q.2 < 4 * m - 1 ∧ q.2 % 2 = 0 := by
    intro q hq
    have hx := mem_evenIdx_iff.mp (hX.subset (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have hy := mem_evenIdx_iff.mp (hY.subset (List.mem_map.mpr ⟨q, hq, rfl⟩))
    exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  have hodd_emptyC : ∀ x < 4 * m - 1, x % 2 = 1 → ¬ occCol D x := by
    intro x _ hodd ⟨q, hq, hqx⟩; have := hq_ev q hq; omega
  have hodd_emptyR : ∀ y < 4 * m - 1, y % 2 = 1 → ¬ occRow D y := by
    intro y _ hodd ⟨q, hq, hqy⟩; have := hq_ev q hq; omega
  -- Moments of `T` and `S`:
  have hmom := scaled_diag_moments u D.queens (fun q hq => by have := hq_ev q hq; omega)
  have hX1 : sumInt (D.queens.map (fun q => (q.1 : Int) - u)) = 0 := by
    have h1 : D.queens.map (fun q => (q.1 : Int) - u) =
        (D.queens.map Prod.fst).map (fun (x : Nat) => (x : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumInt_perm (hX.map _)]; exact sumInt_evenIdx_shift m (by omega)
  have hY1 : sumInt (D.queens.map (fun q => (q.2 : Int) - u)) = 0 := by
    have h1 : D.queens.map (fun q => (q.2 : Int) - u) =
        (D.queens.map Prod.snd).map (fun (y : Nat) => (y : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumInt_perm (hY.map _)]; exact sumInt_evenIdx_shift m (by omega)
  have hX2 : sumSqN (D.queens.map (fun q => (q.1 : Int) - u)) = symSumSqN u := by
    have h1 : D.queens.map (fun q => (q.1 : Int) - u) =
        (D.queens.map Prod.fst).map (fun (x : Nat) => (x : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumSqN_perm (hX.map _)]; exact sumSqN_evenIdx_shift m (by omega)
  have hY2 : sumSqN (D.queens.map (fun q => (q.2 : Int) - u)) = symSumSqN u := by
    have h1 : D.queens.map (fun q => (q.2 : Int) - u) =
        (D.queens.map Prod.snd).map (fun (y : Nat) => (y : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumSqN_perm (hY.map _)]; exact sumSqN_evenIdx_shift m (by omega)
  have hT_sum : sumInt T = 0 := by dsimp only [T]; omega
  have hS_sum : sumInt S = 0 := by dsimp only [S]; omega
  have hTS_sq : sumSqN T + sumSqN S = symSumSqN u := by dsimp only [T, S]; omega
  -- Range bounds on `T` and `S`:
  have hT_bnd : ∀ d ∈ T, d.natAbs ≤ 2 * m - 1 := by
    intro d hd; rw [List.mem_map] at hd; match hd with
    | ⟨q, hq, hqd⟩ => have := hq_ev q hq; subst hqd; omega
  have hS_bnd : ∀ s ∈ S, s.natAbs ≤ 2 * m - 1 := by
    intro s hs; rw [List.mem_map] at hs; match hs with
    | ⟨q, hq, hqs⟩ => have := hq_ev q hq; subst hqs; omega
  -- Parity split: for every queen, `d` even ↔ `s` odd!
  let T0 := T.filter (fun x => x.natAbs % 2 == 0)
  let T1 := T.filter (fun x => x.natAbs % 2 == 1)
  let S0 := S.filter (fun x => x.natAbs % 2 == 0)
  let S1 := S.filter (fun x => x.natAbs % 2 == 1)
  have hTS0_len : T0.length + S0.length = 2 * m := by
    have h := filter_map_add_eq_length D.queens
      (fun q => ((q.1 : Int) - (q.2 : Int)) / 2)
      (fun q => ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)
      (fun x => x.natAbs % 2 == 0) (fun x => x.natAbs % 2 == 0)
      (fun q hq => by
        have := hq_ev q hq
        have hsum_odd : ((((q.1 : Int) - (q.2 : Int)) / 2) +
            (((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)).natAbs % 2 = 1 := by omega
        by_cases h0 : (((q.1 : Int) - (q.2 : Int)) / 2).natAbs % 2 = 0
        · have h1 : (((q.1 : Int) + (q.2 : Int) - 2 * u) / 2).natAbs % 2 = 1 := by omega
          simp [h0, h1]
        · have h1 : (((q.1 : Int) + (q.2 : Int) - 2 * u) / 2).natAbs % 2 = 0 := by omega
          simp [h0, h1])
    rw [D.card] at h; exact h
  have hTS1_len : T1.length + S1.length = 2 * m := by
    have hT := (perm_partition_mod2 T).1.length_eq
    have hS := (perm_partition_mod2 S).1.length_eq
    rw [List.length_append] at hT hS
    have hTl : T.length = 2 * m := by simp [T, D.card]
    have hSl : S.length = 2 * m := by simp [S, D.card]
    dsimp only [T0, T1, S0, S1] at hTS0_len ⊢; omega
  -- Minimal missing radii `r0 ∈ eeRad0 m`, `r1 ∈ eeRad1 m`:
  let P (r : Nat) : Prop := (r > 2 * m - 2) ∨ ((r : Int) ∉ T) ∨ (-(r : Int) ∉ T)
  have hex0 : ∃ r ∈ eeRad0 m, P r := by
    refine ⟨2 * m, ?_, Or.inl (by omega)⟩
    simp only [eeRad0, List.mem_map, List.mem_range]; exact ⟨m, by omega, rfl⟩
  have hex1 : ∃ r ∈ eeRad1 m, P r := by
    refine ⟨2 * m - 1, ?_, Or.inl (by omega)⟩
    simp only [eeRad1, List.mem_map, List.mem_range]; exact ⟨m - 1, by omega, by omega⟩
  match exists_min_in_list P (eeRad0 m) hex0, exists_min_in_list P (eeRad1 m) hex1 with
  | ⟨r0, hr0_mem, hr0_P, hr0_min⟩, ⟨r1, hr1_mem, hr1_P, hr1_min⟩ =>
    have hr0_ev : r0 % 2 = 0 ∧ r0 ≤ 2 * m := by
      simp only [eeRad0, List.mem_map, List.mem_range] at hr0_mem
      match hr0_mem with | ⟨i, hi, hi'⟩ => omega
    have hr1_od : r1 % 2 = 1 ∧ r1 ≤ 2 * m - 1 := by
      simp only [eeRad1, List.mem_map, List.mem_range] at hr1_mem
      match hr1_mem with | ⟨i, hi, hi'⟩ => omega
    let dMax0 := maxWithPar ((r0 : Int) - 1) 0
    let sMax0 := maxWithPar (((2 * m - 2 : Nat) : Int) - (r0 : Int)) 0
    let dMax1 := maxWithPar ((r1 : Int) - 1) 1
    let sMax1 := maxWithPar (((2 * m - 2 : Nat) : Int) - (r1 : Int)) 1
    -- `symList dMax0 ⊆ T0` and `symList dMax1 ⊆ T1`:
    have hd0_sub : ∀ d ∈ symList dMax0, d ∈ T0 := by
      intro d hd
      have hprop := (maxWithPar_props ((r0 : Int) - 1) 0 (Or.inl rfl)).2.1 d |>.mp hd
      have hr_mem : d.natAbs ∈ eeRad0 m := by
        simp only [eeRad0, List.mem_map, List.mem_range]
        exact ⟨d.natAbs / 2, by omega, by omega⟩
      have hnotP := hr0_min d.natAbs hr_mem (by omega)
      have hpos : (d.natAbs : Int) ∈ T := Classical.byContradiction fun h => hnotP (Or.inr (Or.inl h))
      have hneg : -(d.natAbs : Int) ∈ T := Classical.byContradiction fun h => hnotP (Or.inr (Or.inr h))
      have hdT : d ∈ T := by
        by_cases hge : 0 ≤ d
        · have : (d.natAbs : Int) = d := by omega
          exact this ▸ hpos
        · have : -(d.natAbs : Int) = d := by omega
          exact this ▸ hneg
      simp only [T0, List.mem_filter, beq_iff_eq]; exact ⟨hdT, hprop.2.2⟩
    have hd1_sub : ∀ d ∈ symList dMax1, d ∈ T1 := by
      intro d hd
      have hprop := (maxWithPar_props ((r1 : Int) - 1) 1 (Or.inr rfl)).2.1 d |>.mp hd
      have hr_mem : d.natAbs ∈ eeRad1 m := by
        simp only [eeRad1, List.mem_map, List.mem_range]
        exact ⟨d.natAbs / 2, by omega, by omega⟩
      have hnotP := hr1_min d.natAbs hr_mem (by omega)
      have hpos : (d.natAbs : Int) ∈ T := Classical.byContradiction fun h => hnotP (Or.inr (Or.inl h))
      have hneg : -(d.natAbs : Int) ∈ T := Classical.byContradiction fun h => hnotP (Or.inr (Or.inr h))
      have hdT : d ∈ T := by
        by_cases hge : 0 ≤ d
        · have : (d.natAbs : Int) = d := by omega
          exact this ▸ hpos
        · have : -(d.natAbs : Int) = d := by omega
          exact this ▸ hneg
      simp only [T1, List.mem_filter, beq_iff_eq]; exact ⟨hdT, hprop.2.2⟩
    -- Helper for `S`: if `P r` and `s.natAbs ≤ (2m - 2) - r` with `s.natAbs % 2 = r % 2`, then `s ∈ S`!
    have hforceS : ∀ (r : Nat) (s : Int), P r → (r : Int) ≤ ((2 * m - 2 : Nat) : Int) →
        s.natAbs ≤ (2 * m - 2) - r → s.natAbs % 2 = r % 2 → s ∈ S := by
      intro r s hPr hr_le hs_le hs_par
      have hmiss : (r : Int) ∉ T ∨ -(r : Int) ∉ T := by
        cases hPr with | inl hgt => omega | inr h => exact h
      let x : Nat := (u + s + (r : Int)).toNat
      let y : Nat := (u + s - (r : Int)).toNat
      have hx_b : x < 4 * m - 1 ∧ x % 2 = 1 := by omega
      have hy_b : y < 4 * m - 1 ∧ y % 2 = 1 := by omega
      have hxy_diff : ((x : Int) - (y : Int)) / 2 = (r : Int) := by omega
      have hxy_sum : ((x : Int) + (y : Int) - 2 * u) / 2 = s := by omega
      cases hmiss with
      | inl hno_pos =>
        have hcov := empty_intersection_diag_covered D hx_b.1 hy_b.1
          (hodd_emptyC x hx_b.1 hx_b.2) (hodd_emptyR y hy_b.1 hy_b.2)
        cases hcov with
        | inl hT =>
          match hT with
          | ⟨q, hq, hqt⟩ =>
            have := hq_ev q hq
            have hdq : ((q.1 : Int) - (q.2 : Int)) / 2 = (r : Int) := by unfold diagT at hqt; omega
            exact absurd (List.mem_map.mpr ⟨q, hq, hdq⟩) hno_pos
        | inr hS =>
          match hS with
          | ⟨q, hq, hqs⟩ =>
            have := hq_ev q hq
            have hsq : ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2 = s := by unfold diagS at hqs; omega
            exact List.mem_map.mpr ⟨q, hq, hsq⟩
      | inr hno_neg =>
        have hcov := empty_intersection_diag_covered D hy_b.1 hx_b.1
          (hodd_emptyC y hy_b.1 hy_b.2) (hodd_emptyR x hx_b.1 hx_b.2)
        cases hcov with
        | inl hT =>
          match hT with
          | ⟨q, hq, hqt⟩ =>
            have := hq_ev q hq
            have hdq : ((q.1 : Int) - (q.2 : Int)) / 2 = -(r : Int) := by unfold diagT at hqt; omega
            exact absurd (List.mem_map.mpr ⟨q, hq, hdq⟩) hno_neg
        | inr hS =>
          match hS with
          | ⟨q, hq, hqs⟩ =>
            have := hq_ev q hq
            have hsq : ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2 = s := by unfold diagS at hqs; omega
            exact List.mem_map.mpr ⟨q, hq, hsq⟩
    have hs0_sub : ∀ s ∈ symList sMax0, s ∈ S0 := by
      intro s hs
      have hprop := (maxWithPar_props (((2 * m - 2 : Nat) : Int) - (r0 : Int)) 0 (Or.inl rfl)).2.1 s |>.mp hs
      have hsS := hforceS r0 s hr0_P (by omega) (by omega) (by omega)
      simp only [S0, List.mem_filter, beq_iff_eq]; exact ⟨hsS, hprop.2.2⟩
    have hs1_sub : ∀ s ∈ symList sMax1, s ∈ S1 := by
      intro s hs
      have hprop := (maxWithPar_props (((2 * m - 2 : Nat) : Int) - (r1 : Int)) 1 (Or.inr rfl)).2.1 s |>.mp hs
      have hsS := hforceS r1 s hr1_P (by omega) (by omega) (by omega)
      simp only [S1, List.mem_filter, beq_iff_eq]; exact ⟨hsS, hprop.2.2⟩
    -- Decompose `T0, T1, S0, S1`:
    match exists_perm_append_of_nodup_subset (nodup_symList dMax0) hd0_sub,
          exists_perm_append_of_nodup_subset (nodup_symList dMax1) hd1_sub,
          exists_perm_append_of_nodup_subset (nodup_symList sMax0) hs0_sub,
          exists_perm_append_of_nodup_subset (nodup_symList sMax1) hs1_sub with
    | ⟨dEx0, hpd0⟩, ⟨dEx1, hpd1⟩, ⟨sEx0, hps0⟩, ⟨sEx1, hps1⟩ =>
      have hpermT : T.Perm ((symList dMax0 ++ symList dMax1) ++ (dEx0 ++ dEx1)) := by
        have h1 := (perm_partition_mod2 T).1
        have h2 : (T0 ++ T1).Perm ((symList dMax0 ++ dEx0) ++ (symList dMax1 ++ dEx1)) :=
          hpd0.append hpd1
        have h3 : ((symList dMax0 ++ dEx0) ++ (symList dMax1 ++ dEx1)).Perm
            ((symList dMax0 ++ symList dMax1) ++ (dEx0 ++ dEx1)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _
            ((List.perm_append_comm_assoc _ _ _).trans (List.Perm.refl _))
        exact h1.trans (h2.trans h3)
      have hpermS : S.Perm ((symList sMax0 ++ symList sMax1) ++ (sEx0 ++ sEx1)) := by
        have h1 := (perm_partition_mod2 S).1
        have h2 : (S0 ++ S1).Perm ((symList sMax0 ++ sEx0) ++ (symList sMax1 ++ sEx1)) :=
          hps0.append hps1
        have h3 : ((symList sMax0 ++ sEx0) ++ (symList sMax1 ++ sEx1)).Perm
            ((symList sMax0 ++ symList sMax1) ++ (sEx0 ++ sEx1)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _
            ((List.perm_append_comm_assoc _ _ _).trans (List.Perm.refl _))
        exact h1.trans (h2.trans h3)
      have hl0 : symCountN dMax0 + symCountN sMax0 + dEx0.length + sEx0.length = 2 * m := by
        have h1 := hpd0.length_eq; have h2 := hps0.length_eq
        rw [List.length_append, length_symList] at h1 h2; omega
      have hl1 : symCountN dMax1 + symCountN sMax1 + dEx1.length + sEx1.length = 2 * m := by
        have h1 := hpd1.length_eq; have h2 := hps1.length_eq
        rw [List.length_append, length_symList] at h1 h2; omega
      have hsmD : sumInt (dEx0 ++ dEx1) = 0 := by
        have h := sumInt_perm hpermT
        rw [hT_sum, sumInt_append, sumInt_append, sumInt_symList, sumInt_symList] at h; omega
      have hsmS : sumInt (sEx0 ++ sEx1) = 0 := by
        have h := sumInt_perm hpermS
        rw [hS_sum, sumInt_append, sumInt_append, sumInt_symList, sumInt_symList] at h; omega
      have hsqAll : symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1 +
          sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) = symSumSqN u := by
        have h1 := sumSqN_perm hpermT
        have h2 := sumSqN_perm hpermS
        rw [sumSqN_append, sumSqN_append, sumSqN_symList, sumSqN_symList] at h1 h2; omega
      refine ⟨r0, hr0_mem, r1, hr1_mem, dEx0, dEx1, sEx0, sEx1,
        hpermT, hpermS, hl0, hl1, ?_, ?_, ?_, ?_, hsmD, hsmS, hsqAll⟩
      · intro x hx
        have hmem : x ∈ T0 := hpd0.symm.subset (List.mem_append_right _ hx)
        simp only [T0, List.mem_filter, beq_iff_eq] at hmem
        exact ⟨hT_bnd x hmem.1, hmem.2⟩
      · intro x hx
        have hmem : x ∈ T1 := hpd1.symm.subset (List.mem_append_right _ hx)
        simp only [T1, List.mem_filter, beq_iff_eq] at hmem
        exact ⟨hT_bnd x hmem.1, hmem.2⟩
      · intro y hy
        have hmem : y ∈ S0 := hps0.symm.subset (List.mem_append_right _ hy)
        simp only [S0, List.mem_filter, beq_iff_eq] at hmem
        exact ⟨hS_bnd y hmem.1, hmem.2⟩
      · intro y hy
        have hmem : y ∈ S1 := hps1.symm.subset (List.mem_append_right _ hy)
        simp only [S1, List.mem_filter, beq_iff_eq] at hmem
        exact ⟨hS_bnd y hmem.1, hmem.2⟩

/-- Helper: parity of `sumInt (ev ++ od)` equals `od.length % 2`. -/
theorem sumInt_mod2_eq_odd_len (ev od : List Int)
    (hev : ∀ x ∈ ev, x.natAbs % 2 = 0) (hod : ∀ x ∈ od, x.natAbs % 2 = 1) :
    (sumInt (ev ++ od)).natAbs % 2 = od.length % 2 := by
  have h1 : ∀ L : List Int, (∀ x ∈ L, x.natAbs % 2 = 0) → (sumInt L).natAbs % 2 = 0 := by
    intro L hL; induction L with
    | nil => rfl
    | cons a t ih =>
      have := hL a (List.mem_cons_self ..)
      have := ih (fun z hz => hL z (List.mem_cons_of_mem a hz))
      simp only [sumInt]; omega
  have h2 : ∀ L : List Int, (∀ x ∈ L, x.natAbs % 2 = 1) → (sumInt L).natAbs % 2 = L.length % 2 := by
    intro L hL; induction L with
    | nil => rfl
    | cons a t ih =>
      have := hL a (List.mem_cons_self ..)
      have := ih (fun z hz => hL z (List.mem_cons_of_mem a hz))
      simp only [sumInt, List.length_cons]; omega
  rw [sumInt_append]
  have := h1 ev hev; have := h2 od hod; omega

/-- Helper: map `x.natAbs % 2` over a constant-parity list. -/
theorem map_mod2_const (L : List Int) (p : Nat) (hp : ∀ x ∈ L, x.natAbs % 2 = p) :
    L.map (fun x => x.natAbs % 2) = List.replicate L.length p := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    rw [hp a (List.mem_cons_self ..), ih (fun z hz => hp z (List.mem_cons_of_mem a hz))]

/-- Helper: map `mod4N` over a constant-mod4 list. -/
theorem map_mod4N_const (L : List Int) (r : Nat) (hr : ∀ x ∈ L, mod4N x = r) :
    L.map mod4N = List.replicate L.length r := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    rw [hr a (List.mem_cons_self ..), ih (fun z hz => hr z (List.mem_cons_of_mem a hz))]

/-- Soundness of `eeExcluded` for general `m ≥ 2`. -/
theorem eeExcluded_sound {m : Nat} (hm : 2 ≤ m) (hexcl : eeExcluded m = true) :
    ¬ HasEE m := by
  intro ⟨D, hX, hY⟩
  match ee_extract hm D hX hY with
  | ⟨r0, hr0, r1, hr1, dEx0, dEx1, sEx0, sEx1, hpermT, hpermS, hl0, hl1,
     hd0p, hd1p, hs0p, hs1p, hsmD, hsmS, hsqAll⟩ =>
    let dMax0 := maxWithPar ((r0 : Int) - 1) 0
    let sMax0 := maxWithPar (((2 * m - 2 : Nat) : Int) - (r0 : Int)) 0
    let dMax1 := maxWithPar ((r1 : Int) - 1) 1
    let sMax1 := maxWithPar (((2 * m - 2 : Nat) : Int) - (r1 : Int)) 1
    change symCountN dMax0 + symCountN sMax0 + dEx0.length + sEx0.length = 2 * m at hl0
    change symCountN dMax1 + symCountN sMax1 + dEx1.length + sEx1.length = 2 * m at hl1
    change symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1 +
      sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) = symSumSqN ((2 * m - 1 : Nat) : Int) at hsqAll
    have hTlen : symCountN dMax0 + symCountN dMax1 + (dEx0.length + dEx1.length) = 2 * m := by
      have := hpermT.length_eq
      simp only [List.length_append, List.length_map, D.card, length_symList] at this
      dsimp only [dMax0, dMax1]; omega
    have hSlen : symCountN sMax0 + symCountN sMax1 + (sEx0.length + sEx1.length) = 2 * m := by
      have := hpermS.length_eq
      simp only [List.length_append, List.length_map, D.card, length_symList] at this
      dsimp only [sMax0, sMax1]; omega
    have hd1_ev : dEx1.length % 2 = 0 := by
      have := sumInt_mod2_eq_odd_len dEx0 dEx1 (fun x hx => (hd0p x hx).2) (fun x hx => (hd1p x hx).2)
      rw [hsmD] at this; exact this.symm
    have hs1_ev : sEx1.length % 2 = 0 := by
      have := sumInt_mod2_eq_odd_len sEx0 sEx1 (fun y hy => (hs0p y hy).2) (fun y hy => (hs1p y hy).2)
      rw [hsmS] at this; exact this.symm
    have hdBnd : ∀ x ∈ dEx0 ++ dEx1, x.natAbs ≤ 2 * m - 1 := by
      intro x hx; rw [List.mem_append] at hx
      cases hx with | inl h => exact (hd0p x h).1 | inr h => exact (hd1p x h).1
    have hsBnd : ∀ y ∈ sEx0 ++ sEx1, y.natAbs ≤ 2 * m - 1 := by
      intro y hy; rw [List.mem_append] at hy
      cases hy with | inl h => exact (hs0p y h).1 | inr h => exact (hs1p y h).1
    have hsq_le : sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) ≤
        ((dEx0 ++ dEx1).length + (sEx0 ++ sEx1).length) * ((2 * m - 1) * (2 * m - 1)) := by
      have h1 := sumSqN_le (dEx0 ++ dEx1) (2 * m - 1) hdBnd
      have h2 := sumSqN_le (sEx0 ++ sEx1) (2 * m - 1) hsBnd
      rw [Nat.add_mul]; omega
    have hex_true : existsPairVecN (2 * m - 1) (dEx0 ++ dEx1).length 0
        (sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1)) (sEx0 ++ sEx1).length 0
        (List.replicate dEx0.length 0 ++ List.replicate dEx1.length 1)
        (List.replicate sEx0.length 0 ++ List.replicate sEx1.length 1) = true := by
      have h := existsPairVecN_sound (2 * m - 1) (dEx0 ++ dEx1) (sEx0 ++ sEx1)
        (List.replicate dEx0.length 0 ++ List.replicate dEx1.length 1)
        (List.replicate sEx0.length 0 ++ List.replicate sEx1.length 1)
        (by simp) (by simp) hdBnd hsBnd
        (by rw [List.map_append, map_mod2_const dEx0 0 (fun x hx => (hd0p x hx).2),
                map_mod2_const dEx1 1 (fun x hx => (hd1p x hx).2)])
        (by rw [List.map_append, map_mod2_const sEx0 0 (fun y hy => (hs0p y hy).2),
                map_mod2_const sEx1 1 (fun y hy => (hs1p y hy).2)])
      rw [hsmD, hsmS] at h; exact h
    unfold eeExcluded at hexcl
    have hr0_ok := (List.all_eq_true.mp hexcl) r0 hr0
    dsimp only at hr0_ok
    have hc1 : ¬(symCountN dMax0 + symCountN sMax0 > 2 * m) := by omega
    change (if symCountN dMax0 + symCountN sMax0 > 2 * m then true else _) = true at hr0_ok
    simp only [hc1, ↓reduceIte] at hr0_ok
    have hr1_ok := (List.all_eq_true.mp hr0_ok) r1 hr1
    have hc2 : (symCountN dMax1 + symCountN sMax1 > 2 * m ||
        symCountN dMax0 + symCountN dMax1 > 2 * m ||
        symCountN sMax0 + symCountN sMax1 > 2 * m) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    change (if (symCountN dMax1 + symCountN sMax1 > 2 * m ||
        symCountN dMax0 + symCountN dMax1 > 2 * m ||
        symCountN sMax0 + symCountN sMax1 > 2 * m) = true then true else _) = true at hr1_ok
    rw [hc2] at hr1_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hr1_ok
    have hc3 : ¬(symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1 >
        symSumSqN ((2 * m - 1 : Nat) : Int)) := by omega
    change (if symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1 >
        symSumSqN ((2 * m - 1 : Nat) : Int) then true else _) = true at hr1_ok
    simp only [hc3, ↓reduceIte] at hr1_ok
    have hremD : 2 * m - symCountN dMax0 - symCountN dMax1 = (dEx0 ++ dEx1).length := by
      rw [List.length_append]; omega
    have hremS : 2 * m - symCountN sMax0 - symCountN sMax1 = (sEx0 ++ sEx1).length := by
      rw [List.length_append]; omega
    have hneed2 : symSumSqN ((2 * m - 1 : Nat) : Int) -
        (symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1) =
        sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) := by omega
    have hc4 : ¬(symSumSqN ((2 * m - 1 : Nat) : Int) -
        (symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1) >
        (2 * m - symCountN dMax0 - symCountN dMax1 + (2 * m - symCountN sMax0 - symCountN sMax1)) *
        ((2 * m - 1) * (2 * m - 1))) := by rw [hremD, hremS, hneed2]; omega
    change (if symSumSqN ((2 * m - 1 : Nat) : Int) -
        (symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1) >
        (2 * m - symCountN dMax0 - symCountN dMax1 + (2 * m - symCountN sMax0 - symCountN sMax1)) *
        ((2 * m - 1) * (2 * m - 1)) then true else _) = true at hr1_ok
    simp only [hc4, ↓reduceIte] at hr1_ok
    have hd0_mem : dEx0.length ∈ List.range (min (2 * m - symCountN dMax0 - symCountN sMax0)
        (2 * m - symCountN dMax0 - symCountN dMax1) + 1) := by
      rw [List.mem_range]; rw [List.length_append] at hremD; omega
    have hsp := (List.all_eq_true.mp hr1_ok) dEx0.length hd0_mem
    have hsub1 : 2 * m - symCountN dMax0 - symCountN sMax0 - dEx0.length = sEx0.length := by omega
    have hsub2 : 2 * m - symCountN dMax0 - symCountN dMax1 - dEx0.length = dEx1.length := by omega
    have hsub3 : 2 * m - symCountN sMax0 - symCountN sMax1 -
        (2 * m - symCountN dMax0 - symCountN sMax0 - dEx0.length) = sEx1.length := by omega
    have hc5 : (2 * m - symCountN dMax0 - symCountN dMax1 - dEx0.length +
        (2 * m - symCountN sMax0 - symCountN sMax1 -
          (2 * m - symCountN dMax0 - symCountN sMax0 - dEx0.length)) !=
        2 * m - symCountN dMax1 - symCountN sMax1 ||
        2 * m - symCountN dMax0 - symCountN sMax0 - dEx0.length >
        2 * m - symCountN sMax0 - symCountN sMax1) = false := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; omega
    rw [hc5] at hsp; simp only [Bool.false_eq_true, ↓reduceIte] at hsp
    have hc6 : ((2 * m - symCountN dMax0 - symCountN dMax1 - dEx0.length) % 2 != 0 ||
        (2 * m - symCountN sMax0 - symCountN sMax1 -
          (2 * m - symCountN dMax0 - symCountN sMax0 - dEx0.length)) % 2 != 0) = false := by
      rw [hsub2, hsub3]; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]; exact ⟨hd1_ev, hs1_ev⟩
    rw [hc6] at hsp; simp only [Bool.false_eq_true, ↓reduceIte] at hsp
    rw [hsub3, hsub1, hsub2, hremD, hremS, hneed2, hex_true] at hsp
    cases hsp

/-- **End-to-end `Q_67` `EE` exclusion:** composes `eeQ67OnlyCandidates` + `ee_q67_bijection`
    directly with `QueenDom.Q67Orthodox.no_q67_ee_candidate`! -/
theorem no_ee_q67_of_check (hcheck : eeQ67OnlyCandidates = true) : ¬ HasEE 17 := by
  intro ⟨D, hX, hY⟩
  match ee_extract (by omega : 2 ≤ 17) D hX hY, ee_q67_bijection D hX hY with
  | ⟨r0, hr0, r1, hr1, dEx0, dEx1, sEx0, sEx1, hpermT, hpermS, hl0, hl1,
     hd0p, hd1p, hs0p, hs1p, hsmD, hsmS, hsqAll⟩,
    ⟨bfn, hbfn_inj, hperm_diff, hperm_sum⟩ =>
    let dMax0 := maxWithPar ((r0 : Int) - 1) 0
    let sMax0 := maxWithPar (((2 * 17 - 2 : Nat) : Int) - (r0 : Int)) 0
    let dMax1 := maxWithPar ((r1 : Int) - 1) 1
    let sMax1 := maxWithPar (((2 * 17 - 2 : Nat) : Int) - (r1 : Int)) 1
    change symCountN dMax0 + symCountN sMax0 + dEx0.length + sEx0.length = 34 at hl0
    change symCountN dMax1 + symCountN sMax1 + dEx1.length + sEx1.length = 34 at hl1
    change symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1 +
      sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) = symSumSqN ((2 * 17 - 1 : Nat) : Int) at hsqAll
    let dBase := symList dMax0 ++ symList dMax1
    let sBase := symList sMax0 ++ symList sMax1
    let okPair (dEx sEx : List Int) : Bool :=
      let ds := sortInt (dEx ++ dBase)
      let ss := sortInt (sEx ++ sBase)
      (ds == Q67Orthodox.q67D0 && ss == Q67Orthodox.q67S0) ||
      (ds == Q67Orthodox.q67S0 && ss == Q67Orthodox.q67D0)
    -- Show `okPair (dEx0 ++ dEx1) (sEx0 ++ sEx1) = true`, else contradiction with `hcheck`!
    have hok : okPair (dEx0 ++ dEx1) (sEx0 ++ sEx1) = true := by
      cases hval : okPair (dEx0 ++ dEx1) (sEx0 ++ sEx1) with
      | true => rfl
      | false =>
        exfalso
        have hTlen : symCountN dMax0 + symCountN dMax1 + (dEx0.length + dEx1.length) = 34 := by
          have := hpermT.length_eq
          simp only [List.length_append, List.length_map, D.card, length_symList] at this
          dsimp only [dMax0, dMax1]; omega
        have hSlen : symCountN sMax0 + symCountN sMax1 + (sEx0.length + sEx1.length) = 34 := by
          have := hpermS.length_eq
          simp only [List.length_append, List.length_map, D.card, length_symList] at this
          dsimp only [sMax0, sMax1]; omega
        have hd1_ev : dEx1.length % 2 = 0 := by
          have := sumInt_mod2_eq_odd_len dEx0 dEx1 (fun x hx => (hd0p x hx).2) (fun x hx => (hd1p x hx).2)
          rw [hsmD] at this; exact this.symm
        have hs1_ev : sEx1.length % 2 = 0 := by
          have := sumInt_mod2_eq_odd_len sEx0 sEx1 (fun y hy => (hs0p y hy).2) (fun y hy => (hs1p y hy).2)
          rw [hsmS] at this; exact this.symm
        have hdBnd : ∀ x ∈ dEx0 ++ dEx1, x.natAbs ≤ 33 := by
          intro x hx; rw [List.mem_append] at hx
          cases hx with | inl h => exact (hd0p x h).1 | inr h => exact (hd1p x h).1
        have hsBnd : ∀ y ∈ sEx0 ++ sEx1, y.natAbs ≤ 33 := by
          intro y hy; rw [List.mem_append] at hy
          cases hy with | inl h => exact (hs0p y h).1 | inr h => exact (hs1p y h).1
        have hsq_le : sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) ≤
            ((dEx0 ++ dEx1).length + (sEx0 ++ sEx1).length) * (33 * 33) := by
          have h1 := sumSqN_le (dEx0 ++ dEx1) 33 hdBnd
          have h2 := sumSqN_le (sEx0 ++ sEx1) 33 hsBnd
          rw [Nat.add_mul]; omega
        -- `sortInt` is permutation-invariant (sorted permutations of `Int` are equal!):
        have hsort_perm : ∀ l₁ l₂ : List Int, l₁.Perm l₂ → sortInt l₁ = sortInt l₂ := by
          have hsorted_insert : ∀ (x : Int) (l : List Int), l.Pairwise (· ≤ ·) →
              (insertInt x l).Pairwise (· ≤ ·) := by
            intro x l; induction l with
            | nil => intro _; simp [insertInt]
            | cons y ys ih =>
              intro hpw
              rw [List.pairwise_cons] at hpw
              unfold insertInt; split
              · rw [List.pairwise_cons]
                refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hpw⟩
                cases List.mem_cons.mp hz with
                | inl h => omega
                | inr h => have := hpw.1 z h; omega
              · rw [List.pairwise_cons]
                refine ⟨fun z hz => ?_, ih hpw.2⟩
                have hmem : z ∈ x :: ys := (insertInt_perm x ys).symm.subset hz
                cases List.mem_cons.mp hmem with
                | inl h => omega
                | inr h => exact hpw.1 z h
          have hsort_pw : ∀ l : List Int, (sortInt l).Pairwise (· ≤ ·) := by
            intro l; induction l with
            | nil => simp [sortInt]
            | cons x xs ih => exact hsorted_insert x (sortInt xs) ih
          have hpw_perm_eq : ∀ {a b : List Int}, a.Pairwise (· ≤ ·) → b.Pairwise (· ≤ ·) →
              a.Perm b → a = b := by
            intro a; induction a with
            | nil => intro b _ _ hp; exact hp.nil_eq
            | cons x xs ih =>
              intro b hpa hpb hp
              cases b with
              | nil => cases hp.symm.nil_eq
              | cons y ys =>
                rw [List.pairwise_cons] at hpa hpb
                have hx_in : x ∈ y :: ys := hp.subset (List.mem_cons_self ..)
                have hy_in : y ∈ x :: xs := hp.symm.subset (List.mem_cons_self ..)
                have hxy : x = y := by
                  cases List.mem_cons.mp hx_in with
                  | inl h => exact h
                  | inr h =>
                    cases List.mem_cons.mp hy_in with
                    | inl h' => exact h'.symm
                    | inr h' => have := hpb.1 x h; have := hpa.1 y h'; omega
                subst hxy
                exact congrArg (x :: ·) (ih hpa.2 hpb.2 ((List.perm_cons x).mp hp))
          intro l₁ l₂ hp
          exact hpw_perm_eq (hsort_pw l₁) (hsort_pw l₂)
            ((sortInt_perm l₁).symm.trans (hp.trans (sortInt_perm l₂)))
        have hok_perm : ∀ d₁ d₂ s₁ s₂, d₁.Perm d₂ → s₁.Perm s₂ → okPair d₁ s₁ = okPair d₂ s₂ := by
          intro d₁ d₂ s₁ s₂ hd hs
          dsimp only [okPair]
          rw [hsort_perm (d₁ ++ dBase) (d₂ ++ dBase) (hd.append_right _),
              hsort_perm (s₁ ++ sBase) (s₂ ++ sBase) (hs.append_right _)]
        have hbad_true : existsBadPairVec 33 okPair [] (dEx0 ++ dEx1).length 0
            (sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1)) (sEx0 ++ sEx1).length 0
            (List.replicate dEx0.length 0 ++ List.replicate dEx1.length 1)
            (List.replicate sEx0.length 0 ++ List.replicate sEx1.length 1) = true := by
          have h := existsBadPairVec_sound 33 okPair hok_perm (dEx0 ++ dEx1) [] (sEx0 ++ sEx1)
            (List.replicate dEx0.length 0 ++ List.replicate dEx1.length 1)
            (List.replicate sEx0.length 0 ++ List.replicate sEx1.length 1)
            (by simp) (by simp) hdBnd hsBnd
            (by rw [List.map_append, map_mod2_const dEx0 0 (fun x hx => (hd0p x hx).2),
                    map_mod2_const dEx1 1 (fun x hx => (hd1p x hx).2)])
            (by rw [List.map_append, map_mod2_const sEx0 0 (fun y hy => (hs0p y hy).2),
                    map_mod2_const sEx1 1 (fun y hy => (hs1p y hy).2)])
            (by simpa using hval)
          rw [hsmD, hsmS] at h; exact h
        unfold eeQ67OnlyCandidates at hcheck
        have hr0_ok := (List.all_eq_true.mp hcheck) r0 hr0
        dsimp only at hr0_ok
        have hc1 : ¬(symCountN dMax0 + symCountN sMax0 > 34) := by omega
        change (if symCountN dMax0 + symCountN sMax0 > 34 then true else _) = true at hr0_ok
        simp only [hc1, ↓reduceIte] at hr0_ok
        have hr1_ok := (List.all_eq_true.mp hr0_ok) r1 hr1
        have hc2 : (symCountN dMax1 + symCountN sMax1 > 34 ||
            symCountN dMax0 + symCountN dMax1 > 34 ||
            symCountN sMax0 + symCountN sMax1 > 34) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        change (if (symCountN dMax1 + symCountN sMax1 > 34 ||
            symCountN dMax0 + symCountN dMax1 > 34 ||
            symCountN sMax0 + symCountN sMax1 > 34) = true then true else _) = true at hr1_ok
        rw [hc2] at hr1_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hr1_ok
        have hc3 : ¬(symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1 >
            symSumSqN ((2 * 17 - 1 : Nat) : Int)) := by omega
        change (if symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1 >
            symSumSqN ((2 * 17 - 1 : Nat) : Int) then true else _) = true at hr1_ok
        simp only [hc3, ↓reduceIte] at hr1_ok
        have hremD : 34 - symCountN dMax0 - symCountN dMax1 = (dEx0 ++ dEx1).length := by
          rw [List.length_append]; omega
        have hremS : 34 - symCountN sMax0 - symCountN sMax1 = (sEx0 ++ sEx1).length := by
          rw [List.length_append]; omega
        have hneed2 : symSumSqN ((2 * 17 - 1 : Nat) : Int) -
            (symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1) =
            sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) := by omega
        have hc4 : ¬(symSumSqN ((2 * 17 - 1 : Nat) : Int) -
            (symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1) >
            (34 - symCountN dMax0 - symCountN dMax1 + (34 - symCountN sMax0 - symCountN sMax1)) *
            (33 * 33)) := by rw [hremD, hremS, hneed2]; omega
        change (if symSumSqN ((2 * 17 - 1 : Nat) : Int) -
            (symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1) >
            (34 - symCountN dMax0 - symCountN dMax1 + (34 - symCountN sMax0 - symCountN sMax1)) *
            (33 * 33) then true else _) = true at hr1_ok
        simp only [hc4, ↓reduceIte] at hr1_ok
        have hd0_mem : dEx0.length ∈ List.range (min (34 - symCountN dMax0 - symCountN sMax0)
            (34 - symCountN dMax0 - symCountN dMax1) + 1) := by
          rw [List.mem_range]; rw [List.length_append] at hremD; omega
        have hsp := (List.all_eq_true.mp hr1_ok) dEx0.length hd0_mem
        have hsub1 : 34 - symCountN dMax0 - symCountN sMax0 - dEx0.length = sEx0.length := by omega
        have hsub2 : 34 - symCountN dMax0 - symCountN dMax1 - dEx0.length = dEx1.length := by omega
        have hsub3 : 34 - symCountN sMax0 - symCountN sMax1 -
            (34 - symCountN dMax0 - symCountN sMax0 - dEx0.length) = sEx1.length := by omega
        have hc5 : (34 - symCountN dMax0 - symCountN dMax1 - dEx0.length +
            (34 - symCountN sMax0 - symCountN sMax1 -
              (34 - symCountN dMax0 - symCountN sMax0 - dEx0.length)) !=
            34 - symCountN dMax1 - symCountN sMax1 ||
            34 - symCountN dMax0 - symCountN sMax0 - dEx0.length >
            34 - symCountN sMax0 - symCountN sMax1) = false := by
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; omega
        rw [hc5] at hsp; simp only [Bool.false_eq_true, ↓reduceIte] at hsp
        have hc6 : ((34 - symCountN dMax0 - symCountN dMax1 - dEx0.length) % 2 != 0 ||
            (34 - symCountN sMax0 - symCountN sMax1 -
              (34 - symCountN dMax0 - symCountN sMax0 - dEx0.length)) % 2 != 0) = false := by
          rw [hsub2, hsub3]; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]; exact ⟨hd1_ev, hs1_ev⟩
        rw [hc6] at hsp; simp only [Bool.false_eq_true, ↓reduceIte] at hsp
        rw [hsub3, hsub1, hsub2, hremD, hremS, hneed2, hbad_true] at hsp
        cases hsp
    -- Now `okPair (dEx0 ++ dEx1) (sEx0 ++ sEx1) = true`!
    -- Therefore `(diffList bfn, sumList bfn)` is a permutation of `(q67D0, q67S0)` or `(q67S0, q67D0)`!
    have hD_perm : (Q67Orthodox.diffList bfn).Perm (sortInt ((dEx0 ++ dEx1) ++ dBase)) :=
      hperm_diff.symm.trans (hpermT.trans (List.perm_append_comm.trans (sortInt_perm _)))
    have hS_perm : (Q67Orthodox.sumList bfn).Perm (sortInt ((sEx0 ++ sEx1) ++ sBase)) :=
      hperm_sum.symm.trans (hpermS.trans (List.perm_append_comm.trans (sortInt_perm _)))
    simp only [okPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
    have hno := Q67Orthodox.no_q67_ee_candidate bfn hbfn_inj
    cases hok with
    | inl h1 =>
      rw [h1.1] at hD_perm; rw [h1.2] at hS_perm
      exact hno.1 ⟨hD_perm, hS_perm⟩
    | inr h2 =>
      rw [h2.1] at hD_perm; rw [h2.2] at hS_perm
      exact hno.2 ⟨hD_perm, hS_perm⟩

/-! ### Profile 2: `OO_0` checker & soundness -/

def oo0Rad0 (m : Nat) : List Nat :=
  (List.range m).map (fun i => 2 * i + 2)

def oo0Rad1 (m : Nat) : List Nat :=
  (List.range m).map (fun i => 2 * i + 1)

def oo0GoS (ext baseSq targetBaseSq : Nat) (uVal : Int) (dSq : Nat) :
    Nat → List Nat → Int → Nat → Bool
  | 0, _, vVal, sSq =>
    uVal.natAbs % 2 == vVal.natAbs % 2 &&
    uVal.natAbs + vVal.natAbs ≤ ext &&
    baseSq + dSq + sSq == targetBaseSq + uVal.natAbs * uVal.natAbs + vVal.natAbs * vVal.natAbs
  | r + 1, p0 :: rest, vAcc, sSqAcc =>
    let lo : Int := if ext % 2 == p0 then -(ext : Int) else -(ext : Int) + 1
    let steps := ((ext : Int) - lo).toNat / 2 + 1
    anyStep 2 (fun y => oo0GoS ext baseSq targetBaseSq uVal dSq r rest (vAcc + y) (sSqAcc + y.natAbs * y.natAbs)) steps lo
  | _, _, _, _ => false

def oo0GoD (ext baseSq targetBaseSq remS : Nat) (pS : List Nat) :
    Nat → List Nat → Int → Nat → Bool
  | 0, _, uAcc, dSqAcc => oo0GoS ext baseSq targetBaseSq uAcc dSqAcc remS pS 0 0
  | r + 1, p0 :: rest, uAcc, dSqAcc =>
    let lo : Int := if ext % 2 == p0 then -(ext : Int) else -(ext : Int) + 1
    let steps := ((ext : Int) - lo).toNat / 2 + 1
    anyStep 2 (fun x => oo0GoD ext baseSq targetBaseSq remS pS r rest (uAcc + x) (dSqAcc + x.natAbs * x.natAbs)) steps lo
  | _, _, _, _ => false

theorem oo0GoS_sound (ext baseSq targetBaseSq : Nat) (uVal : Int) (dSq : Nat) :
    ∀ (ss : List Int) (pS : List Nat) (vAcc : Int) (sSqAcc : Nat),
      ss.length = pS.length →
      (∀ y ∈ ss, y.natAbs ≤ ext) →
      ss.map (fun y => y.natAbs % 2) = pS →
      uVal.natAbs % 2 = (vAcc + sumInt ss).natAbs % 2 →
      uVal.natAbs + (vAcc + sumInt ss).natAbs ≤ ext →
      baseSq + dSq + (sSqAcc + sumSqN ss) =
        targetBaseSq + uVal.natAbs * uVal.natAbs + (vAcc + sumInt ss).natAbs * (vAcc + sumInt ss).natAbs →
      oo0GoS ext baseSq targetBaseSq uVal dSq ss.length pS vAcc sSqAcc = true
  | [], [], vAcc, sSqAcc, _, _, _, hpar, habs, hsq => by
    simp only [List.length_nil, oo0GoS, sumInt, sumSqN, List.map_nil, sumNat, Int.add_zero,
      Nat.add_zero, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpar habs hsq ⊢
    exact ⟨⟨hpar, habs⟩, hsq⟩
  | y :: ys, p0 :: rest, vAcc, sSqAcc, hlen, hbnd, hmap, hpar, habs, hsq => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    have hy := hbnd y (List.mem_cons_self ..)
    have ih := oo0GoS_sound ext baseSq targetBaseSq uVal dSq ys rest (vAcc + y) (sSqAcc + y.natAbs * y.natAbs)
      (by simpa using hlen) (fun z hz => hbnd z (List.mem_cons_of_mem y hz)) hmap.2
      (by simp only [sumInt] at hpar; have : vAcc + (y + sumInt ys) = vAcc + y + sumInt ys := by omega
          rw [← this]; exact hpar)
      (by simp only [sumInt] at habs; have : vAcc + (y + sumInt ys) = vAcc + y + sumInt ys := by omega
          rw [← this]; exact habs)
      (by simp only [sumInt, sumSqN, List.map_cons, sumNat] at hsq ⊢
          have h1 : vAcc + (y + sumInt ys) = vAcc + y + sumInt ys := by omega
          rw [← h1]; omega)
    simp only [List.length_cons, oo0GoS]
    let lo : Int := if ext % 2 == p0 then -(ext : Int) else -(ext : Int) + 1
    have hlo_le : lo ≤ y := by
      dsimp only [lo]; split <;> rename_i hc
      · omega
      · simp only [beq_iff_eq] at hc; omega
    apply anyStep_of_mem (by omega : (0 : Int) < 2) hlo_le
    · dsimp only [lo]; split <;> rename_i hc <;> simp only [beq_iff_eq] at hc <;> omega
    · omega
    · exact ih
  | [], _ :: _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _, _, _ => by simp at hlen

theorem oo0GoD_sound (ext baseSq targetBaseSq : Nat) (ss : List Int) (pS : List Nat)
    (hsLen : ss.length = pS.length)
    (hsBnd : ∀ y ∈ ss, y.natAbs ≤ ext)
    (hsMap : ss.map (fun y => y.natAbs % 2) = pS) :
    ∀ (ds : List Int) (pD : List Nat) (uAcc : Int) (dSqAcc : Nat),
      ds.length = pD.length →
      (∀ x ∈ ds, x.natAbs ≤ ext) →
      ds.map (fun x => x.natAbs % 2) = pD →
      (uAcc + sumInt ds).natAbs % 2 = (sumInt ss).natAbs % 2 →
      (uAcc + sumInt ds).natAbs + (sumInt ss).natAbs ≤ ext →
      baseSq + (dSqAcc + sumSqN ds) + sumSqN ss =
        targetBaseSq + (uAcc + sumInt ds).natAbs * (uAcc + sumInt ds).natAbs +
          (sumInt ss).natAbs * (sumInt ss).natAbs →
      oo0GoD ext baseSq targetBaseSq ss.length pS ds.length pD uAcc dSqAcc = true
  | [], [], uAcc, dSqAcc, _, _, _, hpar, habs, hsq => by
    simp only [List.length_nil, oo0GoD]
    have h0 : sumInt [] = 0 := rfl
    have hq0 : sumSqN [] = 0 := rfl
    rw [h0, Int.add_zero] at hpar habs hsq
    rw [hq0, Nat.add_zero] at hsq
    exact oo0GoS_sound ext baseSq targetBaseSq uAcc dSqAcc ss pS 0 0 hsLen hsBnd hsMap
      (by rw [Int.zero_add]; exact hpar)
      (by rw [Int.zero_add]; exact habs)
      (by rw [Int.zero_add, Nat.zero_add]; exact hsq)
  | x :: xs, p0 :: rest, uAcc, dSqAcc, hlen, hbnd, hmap, hpar, habs, hsq => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    have hx := hbnd x (List.mem_cons_self ..)
    have ih := oo0GoD_sound ext baseSq targetBaseSq ss pS hsLen hsBnd hsMap xs rest
      (uAcc + x) (dSqAcc + x.natAbs * x.natAbs)
      (by simpa using hlen) (fun z hz => hbnd z (List.mem_cons_of_mem x hz)) hmap.2
      (by simp only [sumInt] at hpar; have : uAcc + (x + sumInt xs) = uAcc + x + sumInt xs := by omega
          rw [← this]; exact hpar)
      (by simp only [sumInt] at habs; have : uAcc + (x + sumInt xs) = uAcc + x + sumInt xs := by omega
          rw [← this]; exact habs)
      (by simp only [sumInt, sumSqN, List.map_cons, sumNat] at hsq ⊢
          have h1 : uAcc + (x + sumInt xs) = uAcc + x + sumInt xs := by omega
          rw [← h1]; omega)
    simp only [List.length_cons, oo0GoD]
    let lo : Int := if ext % 2 == p0 then -(ext : Int) else -(ext : Int) + 1
    have hlo_le : lo ≤ x := by
      dsimp only [lo]; split <;> rename_i hc
      · omega
      · simp only [beq_iff_eq] at hc; omega
    apply anyStep_of_mem (by omega : (0 : Int) < 2) hlo_le
    · dsimp only [lo]; split <;> rename_i hc <;> simp only [beq_iff_eq] at hc <;> omega
    · omega
    · exact ih
  | [], _ :: _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _, _, _ => by simp at hlen

def oo0Excluded (m : Nat) : Bool :=
  let k := 2 * m
  let u := 2 * m - 1
  let ext := 2 * m - 2
  let targetBaseSq := symSumSqN (ext : Int)
  (oo0Rad0 m).all fun r0 =>
    let dMax0 := maxWithPar ((r0 : Int) - 1) 0
    let sMax0 := maxWithPar ((u : Int) - (r0 : Int)) 1
    let nd0 := symCountN dMax0
    let ns0 := symCountN sMax0
    if nd0 + ns0 > k then true
    else
      let sl0 := k - nd0 - ns0
      let sq0 := symSumSqN dMax0 + symSumSqN sMax0
      (oo0Rad1 m).all fun r1 =>
        let dMax1 := maxWithPar ((r1 : Int) - 1) 1
        let sMax1 := maxWithPar ((u : Int) - (r1 : Int)) 0
        let nd1 := symCountN dMax1
        let ns1 := symCountN sMax1
        if nd1 + ns1 > k || nd0 + nd1 > k || ns0 + ns1 > k then true
        else
          let sl1 := k - nd1 - ns1
          let remD := k - nd0 - nd1
          let remS := k - ns0 - ns1
          let baseSq := sq0 + symSumSqN dMax1 + symSumSqN sMax1
          (List.range (min sl0 remD + 1)).all fun rD0 =>
            let rS0 := sl0 - rD0
            let rD1 := remD - rD0
            let rS1 := remS - rS0
            if rD1 + rS1 != sl1 || rS0 > remS then true
            else
              let pD := List.replicate rD0 0 ++ List.replicate rD1 1
              let pS := List.replicate rS0 1 ++ List.replicate rS1 0
              !oo0GoD ext baseSq targetBaseSq remS pS remD pD 0 0

private theorem oo0_empty_sq_arith {m r : Nat} {s : Int} (hm : 2 ≤ m)
    (hr_le : r ≤ 2 * m - 1) (hs_le : s.natAbs ≤ (2 * m - 1) - r)
    (hs_par : s.natAbs % 2 = 1 - r % 2) :
    let u : Int := ((2 * m - 1 : Nat) : Int)
    let x : Nat := (u + s + (r : Int)).toNat
    let y : Nat := (u + s - (r : Int)).toNat
    x < 4 * m - 1 ∧ x % 2 = 0 ∧ y < 4 * m - 1 ∧ y % 2 = 0 ∧
    (x : Int) - (y : Int) = 2 * (r : Int) ∧ (x : Int) + (y : Int) - 2 * u = 2 * s := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem mem_oo0Rad1_of_lt {m a r1 : Nat} (hr1 : r1 ≤ 2 * m - 1)
    (hlt : a < r1) (hod : a % 2 = 1) : a ∈ oo0Rad1 m := by
  simp only [oo0Rad1, List.mem_map, List.mem_range]
  exact ⟨a / 2, by omega, by omega⟩

private theorem natAbs_le_sub_of_int {m r : Nat} {s : Int}
    (h1 : 0 ≤ ((2 * m - 1 : Nat) : Int) - (r : Int))
    (h2 : s.natAbs ≤ (((2 * m - 1 : Nat) : Int) - (r : Int)).toNat) :
    r ≤ 2 * m - 1 ∧ s.natAbs ≤ (2 * m - 1) - r := by omega

theorem oo0Excluded_sound {m : Nat} (hm : 2 ≤ m) (hexcl : oo0Excluded m = true) :
    ¬ HasOO0 m := by
  intro ⟨D, xDup, yDup, hxD1, hxD2, hyD1, hyD2, hX, hY⟩
  let u : Int := ((2 * m - 1 : Nat) : Int)
  let ext : Nat := 2 * m - 2
  let T := D.queens.map (fun q => ((q.1 : Int) - (q.2 : Int)) / 2)
  let S := D.queens.map (fun q => ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)
  have hq_od : ∀ q ∈ D.queens, q.1 < 4 * m - 1 ∧ q.1 % 2 = 1 ∧ q.2 < 4 * m - 1 ∧ q.2 % 2 = 1 := by
    intro q hq
    have hx := hX.subset (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hy := hY.subset (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hx' : q.1 < 4 * m - 1 ∧ q.1 % 2 = 1 := by
      cases List.mem_cons.mp hx with | inl h => subst h; exact ⟨hxD1, hxD2⟩ | inr h => exact mem_oddIdx_iff.mp h
    have hy' : q.2 < 4 * m - 1 ∧ q.2 % 2 = 1 := by
      cases List.mem_cons.mp hy with | inl h => subst h; exact ⟨hyD1, hyD2⟩ | inr h => exact mem_oddIdx_iff.mp h
    exact ⟨hx'.1, hx'.2, hy'.1, hy'.2⟩
  have hev_emptyC : ∀ x < 4 * m - 1, x % 2 = 0 → ¬ occCol D x := by
    intro x _ hev ⟨q, hq, hqx⟩; have := hq_od q hq; omega
  have hev_emptyR : ∀ y < 4 * m - 1, y % 2 = 0 → ¬ occRow D y := by
    intro y _ hev ⟨q, hq, hqy⟩; have := hq_od q hq; omega
  have hT_bnd : ∀ d ∈ T, d.natAbs ≤ ext := by
    intro d hd; rw [List.mem_map] at hd; match hd with | ⟨q, hq, hqd⟩ => have := hq_od q hq; subst hqd; omega
  have hS_bnd : ∀ s ∈ S, s.natAbs ≤ ext := by
    intro s hs; rw [List.mem_map] at hs; match hs with | ⟨q, hq, hqs⟩ => have := hq_od q hq; subst hqs; omega
  -- Exact moments:
  let aD : Int := ((xDup : Int) - u) / 2
  let bD : Int := ((yDup : Int) - u) / 2
  let uVal : Int := aD - bD
  let vVal : Int := aD + bD
  have hmom := scaled_diag_moments u D.queens (fun q hq => by have := hq_od q hq; omega)
  have hX1 : sumInt (D.queens.map (fun q => (q.1 : Int) - u)) = 2 * aD := by
    have h1 : D.queens.map (fun q => (q.1 : Int) - u) =
        (D.queens.map Prod.fst).map (fun (x : Nat) => (x : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumInt_perm (hX.map _)]; simp only [List.map_cons, sumInt]
    have hodd := sumInt_oddIdx_shift m (by omega)
    dsimp only [u, aD] at hodd ⊢; rw [hodd]; omega
  have hY1 : sumInt (D.queens.map (fun q => (q.2 : Int) - u)) = 2 * bD := by
    have h1 : D.queens.map (fun q => (q.2 : Int) - u) =
        (D.queens.map Prod.snd).map (fun (y : Nat) => (y : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumInt_perm (hY.map _)]; simp only [List.map_cons, sumInt]
    have hodd := sumInt_oddIdx_shift m (by omega)
    dsimp only [u, bD] at hodd ⊢; rw [hodd]; omega
  have hX2 : sumSqN (D.queens.map (fun q => (q.1 : Int) - u)) =
      4 * (aD.natAbs * aD.natAbs) + symSumSqN (ext : Int) := by
    have h1 : D.queens.map (fun q => (q.1 : Int) - u) =
        (D.queens.map Prod.fst).map (fun (x : Nat) => (x : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumSqN_perm (hX.map _)]; simp only [List.map_cons, sumSqN, sumNat]
    have hodd := sumSqN_oddIdx_shift m (by omega)
    have h2a : ((xDup : Int) - u).natAbs = 2 * aD.natAbs := by dsimp only [u, aD]; omega
    rw [h2a]; unfold sumSqN at hodd; dsimp only [u, ext]; rw [hodd]
    have : 2 * aD.natAbs * (2 * aD.natAbs) = 4 * (aD.natAbs * aD.natAbs) := by grind
    omega
  have hY2 : sumSqN (D.queens.map (fun q => (q.2 : Int) - u)) =
      4 * (bD.natAbs * bD.natAbs) + symSumSqN (ext : Int) := by
    have h1 : D.queens.map (fun q => (q.2 : Int) - u) =
        (D.queens.map Prod.snd).map (fun (y : Nat) => (y : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumSqN_perm (hY.map _)]; simp only [List.map_cons, sumSqN, sumNat]
    have hodd := sumSqN_oddIdx_shift m (by omega)
    have h2b : ((yDup : Int) - u).natAbs = 2 * bD.natAbs := by dsimp only [u, bD]; omega
    rw [h2b]; unfold sumSqN at hodd; dsimp only [u, ext]; rw [hodd]
    have : 2 * bD.natAbs * (2 * bD.natAbs) = 4 * (bD.natAbs * bD.natAbs) := by grind
    omega
  have hT_sum : sumInt T = uVal := by dsimp only [T, uVal]; omega
  have hS_sum : sumInt S = vVal := by dsimp only [S, vVal]; omega
  have hTS_sq : sumSqN T + sumSqN S =
      symSumSqN (ext : Int) + uVal.natAbs * uVal.natAbs + vVal.natAbs * vVal.natAbs := by
    have hid := sq_diag_identity bD aD
    have hu := int_natAbs_sq uVal; have hv := int_natAbs_sq vVal
    have ha := int_natAbs_sq aD; have hb := int_natAbs_sq bD
    have huv : (uVal.natAbs * uVal.natAbs + vVal.natAbs * vVal.natAbs : Nat) =
        2 * (aD.natAbs * aD.natAbs) + 2 * (bD.natAbs * bD.natAbs) := by
      have h1 : uVal * uVal + vVal * vVal = 2 * (aD * aD) + 2 * (bD * bD) := by
        have h2 : bD + aD = aD + bD := Int.add_comm bD aD
        dsimp only [uVal, vVal]; rw [← h2]; omega
      omega
    dsimp only [T, S]; omega
  have huv_par : uVal.natAbs % 2 = vVal.natAbs % 2 := by dsimp only [uVal, vVal]; omega
  have huv_abs : uVal.natAbs + vVal.natAbs ≤ ext := by dsimp only [uVal, vVal, aD, bD, ext, u]; omega
  -- Corner `(0, 0)` forces `0 ∈ T`!
  have h0T : (0 : Int) ∈ T := by
    have hcov := empty_intersection_diag_covered D (by omega : 0 < 4 * m - 1) (by omega : 0 < 4 * m - 1)
      (hev_emptyC 0 (by omega) rfl) (hev_emptyR 0 (by omega) rfl)
    cases hcov with
    | inl hT =>
      match hT with
      | ⟨q, hq, hqt⟩ =>
        have := hq_od q hq
        have hd0 : ((q.1 : Int) - (q.2 : Int)) / 2 = 0 := by unfold diagT at hqt; omega
        exact List.mem_map.mpr ⟨q, hq, hd0⟩
    | inr hS =>
      match hS with
      | ⟨q, hq, hqs⟩ =>
        have := hq_od q hq; unfold diagS at hqs; omega
  -- Parity split: for every queen `(x, y) ∈ O × O`, `d.natAbs % 2 = s.natAbs % 2`!
  let T0 := T.filter (fun x => x.natAbs % 2 == 0)
  let T1 := T.filter (fun x => x.natAbs % 2 == 1)
  let S0 := S.filter (fun x => x.natAbs % 2 == 0)
  let S1 := S.filter (fun x => x.natAbs % 2 == 1)
  have hT0S1_len : T0.length + S1.length = 2 * m := by
    have h := filter_map_add_eq_length D.queens
      (fun q => ((q.1 : Int) - (q.2 : Int)) / 2)
      (fun q => ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)
      (fun x => x.natAbs % 2 == 0) (fun x => x.natAbs % 2 == 1)
      (fun q hq => by
        have := hq_od q hq
        have hev : ((((q.1 : Int) - (q.2 : Int)) / 2) +
            (((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)).natAbs % 2 = 0 := by omega
        by_cases h0 : (((q.1 : Int) - (q.2 : Int)) / 2).natAbs % 2 = 0
        · have h1 : (((q.1 : Int) + (q.2 : Int) - 2 * u) / 2).natAbs % 2 = 0 := by omega
          simp [h0, h1]
        · have h1 : (((q.1 : Int) + (q.2 : Int) - 2 * u) / 2).natAbs % 2 = 1 := by omega
          simp [h0, h1])
    rw [D.card] at h; exact h
  have hT1S0_len : T1.length + S0.length = 2 * m := by
    have hT := (perm_partition_mod2 T).1.length_eq
    have hS := (perm_partition_mod2 S).1.length_eq
    rw [List.length_append] at hT hS
    have hTl : T.length = 2 * m := by simp [T, D.card]
    have hSl : S.length = 2 * m := by simp [S, D.card]
    dsimp only [T0, T1, S0, S1] at hT0S1_len ⊢; omega
  -- Minimal missing radii `r0 ∈ oo0Rad0 m`, `r1 ∈ oo0Rad1 m`:
  let P (r : Nat) : Prop := (r > ext) ∨ ((r : Int) ∉ T) ∨ (-(r : Int) ∉ T)
  have hex0 : ∃ r ∈ oo0Rad0 m, P r := by
    refine ⟨2 * m, ?_, Or.inl (by omega)⟩
    simp only [oo0Rad0, List.mem_map, List.mem_range]; exact ⟨m - 1, by omega, by omega⟩
  have hex1 : ∃ r ∈ oo0Rad1 m, P r := by
    refine ⟨2 * m - 1, ?_, Or.inl (by omega)⟩
    simp only [oo0Rad1, List.mem_map, List.mem_range]; exact ⟨m - 1, by omega, by omega⟩
  match exists_min_in_list P (oo0Rad0 m) hex0, exists_min_in_list P (oo0Rad1 m) hex1 with
  | ⟨r0, hr0_mem, hr0_P, hr0_min⟩, ⟨r1, hr1_mem, hr1_P, hr1_min⟩ =>
    have hr0_ev : r0 % 2 = 0 ∧ 2 ≤ r0 ∧ r0 ≤ 2 * m := by
      simp only [oo0Rad0, List.mem_map, List.mem_range] at hr0_mem
      match hr0_mem with | ⟨i, hi, hi'⟩ => omega
    have hr1_od : r1 % 2 = 1 ∧ r1 ≤ 2 * m - 1 := by
      simp only [oo0Rad1, List.mem_map, List.mem_range] at hr1_mem
      match hr1_mem with | ⟨i, hi, hi'⟩ => omega
    let dMax0 := maxWithPar ((r0 : Int) - 1) 0
    let sMax0 := maxWithPar (u - (r0 : Int)) 1
    let dMax1 := maxWithPar ((r1 : Int) - 1) 1
    let sMax1 := maxWithPar (u - (r1 : Int)) 0
    have hd0_sub : ∀ d ∈ symList dMax0, d ∈ T0 := by
      intro d hd
      have hprop := (maxWithPar_props ((r0 : Int) - 1) 0 (Or.inl rfl)).2.1 d |>.mp hd
      have hdT : d ∈ T := by
        by_cases hdz : d = 0
        · exact hdz ▸ h0T
        · have hr_mem : d.natAbs ∈ oo0Rad0 m := by
            simp only [oo0Rad0, List.mem_map, List.mem_range]
            exact ⟨d.natAbs / 2 - 1, by omega, by omega⟩
          have hnotP := hr0_min d.natAbs hr_mem (by omega)
          have hpos : (d.natAbs : Int) ∈ T := Classical.byContradiction fun h => hnotP (Or.inr (Or.inl h))
          have hneg : -(d.natAbs : Int) ∈ T := Classical.byContradiction fun h => hnotP (Or.inr (Or.inr h))
          by_cases hge : 0 ≤ d
          · exact (by omega : (d.natAbs : Int) = d) ▸ hpos
          · exact (by omega : -(d.natAbs : Int) = d) ▸ hneg
      simp only [T0, List.mem_filter, beq_iff_eq]; exact ⟨hdT, hprop.2.2⟩
    have hd1_sub : ∀ d ∈ symList dMax1, d ∈ T1 := by
      intro d hd
      have hprop := (maxWithPar_props ((r1 : Int) - 1) 1 (Or.inr rfl)).2.1 d |>.mp hd
      have hd_lt : d.natAbs < r1 := by have h1 := hprop.1; have h2 := hprop.2.1; omega
      have hr_mem : d.natAbs ∈ oo0Rad1 m := mem_oo0Rad1_of_lt hr1_od.2 hd_lt hprop.2.2
      have hnotP := hr1_min d.natAbs hr_mem hd_lt
      have hpos : (d.natAbs : Int) ∈ T := Classical.byContradiction fun h => hnotP (Or.inr (Or.inl h))
      have hneg : -(d.natAbs : Int) ∈ T := Classical.byContradiction fun h => hnotP (Or.inr (Or.inr h))
      have hdT : d ∈ T := by
        by_cases hge : 0 ≤ d
        · exact (by omega : (d.natAbs : Int) = d) ▸ hpos
        · exact (by omega : -(d.natAbs : Int) = d) ▸ hneg
      simp only [T1, List.mem_filter, beq_iff_eq]; exact ⟨hdT, hprop.2.2⟩
    have hforceS : ∀ (r : Nat) (s : Int), P r → r ≤ 2 * m - 1 →
        s.natAbs ≤ (2 * m - 1) - r → s.natAbs % 2 = 1 - r % 2 → s ∈ S := by
      intro r s hPr hr_le hs_le hs_par
      have hmiss : (r : Int) ∉ T ∨ -(r : Int) ∉ T := by
        cases hPr with
        | inl hgt =>
          left; intro hmem; have := hT_bnd (r : Int) hmem; omega
        | inr h => exact h
      let x : Nat := (u + s + (r : Int)).toNat
      let y : Nat := (u + s - (r : Int)).toNat
      have ⟨hx1, hx2, hy1, hy2, hxy_diff, hxy_sum⟩ :=
        oo0_empty_sq_arith hm hr_le hs_le hs_par
      cases hmiss with
      | inl hno_pos =>
        have hcov := empty_intersection_diag_covered D hx1 hy1
          (hev_emptyC x hx1 hx2) (hev_emptyR y hy1 hy2)
        cases hcov with
        | inl hT =>
          match hT with
          | ⟨q, hq, hqt⟩ =>
            have := hq_od q hq
            have hdq : ((q.1 : Int) - (q.2 : Int)) / 2 = (r : Int) := by unfold diagT at hqt; omega
            exact absurd (List.mem_map.mpr ⟨q, hq, hdq⟩) hno_pos
        | inr hS =>
          match hS with
          | ⟨q, hq, hqs⟩ =>
            have := hq_od q hq
            have hsq : ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2 = s := by unfold diagS at hqs; omega
            exact List.mem_map.mpr ⟨q, hq, hsq⟩
      | inr hno_neg =>
        have hcov := empty_intersection_diag_covered D hy1 hx1
          (hev_emptyC y hy1 hy2) (hev_emptyR x hx1 hx2)
        cases hcov with
        | inl hT =>
          match hT with
          | ⟨q, hq, hqt⟩ =>
            have := hq_od q hq
            have hdq : ((q.1 : Int) - (q.2 : Int)) / 2 = -(r : Int) := by unfold diagT at hqt; omega
            exact absurd (List.mem_map.mpr ⟨q, hq, hdq⟩) hno_neg
        | inr hS =>
          match hS with
          | ⟨q, hq, hqs⟩ =>
            have := hq_od q hq
            have hsq : ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2 = s := by unfold diagS at hqs; omega
            exact List.mem_map.mpr ⟨q, hq, hsq⟩
    have hs0_sub : ∀ s ∈ symList sMax0, s ∈ S1 := by
      intro s hs
      have hprop := (maxWithPar_props (u - (r0 : Int)) 1 (Or.inr rfl)).2.1 s |>.mp hs
      have ⟨hr0_le, hs_le⟩ := natAbs_le_sub_of_int hprop.1 hprop.2.1
      have hpar : s.natAbs % 2 = 1 - r0 % 2 := by rw [hprop.2.2, hr0_ev.1]
      have hsS := hforceS r0 s hr0_P hr0_le hs_le hpar
      simp only [S1, List.mem_filter, beq_iff_eq]; exact ⟨hsS, hprop.2.2⟩
    have hs1_sub : ∀ s ∈ symList sMax1, s ∈ S0 := by
      intro s hs
      have hprop := (maxWithPar_props (u - (r1 : Int)) 0 (Or.inl rfl)).2.1 s |>.mp hs
      have ⟨hr1_le, hs_le⟩ := natAbs_le_sub_of_int hprop.1 hprop.2.1
      have hpar : s.natAbs % 2 = 1 - r1 % 2 := by rw [hprop.2.2, hr1_od.1]
      have hsS := hforceS r1 s hr1_P hr1_le hs_le hpar
      simp only [S0, List.mem_filter, beq_iff_eq]; exact ⟨hsS, hprop.2.2⟩
    match exists_perm_append_of_nodup_subset (nodup_symList dMax0) hd0_sub,
          exists_perm_append_of_nodup_subset (nodup_symList dMax1) hd1_sub,
          exists_perm_append_of_nodup_subset (nodup_symList sMax0) hs0_sub,
          exists_perm_append_of_nodup_subset (nodup_symList sMax1) hs1_sub with
    | ⟨dEx0, hpd0⟩, ⟨dEx1, hpd1⟩, ⟨sEx0, hps0⟩, ⟨sEx1, hps1⟩ =>
      have hpermT : T.Perm ((symList dMax0 ++ symList dMax1) ++ (dEx0 ++ dEx1)) := by
        have h1 := (perm_partition_mod2 T).1
        have h2 : (T0 ++ T1).Perm ((symList dMax0 ++ dEx0) ++ (symList dMax1 ++ dEx1)) := hpd0.append hpd1
        have h3 : ((symList dMax0 ++ dEx0) ++ (symList dMax1 ++ dEx1)).Perm
            ((symList dMax0 ++ symList dMax1) ++ (dEx0 ++ dEx1)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _
            ((List.perm_append_comm_assoc _ _ _).trans (List.Perm.refl _))
        exact h1.trans (h2.trans h3)
      have hpermS : S.Perm ((symList sMax0 ++ symList sMax1) ++ (sEx0 ++ sEx1)) := by
        have h1 := (perm_partition_mod2 S).1.trans List.perm_append_comm
        have h2 : (S1 ++ S0).Perm ((symList sMax0 ++ sEx0) ++ (symList sMax1 ++ sEx1)) := hps0.append hps1
        have h3 : ((symList sMax0 ++ sEx0) ++ (symList sMax1 ++ sEx1)).Perm
            ((symList sMax0 ++ symList sMax1) ++ (sEx0 ++ sEx1)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _
            ((List.perm_append_comm_assoc _ _ _).trans (List.Perm.refl _))
        exact h1.trans (h2.trans h3)
      have hl0 : symCountN dMax0 + symCountN sMax0 + dEx0.length + sEx0.length = 2 * m := by
        have h1 := hpd0.length_eq; have h2 := hps0.length_eq
        rw [List.length_append, length_symList] at h1 h2; omega
      have hl1 : symCountN dMax1 + symCountN sMax1 + dEx1.length + sEx1.length = 2 * m := by
        have h1 := hpd1.length_eq; have h2 := hps1.length_eq
        rw [List.length_append, length_symList] at h1 h2; omega
      have hTlen : symCountN dMax0 + symCountN dMax1 + (dEx0.length + dEx1.length) = 2 * m := by
        have := hpermT.length_eq; dsimp only [T] at this
        simp only [List.length_append, List.length_map, D.card, length_symList] at this; omega
      have hSlen : symCountN sMax0 + symCountN sMax1 + (sEx0.length + sEx1.length) = 2 * m := by
        have := hpermS.length_eq; dsimp only [S] at this
        simp only [List.length_append, List.length_map, D.card, length_symList] at this; omega
      have hsmD : sumInt (dEx0 ++ dEx1) = uVal := by
        have h := sumInt_perm hpermT
        rw [hT_sum, sumInt_append, sumInt_append, sumInt_symList, sumInt_symList] at h; omega
      have hsmS : sumInt (sEx0 ++ sEx1) = vVal := by
        have h := sumInt_perm hpermS
        rw [hS_sum, sumInt_append, sumInt_append, sumInt_symList, sumInt_symList] at h; omega
      let baseSq := symSumSqN dMax0 + symSumSqN sMax0 + symSumSqN dMax1 + symSumSqN sMax1
      have hsqAll : baseSq + sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) =
          symSumSqN (ext : Int) + uVal.natAbs * uVal.natAbs + vVal.natAbs * vVal.natAbs := by
        have h1 := sumSqN_perm hpermT; have h2 := sumSqN_perm hpermS
        rw [sumSqN_append, sumSqN_append, sumSqN_symList, sumSqN_symList] at h1 h2
        dsimp only [baseSq]; omega
      have hd0p : ∀ x ∈ dEx0, x.natAbs ≤ ext ∧ x.natAbs % 2 = 0 := fun x hx => by
        have hm := hpd0.symm.subset (List.mem_append_right _ hx)
        simp only [T0, List.mem_filter, beq_iff_eq] at hm; exact ⟨hT_bnd x hm.1, hm.2⟩
      have hd1p : ∀ x ∈ dEx1, x.natAbs ≤ ext ∧ x.natAbs % 2 = 1 := fun x hx => by
        have hm := hpd1.symm.subset (List.mem_append_right _ hx)
        simp only [T1, List.mem_filter, beq_iff_eq] at hm; exact ⟨hT_bnd x hm.1, hm.2⟩
      have hs0p : ∀ y ∈ sEx0, y.natAbs ≤ ext ∧ y.natAbs % 2 = 1 := fun y hy => by
        have hm := hps0.symm.subset (List.mem_append_right _ hy)
        simp only [S1, List.mem_filter, beq_iff_eq] at hm; exact ⟨hS_bnd y hm.1, hm.2⟩
      have hs1p : ∀ y ∈ sEx1, y.natAbs ≤ ext ∧ y.natAbs % 2 = 0 := fun y hy => by
        have hm := hps1.symm.subset (List.mem_append_right _ hy)
        simp only [S0, List.mem_filter, beq_iff_eq] at hm; exact ⟨hS_bnd y hm.1, hm.2⟩
      have hgo_true : oo0GoD ext baseSq (symSumSqN (ext : Int)) (sEx0 ++ sEx1).length
          (List.replicate sEx0.length 1 ++ List.replicate sEx1.length 0)
          (dEx0 ++ dEx1).length
          (List.replicate dEx0.length 0 ++ List.replicate dEx1.length 1) 0 0 = true := by
        apply oo0GoD_sound ext baseSq (symSumSqN (ext : Int)) (sEx0 ++ sEx1)
          (List.replicate sEx0.length 1 ++ List.replicate sEx1.length 0)
          (by simp)
          (fun y hy => by rw [List.mem_append] at hy; cases hy with | inl h => exact (hs0p y h).1 | inr h => exact (hs1p y h).1)
          (by rw [List.map_append, map_mod2_const sEx0 1 (fun y hy => (hs0p y hy).2),
                  map_mod2_const sEx1 0 (fun y hy => (hs1p y hy).2)])
          (dEx0 ++ dEx1)
          (List.replicate dEx0.length 0 ++ List.replicate dEx1.length 1) 0 0
          (by simp)
          (fun x hx => by rw [List.mem_append] at hx; cases hx with | inl h => exact (hd0p x h).1 | inr h => exact (hd1p x h).1)
          (by rw [List.map_append, map_mod2_const dEx0 0 (fun x hx => (hd0p x hx).2),
                  map_mod2_const dEx1 1 (fun x hx => (hd1p x hx).2)])
          (by rw [Int.zero_add, hsmD, hsmS]; exact huv_par)
          (by rw [Int.zero_add, hsmD, hsmS]; exact huv_abs)
          (by rw [Int.zero_add, Nat.zero_add, hsmD, hsmS]; exact hsqAll)
      unfold oo0Excluded at hexcl
      have hr0_ok := (List.all_eq_true.mp hexcl) r0 hr0_mem
      dsimp only at hr0_ok
      have hc1 : ¬(symCountN dMax0 + symCountN sMax0 > 2 * m) := by omega
      change (if symCountN dMax0 + symCountN sMax0 > 2 * m then true else _) = true at hr0_ok
      simp only [hc1, ↓reduceIte] at hr0_ok
      have hr1_ok := (List.all_eq_true.mp hr0_ok) r1 hr1_mem
      have hc2 : (symCountN dMax1 + symCountN sMax1 > 2 * m ||
          symCountN dMax0 + symCountN dMax1 > 2 * m ||
          symCountN sMax0 + symCountN sMax1 > 2 * m) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      change (if (symCountN dMax1 + symCountN sMax1 > 2 * m ||
          symCountN dMax0 + symCountN dMax1 > 2 * m ||
          symCountN sMax0 + symCountN sMax1 > 2 * m) then true else _) = true at hr1_ok
      rw [hc2] at hr1_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hr1_ok
      have hremD : 2 * m - symCountN dMax0 - symCountN dMax1 = (dEx0 ++ dEx1).length := by rw [List.length_append]; omega
      have hremS : 2 * m - symCountN sMax0 - symCountN sMax1 = (sEx0 ++ sEx1).length := by rw [List.length_append]; omega
      have hd0_mem : dEx0.length ∈ List.range (min (2 * m - symCountN dMax0 - symCountN sMax0)
          (2 * m - symCountN dMax0 - symCountN dMax1) + 1) := by
        rw [List.mem_range]; rw [List.length_append] at hremD; omega
      have hsp := (List.all_eq_true.mp hr1_ok) dEx0.length hd0_mem
      have hsub1 : 2 * m - symCountN dMax0 - symCountN sMax0 - dEx0.length = sEx0.length := by omega
      have hsub2 : 2 * m - symCountN dMax0 - symCountN dMax1 - dEx0.length = dEx1.length := by omega
      have hsub3 : 2 * m - symCountN sMax0 - symCountN sMax1 -
          (2 * m - symCountN dMax0 - symCountN sMax0 - dEx0.length) = sEx1.length := by omega
      have hc5 : (2 * m - symCountN dMax0 - symCountN dMax1 - dEx0.length +
          (2 * m - symCountN sMax0 - symCountN sMax1 -
            (2 * m - symCountN dMax0 - symCountN sMax0 - dEx0.length)) !=
          2 * m - symCountN dMax1 - symCountN sMax1 ||
          2 * m - symCountN dMax0 - symCountN sMax0 - dEx0.length >
          2 * m - symCountN sMax0 - symCountN sMax1) = false := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; omega
      change (if (2 * m - symCountN dMax0 - symCountN dMax1 - dEx0.length +
          (2 * m - symCountN sMax0 - symCountN sMax1 -
            (2 * m - symCountN dMax0 - symCountN sMax0 - dEx0.length)) !=
          2 * m - symCountN dMax1 - symCountN sMax1 ||
          2 * m - symCountN dMax0 - symCountN sMax0 - dEx0.length >
          2 * m - symCountN sMax0 - symCountN sMax1) then true else _) = true at hsp
      rw [hc5] at hsp; simp only [Bool.false_eq_true, ↓reduceIte] at hsp
      change !oo0GoD ext baseSq (symSumSqN (ext : Int))
          (2 * m - symCountN sMax0 - symCountN sMax1)
          (List.replicate (2 * m - symCountN dMax0 - symCountN sMax0 - dEx0.length) 1 ++
           List.replicate (2 * m - symCountN sMax0 - symCountN sMax1 -
             (2 * m - symCountN dMax0 - symCountN sMax0 - dEx0.length)) 0)
          (2 * m - symCountN dMax0 - symCountN dMax1)
          (List.replicate dEx0.length 0 ++
           List.replicate (2 * m - symCountN dMax0 - symCountN dMax1 - dEx0.length) 1) 0 0 = true at hsp
      rw [hsub3, hsub1, hsub2, hremD, hremS] at hsp
      rw [hgo_true] at hsp
      cases hsp

/-! ### Profile 3: `EO_0` checker & soundness -/

/-- All odd integers in `[lo, hi]` with `mod4N s = res`. -/
def ap4List (lo hi : Int) (res : Nat) : List Int :=
  let shift := (res + 4 - mod4N lo) % 4
  let start := lo + (shift : Int)
  if start > hi then []
  else
    let cnt := (hi - start).toNat / 4 + 1
    (List.range cnt).map (fun (i : Nat) => start + 4 * (i : Int))

theorem nodup_ap4List (lo hi : Int) (res : Nat) : (ap4List lo hi res).Nodup := by
  unfold ap4List; dsimp only; split
  · exact List.nodup_nil
  · exact nodup_map_of_inj List.nodup_range (fun _ _ _ _ h => by omega)

theorem mem_ap4List_iff (lo hi : Int) (res : Nat) (hres : res < 4) (x : Int) :
    x ∈ ap4List lo hi res ↔ lo ≤ x ∧ x ≤ hi ∧ mod4N x = res := by
  unfold ap4List
  dsimp only
  let shift := (res + 4 - mod4N lo) % 4
  let start := lo + (shift : Int)
  have hmlo := mod4N_eq lo; have hmx := mod4N_eq x
  have hmlo_lt := mod4N_lt lo; have hmx_lt := mod4N_lt x
  by_cases hgt : start > hi
  · simp only [show (lo + ↑((res + 4 - mod4N lo) % 4) > hi) from hgt, ↓reduceIte,
      List.not_mem_nil, false_iff]
    dsimp only [start, shift] at hgt; omega
  · simp only [show ¬(lo + ↑((res + 4 - mod4N lo) % 4) > hi) from hgt, ↓reduceIte,
      List.mem_map, List.mem_range]
    dsimp only [start, shift] at hgt
    constructor
    · intro ⟨i, hi', hix⟩; omega
    · intro ⟨h1, h2, h3⟩
      refine ⟨((x - (lo + ((res + 4 - mod4N lo) % 4 : Int))) / 4).toNat, by omega, by omega⟩

/-- Ordered `d` values of residue `res ∈ {1, 3}` (mod 4) in `[-(4m-3), 4m-3]`,
    ordered by increasing `|d|` (`1, -3, 5, -7, ...` for `res = 1`, `-1, 3, -5, 7, ...` for `res = 3`). -/
def eoOrder (m res : Nat) : List Int :=
  (List.range (2 * m - 1)).map fun (i : Nat) =>
    if mod4N ((2 * i + 1 : Nat) : Int) == res then ((2 * i + 1 : Nat) : Int) else -((2 * i + 1 : Nat) : Int)

theorem nodup_eoOrder (m res : Nat) : (eoOrder m res).Nodup := by
  apply nodup_map_of_inj List.nodup_range
  intro i _ j _ h
  split at h <;> split at h <;> omega

theorem mem_eoOrder_iff (m res : Nat) (hm : 1 ≤ m) (hres : res = 1 ∨ res = 3) (d : Int) :
    d ∈ eoOrder m res ↔ d.natAbs ≤ 4 * m - 3 ∧ mod4N d = res := by
  simp only [eoOrder, List.mem_map, List.mem_range]
  have hmd := mod4N_eq d; have hmd_lt := mod4N_lt d
  constructor
  · intro ⟨i, hi, hid⟩
    split at hid <;> rename_i hc
    · simp only [beq_iff_eq] at hc; subst hid; exact ⟨by omega, hc⟩
    · simp only [beq_iff_eq] at hc
      have hma := mod4N_eq ((2 * i + 1 : Nat) : Int)
      have hma_lt := mod4N_lt ((2 * i + 1 : Nat) : Int)
      have hmn := mod4N_eq (-((2 * i + 1 : Nat) : Int))
      have hmn_lt := mod4N_lt (-((2 * i + 1 : Nat) : Int))
      subst hid; exact ⟨by omega, by omega⟩
  · intro ⟨hab, hmr⟩
    refine ⟨d.natAbs / 2, by omega, ?_⟩
    have ha_eq : ((2 * (d.natAbs / 2) + 1 : Nat) : Int) = (d.natAbs : Int) := by omega
    rw [ha_eq]
    have hma := mod4N_eq (d.natAbs : Int); have hma_lt := mod4N_lt (d.natAbs : Int)
    by_cases hge : 0 ≤ d
    · have hda : (d.natAbs : Int) = d := by omega
      rw [hda, hmr]; simp
    · have hda : (d.natAbs : Int) = -d := by omega
      have hne : mod4N (-d) ≠ res := by
        have hmn := mod4N_eq (-d); have hmn_lt := mod4N_lt (-d); omega
      rw [hda]; simp [hne]

/-- `EO_0` neighbourhood of `d` in `E × O` (empty cols `E`, empty rows `O`). -/
def eo0Nbr (m : Nat) (d : Int) (resS : Nat) : List Int :=
  let u2 : Int := ((4 * m - 2 : Nat) : Int)
  let lo := max (-u2 + d) (2 - u2 - d)
  let hi := min (u2 + d) (u2 - 2 - d)
  ap4List lo hi resS

def eo0CheckRem (ext maxW fixedSq2 : Nat) (sdBase ssBase : Int) (sqBase remS : Nat) (rS : List Nat) :
    Nat → List Nat → Int → Nat → Bool
  | 0, _, dAcc, dSqAcc =>
    let w := -(sdBase + dAcc)
    let wa := w.natAbs
    if wa % 2 != 0 || wa > maxW then false
    else
      let targetSq := fixedSq2 + 2 * (wa * wa)
      let usedSq := sqBase + dSqAcc
      usedSq ≤ targetSq && canSumSqMod4 ext remS (w - ssBase) (targetSq - usedSq) rS
  | r + 1, r0 :: rest, dAcc, dSqAcc =>
    let lo0 : Int := -(ext : Int)
    let shift := (r0 + 4 - mod4N lo0) % 4
    let lo := lo0 + (shift : Int)
    if lo > (ext : Int) then false
    else
      let steps := ((ext : Int) - lo).toNat / 4 + 1
      anyStep 4 (fun x =>
        eo0CheckRem ext maxW fixedSq2 sdBase ssBase sqBase remS rS r rest
          (dAcc + x) (dSqAcc + x.natAbs * x.natAbs)) steps lo
  | _, _, _, _ => false

theorem eo0CheckRem_sound (ext maxW fixedSq2 : Nat) (sdBase ssBase : Int) (sqBase : Nat)
    (ss : List Int) (rS : List Nat)
    (hsLen : ss.length = rS.length)
    (hsBnd : ∀ y ∈ ss, y.natAbs ≤ ext)
    (hsMap : ss.map mod4N = rS) :
    ∀ (ds : List Int) (rD : List Nat) (dAcc : Int) (dSqAcc : Nat),
      ds.length = rD.length →
      (∀ x ∈ ds, x.natAbs ≤ ext) →
      ds.map mod4N = rD →
      (∀ r ∈ rD, r < 4) →
      let w := -(sdBase + (dAcc + sumInt ds))
      w.natAbs % 2 = 0 →
      w.natAbs ≤ maxW →
      ssBase + sumInt ss = w →
      sqBase + (dSqAcc + sumSqN ds) + sumSqN ss = fixedSq2 + 2 * (w.natAbs * w.natAbs) →
      eo0CheckRem ext maxW fixedSq2 sdBase ssBase sqBase ss.length rS ds.length rD dAcc dSqAcc = true
  | [], [], dAcc, dSqAcc, _, _, _, _, hw_ev, hw_le, hss, hsq => by
    simp only [List.length_nil, eo0CheckRem, sumInt, sumSqN, List.map_nil, sumNat, Int.add_zero,
      Nat.add_zero] at hw_ev hw_le hss hsq ⊢
    have hcond : ((-(sdBase + dAcc)).natAbs % 2 != 0 || (-(sdBase + dAcc)).natAbs > maxW) = false := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; exact ⟨hw_ev, by omega⟩
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have h1 : -(sdBase + dAcc) - ssBase = sumInt ss := by omega
    have h2 : fixedSq2 + 2 * ((-(sdBase + dAcc)).natAbs * (-(sdBase + dAcc)).natAbs) -
        (sqBase + dSqAcc) = sumSqN ss := by
      have h0 : sumSqN [] = 0 := rfl
      have : sqBase + dSqAcc + sumSqN ss =
          fixedSq2 + 2 * ((-(sdBase + dAcc)).natAbs * (-(sdBase + dAcc)).natAbs) := hsq
      omega
    rw [h1, h2]
    exact canSumSqMod4_sound ext ss rS hsLen hsBnd hsMap
  | x :: xs, r0 :: rest, dAcc, dSqAcc, hlen, hbnd, hmap, hrlt, hw_ev, hw_le, hss, hsq => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    have hx := hbnd x (List.mem_cons_self ..)
    have hr0_lt : r0 < 4 := hrlt r0 (List.mem_cons_self ..)
    have hassoc : dAcc + (x + sumInt xs) = dAcc + x + sumInt xs := by omega
    have ih := eo0CheckRem_sound ext maxW fixedSq2 sdBase ssBase sqBase ss rS hsLen hsBnd hsMap
      xs rest (dAcc + x) (dSqAcc + x.natAbs * x.natAbs)
      (by simpa using hlen) (fun z hz => hbnd z (List.mem_cons_of_mem x hz)) hmap.2
      (fun r hr => hrlt r (List.mem_cons_of_mem r0 hr))
      (by simp only [sumInt] at hw_ev; rw [← hassoc]; exact hw_ev)
      (by simp only [sumInt] at hw_le; rw [← hassoc]; exact hw_le)
      (by simp only [sumInt] at hss; rw [← hassoc]; exact hss)
      (by simp only [sumInt, sumSqN, List.map_cons, sumNat] at hsq ⊢; rw [← hassoc]; omega)
    simp only [List.length_cons, eo0CheckRem]
    let lo0 : Int := -(ext : Int)
    let shift := (r0 + 4 - mod4N lo0) % 4
    let lo := lo0 + (shift : Int)
    have hmx := mod4N_eq x; have hml := mod4N_eq lo0; have hml_lt := mod4N_lt lo0
    have hlo_le : lo ≤ x := by omega
    have hnotgt : ¬(lo > (ext : Int)) := by omega
    change (if lo > (ext : Int) then false else
      anyStep 4 (fun z =>
        eo0CheckRem ext maxW fixedSq2 sdBase ssBase sqBase ss.length rS xs.length rest
          (dAcc + z) (dSqAcc + z.natAbs * z.natAbs)) (((ext : Int) - lo).toNat / 4 + 1) lo) = true
    simp only [hnotgt, ↓reduceIte]
    apply anyStep_of_mem (by omega : (0 : Int) < 4) hlo_le
    · omega
    · omega
    · exact ih
  | [], _ :: _, _, _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _, _, _, _, _ => by simp at hlen

def eo0Excluded (m : Nat) : Bool :=
  let k := 2 * m
  let ext := 4 * m - 3
  let maxW := 4 * m - 4
  let fixedSq2 := 2 * (symSumSqN ((2 * m - 1 : Nat) : Int) + symSumSqN ((2 * m - 2 : Nat) : Int))
  let ord1 := eoOrder m 1
  let ord3 := eoOrder m 3
  let sideInfo (ord : List Int) (resS : Nat) :=
    (List.range (ord.length + 1)).map fun l =>
      let ds := ord.take l
      let ss := match ord[l]? with | some d => eo0Nbr m d resS | none => []
      (ds.length, ss.length, sumInt ds, sumInt ss, sumSqN ds + sumSqN ss)
  let info1 := sideInfo ord1 3
  let info3 := sideInfo ord3 1
  info1.all fun (nd0, ns0, sd0, ss0, sq0) =>
    if nd0 + ns0 > k then true
    else
      let sl0 := k - nd0 - ns0
      info3.all fun (nd1, ns1, sd1, ss1, sq1) =>
        if nd1 + ns1 > k || nd0 + nd1 > k || ns0 + ns1 > k then true
        else
          let sl1 := k - nd1 - ns1
          let remD := k - nd0 - nd1
          let remS := k - ns0 - ns1
          let sdBase := sd0 + sd1
          let ssBase := ss0 + ss1
          let sqBase := sq0 + sq1
          (List.range (min sl0 remD + 1)).all fun rD0 =>
            let rS0 := sl0 - rD0
            let rD1 := remD - rD0
            let rS1 := remS - rS0
            if rD1 + rS1 != sl1 || rS0 > remS then true
            else
              let rD := List.replicate rD0 1 ++ List.replicate rD1 3
              let rS := List.replicate rS0 3 ++ List.replicate rS1 1
              !eo0CheckRem ext maxW fixedSq2 sdBase ssBase sqBase remS rS remD rD 0 0

/-- Generic first-missing-index lemma for any ordered list `ord : List Int`. -/
theorem exists_first_missing_idx (ord T : List Int) :
    ∃ l ≤ ord.length,
      (∀ x ∈ ord.take l, x ∈ T) ∧
      (∀ d, ord[l]? = some d → d ∉ T) := by
  induction ord with
  | nil => exact ⟨0, Nat.le_refl 0, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons a as ih =>
    by_cases ha : a ∈ T
    · match ih with
      | ⟨l, hl, htake, hmiss⟩ =>
        refine ⟨l + 1, Nat.succ_le_succ hl, ?_, ?_⟩
        · intro x hx
          simp only [List.take_succ_cons, List.mem_cons] at hx
          cases hx with | inl h => exact h ▸ ha | inr h => exact htake x h
        · intro d hd; simp only [List.getElem?_cons_succ] at hd; exact hmiss d hd
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · intro _ h; cases h
      · intro d hd; simp only [List.getElem?_cons_zero, Option.some.injEq] at hd; exact hd ▸ ha

private theorem eo0_empty_sq_arith {m resS : Nat} {d s : Int} (hm : 2 ≤ m)
    (hres : resS = 1 ∨ resS = 3) (hsum4 : mod4N d + resS = 4)
    (hs : s ∈ eo0Nbr m d resS) :
    let u : Int := ((2 * m - 1 : Nat) : Int)
    let x : Nat := ((s - d + 2 * u) / 2).toNat
    let y : Nat := ((s + d + 2 * u) / 2).toNat
    x < 4 * m - 1 ∧ x % 2 = 0 ∧ y < 4 * m - 1 ∧ y % 2 = 1 ∧
    (y : Int) - (x : Int) = d ∧ (x : Int) + (y : Int) - 2 * u = s := by
  unfold eo0Nbr at hs
  have hmem := (mem_ap4List_iff _ _ resS (by omega) s).mp hs
  have hmd := mod4N_eq d; have hms := mod4N_eq s
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem eo0Excluded_sound {m : Nat} (hm : 2 ≤ m) (hexcl : eo0Excluded m = true) :
    ¬ HasEO0 m := by
  intro ⟨D, xDup, hxD1, hxD2, hX, hY⟩
  let u : Int := ((2 * m - 1 : Nat) : Int)
  let ext : Nat := 4 * m - 3
  let T := D.queens.map (fun q => (q.2 : Int) - (q.1 : Int))
  let S := D.queens.map (fun q => (q.1 : Int) + (q.2 : Int) - 2 * u)
  have hq_eo : ∀ q ∈ D.queens, q.1 < 4 * m - 1 ∧ q.1 % 2 = 1 ∧ q.2 < 4 * m - 1 ∧ q.2 % 2 = 0 := by
    intro q hq
    have hx := hX.subset (List.mem_map.mpr ⟨q, hq, rfl⟩)
    have hy := mem_evenIdx_iff.mp (hY.subset (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have hx' : q.1 < 4 * m - 1 ∧ q.1 % 2 = 1 := by
      cases List.mem_cons.mp hx with | inl h => subst h; exact ⟨hxD1, hxD2⟩ | inr h => exact mem_oddIdx_iff.mp h
    exact ⟨hx'.1, hx'.2, hy.1, hy.2⟩
  have hev_emptyC : ∀ x < 4 * m - 1, x % 2 = 0 → ¬ occCol D x := by
    intro x _ hev ⟨q, hq, hqx⟩; have := hq_eo q hq; omega
  have hodd_emptyR : ∀ y < 4 * m - 1, y % 2 = 1 → ¬ occRow D y := by
    intro y _ hodd ⟨q, hq, hqy⟩; have := hq_eo q hq; omega
  have hT_props : ∀ d ∈ T, d.natAbs ≤ ext ∧ (mod4N d = 1 ∨ mod4N d = 3) := by
    intro d hd; rw [List.mem_map] at hd; match hd with
    | ⟨q, hq, hqd⟩ =>
      have := hq_eo q hq; subst hqd
      have hm4 := mod4N_eq ((q.2 : Int) - (q.1 : Int)); have hml := mod4N_lt ((q.2 : Int) - (q.1 : Int))
      exact ⟨by omega, by omega⟩
  have hS_props : ∀ s ∈ S, s.natAbs ≤ ext ∧ (mod4N s = 1 ∨ mod4N s = 3) := by
    intro s hs; rw [List.mem_map] at hs; match hs with
    | ⟨q, hq, hqs⟩ =>
      have := hq_eo q hq; subst hqs
      have hm4 := mod4N_eq ((q.1 : Int) + (q.2 : Int) - 2 * u); have hml := mod4N_lt ((q.1 : Int) + (q.2 : Int) - 2 * u)
      exact ⟨by omega, by omega⟩
  -- Moments:
  let w : Int := (xDup : Int) - u
  have hmom := unscaled_diag_moments u D.queens
  have hX1 : sumInt (D.queens.map (fun q => (q.1 : Int) - u)) = w := by
    have h1 : D.queens.map (fun q => (q.1 : Int) - u) =
        (D.queens.map Prod.fst).map (fun (x : Nat) => (x : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumInt_perm (hX.map _)]; simp only [List.map_cons, sumInt]
    have hodd := sumInt_oddIdx_shift m (by omega)
    dsimp only [u, w] at hodd ⊢; rw [hodd]; omega
  have hY1 : sumInt (D.queens.map (fun q => (q.2 : Int) - u)) = 0 := by
    have h1 : D.queens.map (fun q => (q.2 : Int) - u) =
        (D.queens.map Prod.snd).map (fun (y : Nat) => (y : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumInt_perm (hY.map _)]; exact sumInt_evenIdx_shift m (by omega)
  have hX2 : sumSqN (D.queens.map (fun q => (q.1 : Int) - u)) =
      w.natAbs * w.natAbs + symSumSqN ((2 * m - 2 : Nat) : Int) := by
    have h1 : D.queens.map (fun q => (q.1 : Int) - u) =
        (D.queens.map Prod.fst).map (fun (x : Nat) => (x : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumSqN_perm (hX.map _)]; simp only [List.map_cons, sumSqN, sumNat]
    have hodd := sumSqN_oddIdx_shift m (by omega)
    unfold sumSqN at hodd; rw [hodd]
  have hY2 : sumSqN (D.queens.map (fun q => (q.2 : Int) - u)) = symSumSqN ((2 * m - 1 : Nat) : Int) := by
    have h1 : D.queens.map (fun q => (q.2 : Int) - u) =
        (D.queens.map Prod.snd).map (fun (y : Nat) => (y : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumSqN_perm (hY.map _)]; exact sumSqN_evenIdx_shift m (by omega)
  have hT_sum : sumInt T = -w := by dsimp only [T]; omega
  have hS_sum : sumInt S = w := by dsimp only [S]; omega
  have hTS_sq : sumSqN T + sumSqN S =
      2 * (symSumSqN ((2 * m - 1 : Nat) : Int) + symSumSqN ((2 * m - 2 : Nat) : Int)) +
        2 * (w.natAbs * w.natAbs) := by dsimp only [T, S]; omega
  have hw_ev : w.natAbs % 2 = 0 := by dsimp only [w]; omega
  have hw_le : w.natAbs ≤ 4 * m - 4 := by dsimp only [w]; omega
  -- Mod-4 split: for every queen, `d + s = 2*(y - u) ≡ 2 (mod 4)` ⇒ `mod4N d = mod4N s`!
  let T1 := T.filter (fun x => mod4N x == 1)
  let T3 := T.filter (fun x => mod4N x == 3)
  let S1 := S.filter (fun x => mod4N x == 1)
  let S3 := S.filter (fun x => mod4N x == 3)
  have hT1S3_len : T1.length + S3.length = 2 * m := by
    have h := filter_map_add_eq_length D.queens
      (fun q => (q.2 : Int) - (q.1 : Int))
      (fun q => (q.1 : Int) + (q.2 : Int) - 2 * u)
      (fun x => mod4N x == 1) (fun x => mod4N x == 3)
      (fun q hq => by
        have := hq_eo q hq
        have hmd := mod4N_eq ((q.2 : Int) - (q.1 : Int)); have hmdl := mod4N_lt ((q.2 : Int) - (q.1 : Int))
        have hms := mod4N_eq ((q.1 : Int) + (q.2 : Int) - 2 * u); have hmsl := mod4N_lt ((q.1 : Int) + (q.2 : Int) - 2 * u)
        have heq : mod4N ((q.2 : Int) - (q.1 : Int)) = mod4N ((q.1 : Int) + (q.2 : Int) - 2 * u) := by omega
        have hodd : mod4N ((q.2 : Int) - (q.1 : Int)) = 1 ∨ mod4N ((q.2 : Int) - (q.1 : Int)) = 3 := by omega
        cases hodd with | inl h1 => simp [h1, ← heq] | inr h3 => simp [h3, ← heq])
    rw [D.card] at h; exact h
  have hT3S1_len : T3.length + S1.length = 2 * m := by
    have hT := (perm_partition_mod4_odd T (fun d hd => (hT_props d hd).2)).1.length_eq
    have hS := (perm_partition_mod4_odd S (fun s hs => (hS_props s hs).2)).1.length_eq
    rw [List.length_append] at hT hS
    have hTl : T.length = 2 * m := by simp [T, D.card]
    have hSl : S.length = 2 * m := by simp [S, D.card]
    dsimp only [T1, T3, S1, S3] at hT1S3_len ⊢; omega
  -- Helper: if `d ∉ T` and `s ∈ eo0Nbr m d resS` (with `mod4N d + resS = 4`), then `s ∈ S`!
  have hforceS : ∀ (d : Int) (resS : Nat), (resS = 1 ∨ resS = 3) → mod4N d + resS = 4 →
      d ∉ T → ∀ s ∈ eo0Nbr m d resS, s ∈ S := by
    intro d resS hres hsum4 hd_miss s hs
    have ⟨hx1, hx2, hy1, hy2, hxy_d, hxy_s⟩ := eo0_empty_sq_arith hm hres hsum4 hs
    let x : Nat := ((s - d + 2 * u) / 2).toNat
    let y : Nat := ((s + d + 2 * u) / 2).toNat
    have hcov := empty_intersection_diag_covered D hx1 hy1
      (hev_emptyC x hx1 hx2) (hodd_emptyR y hy1 hy2)
    cases hcov with
    | inl hT =>
      match hT with
      | ⟨q, hq, hqt⟩ =>
        have hdq : (q.2 : Int) - (q.1 : Int) = d := by unfold diagT at hqt; omega
        exact absurd (List.mem_map.mpr ⟨q, hq, hdq⟩) hd_miss
    | inr hS =>
      match hS with
      | ⟨q, hq, hqs⟩ =>
        have hsq : (q.1 : Int) + (q.2 : Int) - 2 * u = s := by unfold diagS at hqs; omega
        exact List.mem_map.mpr ⟨q, hq, hsq⟩
  let ord1 := eoOrder m 1
  let ord3 := eoOrder m 3
  match exists_first_missing_idx ord1 T, exists_first_missing_idx ord3 T with
  | ⟨l0, hl0_le, htake0, hmiss0⟩, ⟨l1, hl1_le, htake1, hmiss1⟩ =>
    let d0 := ord1.take l0
    let s0 := match ord1[l0]? with | some d => eo0Nbr m d 3 | none => []
    let d1 := ord3.take l1
    let s1 := match ord3[l1]? with | some d => eo0Nbr m d 1 | none => []
    have hd0_sub : ∀ d ∈ d0, d ∈ T1 := by
      intro d hd
      have hord : d ∈ ord1 := List.mem_of_mem_take hd
      have hmod := (mem_eoOrder_iff m 1 (by omega) (Or.inl rfl) d).mp hord
      simp only [T1, List.mem_filter, beq_iff_eq]; exact ⟨htake0 d hd, hmod.2⟩
    have hd1_sub : ∀ d ∈ d1, d ∈ T3 := by
      intro d hd
      have hord : d ∈ ord3 := List.mem_of_mem_take hd
      have hmod := (mem_eoOrder_iff m 3 (by omega) (Or.inr rfl) d).mp hord
      simp only [T3, List.mem_filter, beq_iff_eq]; exact ⟨htake1 d hd, hmod.2⟩
    have hs0_sub : ∀ s ∈ s0, s ∈ S3 := by
      intro s hs; dsimp only [s0] at hs
      cases hget : ord1[l0]? with
      | none => rw [hget] at hs; cases hs
      | some d =>
        rw [hget] at hs
        have hd_in : d ∈ ord1 := List.mem_of_getElem? hget
        have hdm := (mem_eoOrder_iff m 1 (by omega) (Or.inl rfl) d).mp hd_in
        have hsS := hforceS d 3 (Or.inr rfl) (by omega) (hmiss0 d hget) s hs
        have hsm := (mem_ap4List_iff _ _ 3 (by omega) s).mp hs
        simp only [S3, List.mem_filter, beq_iff_eq]; exact ⟨hsS, hsm.2.2⟩
    have hs1_sub : ∀ s ∈ s1, s ∈ S1 := by
      intro s hs; dsimp only [s1] at hs
      cases hget : ord3[l1]? with
      | none => rw [hget] at hs; cases hs
      | some d =>
        rw [hget] at hs
        have hd_in : d ∈ ord3 := List.mem_of_getElem? hget
        have hdm := (mem_eoOrder_iff m 3 (by omega) (Or.inr rfl) d).mp hd_in
        have hsS := hforceS d 1 (Or.inl rfl) (by omega) (hmiss1 d hget) s hs
        have hsm := (mem_ap4List_iff _ _ 1 (by omega) s).mp hs
        simp only [S1, List.mem_filter, beq_iff_eq]; exact ⟨hsS, hsm.2.2⟩
    have hd0_nd : d0.Nodup := (nodup_eoOrder m 1).take
    have hd1_nd : d1.Nodup := (nodup_eoOrder m 3).take
    have hs0_nd : s0.Nodup := by dsimp only [s0]; cases ord1[l0]? with | none => simp | some d => exact nodup_ap4List _ _ _
    have hs1_nd : s1.Nodup := by dsimp only [s1]; cases ord3[l1]? with | none => simp | some d => exact nodup_ap4List _ _ _
    match exists_perm_append_of_nodup_subset hd0_nd hd0_sub,
          exists_perm_append_of_nodup_subset hd1_nd hd1_sub,
          exists_perm_append_of_nodup_subset hs0_nd hs0_sub,
          exists_perm_append_of_nodup_subset hs1_nd hs1_sub with
    | ⟨dEx0, hpd0⟩, ⟨dEx1, hpd1⟩, ⟨sEx0, hps0⟩, ⟨sEx1, hps1⟩ =>
      have hpermT : T.Perm ((d0 ++ d1) ++ (dEx0 ++ dEx1)) := by
        have h1 := (perm_partition_mod4_odd T (fun d hd => (hT_props d hd).2)).1
        have h2 : (T1 ++ T3).Perm ((d0 ++ dEx0) ++ (d1 ++ dEx1)) := hpd0.append hpd1
        have h3 : ((d0 ++ dEx0) ++ (d1 ++ dEx1)).Perm ((d0 ++ d1) ++ (dEx0 ++ dEx1)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _
            ((List.perm_append_comm_assoc _ _ _).trans (List.Perm.refl _))
        exact h1.trans (h2.trans h3)
      have hpermS : S.Perm ((s0 ++ s1) ++ (sEx0 ++ sEx1)) := by
        have h1 := (perm_partition_mod4_odd S (fun s hs => (hS_props s hs).2)).1.trans List.perm_append_comm
        have h2 : (S3 ++ S1).Perm ((s0 ++ sEx0) ++ (s1 ++ sEx1)) := hps0.append hps1
        have h3 : ((s0 ++ sEx0) ++ (s1 ++ sEx1)).Perm ((s0 ++ s1) ++ (sEx0 ++ sEx1)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _
            ((List.perm_append_comm_assoc _ _ _).trans (List.Perm.refl _))
        exact h1.trans (h2.trans h3)
      have hl0_sum : d0.length + s0.length + dEx0.length + sEx0.length = 2 * m := by
        have h1 := hpd0.length_eq; have h2 := hps0.length_eq; rw [List.length_append] at h1 h2; omega
      have hl1_sum : d1.length + s1.length + dEx1.length + sEx1.length = 2 * m := by
        have h1 := hpd1.length_eq; have h2 := hps1.length_eq; rw [List.length_append] at h1 h2; omega
      have hTlen : d0.length + d1.length + (dEx0.length + dEx1.length) = 2 * m := by
        have := hpermT.length_eq; simp only [T, List.length_append, List.length_map, D.card] at this; omega
      have hSlen : s0.length + s1.length + (sEx0.length + sEx1.length) = 2 * m := by
        have := hpermS.length_eq; simp only [S, List.length_append, List.length_map, D.card] at this; omega
      let sdBase := sumInt d0 + sumInt d1
      let ssBase := sumInt s0 + sumInt s1
      let sqBase := (sumSqN d0 + sumSqN s0) + (sumSqN d1 + sumSqN s1)
      let fixedSq2 := 2 * (symSumSqN ((2 * m - 1 : Nat) : Int) + symSumSqN ((2 * m - 2 : Nat) : Int))
      have hsmD : sdBase + sumInt (dEx0 ++ dEx1) = -w := by
        have h := sumInt_perm hpermT; rw [hT_sum, sumInt_append, sumInt_append] at h; dsimp only [sdBase]; omega
      have hsmS : ssBase + sumInt (sEx0 ++ sEx1) = w := by
        have h := sumInt_perm hpermS; rw [hS_sum, sumInt_append, sumInt_append] at h; dsimp only [ssBase]; omega
      have hsqAll : sqBase + sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) =
          fixedSq2 + 2 * (w.natAbs * w.natAbs) := by
        have h1 := sumSqN_perm hpermT; have h2 := sumSqN_perm hpermS
        rw [sumSqN_append, sumSqN_append] at h1 h2; dsimp only [sqBase, fixedSq2]; omega
      have hd0p : ∀ x ∈ dEx0, x.natAbs ≤ ext ∧ mod4N x = 1 := fun x hx => by
        have hm := hpd0.symm.subset (List.mem_append_right _ hx)
        simp only [T1, List.mem_filter, beq_iff_eq] at hm; exact ⟨(hT_props x hm.1).1, hm.2⟩
      have hd1p : ∀ x ∈ dEx1, x.natAbs ≤ ext ∧ mod4N x = 3 := fun x hx => by
        have hm := hpd1.symm.subset (List.mem_append_right _ hx)
        simp only [T3, List.mem_filter, beq_iff_eq] at hm; exact ⟨(hT_props x hm.1).1, hm.2⟩
      have hs0p : ∀ y ∈ sEx0, y.natAbs ≤ ext ∧ mod4N y = 3 := fun y hy => by
        have hm := hps0.symm.subset (List.mem_append_right _ hy)
        simp only [S3, List.mem_filter, beq_iff_eq] at hm; exact ⟨(hS_props y hm.1).1, hm.2⟩
      have hs1p : ∀ y ∈ sEx1, y.natAbs ≤ ext ∧ mod4N y = 1 := fun y hy => by
        have hm := hps1.symm.subset (List.mem_append_right _ hy)
        simp only [S1, List.mem_filter, beq_iff_eq] at hm; exact ⟨(hS_props y hm.1).1, hm.2⟩
      have hrem_true : eo0CheckRem ext (4 * m - 4) fixedSq2 sdBase ssBase sqBase
          (sEx0 ++ sEx1).length (List.replicate sEx0.length 3 ++ List.replicate sEx1.length 1)
          (dEx0 ++ dEx1).length (List.replicate dEx0.length 1 ++ List.replicate dEx1.length 3) 0 0 = true := by
        apply eo0CheckRem_sound ext (4 * m - 4) fixedSq2 sdBase ssBase sqBase (sEx0 ++ sEx1)
          (List.replicate sEx0.length 3 ++ List.replicate sEx1.length 1)
          (by simp)
          (fun y hy => by rw [List.mem_append] at hy; cases hy with | inl h => exact (hs0p y h).1 | inr h => exact (hs1p y h).1)
          (by rw [List.map_append, map_mod4N_const sEx0 3 (fun y hy => (hs0p y hy).2),
                  map_mod4N_const sEx1 1 (fun y hy => (hs1p y hy).2)])
          (dEx0 ++ dEx1)
          (List.replicate dEx0.length 1 ++ List.replicate dEx1.length 3) 0 0
          (by simp)
          (fun x hx => by rw [List.mem_append] at hx; cases hx with | inl h => exact (hd0p x h).1 | inr h => exact (hd1p x h).1)
          (by rw [List.map_append, map_mod4N_const dEx0 1 (fun x hx => (hd0p x hx).2),
                  map_mod4N_const dEx1 3 (fun x hx => (hd1p x hx).2)])
          (fun r hr => by rw [List.mem_append] at hr; cases hr with
            | inl h => have := List.eq_of_mem_replicate h; omega
            | inr h => have := List.eq_of_mem_replicate h; omega)
          (by have : -(sdBase + (0 + sumInt (dEx0 ++ dEx1))) = w := by omega
              rw [this]; exact hw_ev)
          (by have : -(sdBase + (0 + sumInt (dEx0 ++ dEx1))) = w := by omega
              rw [this]; exact hw_le)
          (by omega)
          (by have : -(sdBase + (0 + sumInt (dEx0 ++ dEx1))) = w := by omega
              rw [this, Nat.zero_add]; exact hsqAll)
      unfold eo0Excluded at hexcl
      have hi0_mem : (d0.length, s0.length, sumInt d0, sumInt s0, sumSqN d0 + sumSqN s0) ∈
          (List.range (ord1.length + 1)).map (fun l =>
            let ds := ord1.take l
            let ss := match ord1[l]? with | some d => eo0Nbr m d 3 | none => []
            (ds.length, ss.length, sumInt ds, sumInt ss, sumSqN ds + sumSqN ss)) :=
        List.mem_map.mpr ⟨l0, List.mem_range.mpr (by omega), rfl⟩
      have hi1_mem : (d1.length, s1.length, sumInt d1, sumInt s1, sumSqN d1 + sumSqN s1) ∈
          (List.range (ord3.length + 1)).map (fun l =>
            let ds := ord3.take l
            let ss := match ord3[l]? with | some d => eo0Nbr m d 1 | none => []
            (ds.length, ss.length, sumInt ds, sumInt ss, sumSqN ds + sumSqN ss)) :=
        List.mem_map.mpr ⟨l1, List.mem_range.mpr (by omega), rfl⟩
      have hok0 := (List.all_eq_true.mp hexcl) _ hi0_mem
      dsimp only at hok0
      have hc1 : ¬(d0.length + s0.length > 2 * m) := by omega
      simp only [hc1, ↓reduceIte] at hok0
      have hok1 := (List.all_eq_true.mp hok0) _ hi1_mem
      have hc2 : (d1.length + s1.length > 2 * m || d0.length + d1.length > 2 * m ||
          s0.length + s1.length > 2 * m) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      change (if (d1.length + s1.length > 2 * m || d0.length + d1.length > 2 * m ||
          s0.length + s1.length > 2 * m) = true then true else _) = true at hok1
      rw [hc2] at hok1; simp only [Bool.false_eq_true, ↓reduceIte] at hok1
      have hremD : 2 * m - d0.length - d1.length = (dEx0 ++ dEx1).length := by rw [List.length_append]; omega
      have hremS : 2 * m - s0.length - s1.length = (sEx0 ++ sEx1).length := by rw [List.length_append]; omega
      have hd0_mem : dEx0.length ∈ List.range (min (2 * m - d0.length - s0.length)
          (2 * m - d0.length - d1.length) + 1) := by
        rw [List.mem_range]; rw [List.length_append] at hremD; omega
      have hsp := (List.all_eq_true.mp hok1) dEx0.length hd0_mem
      have hsub1 : 2 * m - d0.length - s0.length - dEx0.length = sEx0.length := by omega
      have hsub2 : 2 * m - d0.length - d1.length - dEx0.length = dEx1.length := by omega
      have hsub3 : 2 * m - s0.length - s1.length -
          (2 * m - d0.length - s0.length - dEx0.length) = sEx1.length := by omega
      have hc5 : (2 * m - d0.length - d1.length - dEx0.length +
          (2 * m - s0.length - s1.length - (2 * m - d0.length - s0.length - dEx0.length)) !=
          2 * m - d1.length - s1.length ||
          2 * m - d0.length - s0.length - dEx0.length > 2 * m - s0.length - s1.length) = false := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; omega
      rw [hc5] at hsp; simp only [Bool.false_eq_true, ↓reduceIte] at hsp
      rw [hsub3, hsub1, hsub2, hremD, hremS] at hsp
      change !eo0CheckRem ext (4 * m - 4) fixedSq2 sdBase ssBase sqBase
          (sEx0 ++ sEx1).length (List.replicate sEx0.length 3 ++ List.replicate sEx1.length 1)
          (dEx0 ++ dEx1).length (List.replicate dEx0.length 1 ++ List.replicate dEx1.length 3) 0 0 = true at hsp
      rw [hrem_true] at hsp
      cases hsp

#print axioms eeExcluded_sound
#print axioms no_ee_q67_of_check
#print axioms oo0Excluded_sound
#print axioms eo0Excluded_sound

end QueenDom.OddOrthodoxPureCheckers
