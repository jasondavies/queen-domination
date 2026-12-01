/-
  QueenDom/OddOrthodoxHoleCheckers.lean

  Formal verification (pure Lean 4 core, zero Mathlib, zero `sorry`, zero `native_decide`)
  of Priority 4 (Part 3):
    Executable moment checkers and complete soundness proofs for the three
    exceptional-line ("hole") orthodox profiles on `Q_(4m-1)`:
      4. `EO_1` (`eo1Excluded_sound`),
      5. `OO_1` (`oo1Excluded_sound`, allowing arbitrary `y0, yDup ∈ O`, strictly
         stronger than the Python script which assumed `yDup = y0`),
      6. `OO_2` (`oo2PairExcluded_sound` + `oo2RowExcluded_sound` using our O(1)
         closed-form interval-minus-holes evaluator),
    plus the master composition theorems `no_orthodox_of_checks` (general `m ≥ 2`)
    and `no_orthodox_q67_of_checks` (end-to-end `Q_67` orthodox exclusion composing
    with `QueenDom.Q67Orthodox.no_q67_ee_candidate`).
-/

import QueenDom.BoardCore
import QueenDom.EvenOddlineMoments
import QueenDom.Q67Orthodox
import QueenDom.OddOrthodoxProfiles
import QueenDom.OddOrthodoxArith
import QueenDom.OddOrthodoxPureCheckers

namespace QueenDom.OddOrthodoxHoleCheckers

open QueenDom.BoardCore
open QueenDom.EvenOddlineMoments
open QueenDom.OddOrthodoxProfiles
open QueenDom.OddOrthodoxArith
open QueenDom.OddOrthodoxPureCheckers

/-! ### Shared Leaf type & ordered diff list for `OO_1` / `OO_2` -/

abbrev Leaf := Nat × Nat × Nat × Int × Int × Nat

def ooOrder (ext p : Nat) : List Int :=
  if p == 0 then
    0 :: ((List.range (ext / 2)).flatMap (fun i => [((2 * i + 2 : Nat) : Int), -((2 * i + 2 : Nat) : Int)]))
  else
    (List.range ((ext + 1) / 2)).flatMap (fun i => [((2 * i + 1 : Nat) : Int), -((2 * i + 1 : Nat) : Int)])

theorem nodup_ooOrder (ext p : Nat) (hp : p = 0 ∨ p = 1) : (ooOrder ext p).Nodup := by
  have hflat : ∀ (k : Nat) (f : Nat → Nat), (∀ i j, f i = f j → i = j) → (∀ i, 0 < f i) →
      ((List.range k).flatMap (fun i => [((f i : Nat) : Int), -((f i : Nat) : Int)])).Nodup := by
    intro k f hinj hpos
    have hnd : ∀ (L : List Nat), L.Nodup →
        (L.flatMap (fun i => [((f i : Nat) : Int), -((f i : Nat) : Int)])).Nodup := by
      intro L; induction L with
      | nil => intro _; exact List.nodup_nil
      | cons a t ih =>
        intro hL
        rw [List.nodup_cons] at hL
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
          List.mem_cons, List.mem_flatMap, not_or]
        refine ⟨⟨by have := hpos a; omega, ?_⟩, ?_, ih hL.2⟩
        · intro ⟨j, hj, hmem⟩
          simp only [List.not_mem_nil, or_false] at hmem
          cases hmem with
          | inl h => exact hL.1 (hinj a j (by omega) ▸ hj)
          | inr h => have := hpos a; have := hpos j; omega
        · intro ⟨j, hj, hmem⟩
          simp only [List.not_mem_nil, or_false] at hmem
          cases hmem with
          | inl h => have := hpos a; have := hpos j; omega
          | inr h => exact hL.1 (hinj a j (by omega) ▸ hj)
    exact hnd (List.range k) List.nodup_range
  unfold ooOrder
  cases hp with
  | inl hp0 =>
    subst hp0; simp only [beq_self_eq_true, ↓reduceIte, List.nodup_cons, List.mem_flatMap]
    refine ⟨?_, hflat (ext / 2) (fun i => 2 * i + 2) (fun _ _ h => by omega) (fun _ => by omega)⟩
    intro ⟨i, _, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
  | inr hp1 =>
    subst hp1; simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact hflat ((ext + 1) / 2) (fun i => 2 * i + 1) (fun _ _ h => by omega) (fun _ => by omega)

theorem mem_ooOrder_iff (ext p : Nat) (hp : p = 0 ∨ p = 1) (d : Int) :
    d ∈ ooOrder ext p ↔ d.natAbs ≤ ext ∧ d.natAbs % 2 = p := by
  unfold ooOrder
  cases hp with
  | inl hp0 =>
    subst hp0
    simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false]
    constructor
    · intro h
      cases h with
      | inl h0 => subst h0; omega
      | inr h1 => match h1 with | ⟨i, hi, h2⟩ => cases h2 with | inl h => omega | inr h => omega
    · intro ⟨hab, hev⟩
      by_cases hd0 : d = 0
      · exact Or.inl hd0
      · right; refine ⟨d.natAbs / 2 - 1, by omega, ?_⟩
        by_cases hge : 0 ≤ d
        · left; omega
        · right; omega
  | inr hp1 =>
    subst hp1
    simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro ⟨i, hi, h2⟩; cases h2 with | inl h => omega | inr h => omega
    · intro ⟨hab, hod⟩
      refine ⟨d.natAbs / 2, by omega, ?_⟩
      by_cases hge : 0 ≤ d
      · left; omega
      · right; omega

/-- Helper: partition a list `l` of `Coord` by removing the unique queen with `q.1 = x0`. -/
theorem extract_unique_col_queen {m x0 : Nat} {D : DomSet (4 * m - 1) (2 * m)}
    (_hx0_ev : x0 % 2 = 0)
    (hX : (D.queens.map Prod.fst).Perm (x0 :: oddIdx m)) :
    ∃ (y0 : Nat) (body : List Coord),
      D.queens.Perm ((x0, y0) :: body) ∧
      (body.map Prod.fst).Perm (oddIdx m) := by
  have hx0_mem : x0 ∈ D.queens.map Prod.fst := hX.symm.subset (List.mem_cons_self ..)
  match List.mem_map.mp hx0_mem with
  | ⟨q, hq_mem, hq_fst⟩ =>
    have hq_eq : q = (x0, q.2) := Prod.ext hq_fst rfl
    rw [hq_eq] at hq_mem
    refine ⟨q.2, D.queens.erase (x0, q.2), List.perm_cons_erase hq_mem, ?_⟩
    have h1 := (List.perm_cons_erase hq_mem).symm.map Prod.fst
    simp only [List.map_cons] at h1
    exact (List.perm_cons x0).mp (h1.trans hX)

/-! ### Profile 4: `EO_1` checker & soundness -/

def eo1SideLeaves (m x0 resD : Nat) : List Leaf :=
  let body := 2 * m - 1
  let u2 : Int := ((4 * m - 2 : Nat) : Int)
  let resS := 4 - resD
  let ord := eoOrder m resD
  let allLeaf : List Leaf :=
    if ord.length ≤ body then [(ord.length, 0, body - ord.length, sumInt ord, 0, sumSqN ord)] else []
  let idxLeaves := (List.range ord.length).flatMap fun l =>
    match ord[l]? with
    | none => []
    | some d1 =>
      let baseD := ord.take l
      let fullS := eo0Nbr m d1 resS
      let h1 : Int := 2 * (x0 : Int) - u2 + d1
      let hasH1 := fullS.contains h1
      let baseS := if hasH1 then fullS.erase h1 else fullS
      let nd := baseD.length; let ns := baseS.length
      if nd + ns > body then []
      else
        let sd := sumInt baseD; let ss := sumInt baseS
        let sqd := sumSqN baseD; let sqs := sumSqN baseS
        if !hasH1 then
          [(nd, ns, body - nd - ns, sd, ss, sqd + sqs)]
        else
          let lIn : List Leaf :=
            if nd + ns + 1 ≤ body then
              [(nd, ns + 1, body - nd - (ns + 1), sd, ss + h1, sqd + sqs + h1.natAbs * h1.natAbs)]
            else []
          let loD := max (h1 - u2) (2 - u2 - h1)
          let hiD := min (h1 + u2) (u2 - 2 - h1)
          let hitD := (ord.drop (l + 1)).filter (fun d => decide (loD ≤ d ∧ d ≤ hiD ∧ d ≠ d1))
          let nd2 := nd + hitD.length
          let lOut : List Leaf :=
            if nd2 + ns ≤ body then
              [(nd2, ns, body - nd2 - ns, sd + sumInt hitD, ss, sqd + sumSqN hitD + sqs)]
            else []
          lIn ++ lOut
  allLeaf ++ idxLeaves

def eo1Excluded (m : Nat) : Bool :=
  let body := 2 * m - 1
  let ext := 4 * m - 3
  let u : Int := ((2 * m - 1 : Nat) : Int)
  let fixedSq := symSumSqN ((2 * m - 1 : Nat) : Int) + symSumSqN ((2 * m - 2 : Nat) : Int)
  (List.range m).all fun i =>
    let x0 := 2 * i
    let l1 := eo1SideLeaves m x0 1
    let l3 := eo1SideLeaves m x0 3
    l1.all fun (nd0, ns0, sl0, sd0, ss0, sq0) =>
      l3.all fun (nd1, ns1, sl1, sd1, ss1, sq1) =>
        if nd0 + nd1 > body || ns0 + ns1 > body then true
        else
          let remD := body - nd0 - nd1
          let remS := body - ns0 - ns1
          let sqSum := sq0 + sq1
          (List.range (2 * m)).all fun j =>
            let y0 := 2 * j
            let yOff := (y0 : Int) - u
            let tsum := -yOff
            let tsq := 2 * (fixedSq - yOff.natAbs * yOff.natAbs)
            if sqSum > tsq then true
            else
              let need2 := tsq - sqSum
              if need2 > (remD + remS) * (ext * ext) then true
              else
                let needD := tsum - sd0 - sd1
                let needS := tsum - ss0 - ss1
                if needD.natAbs > remD * ext || needS.natAbs > remS * ext then true
                else
                  (List.range (min sl0 remD + 1)).all fun rD0 =>
                    let rS0 := sl0 - rD0
                    let rD1 := remD - rD0
                    let rS1 := remS - rS0
                    if rD1 + rS1 != sl1 || rS0 > remS then true
                    else
                      let rD := List.replicate rD0 1 ++ List.replicate rD1 3
                      let rS := List.replicate rS0 3 ++ List.replicate rS1 1
                      !existsPairVecMod4 ext remD needD need2 remS needS rD rS

private theorem eo1_empty_sq_arith {m x0 resS : Nat} {d s : Int} (hm : 2 ≤ m)
    (hres : resS = 1 ∨ resS = 3) (hsum4 : mod4N d + resS = 4)
    (hs : s ∈ eo0Nbr m d resS) (hne : s ≠ 2 * (x0 : Int) - ((4 * m - 2 : Nat) : Int) + d) :
    let u : Int := ((2 * m - 1 : Nat) : Int)
    let x : Nat := ((s - d + 2 * u) / 2).toNat
    let y : Nat := ((s + d + 2 * u) / 2).toNat
    x < 4 * m - 1 ∧ x % 2 = 0 ∧ x ≠ x0 ∧ y < 4 * m - 1 ∧ y % 2 = 1 ∧
    (y : Int) - (x : Int) = d ∧ (x : Int) + (y : Int) - 2 * u = s := by
  unfold eo0Nbr at hs
  have hmem := (mem_ap4List_iff _ _ resS (by omega) s).mp hs
  have hmd := mod4N_eq d; have hms := mod4N_eq s
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem eo1_hit_sq_arith {m x0 resD : Nat} {h d : Int} (hm : 2 ≤ m)
    (hres : resD = 1 ∨ resD = 3) (hmd : mod4N d = resD) (hmh : mod4N h = 4 - resD)
    (hlo : max (h - ((4 * m - 2 : Nat) : Int)) (2 - ((4 * m - 2 : Nat) : Int) - h) ≤ d)
    (hhi : d ≤ min (h + ((4 * m - 2 : Nat) : Int)) (((4 * m - 2 : Nat) : Int) - 2 - h))
    (hne : d ≠ h + ((4 * m - 2 : Nat) : Int) - 2 * (x0 : Int)) :
    let u : Int := ((2 * m - 1 : Nat) : Int)
    let x : Nat := ((h - d + 2 * u) / 2).toNat
    let y : Nat := ((h + d + 2 * u) / 2).toNat
    x < 4 * m - 1 ∧ x % 2 = 0 ∧ x ≠ x0 ∧ y < 4 * m - 1 ∧ y % 2 = 1 ∧
    (y : Int) - (x : Int) = d ∧ (x : Int) + (y : Int) - 2 * u = h := by
  have hd4 := mod4N_eq d; have hh4 := mod4N_eq h
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem eo1SideLeaves_sound {m x0 resD : Nat} (hm : 2 ≤ m) (hresD : resD = 1 ∨ resD = 3)
    {Tp Sp : List Int}
    (hlen : Tp.length + Sp.length = 2 * m - 1)
    (hcov_S : ∀ d, mod4N d = resD → d ∉ Tp →
      ∀ s ∈ eo0Nbr m d (4 - resD), s ≠ 2 * (x0 : Int) - ((4 * m - 2 : Nat) : Int) + d → s ∈ Sp)
    (hcov_D : ∀ h, mod4N h = 4 - resD → h ∉ Sp →
      ∀ d, mod4N d = resD →
        max (h - ((4 * m - 2 : Nat) : Int)) (2 - ((4 * m - 2 : Nat) : Int) - h) ≤ d →
        d ≤ min (h + ((4 * m - 2 : Nat) : Int)) (((4 * m - 2 : Nat) : Int) - 2 - h) →
        d ≠ h + ((4 * m - 2 : Nat) : Int) - 2 * (x0 : Int) → d ∈ Tp) :
    ∃ (reqD reqS : List Int),
      reqD.Nodup ∧ reqS.Nodup ∧
      (∀ d ∈ reqD, d ∈ Tp) ∧ (∀ s ∈ reqS, s ∈ Sp) ∧
      (reqD.length, reqS.length, (2 * m - 1) - reqD.length - reqS.length,
        sumInt reqD, sumInt reqS, sumSqN reqD + sumSqN reqS) ∈ eo1SideLeaves m x0 resD := by
  let body := 2 * m - 1
  let u2 : Int := ((4 * m - 2 : Nat) : Int)
  let resS := 4 - resD
  let ord := eoOrder m resD
  match exists_first_missing_idx ord Tp with
  | ⟨l, hl_le, htake, hmiss⟩ =>
    by_cases hl_eq : l = ord.length
    · -- All elements of `ord` lie in `Tp`!
      have hall_sub : ∀ d ∈ ord, d ∈ Tp := by
        intro d hd; rw [← List.take_length (l := ord), ← hl_eq] at hd; exact htake d hd
      have hord_le : ord.length ≤ body := by
        have := nodup_length_le_of_subset (nodup_eoOrder m resD) hall_sub
        dsimp only [ord, body]; omega
      refine ⟨ord, [], nodup_eoOrder m resD, List.nodup_nil, hall_sub, (fun _ h => by cases h), ?_⟩
      unfold eo1SideLeaves
      rw [List.mem_append]; left
      dsimp only [ord, body] at hord_le ⊢
      simp only [hord_le, ↓reduceIte, List.length_nil, Nat.sub_zero, sumInt, sumSqN, List.map_nil,
        sumNat, Nat.add_zero, List.mem_singleton]
    · have hl_lt : l < ord.length := by omega
      have hget : ord[l]? = some (ord[l]'hl_lt) := List.getElem?_eq_getElem hl_lt
      let d1 := ord[l]'hl_lt
      have hd1_in : d1 ∈ ord := List.getElem_mem hl_lt
      have hd1_mod : mod4N d1 = resD := ((mem_eoOrder_iff m resD (by omega) hresD d1).mp hd1_in).2
      have hd1_miss : d1 ∉ Tp := hmiss d1 hget
      let baseD := ord.take l
      let fullS := eo0Nbr m d1 resS
      let h1 : Int := 2 * (x0 : Int) - u2 + d1
      let hasH1 := fullS.contains h1
      let baseS := if hasH1 then fullS.erase h1 else fullS
      have hbaseD_nd : baseD.Nodup := (nodup_eoOrder m resD).take
      have hbaseD_sub : ∀ d ∈ baseD, d ∈ Tp := htake
      have hfullS_nd : fullS.Nodup := nodup_ap4List _ _ _
      have hbaseS_nd : baseS.Nodup := by
        dsimp only [baseS]; split
        · exact hfullS_nd.erase h1
        · exact hfullS_nd
      have hbaseS_sub : ∀ s ∈ baseS, s ∈ Sp := by
        intro s hs
        have hmem_full : s ∈ fullS ∧ s ≠ h1 := by
          dsimp only [baseS] at hs; split at hs
          · exact ⟨List.mem_of_mem_erase hs, fun heq => hfullS_nd.not_mem_erase (heq ▸ hs)⟩
          · rename_i hno
            refine ⟨hs, fun heq => ?_⟩
            subst heq
            have hc : fullS.contains h1 = true := List.elem_eq_true_of_mem hs
            exact hno hc
        exact hcov_S d1 hd1_mod hd1_miss s hmem_full.1 hmem_full.2
      have hnd_ns_le : baseD.length + baseS.length ≤ body := by
        have h1 := nodup_length_le_of_subset hbaseD_nd hbaseD_sub
        have h2 := nodup_length_le_of_subset hbaseS_nd hbaseS_sub; omega
      -- Helper to prove membership in `idxLeaves` of `eo1SideLeaves`:
      have hmem_idx : ∀ (leaf : Leaf),
          leaf ∈ (match ord[l]? with
            | none => []
            | some d1 =>
              let baseD := ord.take l
              let fullS := eo0Nbr m d1 resS
              let h1 : Int := 2 * (x0 : Int) - u2 + d1
              let hasH1 := fullS.contains h1
              let baseS := if hasH1 then fullS.erase h1 else fullS
              let nd := baseD.length; let ns := baseS.length
              if nd + ns > body then []
              else
                let sd := sumInt baseD; let ss := sumInt baseS
                let sqd := sumSqN baseD; let sqs := sumSqN baseS
                if !hasH1 then [(nd, ns, body - nd - ns, sd, ss, sqd + sqs)]
                else
                  let lIn : List Leaf :=
                    if nd + ns + 1 ≤ body then
                      [(nd, ns + 1, body - nd - (ns + 1), sd, ss + h1, sqd + sqs + h1.natAbs * h1.natAbs)]
                    else []
                  let loD := max (h1 - u2) (2 - u2 - h1)
                  let hiD := min (h1 + u2) (u2 - 2 - h1)
                  let hitD := (ord.drop (l + 1)).filter (fun d => decide (loD ≤ d ∧ d ≤ hiD ∧ d ≠ d1))
                  let nd2 := nd + hitD.length
                  let lOut : List Leaf :=
                    if nd2 + ns ≤ body then
                      [(nd2, ns, body - nd2 - ns, sd + sumInt hitD, ss, sqd + sumSqN hitD + sqs)]
                    else []
                  lIn ++ lOut) →
          leaf ∈ eo1SideLeaves m x0 resD := by
        intro leaf hleaf
        unfold eo1SideLeaves
        rw [List.mem_append]; right
        rw [List.mem_flatMap]
        exact ⟨l, List.mem_range.mpr hl_lt, hleaf⟩
      cases hhas : hasH1
      · -- `h1 ∉ fullS`: emit `(baseD, baseS)`!
        refine ⟨baseD, baseS, hbaseD_nd, hbaseS_nd, hbaseD_sub, hbaseS_sub, hmem_idx _ ?_⟩
        rw [hget]; dsimp only
        have hng : ¬(baseD.length + baseS.length > body) := by omega
        change _ ∈ (if baseD.length + baseS.length > body then [] else _)
        simp only [hng, ↓reduceIte]
        change _ ∈ (if !hasH1 then _ else _)
        simp only [hhas, Bool.not_false, ↓reduceIte, List.mem_singleton]
        rfl
      · -- `h1 ∈ fullS`: split on whether `h1 ∈ Sp` or `h1 ∉ Sp`!
        have hh1_mem : h1 ∈ fullS := List.mem_of_elem_eq_true hhas
        have hh1_not_base : h1 ∉ baseS := by
          dsimp only [baseS]; rw [hhas]; simp only [↓reduceIte]; exact hfullS_nd.not_mem_erase
        by_cases hh1_in : h1 ∈ Sp
        · -- Branch 1: `h1 ∈ Sp` -> emit `(baseD, h1 :: baseS)`!
          have hs_nd : (h1 :: baseS).Nodup := List.nodup_cons.mpr ⟨hh1_not_base, hbaseS_nd⟩
          have hs_sub : ∀ s ∈ h1 :: baseS, s ∈ Sp := fun s hs => by
            cases List.mem_cons.mp hs with | inl h => exact h ▸ hh1_in | inr h => exact hbaseS_sub s h
          have hlen1 : baseD.length + baseS.length + 1 ≤ body := by
            have h1' := nodup_length_le_of_subset hbaseD_nd hbaseD_sub
            have h2' := nodup_length_le_of_subset hs_nd hs_sub
            simp only [List.length_cons] at h2'; omega
          refine ⟨baseD, h1 :: baseS, hbaseD_nd, hs_nd, hbaseD_sub, hs_sub, hmem_idx _ ?_⟩
          rw [hget]; dsimp only
          have hng : ¬(baseD.length + baseS.length > body) := by omega
          change _ ∈ (if baseD.length + baseS.length > body then [] else _)
          simp only [hng, ↓reduceIte]
          change _ ∈ (if !hasH1 then _ else _)
          simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append]
          left
          change _ ∈ (if baseD.length + baseS.length + 1 ≤ body then _ else [])
          simp only [hlen1, ↓reduceIte, List.length_cons, sumInt, sumSqN, List.map_cons, sumNat,
            List.mem_singleton]
          dsimp only [baseD, baseS, body, h1, fullS, hasH1, d1]
          simp only [Prod.mk.injEq, true_and]
          exact ⟨by omega, by omega⟩
        · -- Branch 2: `h1 ∉ Sp` -> emit `(baseD ++ hitD, baseS)`!
          let loD := max (h1 - u2) (2 - u2 - h1)
          let hiD := min (h1 + u2) (u2 - 2 - h1)
          let hitD := (ord.drop (l + 1)).filter (fun d => decide (loD ≤ d ∧ d ≤ hiD ∧ d ≠ d1))
          have hhit_nd : hitD.Nodup := (nodup_eoOrder m resD).drop.filter _
          have hdisj : ∀ a ∈ baseD, ∀ b ∈ hitD, a ≠ b := by
            intro a ha b hb heq; subst heq
            have h1' : ord = ord.take l ++ ord.drop l := (List.take_append_drop l ord).symm
            have hnd_ord : ord.Nodup := nodup_eoOrder m resD
            rw [h1', List.nodup_append] at hnd_ord
            have hb_drop : a ∈ ord.drop (l + 1) := (List.mem_filter.mp hb).1
            have hb_drop' : a ∈ ord.drop l := by
              have hsp : ord.drop l = d1 :: ord.drop (l + 1) := List.drop_eq_getElem_cons hl_lt
              rw [hsp]; exact List.mem_cons_of_mem d1 hb_drop
            exact hnd_ord.2.2 a ha a hb_drop' rfl
          have hd2_nd : (baseD ++ hitD).Nodup := List.nodup_append.mpr ⟨hbaseD_nd, hhit_nd, hdisj⟩
          have hh1_mod : mod4N h1 = resS := ((mem_ap4List_iff _ _ resS (by omega) h1).mp hh1_mem).2.2
          have hd2_sub : ∀ d ∈ baseD ++ hitD, d ∈ Tp := by
            intro d hd; rw [List.mem_append] at hd
            cases hd with
            | inl h => exact hbaseD_sub d h
            | inr h =>
              have hf := List.mem_filter.mp h
              simp only [decide_eq_true_eq] at hf
              have hd_ord : d ∈ ord := List.mem_of_mem_drop hf.1
              have hd_mod : mod4N d = resD := ((mem_eoOrder_iff m resD (by omega) hresD d).mp hd_ord).2
              have hne' : d ≠ h1 + u2 - 2 * (x0 : Int) := by dsimp only [h1]; omega
              exact hcov_D h1 hh1_mod hh1_in d hd_mod hf.2.1 hf.2.2.1 hne'
          have hlen2 : baseD.length + hitD.length + baseS.length ≤ body := by
            have h1' := nodup_length_le_of_subset hd2_nd hd2_sub
            have h2' := nodup_length_le_of_subset hbaseS_nd hbaseS_sub
            rw [List.length_append] at h1'; omega
          refine ⟨baseD ++ hitD, baseS, hd2_nd, hbaseS_nd, hd2_sub, hbaseS_sub, hmem_idx _ ?_⟩
          rw [hget]; dsimp only
          have hng : ¬(baseD.length + baseS.length > body) := by omega
          change _ ∈ (if baseD.length + baseS.length > body then [] else _)
          simp only [hng, ↓reduceIte]
          change _ ∈ (if !hasH1 then _ else _)
          simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append]
          right
          change _ ∈ (if baseD.length + hitD.length + baseS.length ≤ body then _ else [])
          simp only [hlen2, ↓reduceIte, List.length_append, sumInt_append, sumSqN_append,
            List.mem_singleton]
          rfl

private theorem eo1_arith_bundle {m x0 y0 ext d0 d1 s0 s1 de0 de1 se0 se1 sqSum tsq sumDSq : Nat}
    {sd ss : Int}
    (hx0_le : x0 ≤ 2 * m - 1) (hx0_ev : x0 % 2 = 0)
    (hy0_lt0 : y0 < 4 * m - 1) (hy0_ev : y0 % 2 = 0)
    (h1 : d0 + s0 + de0 + se0 = 2 * m - 1) (h2 : d1 + s1 + de1 + se1 = 2 * m - 1)
    (h3 : d0 + d1 + (de0 + de1) = 2 * m - 1) (_h4 : s0 + s1 + (se0 + se1) = 2 * m - 1)
    (hsqAll : sqSum + sumDSq = tsq)
    (hsq_le : sumDSq ≤ (de0 + de1 + (se0 + se1)) * (ext * ext))
    (hd1_le : sd.natAbs ≤ (de0 + de1) * ext) (hs1_le : ss.natAbs ≤ (se0 + se1) * ext) :
    (2 * m - 1 - d0 - d1 = de0 + de1) ∧
    (2 * m - 1 - s0 - s1 = se0 + se1) ∧
    ((d0 + d1 > 2 * m - 1 || s0 + s1 > 2 * m - 1) = false) ∧
    ¬(sqSum > tsq) ∧
    (tsq - sqSum = sumDSq) ∧
    ¬(tsq - sqSum > (2 * m - 1 - d0 - d1 + (2 * m - 1 - s0 - s1)) * (ext * ext)) ∧
    ((sd.natAbs > (2 * m - 1 - d0 - d1) * ext || ss.natAbs > (2 * m - 1 - s0 - s1) * ext) = false) ∧
    (de0 ∈ List.range (min (2 * m - 1 - d0 - s0) (2 * m - 1 - d0 - d1) + 1)) ∧
    (x0 / 2 < m ∧ 2 * (x0 / 2) = x0 ∧ y0 / 2 < 2 * m ∧ 2 * (y0 / 2) = y0) ∧
    (2 * m - 1 - d0 - s0 - de0 = se0) ∧
    (2 * m - 1 - d0 - d1 - de0 = de1) ∧
    (2 * m - 1 - s0 - s1 - (2 * m - 1 - d0 - s0 - de0) = se1) ∧
    ((2 * m - 1 - d0 - d1 - de0 +
        (2 * m - 1 - s0 - s1 - (2 * m - 1 - d0 - s0 - de0)) != 2 * m - 1 - d1 - s1 ||
      2 * m - 1 - d0 - s0 - de0 > 2 * m - 1 - s0 - s1) = false) := by
  have hrD : 2 * m - 1 - d0 - d1 = de0 + de1 := by omega
  have hrS : 2 * m - 1 - s0 - s1 = se0 + se1 := by omega
  have hneed : tsq - sqSum = sumDSq := by omega
  refine ⟨hrD, hrS, ?_, by omega, hneed, ?_, ?_, ?_, ⟨by omega, by omega, by omega, by omega⟩,
    by omega, by omega, by omega, ?_⟩
  · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  · rw [hneed, hrD, hrS]; omega
  · rw [hrD, hrS]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by omega, by omega⟩
  · rw [List.mem_range]; omega
  · simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; omega

set_option maxHeartbeats 400000 in
theorem eo1Excluded_sound {m : Nat} (hm : 2 ≤ m) (hexcl : eo1Excluded m = true) :
    ¬ HasEO1 m := by
  intro ⟨D, x0, hx0_le, hx0_ev, hX, hY⟩
  match extract_unique_col_queen hx0_ev hX with
  | ⟨y0, bodyQ, hpermQ, hbX⟩ =>
    have hy0_mem : y0 ∈ evenIdx m := by
      have h1 := (hpermQ.symm.map Prod.snd).trans hY
      exact h1.subset (List.mem_cons_self ..)
    have hy0_p := mem_evenIdx_iff.mp hy0_mem
    have hbY : (bodyQ.map Prod.snd).Perm ((evenIdx m).erase y0) := by
      have h1 : (y0 :: bodyQ.map Prod.snd).Perm (evenIdx m) := by
        have := (hpermQ.symm.map Prod.snd).trans hY; simpa using this
      exact (List.perm_cons y0).mp (h1.trans (List.perm_cons_erase hy0_mem))
    have hb_len : bodyQ.length = 2 * m - 1 := by
      have := hbX.length_eq; simp [oddIdx] at this; exact this
    have hb_eo : ∀ q ∈ bodyQ, q.1 < 4 * m - 1 ∧ q.1 % 2 = 1 ∧ q.2 < 4 * m - 1 ∧ q.2 % 2 = 0 := by
      intro q hq
      have hx := mem_oddIdx_iff.mp (hbX.subset (List.mem_map.mpr ⟨q, hq, rfl⟩))
      have hy := mem_evenIdx_iff.mp (List.mem_of_mem_erase (hbY.subset (List.mem_map.mpr ⟨q, hq, rfl⟩)))
      exact ⟨hx.1, hx.2, hy.1, hy.2⟩
    have hev_emptyC : ∀ x < 4 * m - 1, x % 2 = 0 → x ≠ x0 → ¬ occCol D x := by
      intro x _ hev hne ⟨q, hq, hqx⟩
      have hmem := hX.subset (List.mem_map.mpr ⟨q, hq, hqx⟩)
      cases List.mem_cons.mp hmem with | inl h => exact hne h | inr h => have := mem_oddIdx_iff.mp h; omega
    have hodd_emptyR : ∀ y < 4 * m - 1, y % 2 = 1 → ¬ occRow D y := by
      intro y _ hod ⟨q, hq, hqy⟩
      have := mem_evenIdx_iff.mp (hY.subset (List.mem_map.mpr ⟨q, hq, hqy⟩)); omega
    let u : Int := ((2 * m - 1 : Nat) : Int)
    let ext : Nat := 4 * m - 3
    let T := bodyQ.map (fun q => (q.2 : Int) - (q.1 : Int))
    let S := bodyQ.map (fun q => (q.1 : Int) + (q.2 : Int) - 2 * u)
    -- Every empty square `(x, y)` in `(E \ {x0}) × O` is covered by `T` or `S` (since `(x0, y0)` has EVEN diags!):
    have hcov_body : ∀ x y : Nat, x < 4 * m - 1 → x % 2 = 0 → x ≠ x0 →
        y < 4 * m - 1 → y % 2 = 1 →
        ((y : Int) - (x : Int)) ∈ T ∨ ((x : Int) + (y : Int) - 2 * u) ∈ S := by
      intro x y hx1 hx2 hne hy1 hy2
      have hcov := empty_intersection_diag_covered D hx1 hy1 (hev_emptyC x hx1 hx2 hne) (hodd_emptyR y hy1 hy2)
      cases hcov with
      | inl hT =>
        match hT with
        | ⟨q, hq, hqt⟩ =>
          have hq_in : q ∈ (x0, y0) :: bodyQ := hpermQ.subset hq
          cases List.mem_cons.mp hq_in with
          | inl h => subst h; unfold diagT at hqt; omega
          | inr h => left; exact List.mem_map.mpr ⟨q, h, by unfold diagT at hqt; omega⟩
      | inr hS =>
        match hS with
        | ⟨q, hq, hqs⟩ =>
          have hq_in : q ∈ (x0, y0) :: bodyQ := hpermQ.subset hq
          cases List.mem_cons.mp hq_in with
          | inl h => subst h; unfold diagS at hqs; omega
          | inr h => right; exact List.mem_map.mpr ⟨q, h, by unfold diagS at hqs; omega⟩
    have hT_props : ∀ d ∈ T, d.natAbs ≤ ext ∧ (mod4N d = 1 ∨ mod4N d = 3) := by
      intro d hd; rw [List.mem_map] at hd; match hd with
      | ⟨q, hq, hqd⟩ =>
        have := hb_eo q hq; subst hqd
        have h1 := mod4N_eq ((q.2 : Int) - (q.1 : Int)); have h2 := mod4N_lt ((q.2 : Int) - (q.1 : Int))
        exact ⟨by omega, by omega⟩
    have hS_props : ∀ s ∈ S, s.natAbs ≤ ext ∧ (mod4N s = 1 ∨ mod4N s = 3) := by
      intro s hs; rw [List.mem_map] at hs; match hs with
      | ⟨q, hq, hqs⟩ =>
        have := hb_eo q hq; subst hqs
        have h1 := mod4N_eq ((q.1 : Int) + (q.2 : Int) - 2 * u); have h2 := mod4N_lt ((q.1 : Int) + (q.2 : Int) - 2 * u)
        exact ⟨by omega, by omega⟩
    -- Moments of `T` and `S`:
    let yOff : Int := (y0 : Int) - u
    let fixedSq := symSumSqN ((2 * m - 1 : Nat) : Int) + symSumSqN ((2 * m - 2 : Nat) : Int)
    have hmom := unscaled_diag_moments u bodyQ
    have hX1 : sumInt (bodyQ.map (fun q => (q.1 : Int) - u)) = 0 := by
      have h1 : bodyQ.map (fun q => (q.1 : Int) - u) =
          (bodyQ.map Prod.fst).map (fun (x : Nat) => (x : Int) - u) := by rw [List.map_map]; rfl
      rw [h1, sumInt_perm (hbX.map _)]; exact sumInt_oddIdx_shift m (by omega)
    have hY1 : sumInt (bodyQ.map (fun q => (q.2 : Int) - u)) = -yOff := by
      have h1 : bodyQ.map (fun q => (q.2 : Int) - u) =
          (bodyQ.map Prod.snd).map (fun (y : Nat) => (y : Int) - u) := by rw [List.map_map]; rfl
      have hpe : (evenIdx m).Perm (y0 :: (evenIdx m).erase y0) := List.perm_cons_erase hy0_mem
      have hsum := sumInt_perm (hpe.map (fun (y : Nat) => (y : Int) - u))
      rw [sumInt_evenIdx_shift m (by omega)] at hsum
      simp only [List.map_cons, sumInt] at hsum
      rw [h1, sumInt_perm (hbY.map _)]; dsimp only [u, yOff] at hsum ⊢; omega
    have hX2 : sumSqN (bodyQ.map (fun q => (q.1 : Int) - u)) = symSumSqN ((2 * m - 2 : Nat) : Int) := by
      have h1 : bodyQ.map (fun q => (q.1 : Int) - u) =
          (bodyQ.map Prod.fst).map (fun (x : Nat) => (x : Int) - u) := by rw [List.map_map]; rfl
      rw [h1, sumSqN_perm (hbX.map _)]; exact sumSqN_oddIdx_shift m (by omega)
    have hY2 : sumSqN (bodyQ.map (fun q => (q.2 : Int) - u)) + yOff.natAbs * yOff.natAbs =
        symSumSqN ((2 * m - 1 : Nat) : Int) := by
      have h1 : bodyQ.map (fun q => (q.2 : Int) - u) =
          (bodyQ.map Prod.snd).map (fun (y : Nat) => (y : Int) - u) := by rw [List.map_map]; rfl
      have hpe : (evenIdx m).Perm (y0 :: (evenIdx m).erase y0) := List.perm_cons_erase hy0_mem
      have hsq := sumSqN_perm (hpe.map (fun (y : Nat) => (y : Int) - u))
      rw [sumSqN_evenIdx_shift m (by omega)] at hsq
      simp only [List.map_cons, sumSqN, sumNat] at hsq
      rw [h1, sumSqN_perm (hbY.map _)]; unfold sumSqN; dsimp only [u, yOff] at hsq ⊢; omega
    have hT_sum : sumInt T = -yOff := by dsimp only [T]; omega
    have hS_sum : sumInt S = -yOff := by dsimp only [S]; omega
    have hTS_sq : sumSqN T + sumSqN S = 2 * (fixedSq - yOff.natAbs * yOff.natAbs) := by
      dsimp only [T, S, fixedSq]; omega
    -- Mod-4 split on `T` and `S`:
    let T1 := T.filter (fun x => mod4N x == 1)
    let T3 := T.filter (fun x => mod4N x == 3)
    let S1 := S.filter (fun x => mod4N x == 1)
    let S3 := S.filter (fun x => mod4N x == 3)
    have hT1S3_len : T1.length + S3.length = 2 * m - 1 := by
      have h := filter_map_add_eq_length bodyQ
        (fun q => (q.2 : Int) - (q.1 : Int)) (fun q => (q.1 : Int) + (q.2 : Int) - 2 * u)
        (fun x => mod4N x == 1) (fun x => mod4N x == 3)
        (fun q hq => by
          have := hb_eo q hq
          have hmd := mod4N_eq ((q.2 : Int) - (q.1 : Int)); have hmdl := mod4N_lt ((q.2 : Int) - (q.1 : Int))
          have hms := mod4N_eq ((q.1 : Int) + (q.2 : Int) - 2 * u); have hmsl := mod4N_lt ((q.1 : Int) + (q.2 : Int) - 2 * u)
          have heq : mod4N ((q.2 : Int) - (q.1 : Int)) = mod4N ((q.1 : Int) + (q.2 : Int) - 2 * u) := by omega
          have hodd : mod4N ((q.2 : Int) - (q.1 : Int)) = 1 ∨ mod4N ((q.2 : Int) - (q.1 : Int)) = 3 := by omega
          cases hodd with | inl h1 => simp [h1, ← heq] | inr h3 => simp [h3, ← heq])
      rw [hb_len] at h; exact h
    have hT3S1_len : T3.length + S1.length = 2 * m - 1 := by
      have hT := (perm_partition_mod4_odd T (fun d hd => (hT_props d hd).2)).1.length_eq
      have hS := (perm_partition_mod4_odd S (fun s hs => (hS_props s hs).2)).1.length_eq
      rw [List.length_append] at hT hS
      have hTl : T.length = 2 * m - 1 := by simp [T, hb_len]
      have hSl : S.length = 2 * m - 1 := by simp [S, hb_len]
      dsimp only [T1, T3, S1, S3] at hT1S3_len ⊢; omega
    -- Apply `eo1SideLeaves_sound` to both sides `(1, 3)` and `(3, 1)`!
    have hside1 := eo1SideLeaves_sound (x0 := x0) hm (Or.inl rfl) hT1S3_len
      (fun d hdm hdmiss s hs hne => by
        have ⟨hx1, hx2, hxne, hy1, hy2, hd_eq, hs_eq⟩ := eo1_empty_sq_arith hm (Or.inr rfl) (by omega) hs hne
        have hsm := ((mem_ap4List_iff _ _ 3 (by omega) s).mp hs).2.2
        cases hcov_body _ _ hx1 hx2 hxne hy1 hy2 with
        | inl hT => rw [hd_eq] at hT; exact absurd (List.mem_filter.mpr ⟨hT, by simp [hdm]⟩) hdmiss
        | inr hS => rw [hs_eq] at hS; exact List.mem_filter.mpr ⟨hS, by simp [hsm]⟩)
      (fun h hhm hhmiss d hdm hlo hhi hne => by
        have ⟨hx1, hx2, hxne, hy1, hy2, hd_eq, hs_eq⟩ := eo1_hit_sq_arith hm (Or.inl rfl) hdm hhm hlo hhi hne
        cases hcov_body _ _ hx1 hx2 hxne hy1 hy2 with
        | inl hT => rw [hd_eq] at hT; exact List.mem_filter.mpr ⟨hT, by simp [hdm]⟩
        | inr hS => rw [hs_eq] at hS; exact absurd (List.mem_filter.mpr ⟨hS, by simp [hhm]⟩) hhmiss)
    have hside3 := eo1SideLeaves_sound (x0 := x0) hm (Or.inr rfl) hT3S1_len
      (fun d hdm hdmiss s hs hne => by
        have ⟨hx1, hx2, hxne, hy1, hy2, hd_eq, hs_eq⟩ := eo1_empty_sq_arith hm (Or.inl rfl) (by omega) hs hne
        have hsm := ((mem_ap4List_iff _ _ 1 (by omega) s).mp hs).2.2
        cases hcov_body _ _ hx1 hx2 hxne hy1 hy2 with
        | inl hT => rw [hd_eq] at hT; exact absurd (List.mem_filter.mpr ⟨hT, by simp [hdm]⟩) hdmiss
        | inr hS => rw [hs_eq] at hS; exact List.mem_filter.mpr ⟨hS, by simp [hsm]⟩)
      (fun h hhm hhmiss d hdm hlo hhi hne => by
        have ⟨hx1, hx2, hxne, hy1, hy2, hd_eq, hs_eq⟩ := eo1_hit_sq_arith hm (Or.inr rfl) hdm hhm hlo hhi hne
        cases hcov_body _ _ hx1 hx2 hxne hy1 hy2 with
        | inl hT => rw [hd_eq] at hT; exact List.mem_filter.mpr ⟨hT, by simp [hdm]⟩
        | inr hS => rw [hs_eq] at hS; exact absurd (List.mem_filter.mpr ⟨hS, by simp [hhm]⟩) hhmiss)
    match hside1, hside3 with
    | ⟨d0, s0, hd0_nd, hs0_nd, hd0_sub, hs0_sub, hl0_mem⟩,
      ⟨d1, s1, hd1_nd, hs1_nd, hd1_sub, hs1_sub, hl1_mem⟩ =>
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
            exact List.Perm.append_left _ ((List.perm_append_comm_assoc _ _ _).trans (List.Perm.refl _))
          exact h1.trans (h2.trans h3)
        have hpermS : S.Perm ((s0 ++ s1) ++ (sEx0 ++ sEx1)) := by
          have h1 := (perm_partition_mod4_odd S (fun s hs => (hS_props s hs).2)).1.trans List.perm_append_comm
          have h2 : (S3 ++ S1).Perm ((s0 ++ sEx0) ++ (s1 ++ sEx1)) := hps0.append hps1
          have h3 : ((s0 ++ sEx0) ++ (s1 ++ sEx1)).Perm ((s0 ++ s1) ++ (sEx0 ++ sEx1)) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left _ ((List.perm_append_comm_assoc _ _ _).trans (List.Perm.refl _))
          exact h1.trans (h2.trans h3)
        have hl0_sum : d0.length + s0.length + dEx0.length + sEx0.length = 2 * m - 1 := by
          have h1 := hpd0.length_eq; have h2 := hps0.length_eq; rw [List.length_append] at h1 h2; omega
        have hl1_sum : d1.length + s1.length + dEx1.length + sEx1.length = 2 * m - 1 := by
          have h1 := hpd1.length_eq; have h2 := hps1.length_eq; rw [List.length_append] at h1 h2; omega
        have hTlen : d0.length + d1.length + (dEx0.length + dEx1.length) = 2 * m - 1 := by
          have := hpermT.length_eq; simp only [T, List.length_append, List.length_map, hb_len] at this; omega
        have hSlen : s0.length + s1.length + (sEx0.length + sEx1.length) = 2 * m - 1 := by
          have := hpermS.length_eq; simp only [S, List.length_append, List.length_map, hb_len] at this; omega
        have hsmD : sumInt (dEx0 ++ dEx1) = -yOff - sumInt d0 - sumInt d1 := by
          have h := sumInt_perm hpermT; rw [hT_sum, sumInt_append, sumInt_append] at h; omega
        have hsmS : sumInt (sEx0 ++ sEx1) = -yOff - sumInt s0 - sumInt s1 := by
          have h := sumInt_perm hpermS; rw [hS_sum, sumInt_append, sumInt_append] at h; omega
        let sqSum := (sumSqN d0 + sumSqN s0) + (sumSqN d1 + sumSqN s1)
        let tsq := 2 * (fixedSq - yOff.natAbs * yOff.natAbs)
        have hsqAll : sqSum + sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) = tsq := by
          have h1 := sumSqN_perm hpermT; have h2 := sumSqN_perm hpermS
          rw [sumSqN_append, sumSqN_append] at h1 h2; dsimp only [sqSum, tsq]; omega
        have hd0p : ∀ x ∈ dEx0, x.natAbs ≤ ext ∧ mod4N x = 1 := fun x hx => by
          have hm' := hpd0.symm.subset (List.mem_append_right _ hx)
          simp only [T1, List.mem_filter, beq_iff_eq] at hm'; exact ⟨(hT_props x hm'.1).1, hm'.2⟩
        have hd1p : ∀ x ∈ dEx1, x.natAbs ≤ ext ∧ mod4N x = 3 := fun x hx => by
          have hm' := hpd1.symm.subset (List.mem_append_right _ hx)
          simp only [T3, List.mem_filter, beq_iff_eq] at hm'; exact ⟨(hT_props x hm'.1).1, hm'.2⟩
        have hs0p : ∀ y ∈ sEx0, y.natAbs ≤ ext ∧ mod4N y = 3 := fun y hy => by
          have hm' := hps0.symm.subset (List.mem_append_right _ hy)
          simp only [S3, List.mem_filter, beq_iff_eq] at hm'; exact ⟨(hS_props y hm'.1).1, hm'.2⟩
        have hs1p : ∀ y ∈ sEx1, y.natAbs ≤ ext ∧ mod4N y = 1 := fun y hy => by
          have hm' := hps1.symm.subset (List.mem_append_right _ hy)
          simp only [S1, List.mem_filter, beq_iff_eq] at hm'; exact ⟨(hS_props y hm'.1).1, hm'.2⟩
        have hdBnd : ∀ x ∈ dEx0 ++ dEx1, x.natAbs ≤ ext := fun x hx => by
          rw [List.mem_append] at hx; cases hx with | inl h => exact (hd0p x h).1 | inr h => exact (hd1p x h).1
        have hsBnd : ∀ y ∈ sEx0 ++ sEx1, y.natAbs ≤ ext := fun y hy => by
          rw [List.mem_append] at hy; cases hy with | inl h => exact (hs0p y h).1 | inr h => exact (hs1p y h).1
        have hsq_le : sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) ≤
            ((dEx0 ++ dEx1).length + (sEx0 ++ sEx1).length) * (ext * ext) := by
          have h1 := sumSqN_le (dEx0 ++ dEx1) ext hdBnd
          have h2 := sumSqN_le (sEx0 ++ sEx1) ext hsBnd; rw [Nat.add_mul]; omega
        have hd1_le := sumInt_natAbs_le (dEx0 ++ dEx1) ext hdBnd
        have hs1_le := sumInt_natAbs_le (sEx0 ++ sEx1) ext hsBnd
        have hsq_le' : sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) ≤
            (dEx0.length + dEx1.length + (sEx0.length + sEx1.length)) * (ext * ext) := by
          simpa only [List.length_append] using hsq_le
        have hd1_le' : (-yOff - sumInt d0 - sumInt d1).natAbs ≤ (dEx0.length + dEx1.length) * ext := by
          rw [← hsmD]; simpa only [List.length_append] using hd1_le
        have hs1_le' : (-yOff - sumInt s0 - sumInt s1).natAbs ≤ (sEx0.length + sEx1.length) * ext := by
          rw [← hsmS]; simpa only [List.length_append] using hs1_le
        have hsqAll' : sqSum + (sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1)) = tsq := by
          rw [← Nat.add_assoc]; exact hsqAll
        have ⟨hremD0, hremS0, hc1, hc2, hneed2, hc3, hc4, hd0_mem, ⟨hx0_lt, hx0_eq, hy0_lt, hy0_eq⟩,
            hsub1, hsub2, hsub3, hc5⟩ :=
          eo1_arith_bundle hx0_le hx0_ev hy0_p.1 hy0_p.2 hl0_sum hl1_sum hTlen hSlen
            hsqAll' hsq_le' hd1_le' hs1_le'
        have hremD : 2 * m - 1 - d0.length - d1.length = (dEx0 ++ dEx1).length := by
          rw [List.length_append]; exact hremD0
        have hremS : 2 * m - 1 - s0.length - s1.length = (sEx0 ++ sEx1).length := by
          rw [List.length_append]; exact hremS0
        have hex_true : existsPairVecMod4 ext (dEx0 ++ dEx1).length (-yOff - sumInt d0 - sumInt d1)
            (sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1)) (sEx0 ++ sEx1).length (-yOff - sumInt s0 - sumInt s1)
            (List.replicate dEx0.length 1 ++ List.replicate dEx1.length 3)
            (List.replicate sEx0.length 3 ++ List.replicate sEx1.length 1) = true := by
          have h := existsPairVecMod4_sound ext (dEx0 ++ dEx1) (sEx0 ++ sEx1)
            (List.replicate dEx0.length 1 ++ List.replicate dEx1.length 3)
            (List.replicate sEx0.length 3 ++ List.replicate sEx1.length 1)
            (by simp) (by simp) hdBnd hsBnd
            (by rw [List.map_append, map_mod4N_const dEx0 1 (fun x hx => (hd0p x hx).2),
                    map_mod4N_const dEx1 3 (fun x hx => (hd1p x hx).2)])
            (by rw [List.map_append, map_mod4N_const sEx0 3 (fun y hy => (hs0p y hy).2),
                    map_mod4N_const sEx1 1 (fun y hy => (hs1p y hy).2)])
          rw [hsmD, hsmS] at h; exact h
        unfold eo1Excluded at hexcl
        have hi_ok := (List.all_eq_true.mp hexcl) (x0 / 2) (List.mem_range.mpr hx0_lt)
        dsimp only at hi_ok; rw [hx0_eq] at hi_ok
        have hl0_ok := (List.all_eq_true.mp hi_ok) _ hl0_mem
        have hl1_ok := (List.all_eq_true.mp hl0_ok) _ hl1_mem
        change (if (d0.length + d1.length > 2 * m - 1 || s0.length + s1.length > 2 * m - 1) = true
          then true else _) = true at hl1_ok
        rw [hc1] at hl1_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hl1_ok
        have hj_ok := (List.all_eq_true.mp hl1_ok) (y0 / 2) (List.mem_range.mpr hy0_lt)
        rw [hy0_eq] at hj_ok
        change (if sqSum > tsq then true else _) = true at hj_ok
        simp only [hc2, ↓reduceIte] at hj_ok
        change (if tsq - sqSum > (2 * m - 1 - d0.length - d1.length + (2 * m - 1 - s0.length - s1.length)) *
            (ext * ext) then true else _) = true at hj_ok
        simp only [hc3, ↓reduceIte] at hj_ok
        change (if ((-yOff - sumInt d0 - sumInt d1).natAbs > (2 * m - 1 - d0.length - d1.length) * ext ||
            (-yOff - sumInt s0 - sumInt s1).natAbs > (2 * m - 1 - s0.length - s1.length) * ext) = true
          then true else _) = true at hj_ok
        rw [hc4] at hj_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hj_ok
        have hsp := (List.all_eq_true.mp hj_ok) dEx0.length hd0_mem
        change (if (2 * m - 1 - d0.length - d1.length - dEx0.length +
            (2 * m - 1 - s0.length - s1.length - (2 * m - 1 - d0.length - s0.length - dEx0.length)) !=
            2 * m - 1 - d1.length - s1.length ||
            2 * m - 1 - d0.length - s0.length - dEx0.length > 2 * m - 1 - s0.length - s1.length) = true
          then true else _) = true at hsp
        rw [hc5] at hsp; simp only [Bool.false_eq_true, ↓reduceIte] at hsp
        rw [hsub3, hsub1, hsub2, hremD, hremS, hneed2] at hsp
        change !existsPairVecMod4 ext (dEx0 ++ dEx1).length (-yOff - sumInt d0 - sumInt d1)
            (sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1)) (sEx0 ++ sEx1).length (-yOff - sumInt s0 - sumInt s1)
            (List.replicate dEx0.length 1 ++ List.replicate dEx1.length 3)
            (List.replicate sEx0.length 3 ++ List.replicate sEx1.length 1) = true at hsp
        rw [hex_true] at hsp; cases hsp

/-! ### Profile 5: `OO_1` checker & soundness (general `y0, yDup ∈ O`!) -/

def oo1SideLeaves (m x0 p : Nat) : List Leaf :=
  let body := 2 * m - 1
  let ext := 2 * m - 2
  let uI : Int := ((2 * m - 1 : Nat) : Int)
  let extI : Int := (ext : Int)
  let sPar := 1 - p
  let ord := ooOrder ext p
  let allLeaf : List Leaf :=
    if ord.length ≤ body then [(ord.length, 0, body - ord.length, sumInt ord, 0, sumSqN ord)] else []
  let idxLeaves := (List.range ord.length).flatMap fun l =>
    if p == 0 && l == 0 then []
    else
      match ord[l]? with
      | none => []
      | some d1 =>
        let baseD := ord.take l
        let limS := maxWithPar (min (uI - (d1.natAbs : Int)) extI) sPar
        let fullS := symList limS
        let h1 : Int := (x0 : Int) - uI - d1
        let hasH1 := inSym limS sPar h1
        let baseS := if hasH1 then fullS.erase h1 else fullS
        let nd := baseD.length; let ns := baseS.length
        if nd + ns > body then []
        else
          let sd := sumInt baseD; let ss := sumInt baseS
          let sqd := sumSqN baseD; let sqs := sumSqN baseS
          if !hasH1 then
            [(nd, ns, body - nd - ns, sd, ss, sqd + sqs)]
          else
            let lIn : List Leaf :=
              if nd + ns + 1 ≤ body then
                [(nd, ns + 1, body - nd - (ns + 1), sd, ss + h1, sqd + sqs + h1.natAbs * h1.natAbs)]
              else []
            let limD := min (uI - (h1.natAbs : Int)) extI
            let hitD := (ord.drop (l + 1)).filter (fun d =>
              decide ((d.natAbs : Int) ≤ limD ∧ d ≠ d1))
            let nd2 := nd + hitD.length
            let lOut : List Leaf :=
              if nd2 + ns ≤ body then
                [(nd2, ns, body - nd2 - ns, sd + sumInt hitD, ss, sqd + sumSqN hitD + sqs)]
              else []
            lIn ++ lOut
  allLeaf ++ idxLeaves

/-- Check whether `totD = -(bd - b0)`, `totS = +(bd - b0)`, `totSq + 2*b0^2 = baseSq + 2*bd^2`
    admits any solution `b0, bd ∈ [-(m-1), m-1]`!
    Note: `delta = bd - b0 = totS`, and `totSq - baseSq = 2*(bd^2 - b0^2) = 2 * delta * (bd + b0)`! -/
def oo1TargetOk (m baseSq : Nat) (totD totS : Int) (totSq : Nat) : Bool :=
  if totD + totS != 0 then false
  else if totS == 0 then totSq == baseSq
  else
    let delta := totS
    let maxB : Int := ((m - 1 : Nat) : Int)
    if delta.natAbs > 2 * (m - 1) then false
    else
      -- Check if there exists `b0` in `[-maxB, maxB]` with `bd = b0 + delta` in `[-maxB, maxB]`
      -- and `totSq + 2 * b0^2 == baseSq + 2 * bd^2`!
      let lo := max (-maxB) (-maxB - delta)
      let hi := min maxB (maxB - delta)
      if lo > hi then false
      else
        anyStep 1 (fun b0 =>
          let bd := b0 + delta
          totSq + 2 * (b0.natAbs * b0.natAbs) == baseSq + 2 * (bd.natAbs * bd.natAbs))
          ((hi - lo).toNat + 1) lo

theorem oo1TargetOk_sound {m baseSq : Nat} {b0 bd : Int} {totD totS : Int} {totSq : Nat}
    (_hm : 1 ≤ m)
    (hb0 : b0.natAbs ≤ m - 1) (hbd : bd.natAbs ≤ m - 1)
    (hD : totD = -(bd - b0)) (hS : totS = bd - b0)
    (hsq : totSq + 2 * (b0.natAbs * b0.natAbs) = baseSq + 2 * (bd.natAbs * bd.natAbs)) :
    oo1TargetOk m baseSq totD totS totSq = true := by
  unfold oo1TargetOk
  have hsum0 : totD + totS = 0 := by omega
  simp only [hsum0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hsz : totS = 0
  · have hbe : bd = b0 := by omega
    subst hbe; simp only [hsz, beq_self_eq_true, ↓reduceIte, beq_iff_eq]; omega
  · have hszf : (totS == 0) = false := beq_false_of_ne hsz
    simp only [hszf, Bool.false_eq_true, ↓reduceIte]
    have hda : ¬(totS.natAbs > 2 * (m - 1)) := by omega
    simp only [hda, ↓reduceIte]
    let maxB : Int := ((m - 1 : Nat) : Int)
    let lo := max (-maxB) (-maxB - totS)
    let hi := min maxB (maxB - totS)
    have hlo_le : lo ≤ b0 := by dsimp only [lo, maxB]; omega
    have hle_hi : b0 ≤ hi := by dsimp only [hi, maxB]; omega
    have hnotgt : ¬(lo > hi) := by omega
    change (if lo > hi then false else
      anyStep 1 (fun z =>
        totSq + 2 * (z.natAbs * z.natAbs) ==
          baseSq + 2 * ((z + totS).natAbs * (z + totS).natAbs)) ((hi - lo).toNat + 1) lo) = true
    simp only [hnotgt, ↓reduceIte]
    apply anyStep_of_mem (by omega : (0 : Int) < 1) hlo_le (by omega) (by omega)
    have hbd_eq : b0 + totS = bd := by omega
    rw [hbd_eq]; simp only [beq_iff_eq]; exact hsq

def oo1GoS (m ext baseSq : Nat) (sdAcc : Int) (dSqAcc : Nat) :
    Nat → List Nat → Int → Nat → Bool
  | 0, _, ssAcc, sSqAcc => oo1TargetOk m baseSq sdAcc ssAcc (dSqAcc + sSqAcc)
  | r + 1, p0 :: rest, ssAcc, sSqAcc =>
    let lo : Int := if ext % 2 == p0 then -(ext : Int) else -(ext : Int) + 1
    let steps := ((ext : Int) - lo).toNat / 2 + 1
    anyStep 2 (fun y => oo1GoS m ext baseSq sdAcc dSqAcc r rest (ssAcc + y) (sSqAcc + y.natAbs * y.natAbs)) steps lo
  | _, _, _, _ => false

def oo1GoD (m ext baseSq remS : Nat) (pS : List Nat) (ssBase : Int) :
    Nat → List Nat → Int → Nat → Bool
  | 0, _, sdAcc, dSqAcc => oo1GoS m ext baseSq sdAcc dSqAcc remS pS ssBase 0
  | r + 1, p0 :: rest, sdAcc, dSqAcc =>
    let lo : Int := if ext % 2 == p0 then -(ext : Int) else -(ext : Int) + 1
    let steps := ((ext : Int) - lo).toNat / 2 + 1
    anyStep 2 (fun x => oo1GoD m ext baseSq remS pS ssBase r rest (sdAcc + x) (dSqAcc + x.natAbs * x.natAbs)) steps lo
  | _, _, _, _ => false

theorem oo1GoS_sound (m ext baseSq : Nat) (sdAcc : Int) (dSqAcc : Nat) :
    ∀ (ss : List Int) (pS : List Nat) (ssAcc : Int) (sSqAcc : Nat),
      ss.length = pS.length →
      (∀ y ∈ ss, y.natAbs ≤ ext) →
      ss.map (fun y => y.natAbs % 2) = pS →
      oo1TargetOk m baseSq sdAcc (ssAcc + sumInt ss) (dSqAcc + (sSqAcc + sumSqN ss)) = true →
      oo1GoS m ext baseSq sdAcc dSqAcc ss.length pS ssAcc sSqAcc = true
  | [], [], ssAcc, sSqAcc, _, _, _, hok => by
    simp only [List.length_nil, oo1GoS]
    have h0 : sumInt [] = 0 := rfl; have hq0 : sumSqN [] = 0 := rfl
    rw [h0, Int.add_zero, hq0, Nat.add_zero] at hok; exact hok
  | y :: ys, p0 :: rest, ssAcc, sSqAcc, hlen, hbnd, hmap, hok => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    have hy := hbnd y (List.mem_cons_self ..)
    have ih := oo1GoS_sound m ext baseSq sdAcc dSqAcc ys rest (ssAcc + y) (sSqAcc + y.natAbs * y.natAbs)
      (by simpa using hlen) (fun z hz => hbnd z (List.mem_cons_of_mem y hz)) hmap.2
      (by simp only [sumInt, sumSqN, List.map_cons, sumNat] at hok ⊢
          have h1 : ssAcc + (y + sumInt ys) = ssAcc + y + sumInt ys := by omega
          have h2 : dSqAcc + (sSqAcc + (y.natAbs * y.natAbs + sumNat (ys.map (fun x => x.natAbs * x.natAbs)))) =
              dSqAcc + (sSqAcc + y.natAbs * y.natAbs + sumNat (ys.map (fun x => x.natAbs * x.natAbs))) := by omega
          rw [← h1, ← h2]; exact hok)
    simp only [List.length_cons, oo1GoS]
    let lo : Int := if ext % 2 == p0 then -(ext : Int) else -(ext : Int) + 1
    have hlo_le : lo ≤ y := by
      dsimp only [lo]; split <;> rename_i hc
      · omega
      · simp only [beq_iff_eq] at hc; omega
    apply anyStep_of_mem (by omega : (0 : Int) < 2) hlo_le
    · dsimp only [lo]; split <;> rename_i hc <;> simp only [beq_iff_eq] at hc <;> omega
    · omega
    · exact ih
  | [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen

theorem oo1GoD_sound (m ext baseSq : Nat) (ss : List Int) (pS : List Nat) (ssBase : Int)
    (hsLen : ss.length = pS.length)
    (hsBnd : ∀ y ∈ ss, y.natAbs ≤ ext)
    (hsMap : ss.map (fun y => y.natAbs % 2) = pS) :
    ∀ (ds : List Int) (pD : List Nat) (sdAcc : Int) (dSqAcc : Nat),
      ds.length = pD.length →
      (∀ x ∈ ds, x.natAbs ≤ ext) →
      ds.map (fun x => x.natAbs % 2) = pD →
      oo1TargetOk m baseSq (sdAcc + sumInt ds) (ssBase + sumInt ss) (dSqAcc + sumSqN ds + sumSqN ss) = true →
      oo1GoD m ext baseSq ss.length pS ssBase ds.length pD sdAcc dSqAcc = true
  | [], [], sdAcc, dSqAcc, _, _, _, hok => by
    simp only [List.length_nil, oo1GoD]
    have h0 : sumInt [] = 0 := rfl; have hq0 : sumSqN [] = 0 := rfl
    rw [h0, Int.add_zero, hq0, Nat.add_zero] at hok
    exact oo1GoS_sound m ext baseSq sdAcc dSqAcc ss pS ssBase 0 hsLen hsBnd hsMap
      (by rw [Nat.zero_add]; exact hok)
  | x :: xs, p0 :: rest, sdAcc, dSqAcc, hlen, hbnd, hmap, hok => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    have hx := hbnd x (List.mem_cons_self ..)
    have ih := oo1GoD_sound m ext baseSq ss pS ssBase hsLen hsBnd hsMap xs rest
      (sdAcc + x) (dSqAcc + x.natAbs * x.natAbs)
      (by simpa using hlen) (fun z hz => hbnd z (List.mem_cons_of_mem x hz)) hmap.2
      (by simp only [sumInt, sumSqN, List.map_cons, sumNat] at hok ⊢
          have h1 : sdAcc + (x + sumInt xs) = sdAcc + x + sumInt xs := by omega
          have h2 : dSqAcc + (x.natAbs * x.natAbs + sumNat (xs.map (fun z => z.natAbs * z.natAbs))) +
              sumNat (ss.map (fun z => z.natAbs * z.natAbs)) =
              dSqAcc + x.natAbs * x.natAbs + sumNat (xs.map (fun z => z.natAbs * z.natAbs)) +
              sumNat (ss.map (fun z => z.natAbs * z.natAbs)) := by omega
          rw [← h1, ← h2]; exact hok)
    simp only [List.length_cons, oo1GoD]
    let lo : Int := if ext % 2 == p0 then -(ext : Int) else -(ext : Int) + 1
    have hlo_le : lo ≤ x := by
      dsimp only [lo]; split <;> rename_i hc
      · omega
      · simp only [beq_iff_eq] at hc; omega
    apply anyStep_of_mem (by omega : (0 : Int) < 2) hlo_le
    · dsimp only [lo]; split <;> rename_i hc <;> simp only [beq_iff_eq] at hc <;> omega
    · omega
    · exact ih
  | [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen

def oo1Excluded (m : Nat) : Bool :=
  let body := 2 * m - 1
  let ext := 2 * m - 2
  let baseSq := symSumSqN (ext : Int)
  (List.range m).all fun i =>
    let x0 := 2 * i
    let l0 := oo1SideLeaves m x0 0
    let l1 := oo1SideLeaves m x0 1
    l0.all fun (nd0, ns0, sl0, sd0, ss0, sq0) =>
      l1.all fun (nd1, ns1, sl1, sd1, ss1, sq1) =>
        if nd0 + nd1 > body || ns0 + ns1 > body then true
        else
          let remD := body - nd0 - nd1
          let remS := body - ns0 - ns1
          let sdBase := sd0 + sd1
          let ssBase := ss0 + ss1
          let sqBase := sq0 + sq1
          (List.range (min sl0 remD + 1)).all fun rD0 =>
            let rS0 := sl0 - rD0
            let rD1 := remD - rD0
            let rS1 := remS - rS0
            if rD1 + rS1 != sl1 || rS0 > remS then true
            else
              let pD := List.replicate rD0 0 ++ List.replicate rD1 1
              let pS := List.replicate rS0 1 ++ List.replicate rS1 0
              !oo1GoD m ext baseSq remS pS ssBase remD pD sdBase sqBase

private theorem oo1_empty_sq_arith {m x0 p : Nat} {d s : Int} (hm : 2 ≤ m)
    (_hp : p = 0 ∨ p = 1) (hdp : d.natAbs % 2 = p) (hsp : s.natAbs % 2 = 1 - p)
    (hsle : (s.natAbs : Int) ≤ ((2 * m - 1 : Nat) : Int) - (d.natAbs : Int))
    (hne : s ≠ (x0 : Int) - ((2 * m - 1 : Nat) : Int) - d) :
    let u : Int := ((2 * m - 1 : Nat) : Int)
    let x : Nat := (u + s + d).toNat
    let y : Nat := (u + s - d).toNat
    x < 4 * m - 1 ∧ x % 2 = 0 ∧ x ≠ x0 ∧ y < 4 * m - 1 ∧ y % 2 = 0 ∧
    (x : Int) - (y : Int) = 2 * d ∧ (x : Int) + (y : Int) - 2 * u = 2 * s := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem oo1SideLeaves_sound {m x0 p : Nat} (_hm : 2 ≤ m) (hp : p = 0 ∨ p = 1)
    {Tp Sp : List Int}
    (hlen : Tp.length + Sp.length = 2 * m - 1)
    (h0_in : p = 0 → (0 : Int) ∈ Tp)
    (hcov_S : ∀ d, d.natAbs ≤ 2 * m - 2 → d.natAbs % 2 = p → d ∉ Tp →
      ∀ s, s.natAbs ≤ 2 * m - 2 → s.natAbs % 2 = 1 - p →
        (s.natAbs : Int) ≤ ((2 * m - 1 : Nat) : Int) - (d.natAbs : Int) →
        s ≠ (x0 : Int) - ((2 * m - 1 : Nat) : Int) - d → s ∈ Sp)
    (hcov_D : ∀ h, h.natAbs ≤ 2 * m - 2 → h.natAbs % 2 = 1 - p → h ∉ Sp →
      ∀ d, d.natAbs ≤ 2 * m - 2 → d.natAbs % 2 = p →
        (d.natAbs : Int) ≤ ((2 * m - 1 : Nat) : Int) - (h.natAbs : Int) →
        d ≠ (x0 : Int) - ((2 * m - 1 : Nat) : Int) - h → d ∈ Tp) :
    ∃ (reqD reqS : List Int),
      reqD.Nodup ∧ reqS.Nodup ∧
      (∀ d ∈ reqD, d ∈ Tp) ∧ (∀ s ∈ reqS, s ∈ Sp) ∧
      (reqD.length, reqS.length, (2 * m - 1) - reqD.length - reqS.length,
        sumInt reqD, sumInt reqS, sumSqN reqD + sumSqN reqS) ∈ oo1SideLeaves m x0 p := by
  let body := 2 * m - 1
  let ext := 2 * m - 2
  let uI : Int := ((2 * m - 1 : Nat) : Int)
  let extI : Int := (ext : Int)
  let sPar := 1 - p
  let ord := ooOrder ext p
  match exists_first_missing_idx ord Tp with
  | ⟨l, hl_le, htake, hmiss⟩ =>
    by_cases hl_eq : l = ord.length
    · have hall_sub : ∀ d ∈ ord, d ∈ Tp := by
        intro d hd; rw [← List.take_length (l := ord), ← hl_eq] at hd; exact htake d hd
      have hord_le : ord.length ≤ body := by
        have := nodup_length_le_of_subset (nodup_ooOrder ext p hp) hall_sub
        dsimp only [ord, body]; omega
      refine ⟨ord, [], nodup_ooOrder ext p hp, List.nodup_nil, hall_sub, (fun _ h => by cases h), ?_⟩
      unfold oo1SideLeaves; rw [List.mem_append]; left
      dsimp only [ord, body, ext] at hord_le ⊢
      simp only [hord_le, ↓reduceIte, List.length_nil, Nat.sub_zero, sumInt, sumSqN, List.map_nil,
        sumNat, Nat.add_zero, List.mem_singleton]
    · have hl_lt : l < ord.length := by omega
      have hget : ord[l]? = some (ord[l]'hl_lt) := List.getElem?_eq_getElem hl_lt
      let d1 := ord[l]'hl_lt
      have hd1_in : d1 ∈ ord := List.getElem_mem hl_lt
      have hd1_p := (mem_ooOrder_iff ext p hp d1).mp hd1_in
      have hd1_miss : d1 ∉ Tp := hmiss d1 hget
      have hnot_p0_l0 : ¬(p = 0 ∧ l = 0) := by
        intro ⟨hp0, hl0⟩
        have h0_at : ord[0]? = some (0 : Int) := by simp [ord, ooOrder, hp0]
        have h0_eq : ord[l]? = some (0 : Int) := by rw [hl0]; exact h0_at
        have hd1_zero : d1 = 0 := Option.some.inj (hget.symm.trans h0_eq)
        exact hd1_miss (hd1_zero ▸ h0_in hp0)
      let baseD := ord.take l
      let limS := maxWithPar (min (uI - (d1.natAbs : Int)) extI) sPar
      let fullS := symList limS
      let h1 : Int := (x0 : Int) - uI - d1
      let hasH1 := inSym limS sPar h1
      let baseS := if hasH1 then fullS.erase h1 else fullS
      have hbaseD_nd : baseD.Nodup := (nodup_ooOrder ext p hp).take
      have hbaseD_sub : ∀ d ∈ baseD, d ∈ Tp := htake
      have hfullS_nd : fullS.Nodup := nodup_symList limS
      have hbaseS_nd : baseS.Nodup := by
        dsimp only [baseS]; split; exact hfullS_nd.erase h1; exact hfullS_nd
      have hsPar_01 : sPar = 0 ∨ sPar = 1 := by dsimp only [sPar]; omega
      have hmem_fullS : ∀ s, s ∈ fullS ↔ inSym limS sPar s = true :=
        fun s => mem_symList_iff_inSym _ sPar hsPar_01 s
      have hbaseS_sub : ∀ s ∈ baseS, s ∈ Sp := by
        intro s hs
        have hmem_full : s ∈ fullS ∧ s ≠ h1 := by
          dsimp only [baseS] at hs; split at hs
          · exact ⟨List.mem_of_mem_erase hs, fun heq => hfullS_nd.not_mem_erase (heq ▸ hs)⟩
          · rename_i hno; refine ⟨hs, fun heq => by subst heq; exact hno ((hmem_fullS h1).mp hs)⟩
        have hprop := ((maxWithPar_props (min (uI - (d1.natAbs : Int)) extI) sPar hsPar_01).2.1 s).mp hmem_full.1
        exact hcov_S d1 hd1_p.1 hd1_p.2 hd1_miss s (by dsimp only [extI] at hprop; omega)
          hprop.2.2 (by dsimp only [uI, extI] at hprop; omega) hmem_full.2
      have hnd_ns_le : baseD.length + baseS.length ≤ body := by
        have h1' := nodup_length_le_of_subset hbaseD_nd hbaseD_sub
        have h2' := nodup_length_le_of_subset hbaseS_nd hbaseS_sub; omega
      have hmem_idx : ∀ (leaf : Leaf),
          leaf ∈ (if p == 0 && l == 0 then []
            else match ord[l]? with
            | none => []
            | some d1 =>
              let baseD := ord.take l
              let limS := maxWithPar (min (uI - (d1.natAbs : Int)) extI) sPar
              let fullS := symList limS
              let h1 : Int := (x0 : Int) - uI - d1
              let hasH1 := inSym limS sPar h1
              let baseS := if hasH1 then fullS.erase h1 else fullS
              let nd := baseD.length; let ns := baseS.length
              if nd + ns > body then []
              else
                let sd := sumInt baseD; let ss := sumInt baseS
                let sqd := sumSqN baseD; let sqs := sumSqN baseS
                if !hasH1 then [(nd, ns, body - nd - ns, sd, ss, sqd + sqs)]
                else
                  let lIn : List Leaf :=
                    if nd + ns + 1 ≤ body then
                      [(nd, ns + 1, body - nd - (ns + 1), sd, ss + h1, sqd + sqs + h1.natAbs * h1.natAbs)]
                    else []
                  let limD := min (uI - (h1.natAbs : Int)) extI
                  let hitD := (ord.drop (l + 1)).filter (fun d => decide ((d.natAbs : Int) ≤ limD ∧ d ≠ d1))
                  let nd2 := nd + hitD.length
                  let lOut : List Leaf :=
                    if nd2 + ns ≤ body then
                      [(nd2, ns, body - nd2 - ns, sd + sumInt hitD, ss, sqd + sumSqN hitD + sqs)]
                    else []
                  lIn ++ lOut) →
          leaf ∈ oo1SideLeaves m x0 p := by
        intro leaf hleaf
        unfold oo1SideLeaves; rw [List.mem_append]; right
        rw [List.mem_flatMap]; exact ⟨l, List.mem_range.mpr hl_lt, hleaf⟩
      have hp0l0_false : (p == 0 && l == 0) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases hp0 : p = 0
        · right; intro hl0; exact hnot_p0_l0 ⟨hp0, hl0⟩
        · left; exact hp0
      cases hhas : hasH1
      · refine ⟨baseD, baseS, hbaseD_nd, hbaseS_nd, hbaseD_sub, hbaseS_sub, hmem_idx _ ?_⟩
        rw [hp0l0_false]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hget]; dsimp only
        have hng : ¬(baseD.length + baseS.length > body) := by omega
        change _ ∈ (if baseD.length + baseS.length > body then [] else _)
        simp only [hng, ↓reduceIte]
        change _ ∈ (if !hasH1 then _ else _)
        simp only [hhas, Bool.not_false, ↓reduceIte, List.mem_singleton]
        rfl
      · have hh1_mem : h1 ∈ fullS := (hmem_fullS h1).mpr hhas
        have hh1_prop := ((maxWithPar_props (min (uI - (d1.natAbs : Int)) extI) sPar hsPar_01).2.1 h1).mp hh1_mem
        have hh1_not_base : h1 ∉ baseS := by
          dsimp only [baseS]; rw [hhas]; simp only [↓reduceIte]; exact hfullS_nd.not_mem_erase
        by_cases hh1_in : h1 ∈ Sp
        · have hs_nd : (h1 :: baseS).Nodup := List.nodup_cons.mpr ⟨hh1_not_base, hbaseS_nd⟩
          have hs_sub : ∀ s ∈ h1 :: baseS, s ∈ Sp := fun s hs => by
            cases List.mem_cons.mp hs with | inl h => exact h ▸ hh1_in | inr h => exact hbaseS_sub s h
          have hlen1 : baseD.length + baseS.length + 1 ≤ body := by
            have h1' := nodup_length_le_of_subset hbaseD_nd hbaseD_sub
            have h2' := nodup_length_le_of_subset hs_nd hs_sub
            simp only [List.length_cons] at h2'; omega
          refine ⟨baseD, h1 :: baseS, hbaseD_nd, hs_nd, hbaseD_sub, hs_sub, hmem_idx _ ?_⟩
          rw [hp0l0_false]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hget]; dsimp only
          have hng : ¬(baseD.length + baseS.length > body) := by omega
          change _ ∈ (if baseD.length + baseS.length > body then [] else _)
          simp only [hng, ↓reduceIte]
          change _ ∈ (if !hasH1 then _ else _)
          simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append]
          left
          change _ ∈ (if baseD.length + baseS.length + 1 ≤ body then _ else [])
          simp only [hlen1, ↓reduceIte, List.length_cons, sumInt, sumSqN, List.map_cons, sumNat,
            List.mem_singleton]
          dsimp only [baseD, baseS, body, h1, fullS, hasH1, limS, d1]
          simp only [Prod.mk.injEq, true_and]
          exact ⟨by omega, by omega⟩
        · let limD := min (uI - (h1.natAbs : Int)) extI
          let hitD := (ord.drop (l + 1)).filter (fun d => decide ((d.natAbs : Int) ≤ limD ∧ d ≠ d1))
          have hhit_nd : hitD.Nodup := (nodup_ooOrder ext p hp).drop.filter _
          have hdisj : ∀ a ∈ baseD, ∀ b ∈ hitD, a ≠ b := by
            intro a ha b hb heq; subst heq
            have h1' : ord = ord.take l ++ ord.drop l := (List.take_append_drop l ord).symm
            have hnd_ord : ord.Nodup := nodup_ooOrder ext p hp
            rw [h1', List.nodup_append] at hnd_ord
            have hb_drop : a ∈ ord.drop (l + 1) := (List.mem_filter.mp hb).1
            have hb_drop' : a ∈ ord.drop l := by
              have hsp : ord.drop l = d1 :: ord.drop (l + 1) := List.drop_eq_getElem_cons hl_lt
              rw [hsp]; exact List.mem_cons_of_mem d1 hb_drop
            exact hnd_ord.2.2 a ha a hb_drop' rfl
          have hd2_nd : (baseD ++ hitD).Nodup := List.nodup_append.mpr ⟨hbaseD_nd, hhit_nd, hdisj⟩
          have hd2_sub : ∀ d ∈ baseD ++ hitD, d ∈ Tp := by
            intro d hd; rw [List.mem_append] at hd
            cases hd with
            | inl h => exact hbaseD_sub d h
            | inr h =>
              have hf := List.mem_filter.mp h; simp only [decide_eq_true_eq] at hf
              have hd_p := (mem_ooOrder_iff ext p hp d).mp (List.mem_of_mem_drop hf.1)
              have hne' : d ≠ (x0 : Int) - uI - h1 := by dsimp only [h1]; omega
              exact hcov_D h1 (by dsimp only [extI] at hh1_prop; omega) hh1_prop.2.2 hh1_in
                d hd_p.1 hd_p.2 (by dsimp only [limD, uI, extI] at hf; omega) hne'
          have hlen2 : baseD.length + hitD.length + baseS.length ≤ body := by
            have h1' := nodup_length_le_of_subset hd2_nd hd2_sub
            have h2' := nodup_length_le_of_subset hbaseS_nd hbaseS_sub
            rw [List.length_append] at h1'; omega
          refine ⟨baseD ++ hitD, baseS, hd2_nd, hbaseS_nd, hd2_sub, hbaseS_sub, hmem_idx _ ?_⟩
          rw [hp0l0_false]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hget]; dsimp only
          have hng : ¬(baseD.length + baseS.length > body) := by omega
          change _ ∈ (if baseD.length + baseS.length > body then [] else _)
          simp only [hng, ↓reduceIte]
          change _ ∈ (if !hasH1 then _ else _)
          simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append]
          right
          change _ ∈ (if baseD.length + hitD.length + baseS.length ≤ body then _ else [])
          simp only [hlen2, ↓reduceIte, List.length_append, sumInt_append, sumSqN_append,
            List.mem_singleton]
          rfl

set_option maxHeartbeats 400000 in
theorem oo1Excluded_sound {m : Nat} (hm : 2 ≤ m) (hexcl : oo1Excluded m = true) :
    ¬ HasOO1 m := by
  intro ⟨D, x0, yDup, hx0_le, hx0_ev, hyD1, hyD2, hX, hY⟩
  match extract_unique_col_queen hx0_ev hX with
  | ⟨y0, bodyQ, hpermQ, hbX⟩ =>
    have hy0_mem : y0 ∈ yDup :: oddIdx m := by
      have h1 := (hpermQ.symm.map Prod.snd).trans hY
      exact h1.subset (List.mem_cons_self ..)
    have hy0_p : y0 < 4 * m - 1 ∧ y0 % 2 = 1 := by
      cases List.mem_cons.mp hy0_mem with
      | inl h => subst h; exact ⟨hyD1, hyD2⟩
      | inr h => exact mem_oddIdx_iff.mp h
    have hbY : (bodyQ.map Prod.snd).Perm ((yDup :: oddIdx m).erase y0) := by
      have h1 : (y0 :: bodyQ.map Prod.snd).Perm (yDup :: oddIdx m) := by
        have := (hpermQ.symm.map Prod.snd).trans hY; simpa using this
      exact (List.perm_cons y0).mp (h1.trans (List.perm_cons_erase hy0_mem))
    have hb_len : bodyQ.length = 2 * m - 1 := by
      have := hbX.length_eq; simp [oddIdx] at this; exact this
    have hb_od : ∀ q ∈ bodyQ, q.1 < 4 * m - 1 ∧ q.1 % 2 = 1 ∧ q.2 < 4 * m - 1 ∧ q.2 % 2 = 1 := by
      intro q hq
      have hx := mem_oddIdx_iff.mp (hbX.subset (List.mem_map.mpr ⟨q, hq, rfl⟩))
      have hy_m := List.mem_of_mem_erase (hbY.subset (List.mem_map.mpr ⟨q, hq, rfl⟩))
      have hy : q.2 < 4 * m - 1 ∧ q.2 % 2 = 1 := by
        cases List.mem_cons.mp hy_m with | inl h => subst h; exact ⟨hyD1, hyD2⟩ | inr h => exact mem_oddIdx_iff.mp h
      exact ⟨hx.1, hx.2, hy.1, hy.2⟩
    have hev_emptyC : ∀ x < 4 * m - 1, x % 2 = 0 → x ≠ x0 → ¬ occCol D x := by
      intro x _ hev hne ⟨q, hq, hqx⟩
      have hmem := hX.subset (List.mem_map.mpr ⟨q, hq, hqx⟩)
      cases List.mem_cons.mp hmem with | inl h => exact hne h | inr h => have := mem_oddIdx_iff.mp h; omega
    have hev_emptyR : ∀ y < 4 * m - 1, y % 2 = 0 → ¬ occRow D y := by
      intro y _ hev ⟨q, hq, hqy⟩
      have hmem := hY.subset (List.mem_map.mpr ⟨q, hq, hqy⟩)
      cases List.mem_cons.mp hmem with | inl h => omega | inr h => have := mem_oddIdx_iff.mp h; omega
    let u : Int := ((2 * m - 1 : Nat) : Int)
    let ext : Nat := 2 * m - 2
    let T := bodyQ.map (fun q => ((q.1 : Int) - (q.2 : Int)) / 2)
    let S := bodyQ.map (fun q => ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)
    have hcov_body : ∀ x y : Nat, x < 4 * m - 1 → x % 2 = 0 → x ≠ x0 →
        y < 4 * m - 1 → y % 2 = 0 →
        (((x : Int) - (y : Int)) / 2) ∈ T ∨ (((x : Int) + (y : Int) - 2 * u) / 2) ∈ S := by
      intro x y hx1 hx2 hne hy1 hy2
      have hcov := empty_intersection_diag_covered D hx1 hy1 (hev_emptyC x hx1 hx2 hne) (hev_emptyR y hy1 hy2)
      cases hcov with
      | inl hT =>
        match hT with
        | ⟨q, hq, hqt⟩ =>
          have hq_in : q ∈ (x0, y0) :: bodyQ := hpermQ.subset hq
          cases List.mem_cons.mp hq_in with
          | inl h => subst h; unfold diagT at hqt; omega
          | inr h =>
            have := hb_od q h
            left; exact List.mem_map.mpr ⟨q, h, by unfold diagT at hqt; omega⟩
      | inr hS =>
        match hS with
        | ⟨q, hq, hqs⟩ =>
          have hq_in : q ∈ (x0, y0) :: bodyQ := hpermQ.subset hq
          cases List.mem_cons.mp hq_in with
          | inl h => subst h; unfold diagS at hqs; omega
          | inr h =>
            have := hb_od q h
            right; exact List.mem_map.mpr ⟨q, h, by unfold diagS at hqs; omega⟩
    have hT_bnd : ∀ d ∈ T, d.natAbs ≤ ext := by
      intro d hd; rw [List.mem_map] at hd; match hd with | ⟨q, hq, hqd⟩ => have := hb_od q hq; subst hqd; omega
    have hS_bnd : ∀ s ∈ S, s.natAbs ≤ ext := by
      intro s hs; rw [List.mem_map] at hs; match hs with | ⟨q, hq, hqs⟩ => have := hb_od q hq; subst hqs; omega
    -- Corner `(4m - 2, 4m - 2)` forces `0 ∈ T` (since `x0 ≤ 2m - 1 < 4m - 2` and `s = u > ext`!):
    have h0T : (0 : Int) ∈ T := by
      cases hcov_body (4 * m - 2) (4 * m - 2) (by omega) (by omega) (by omega) (by omega) (by omega) with
      | inl hT => simpa using hT
      | inr hS =>
        have hb := hS_bnd _ hS
        dsimp only [u, ext] at hb; omega
    -- Moments of `T` and `S` (for ARBITRARY `y0, yDup ∈ O`!):
    let b0 : Int := ((y0 : Int) - u) / 2
    let bd : Int := ((yDup : Int) - u) / 2
    have hmom := scaled_diag_moments u bodyQ (fun q hq => by have := hb_od q hq; omega)
    have hX1 : sumInt (bodyQ.map (fun q => (q.1 : Int) - u)) = 0 := by
      have h1 : bodyQ.map (fun q => (q.1 : Int) - u) =
          (bodyQ.map Prod.fst).map (fun (x : Nat) => (x : Int) - u) := by rw [List.map_map]; rfl
      rw [h1, sumInt_perm (hbX.map _)]; exact sumInt_oddIdx_shift m (by omega)
    have hY_perm_y0 : (y0 :: bodyQ.map Prod.snd).Perm (yDup :: oddIdx m) := by
      have h1 := (hpermQ.symm.map Prod.snd).trans hY; simpa using h1
    have hY1 : sumInt (bodyQ.map (fun q => (q.2 : Int) - u)) = 2 * (bd - b0) := by
      have h1 : bodyQ.map (fun q => (q.2 : Int) - u) =
          (bodyQ.map Prod.snd).map (fun (y : Nat) => (y : Int) - u) := by rw [List.map_map]; rfl
      have hsum := sumInt_perm (hY_perm_y0.map (fun (y : Nat) => (y : Int) - u))
      simp only [List.map_cons, sumInt] at hsum
      have hodd := sumInt_oddIdx_shift m (by omega)
      rw [h1]; dsimp only [u, b0, bd] at hodd hsum ⊢; rw [hodd] at hsum; omega
    have hX2 : sumSqN (bodyQ.map (fun q => (q.1 : Int) - u)) = symSumSqN (ext : Int) := by
      have h1 : bodyQ.map (fun q => (q.1 : Int) - u) =
          (bodyQ.map Prod.fst).map (fun (x : Nat) => (x : Int) - u) := by rw [List.map_map]; rfl
      rw [h1, sumSqN_perm (hbX.map _)]; exact sumSqN_oddIdx_shift m (by omega)
    have hY2 : sumSqN (bodyQ.map (fun q => (q.2 : Int) - u)) + 4 * (b0.natAbs * b0.natAbs) =
        symSumSqN (ext : Int) + 4 * (bd.natAbs * bd.natAbs) := by
      have h1 : bodyQ.map (fun q => (q.2 : Int) - u) =
          (bodyQ.map Prod.snd).map (fun (y : Nat) => (y : Int) - u) := by rw [List.map_map]; rfl
      have hsq := sumSqN_perm (hY_perm_y0.map (fun (y : Nat) => (y : Int) - u))
      simp only [List.map_cons, sumSqN, sumNat] at hsq
      have hodd := sumSqN_oddIdx_shift m (by omega)
      have hb0_2 : ((y0 : Int) - u).natAbs = 2 * b0.natAbs := by dsimp only [u, b0]; omega
      have hbd_2 : ((yDup : Int) - u).natAbs = 2 * bd.natAbs := by dsimp only [u, bd]; omega
      rw [hb0_2, hbd_2] at hsq
      have h40 : 2 * b0.natAbs * (2 * b0.natAbs) = 4 * (b0.natAbs * b0.natAbs) := by grind
      have h4d : 2 * bd.natAbs * (2 * bd.natAbs) = 4 * (bd.natAbs * bd.natAbs) := by grind
      rw [h40, h4d] at hsq
      rw [h1]; unfold sumSqN at hodd ⊢; dsimp only [u, ext] at hodd hsq ⊢; rw [hodd] at hsq; omega
    have hT_sum : sumInt T = -(bd - b0) := by dsimp only [T]; omega
    have hS_sum : sumInt S = bd - b0 := by dsimp only [S]; omega
    have hTS_sq : sumSqN T + sumSqN S + 2 * (b0.natAbs * b0.natAbs) =
        symSumSqN (ext : Int) + 2 * (bd.natAbs * bd.natAbs) := by dsimp only [T, S]; omega
    have hb0_le : b0.natAbs ≤ m - 1 := by dsimp only [u, b0]; omega
    have hbd_le : bd.natAbs ≤ m - 1 := by dsimp only [u, bd]; omega
    -- Parity split:
    let T0 := T.filter (fun x => x.natAbs % 2 == 0)
    let T1 := T.filter (fun x => x.natAbs % 2 == 1)
    let S0 := S.filter (fun x => x.natAbs % 2 == 0)
    let S1 := S.filter (fun x => x.natAbs % 2 == 1)
    have hT0S1_len : T0.length + S1.length = 2 * m - 1 := by
      have h := filter_map_add_eq_length bodyQ
        (fun q => ((q.1 : Int) - (q.2 : Int)) / 2) (fun q => ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)
        (fun x => x.natAbs % 2 == 0) (fun x => x.natAbs % 2 == 1)
        (fun q hq => by
          have := hb_od q hq
          have hev : ((((q.1 : Int) - (q.2 : Int)) / 2) +
              (((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)).natAbs % 2 = 0 := by omega
          by_cases h0 : (((q.1 : Int) - (q.2 : Int)) / 2).natAbs % 2 = 0
          · have h1 : (((q.1 : Int) + (q.2 : Int) - 2 * u) / 2).natAbs % 2 = 0 := by omega
            simp [h0, h1]
          · have h1 : (((q.1 : Int) + (q.2 : Int) - 2 * u) / 2).natAbs % 2 = 1 := by omega
            simp [h0, h1])
      rw [hb_len] at h; exact h
    have hT1S0_len : T1.length + S0.length = 2 * m - 1 := by
      have hT := (perm_partition_mod2 T).1.length_eq; have hS := (perm_partition_mod2 S).1.length_eq
      rw [List.length_append] at hT hS
      have hTl : T.length = 2 * m - 1 := by simp [T, hb_len]
      have hSl : S.length = 2 * m - 1 := by simp [S, hb_len]
      dsimp only [T0, T1, S0, S1] at hT0S1_len ⊢; omega
    have hside0 := oo1SideLeaves_sound (x0 := x0) hm (Or.inl rfl) hT0S1_len
      (fun _ => List.mem_filter.mpr ⟨h0T, by decide⟩)
      (fun d _ hdp hdmiss s _ hsp hsle hne => by
        have ⟨hx1, hx2, hxne, hy1, hy2, hd_eq, hs_eq⟩ := oo1_empty_sq_arith hm (Or.inl rfl) hdp hsp hsle hne
        cases hcov_body _ _ hx1 hx2 hxne hy1 hy2 with
        | inl hT => rw [hd_eq, Int.mul_ediv_cancel_left _ (by decide)] at hT
                    exact absurd (List.mem_filter.mpr ⟨hT, by simp [hdp]⟩) hdmiss
        | inr hS => rw [hs_eq, Int.mul_ediv_cancel_left _ (by decide)] at hS
                    exact List.mem_filter.mpr ⟨hS, by simp [hsp]⟩)
      (fun h _ hhp hhmiss d _ hdp hdle hne => by
        have ⟨hx1, hx2, hxne, hy1, hy2, hd_eq, hs_eq⟩ :=
          oo1_empty_sq_arith (x0 := x0) hm (Or.inl rfl) hdp hhp (by omega) (by omega)
        cases hcov_body _ _ hx1 hx2 hxne hy1 hy2 with
        | inl hT => rw [hd_eq, Int.mul_ediv_cancel_left _ (by decide)] at hT
                    exact List.mem_filter.mpr ⟨hT, by simp [hdp]⟩
        | inr hS => rw [hs_eq, Int.mul_ediv_cancel_left _ (by decide)] at hS
                    exact absurd (List.mem_filter.mpr ⟨hS, by simp [hhp]⟩) hhmiss)
    have hside1 := oo1SideLeaves_sound (x0 := x0) hm (Or.inr rfl) hT1S0_len
      (fun h => by omega)
      (fun d _ hdp hdmiss s _ hsp hsle hne => by
        have ⟨hx1, hx2, hxne, hy1, hy2, hd_eq, hs_eq⟩ := oo1_empty_sq_arith hm (Or.inr rfl) hdp hsp hsle hne
        cases hcov_body _ _ hx1 hx2 hxne hy1 hy2 with
        | inl hT => rw [hd_eq, Int.mul_ediv_cancel_left _ (by decide)] at hT
                    exact absurd (List.mem_filter.mpr ⟨hT, by simp [hdp]⟩) hdmiss
        | inr hS => rw [hs_eq, Int.mul_ediv_cancel_left _ (by decide)] at hS
                    exact List.mem_filter.mpr ⟨hS, by simp [hsp]⟩)
      (fun h _ hhp hhmiss d _ hdp hdle hne => by
        have ⟨hx1, hx2, hxne, hy1, hy2, hd_eq, hs_eq⟩ :=
          oo1_empty_sq_arith (x0 := x0) hm (Or.inr rfl) hdp hhp (by omega) (by omega)
        cases hcov_body _ _ hx1 hx2 hxne hy1 hy2 with
        | inl hT => rw [hd_eq, Int.mul_ediv_cancel_left _ (by decide)] at hT
                    exact List.mem_filter.mpr ⟨hT, by simp [hdp]⟩
        | inr hS => rw [hs_eq, Int.mul_ediv_cancel_left _ (by decide)] at hS
                    exact absurd (List.mem_filter.mpr ⟨hS, by simp [hhp]⟩) hhmiss)
    match hside0, hside1 with
    | ⟨d0, s0, hd0_nd, hs0_nd, hd0_sub, hs0_sub, hl0_mem⟩,
      ⟨d1, s1, hd1_nd, hs1_nd, hd1_sub, hs1_sub, hl1_mem⟩ =>
      match exists_perm_append_of_nodup_subset hd0_nd hd0_sub,
            exists_perm_append_of_nodup_subset hd1_nd hd1_sub,
            exists_perm_append_of_nodup_subset hs0_nd hs0_sub,
            exists_perm_append_of_nodup_subset hs1_nd hs1_sub with
      | ⟨dEx0, hpd0⟩, ⟨dEx1, hpd1⟩, ⟨sEx0, hps0⟩, ⟨sEx1, hps1⟩ =>
        have hpermT : T.Perm ((d0 ++ d1) ++ (dEx0 ++ dEx1)) := by
          have h1 := (perm_partition_mod2 T).1
          have h2 : (T0 ++ T1).Perm ((d0 ++ dEx0) ++ (d1 ++ dEx1)) := hpd0.append hpd1
          have h3 : ((d0 ++ dEx0) ++ (d1 ++ dEx1)).Perm ((d0 ++ d1) ++ (dEx0 ++ dEx1)) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left _ ((List.perm_append_comm_assoc _ _ _).trans (List.Perm.refl _))
          exact h1.trans (h2.trans h3)
        have hpermS : S.Perm ((s0 ++ s1) ++ (sEx0 ++ sEx1)) := by
          have h1 := (perm_partition_mod2 S).1.trans List.perm_append_comm
          have h2 : (S1 ++ S0).Perm ((s0 ++ sEx0) ++ (s1 ++ sEx1)) := hps0.append hps1
          have h3 : ((s0 ++ sEx0) ++ (s1 ++ sEx1)).Perm ((s0 ++ s1) ++ (sEx0 ++ sEx1)) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left _ ((List.perm_append_comm_assoc _ _ _).trans (List.Perm.refl _))
          exact h1.trans (h2.trans h3)
        have hl0_sum : d0.length + s0.length + dEx0.length + sEx0.length = 2 * m - 1 := by
          have h1 := hpd0.length_eq; have h2 := hps0.length_eq; rw [List.length_append] at h1 h2; omega
        have hl1_sum : d1.length + s1.length + dEx1.length + sEx1.length = 2 * m - 1 := by
          have h1 := hpd1.length_eq; have h2 := hps1.length_eq; rw [List.length_append] at h1 h2; omega
        have hTlen : d0.length + d1.length + (dEx0.length + dEx1.length) = 2 * m - 1 := by
          have := hpermT.length_eq; simp only [T, List.length_append, List.length_map, hb_len] at this; omega
        have hSlen : s0.length + s1.length + (sEx0.length + sEx1.length) = 2 * m - 1 := by
          have := hpermS.length_eq; simp only [S, List.length_append, List.length_map, hb_len] at this; omega
        let sdBase := sumInt d0 + sumInt d1
        let ssBase := sumInt s0 + sumInt s1
        let sqBase := (sumSqN d0 + sumSqN s0) + (sumSqN d1 + sumSqN s1)
        have hsmD : sdBase + sumInt (dEx0 ++ dEx1) = -(bd - b0) := by
          have h := sumInt_perm hpermT; rw [hT_sum, sumInt_append, sumInt_append] at h; dsimp only [sdBase]; omega
        have hsmS : ssBase + sumInt (sEx0 ++ sEx1) = bd - b0 := by
          have h := sumInt_perm hpermS; rw [hS_sum, sumInt_append, sumInt_append] at h; dsimp only [ssBase]; omega
        have hsqAll : sqBase + sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) + 2 * (b0.natAbs * b0.natAbs) =
            symSumSqN (ext : Int) + 2 * (bd.natAbs * bd.natAbs) := by
          have h1 := sumSqN_perm hpermT; have h2 := sumSqN_perm hpermS
          rw [sumSqN_append, sumSqN_append] at h1 h2; dsimp only [sqBase]; omega
        have hd0p : ∀ x ∈ dEx0, x.natAbs ≤ ext ∧ x.natAbs % 2 = 0 := fun x hx => by
          have hm' := hpd0.symm.subset (List.mem_append_right _ hx)
          simp only [T0, List.mem_filter, beq_iff_eq] at hm'; exact ⟨hT_bnd x hm'.1, hm'.2⟩
        have hd1p : ∀ x ∈ dEx1, x.natAbs ≤ ext ∧ x.natAbs % 2 = 1 := fun x hx => by
          have hm' := hpd1.symm.subset (List.mem_append_right _ hx)
          simp only [T1, List.mem_filter, beq_iff_eq] at hm'; exact ⟨hT_bnd x hm'.1, hm'.2⟩
        have hs0p : ∀ y ∈ sEx0, y.natAbs ≤ ext ∧ y.natAbs % 2 = 1 := fun y hy => by
          have hm' := hps0.symm.subset (List.mem_append_right _ hy)
          simp only [S1, List.mem_filter, beq_iff_eq] at hm'; exact ⟨hS_bnd y hm'.1, hm'.2⟩
        have hs1p : ∀ y ∈ sEx1, y.natAbs ≤ ext ∧ y.natAbs % 2 = 0 := fun y hy => by
          have hm' := hps1.symm.subset (List.mem_append_right _ hy)
          simp only [S0, List.mem_filter, beq_iff_eq] at hm'; exact ⟨hS_bnd y hm'.1, hm'.2⟩
        have hgo_true : oo1GoD m ext (symSumSqN (ext : Int)) (sEx0 ++ sEx1).length
            (List.replicate sEx0.length 1 ++ List.replicate sEx1.length 0) ssBase
            (dEx0 ++ dEx1).length (List.replicate dEx0.length 0 ++ List.replicate dEx1.length 1)
            sdBase sqBase = true := by
          apply oo1GoD_sound m ext (symSumSqN (ext : Int)) (sEx0 ++ sEx1)
            (List.replicate sEx0.length 1 ++ List.replicate sEx1.length 0) ssBase
            (by simp)
            (fun y hy => by rw [List.mem_append] at hy; cases hy with | inl h => exact (hs0p y h).1 | inr h => exact (hs1p y h).1)
            (by rw [List.map_append, map_mod2_const sEx0 1 (fun y hy => (hs0p y hy).2),
                    map_mod2_const sEx1 0 (fun y hy => (hs1p y hy).2)])
            (dEx0 ++ dEx1) (List.replicate dEx0.length 0 ++ List.replicate dEx1.length 1) sdBase sqBase
            (by simp)
            (fun x hx => by rw [List.mem_append] at hx; cases hx with | inl h => exact (hd0p x h).1 | inr h => exact (hd1p x h).1)
            (by rw [List.map_append, map_mod2_const dEx0 0 (fun x hx => (hd0p x hx).2),
                    map_mod2_const dEx1 1 (fun x hx => (hd1p x hx).2)])
            (oo1TargetOk_sound (by omega) hb0_le hbd_le hsmD hsmS hsqAll)
        unfold oo1Excluded at hexcl
        have hi_ok := (List.all_eq_true.mp hexcl) (x0 / 2) (List.mem_range.mpr (by omega))
        have hx0_eq : 2 * (x0 / 2) = x0 := by omega
        dsimp only at hi_ok; rw [hx0_eq] at hi_ok
        have hl0_ok := (List.all_eq_true.mp hi_ok) _ hl0_mem
        have hl1_ok := (List.all_eq_true.mp hl0_ok) _ hl1_mem
        have hc1 : (d0.length + d1.length > 2 * m - 1 || s0.length + s1.length > 2 * m - 1) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        change (if (d0.length + d1.length > 2 * m - 1 || s0.length + s1.length > 2 * m - 1) = true
          then true else _) = true at hl1_ok
        rw [hc1] at hl1_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hl1_ok
        have hremD : 2 * m - 1 - d0.length - d1.length = (dEx0 ++ dEx1).length := by rw [List.length_append]; omega
        have hremS : 2 * m - 1 - s0.length - s1.length = (sEx0 ++ sEx1).length := by rw [List.length_append]; omega
        have hd0_mem : dEx0.length ∈ List.range (min (2 * m - 1 - d0.length - s0.length)
            (2 * m - 1 - d0.length - d1.length) + 1) := by
          rw [List.mem_range]; rw [List.length_append] at hremD; omega
        have hsp := (List.all_eq_true.mp hl1_ok) dEx0.length hd0_mem
        have hsub1 : 2 * m - 1 - d0.length - s0.length - dEx0.length = sEx0.length := by omega
        have hsub2 : 2 * m - 1 - d0.length - d1.length - dEx0.length = dEx1.length := by omega
        have hsub3 : 2 * m - 1 - s0.length - s1.length -
            (2 * m - 1 - d0.length - s0.length - dEx0.length) = sEx1.length := by omega
        have hc5 : (2 * m - 1 - d0.length - d1.length - dEx0.length +
            (2 * m - 1 - s0.length - s1.length - (2 * m - 1 - d0.length - s0.length - dEx0.length)) !=
            2 * m - 1 - d1.length - s1.length ||
            2 * m - 1 - d0.length - s0.length - dEx0.length > 2 * m - 1 - s0.length - s1.length) = false := by
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; omega
        change (if (2 * m - 1 - d0.length - d1.length - dEx0.length +
            (2 * m - 1 - s0.length - s1.length - (2 * m - 1 - d0.length - s0.length - dEx0.length)) !=
            2 * m - 1 - d1.length - s1.length ||
            2 * m - 1 - d0.length - s0.length - dEx0.length > 2 * m - 1 - s0.length - s1.length) = true
          then true else _) = true at hsp
        rw [hc5] at hsp; simp only [Bool.false_eq_true, ↓reduceIte] at hsp
        rw [hsub3, hsub1, hsub2, hremD, hremS] at hsp
        change !oo1GoD m ext (symSumSqN (ext : Int)) (sEx0 ++ sEx1).length
            (List.replicate sEx0.length 1 ++ List.replicate sEx1.length 0) ssBase
            (dEx0 ++ dEx1).length (List.replicate dEx0.length 0 ++ List.replicate dEx1.length 1)
            sdBase sqBase = true at hsp
        rw [hgo_true] at hsp; cases hsp

/-! ### Profile 6: `OO_2` O(1) closed-form checker & soundness -/

def oo2SideLeaves (ext body u : Nat) (x0 y0 : Nat) (d0 s0 : Int) (p : Nat) : List Leaf :=
  let uI : Int := u
  let extI : Int := ext
  let sPar := 1 - p
  let d1s : List (Int × Bool) :=
    if p == 0 then
      (if d0 == 0 then [] else [(0, false)]) ++
      ((List.range (ext / 2)).flatMap (fun i =>
        let a : Int := ((2 * i + 2 : Nat) : Int)
        (if a == d0 then [] else [(a, false)]) ++
        (if -a == d0 then [] else [(-a, true)])))
    else
      (List.range ((ext + 1) / 2)).flatMap (fun i =>
        let a : Int := ((2 * i + 1 : Nat) : Int)
        (if a == d0 then [] else [(a, false)]) ++
        (if -a == d0 then [] else [(-a, true)]))
  let aMax := maxWithPar extI p
  let (allCnt, allSm, allSq) := subElemN (symCountN aMax) 0 (symSumSqN aMax) (inSym aMax p d0) d0
  let allLeaf : List Leaf :=
    if allCnt ≤ body then [(allCnt, 0, body - allCnt, allSm, 0, allSq)] else []
  let d1Leaves := d1s.flatMap fun (d1, isNeg) =>
    if p == 0 && d0 != 0 && d1 == 0 then []
    else
      let rN : Nat := d1.natAbs
      let r : Int := rN
      let prevMax := maxWithPar (r - 1) p
      let (c0, sm0, sq0) := (symCountN prevMax, (0 : Int), symSumSqN prevMax)
      let (c1, sm1, sq1) := addElemN c0 sm0 sq0 (isNeg && (r != d0)) r
      let d0InBase := inSym prevMax p d0
      let (cd, smd, sqd) := subElemN c1 sm1 sq1 d0InBase d0
      let limS := maxWithPar (min (uI - r) extI) sPar
      let h1 : Int := (x0 : Int) - uI - d1
      let h2 : Int := (y0 : Int) - uI + d1
      let inS (x : Int) := inSym limS sPar x
      let s0In := inS s0
      let h1In := inS h1 && (h1 != s0)
      let h2In := inS h2 && (h2 != s0) && (h2 != h1)
      let (cs0, sms0, sqs0) := subElemN (symCountN limS) 0 (symSumSqN limS) s0In s0
      let (cs1, sms1, sqs1) := subElemN cs0 sms0 sqs0 h1In h1
      let (cs, sms, sqs) := subElemN cs1 sms1 sqs1 h2In h2
      if cd + cs > body then []
      else
        let addHitD (cd' : Nat) (smd' : Int) (sqd' : Nat) (h : Int) : Nat × Int × Nat :=
          let limD := maxWithPar (min (uI - (h.natAbs : Int)) extI) p
          if limD < r then (cd', smd', sqd')
          else
            let b1 : Int := (x0 : Int) - uI - h
            let b2 : Int := h + uI - (y0 : Int)
            let inBand (x : Int) : Bool :=
              inSym limD p x && !(inSym prevMax p x) && !(isNeg && x == r)
            let cB := symCountN limD - symCountN prevMax - (if isNeg then 1 else 0)
            let smB : Int := if isNeg then -r else 0
            let sqB : Nat := symSumSqN limD - symSumSqN prevMax - (if isNeg then rN * rN else 0)
            let ex1 := inBand d1
            let ex2 := inBand d0 && d0 != d1
            let ex3 := inBand b1 && b1 != d1 && b1 != d0
            let ex4 := inBand b2 && b2 != d1 && b2 != d0 && b2 != b1
            let (c2, sm2, sq2) := subElemN (cd' + cB) (smd' + smB) (sqd' + sqB) ex1 d1
            let (c3, sm3, sq3) := subElemN c2 sm2 sq2 ex2 d0
            let (c4, sm4, sq4) := subElemN c3 sm3 sq3 ex3 b1
            subElemN c4 sm4 sq4 ex4 b2
        let emit (cd' cs' : Nat) (smd' sms' : Int) (sqd' sqs' : Nat) : List Leaf :=
          if cd' + cs' ≤ body then [(cd', cs', body - cd' - cs', smd', sms', sqd' + sqs')] else []
        match h1In, h2In with
        | false, false => emit cd cs smd sms sqd sqs
        | true, false =>
          let l1 := emit cd (cs + 1) smd (sms + h1) sqd (sqs + h1.natAbs * h1.natAbs)
          let (cd2, smd2, sqd2) := addHitD cd smd sqd h1
          l1 ++ emit cd2 cs smd2 sms sqd2 sqs
        | false, true =>
          let l1 := emit cd (cs + 1) smd (sms + h2) sqd (sqs + h2.natAbs * h2.natAbs)
          let (cd2, smd2, sqd2) := addHitD cd smd sqd h2
          l1 ++ emit cd2 cs smd2 sms sqd2 sqs
        | true, true =>
          let l11 := emit cd (cs + 2) smd (sms + h1 + h2) sqd (sqs + h1.natAbs * h1.natAbs + h2.natAbs * h2.natAbs)
          let (cd_h2, smd_h2, sqd_h2) := addHitD cd smd sqd h2
          let l10 := emit cd_h2 (cs + 1) smd_h2 (sms + h1) sqd_h2 (sqs + h1.natAbs * h1.natAbs)
          let (cd_h1, smd_h1, sqd_h1) := addHitD cd smd sqd h1
          let l01 := emit cd_h1 (cs + 1) smd_h1 (sms + h2) sqd_h1 (sqs + h2.natAbs * h2.natAbs)
          let l00 :=
            if h1.natAbs ≤ h2.natAbs then
              emit cd_h1 cs smd_h1 sms sqd_h1 sqs
            else
              emit cd_h2 cs smd_h2 sms sqd_h2 sqs
          l11 ++ l10 ++ l01 ++ l00
  allLeaf ++ d1Leaves

def oo2PairExcluded (m targetSq x0 y0 : Nat) : Bool :=
  let u := 2 * m - 1
  let body := 2 * m - 1
  let ext := 2 * m - 2
  let d0 : Int := ((x0 : Int) - (y0 : Int)) / 2
  let s0 : Int := ((x0 : Int) + (y0 : Int) - 2 * (u : Int)) / 2
  let l0 := oo2SideLeaves ext body u x0 y0 d0 s0 0
  let l1 := oo2SideLeaves ext body u x0 y0 d0 s0 1
  l0.all fun (nd0, ns0, sl0, sd0, ss0, sq0) =>
    l1.all fun (nd1, ns1, sl1, sd1, ss1, sq1) =>
      if nd0 + nd1 > body || ns0 + ns1 > body then true
      else
        let sqSum := sq0 + sq1
        if sqSum > targetSq then true
        else
          let remD := body - nd0 - nd1
          let remS := body - ns0 - ns1
          let need2 := targetSq - sqSum
          if need2 > (remD + remS) * (ext * ext) then true
          else
            let sd := -(sd0 + sd1)
            let ss := -(ss0 + ss1)
            let sda := sd.natAbs
            let ssa := ss.natAbs
            if sda > remD * ext || ssa > remS * ext then true
            else
              let minD := if remD == 0 then 0 else (sda * sda + remD - 1) / remD
              let minS := if remS == 0 then 0 else (ssa * ssa + remS - 1) / remS
              if minD + minS > need2 then true
              else
                (List.range (min sl0 remD + 1)).all fun rD0 =>
                  let rS0 := sl0 - rD0
                  let rD1 := remD - rD0
                  let rS1 := remS - rS0
                  if rD1 + rS1 != sl1 || rS0 > remS then true
                  else if sda % 2 != rD1 % 2 || ssa % 2 != rS0 % 2 then true
                  else
                    let pD := List.replicate rD0 0 ++ List.replicate rD1 1
                    let pS := List.replicate rS0 1 ++ List.replicate rS1 0
                    !existsPairVecN ext remD sd need2 remS ss pD pS

def oo2RowExcluded (m i : Nat) : Bool :=
  let targetSq := symSumSqN ((2 * m - 2 : Nat) : Int)
  (List.range (m - i)).all fun j =>
    oo2PairExcluded m targetSq (2 * i) (2 * (i + j))

private theorem oo2_empty_sq_arith {m x0 y0 p : Nat} {d0 s0 d s : Int} (hm : 2 ≤ m)
    (_hp : p = 0 ∨ p = 1) (hdp : d.natAbs % 2 = p) (hsp : s.natAbs % 2 = 1 - p)
    (hsle : (s.natAbs : Int) ≤ ((2 * m - 1 : Nat) : Int) - (d.natAbs : Int))
    (hne1 : s ≠ (x0 : Int) - ((2 * m - 1 : Nat) : Int) - d)
    (hne2 : s ≠ (y0 : Int) - ((2 * m - 1 : Nat) : Int) + d)
    (hne_d : d ≠ d0) (hne_s : s ≠ s0) :
    let u : Int := ((2 * m - 1 : Nat) : Int)
    let x : Nat := (u + s + d).toNat
    let y : Nat := (u + s - d).toNat
    x < 4 * m - 1 ∧ x % 2 = 0 ∧ x ≠ x0 ∧ y < 4 * m - 1 ∧ y % 2 = 0 ∧ y ≠ y0 ∧
    (x : Int) - (y : Int) = 2 * d ∧ (x : Int) + (y : Int) - 2 * u = 2 * s := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem maxWithPar_idem (lim : Int) (p : Nat) (hp : p = 0 ∨ p = 1) :
    maxWithPar (maxWithPar lim p) p = maxWithPar lim p := by
  unfold maxWithPar
  by_cases hneg : lim < 0
  · simp [hneg]
  · by_cases hpar : lim.toNat % 2 = p
    · simp [hneg, hpar]
    · simp only [hneg, show (lim.toNat % 2 == p) = false from beq_false_of_ne hpar,
        Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : lim = 0
      · subst h0; simp
      · have hpos : ¬(lim - 1 < 0) := by omega
        have hpar' : (lim.toNat - 1) % 2 = p := by omega
        simp [hpos, hpar']

/-- Exact soundness of `oo2SideLeaves`: for any `Tp, Sp` covering the `(x0, y0, d0, s0)`-punctured
    empty grid of parity `p` with `|Tp| + |Sp| = body`, there exist `Nodup` subsets `reqD ⊆ Tp`,
    `reqS ⊆ Sp` whose exact `(nd, ns, sl, sd, ss, sq)` tuple appears in `oo2SideLeaves`! -/
theorem oo2SideLeaves_sound {m x0 y0 p : Nat} (hm : 2 ≤ m) (hp : p = 0 ∨ p = 1)
    {d0 s0 : Int} {Tp Sp : List Int}
    (hlen : Tp.length + Sp.length = 2 * m - 1)
    (h0_in : p = 0 → d0 ≠ 0 → (0 : Int) ∈ Tp)
    (hcov_S : ∀ d, d.natAbs ≤ 2 * m - 2 → d.natAbs % 2 = p → d ≠ d0 → d ∉ Tp →
      ∀ s, s.natAbs ≤ 2 * m - 2 → s.natAbs % 2 = 1 - p →
        (s.natAbs : Int) ≤ ((2 * m - 1 : Nat) : Int) - (d.natAbs : Int) →
        s ≠ (x0 : Int) - ((2 * m - 1 : Nat) : Int) - d →
        s ≠ (y0 : Int) - ((2 * m - 1 : Nat) : Int) + d → s ≠ s0 → s ∈ Sp)
    (hcov_D : ∀ h, h.natAbs ≤ 2 * m - 2 → h.natAbs % 2 = 1 - p → h ≠ s0 → h ∉ Sp →
      ∀ d, d.natAbs ≤ 2 * m - 2 → d.natAbs % 2 = p → d ≠ d0 →
        (d.natAbs : Int) ≤ ((2 * m - 1 : Nat) : Int) - (h.natAbs : Int) →
        d ≠ (x0 : Int) - ((2 * m - 1 : Nat) : Int) - h →
        d ≠ h + ((2 * m - 1 : Nat) : Int) - (y0 : Int) → d ∈ Tp) :
    ∃ (reqD reqS : List Int),
      reqD.Nodup ∧ reqS.Nodup ∧
      (∀ d ∈ reqD, d ∈ Tp) ∧ (∀ s ∈ reqS, s ∈ Sp) ∧
      (reqD.length, reqS.length, (2 * m - 1) - reqD.length - reqS.length,
        sumInt reqD, sumInt reqS, sumSqN reqD + sumSqN reqS) ∈
        oo2SideLeaves (2 * m - 2) (2 * m - 1) (2 * m - 1) x0 y0 d0 s0 p := by
  let ext := 2 * m - 2
  let body := 2 * m - 1
  let u := 2 * m - 1
  let uI : Int := u
  let extI : Int := ext
  let sPar := 1 - p
  have hsPar_01 : sPar = 0 ∨ sPar = 1 := by dsimp only [sPar]; omega
  let d1s : List (Int × Bool) :=
    if p == 0 then
      (if d0 == 0 then [] else [(0, false)]) ++
      ((List.range (ext / 2)).flatMap (fun i =>
        let a : Int := ((2 * i + 2 : Nat) : Int)
        (if a == d0 then [] else [(a, false)]) ++
        (if -a == d0 then [] else [(-a, true)])))
    else
      (List.range ((ext + 1) / 2)).flatMap (fun i =>
        let a : Int := ((2 * i + 1 : Nat) : Int)
        (if a == d0 then [] else [(a, false)]) ++
        (if -a == d0 then [] else [(-a, true)]))
  -- Map `d1s.map Prod.fst` equals `(ooOrder ext p).filter (· != d0)`!
  have hd1s_fst : d1s.map Prod.fst = (ooOrder ext p).filter (fun d => d != d0) := by
    unfold d1s ooOrder
    cases hp with
    | inl hp0 =>
      subst hp0; simp only [beq_self_eq_true, ↓reduceIte, List.map_append, List.filter_cons]
      have htail :
          (List.map Prod.fst ((List.range (ext / 2)).flatMap (fun i =>
            (if ((2 * i + 2 : Nat) : Int) == d0 then [] else [(((2 * i + 2 : Nat) : Int), false)]) ++
            (if -((2 * i + 2 : Nat) : Int) == d0 then [] else [(-((2 * i + 2 : Nat) : Int), true)])))) =
          List.filter (fun d => d != d0)
            ((List.range (ext / 2)).flatMap (fun i => [((2 * i + 2 : Nat) : Int), -((2 * i + 2 : Nat) : Int)])) := by
        rw [List.map_flatMap, List.filter_flatMap]
        apply congrArg List.flatten; apply List.map_congr_left
        intro i _
        by_cases h1 : (2 * (i : Int) + 2) = d0
        · have h2 : -d0 ≠ d0 := by omega
          simp [h1, h2]
        · by_cases h2 : -(2 * (i : Int) + 2) = d0 <;> simp [h1, h2]
      by_cases hd : d0 = 0
      · simp only [hd, beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          List.map_nil, List.nil_append]; exact hd ▸ htail
      · have hne : (0 : Int) ≠ d0 := Ne.symm hd
        simp only [beq_false_of_ne hd, bne_iff_ne, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        have hif : (if (0 : Int) ≠ d0 then (0 : Int) ::
            List.filter (fun d => d != d0) (List.flatMap (fun i => [((2 * i + 2 : Nat) : Int), -((2 * i + 2 : Nat) : Int)]) (List.range (ext / 2)))
            else List.filter (fun d => d != d0) (List.flatMap (fun i => [((2 * i + 2 : Nat) : Int), -((2 * i + 2 : Nat) : Int)]) (List.range (ext / 2)))) =
            (0 : Int) :: List.filter (fun d => d != d0) (List.flatMap (fun i => [((2 * i + 2 : Nat) : Int), -((2 * i + 2 : Nat) : Int)]) (List.range (ext / 2))) := by
          simp [hne]
        rw [hif]; exact congrArg (0 :: ·) htail
    | inr hp1 =>
      subst hp1; simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [List.map_flatMap, List.filter_flatMap]
      apply congrArg List.flatten; apply List.map_congr_left
      intro i _
      by_cases h1 : (2 * (i : Int) + 1) = d0
      · have h2 : -d0 ≠ d0 := by omega
        simp [h1, h2]
      · by_cases h2 : -(2 * (i : Int) + 1) = d0 <;> simp [h1, h2]
  -- Properties of every `(d1, isNeg) ∈ d1s`:
  have hd1s_prop : ∀ pair ∈ d1s,
      pair.1.natAbs ≤ ext ∧ pair.1.natAbs % 2 = p ∧ pair.1 ≠ d0 ∧
      (pair.2 = false → 0 ≤ pair.1) ∧ (pair.2 = true → pair.1 < 0) := by
    intro ⟨d1, isNeg⟩ hmem
    unfold d1s at hmem
    cases hp with
    | inl hp0 =>
      subst hp0; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_flatMap,
        List.mem_range] at hmem
      cases hmem with
      | inl h0 =>
        by_cases hd : d0 = 0
        · simp [hd] at h0
        · simp [hd] at h0; cases h0.1; cases h0.2; exact ⟨by omega, by omega, by omega, fun _ => by omega, fun h => by cases h⟩
      | inr h1 =>
        match h1 with
        | ⟨i, hi, h2⟩ =>
          cases h2 with
          | inl ha =>
            simp at ha; have ⟨hne, h1', h2'⟩ := ha; subst h1'; subst h2'
            exact ⟨by omega, by omega, hne, fun _ => by omega, fun h => by cases h⟩
          | inr hb =>
            simp at hb; have ⟨hne, h1', h2'⟩ := hb; subst h1'; subst h2'
            exact ⟨by omega, by omega, hne, (fun h => by cases h), fun _ => by omega⟩
    | inr hp1 =>
      subst hp1; simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        List.mem_flatMap, List.mem_range] at hmem
      match hmem with
      | ⟨i, hi, h2⟩ =>
        rw [List.mem_append] at h2
        cases h2 with
        | inl ha =>
          simp at ha; have ⟨hne, h1', h2'⟩ := ha; subst h1'; subst h2'
          exact ⟨by omega, by omega, hne, fun _ => by omega, fun h => by cases h⟩
        | inr hb =>
          simp at hb; have ⟨hne, h1', h2'⟩ := hb; subst h1'; subst h2'
          exact ⟨by omega, by omega, hne, (fun h => by cases h), fun _ => by omega⟩
  -- Find first missing index in `ordF = d1s.map Prod.fst`!
  let ordF := d1s.map Prod.fst
  match exists_first_missing_idx ordF Tp with
  | ⟨l, hl_le, htake, hmiss⟩ =>
    by_cases hl_eq : l = ordF.length
    · -- All `d ∈ symList (maxWithPar extI p) \ {d0}` lie in `Tp`!
      let aMax := maxWithPar extI p
      let fullD := symList aMax
      let reqD := if inSym aMax p d0 then fullD.erase d0 else fullD
      have hreqD_nd : reqD.Nodup := by dsimp only [reqD]; split; exact (nodup_symList aMax).erase d0; exact nodup_symList aMax
      have hreqD_sub : ∀ d ∈ reqD, d ∈ Tp := by
        intro d hd
        have hmem_full : d ∈ fullD ∧ d ≠ d0 := by
          dsimp only [reqD] at hd; split at hd
          · exact ⟨List.mem_of_mem_erase hd, fun heq => (nodup_symList aMax).not_mem_erase (heq ▸ hd)⟩
          · rename_i hno
            exact ⟨hd, fun heq => hno (heq ▸ (mem_symList_iff_inSym extI p hp d).mp hd)⟩
        have hdp := ((maxWithPar_props extI p hp).2.1 d).mp hmem_full.1
        have hd_ordF : d ∈ ordF := by
          rw [show ordF = (ooOrder ext p).filter (fun x => x != d0) from hd1s_fst, List.mem_filter]
          exact ⟨(mem_ooOrder_iff ext p hp d).mpr ⟨by dsimp only [extI] at hdp; omega, hdp.2.2⟩,
                 bne_iff_ne.mpr hmem_full.2⟩
        rw [← List.take_length (l := ordF), ← hl_eq] at hd_ordF
        exact htake d hd_ordF
      have hst := subElemN_erase_eq (L := fullD) (inSym aMax p d0) d0
        ((mem_symList_iff_inSym extI p hp d0).symm)
      rw [length_symList, sumInt_symList, sumSqN_symList] at hst
      have hlen_le : reqD.length ≤ body := by
        have := nodup_length_le_of_subset hreqD_nd hreqD_sub; omega
      refine ⟨reqD, [], hreqD_nd, List.nodup_nil, hreqD_sub, (fun _ h => by cases h), ?_⟩
      unfold oo2SideLeaves; rw [List.mem_append]; left
      dsimp only [reqD, fullD, aMax, body] at hst hlen_le ⊢
      rw [← hst]; simp only [hlen_le, ↓reduceIte, List.length_nil, Nat.sub_zero, sumInt, sumSqN,
        List.map_nil, sumNat, Nat.add_zero, List.mem_singleton]
    · -- First missing element `(d1, isNeg) = d1s[l]`!
      have hl_lt : l < d1s.length := by rw [← List.length_map (f := Prod.fst)]; exact Nat.lt_of_le_of_ne hl_le hl_eq
      let pair := d1s[l]'hl_lt
      let d1 := pair.1
      let isNeg := pair.2
      have hpair_mem : (d1, isNeg) ∈ d1s := List.getElem_mem hl_lt
      have hpair_p := hd1s_prop (d1, isNeg) hpair_mem
      have hd1_miss : d1 ∉ Tp := by
        apply hmiss d1
        have hlt' : l < ordF.length := by simp [ordF, hl_lt]
        rw [List.getElem?_eq_getElem hlt']; simp [ordF, d1, pair]
      have hnot_zero : ¬(p = 0 ∧ d0 ≠ 0 ∧ d1 = 0) := by
        intro ⟨hp0, hne, hz⟩; exact hd1_miss (hz ▸ h0_in hp0 hne)
      -- Characterize EVERY element of `baseD = symList prevMax` (+ `r` if `isNeg ∧ r ≠ d0`) \ `{d0}`:
      -- All of them appear BEFORE `d1` in `ordF` (strictly smaller `natAbs`, or equal `natAbs` with `d = +r` and `d1 = -r`)!
      let rN : Nat := d1.natAbs
      let r : Int := rN
      let prevMax := maxWithPar (r - 1) p
      have hbefore_in_Tp : ∀ x : Int, x.natAbs ≤ ext → x.natAbs % 2 = p → x ≠ d0 →
          (x.natAbs < rN ∨ (isNeg = true ∧ x = r)) → x ∈ Tp := by
        intro x hx1 hx2 hxne hlt
        -- Show `x` appears in `ordF` at some index `< l`!
        have hx_ordF : x ∈ ordF := by
          rw [show ordF = (ooOrder ext p).filter (fun z => z != d0) from hd1s_fst, List.mem_filter]
          exact ⟨(mem_ooOrder_iff ext p hp x).mpr ⟨hx1, hx2⟩, bne_iff_ne.mpr hxne⟩
        -- Since `ordF = ordF.take l ++ d1 :: ordF.drop (l+1)`, if `x ∉ ordF.take l`, then `x` appears at `≥ l`,
        -- contradicting the monotonic ordering of `ooOrder`!
        have htake_mem : x ∈ ordF.take l := by
          -- Every element of `ordF.drop l` has `z.natAbs > rN ∨ (z.natAbs = rN ∧ (isNeg = true → z = -r))`!
          -- Wait: simply check `ooOrder`'s ordering directly on indices!
          have hord_mono : ∀ (i j : Nat) (hi : i < (ooOrder ext p).length) (hj : j < (ooOrder ext p).length),
              i < j →
              let a := (ooOrder ext p)[i]'hi
              let b := (ooOrder ext p)[j]'hj
              a.natAbs < b.natAbs ∨ (a.natAbs = b.natAbs ∧ 0 < a ∧ b < 0) := by
            -- Prove by direct index formula on `ooOrder ext p`!
            intro i j hi hj hij
            have hget_pair : ∀ (k idx : Nat) (f : Nat → Nat), idx < 2 * k →
                ((List.range k).flatMap (fun t => [((f t : Nat) : Int), -((f t : Nat) : Int)]))[idx]?.getD 0 =
                  if idx % 2 = 0 then ((f (idx / 2) : Nat) : Int) else -((f (idx / 2) : Nat) : Int) := by
              intro k; induction k with
              | zero => intro _ _ h; omega
              | succ k ih =>
                intro idx f hidx
                rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
                have hlen_l : ((List.range k).flatMap (fun t => [((f t : Nat) : Int), -((f t : Nat) : Int)])).length = 2 * k := by
                  clear ih hidx; induction k with
                  | zero => rfl
                  | succ k' ih' => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih']; rfl
                by_cases hlt' : idx < 2 * k
                · rw [List.getElem?_append_left (by omega)]; exact ih idx f hlt'
                · rw [List.getElem?_append_right (by omega), hlen_l]
                  have hsub : idx - 2 * k = 0 ∨ idx - 2 * k = 1 := by omega
                  cases hsub with
                  | inl h0 => have hm2 : idx % 2 = 0 := by omega
                              have hd2 : idx / 2 = k := by omega
                              rw [h0]; simp [hm2, hd2]
                  | inr h1 => have hm2 : idx % 2 = 1 := by omega
                              have hd2 : idx / 2 = k := by omega
                              rw [h1]; simp [hm2, hd2]
            have hget_eq : ∀ (L : List Int) (idx : Nat) (h : idx < L.length), L[idx]?.getD 0 = L[idx]'h := by
              intro L idx h; rw [List.getElem?_eq_getElem h]; rfl
            cases hp with
            | inl hp0 =>
              subst hp0
              have hlen_oo : (ooOrder ext 0).length = 1 + 2 * (ext / 2) := by
                unfold ooOrder; simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
                have : ∀ k, ((List.range k).flatMap (fun i => [((2 * i + 2 : Nat) : Int), -((2 * i + 2 : Nat) : Int)])).length = 2 * k := by
                  intro k; induction k with
                  | zero => rfl
                  | succ k' ih' => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih']; rfl
                rw [this]; omega
              cases i with
              | zero =>
                cases j with
                | zero => omega
                | succ j' =>
                  have ha : (ooOrder ext 0)[0]'hi = 0 := by simp [ooOrder]
                  have hb : (ooOrder ext 0)[j' + 1]'hj =
                      if j' % 2 = 0 then ((2 * (j' / 2) + 2 : Nat) : Int) else -((2 * (j' / 2) + 2 : Nat) : Int) := by
                    rw [← hget_eq (ooOrder ext 0) (j' + 1) hj]
                    simp only [ooOrder, beq_self_eq_true, ↓reduceIte, List.getElem?_cons_succ]
                    exact hget_pair (ext / 2) j' (fun t => 2 * t + 2) (by omega)
                  dsimp only; rw [ha, hb]; split <;> omega
              | succ i' =>
                cases j with
                | zero => omega
                | succ j' =>
                  have ha : (ooOrder ext 0)[i' + 1]'hi =
                      if i' % 2 = 0 then ((2 * (i' / 2) + 2 : Nat) : Int) else -((2 * (i' / 2) + 2 : Nat) : Int) := by
                    rw [← hget_eq (ooOrder ext 0) (i' + 1) hi]
                    simp only [ooOrder, beq_self_eq_true, ↓reduceIte, List.getElem?_cons_succ]
                    exact hget_pair (ext / 2) i' (fun t => 2 * t + 2) (by omega)
                  have hb : (ooOrder ext 0)[j' + 1]'hj =
                      if j' % 2 = 0 then ((2 * (j' / 2) + 2 : Nat) : Int) else -((2 * (j' / 2) + 2 : Nat) : Int) := by
                    rw [← hget_eq (ooOrder ext 0) (j' + 1) hj]
                    simp only [ooOrder, beq_self_eq_true, ↓reduceIte, List.getElem?_cons_succ]
                    exact hget_pair (ext / 2) j' (fun t => 2 * t + 2) (by omega)
                  dsimp only; rw [ha, hb]; split <;> split <;> omega
            | inr hp1 =>
              subst hp1
              have hlen_oo : (ooOrder ext 1).length = 2 * ((ext + 1) / 2) := by
                unfold ooOrder; simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                have : ∀ k, ((List.range k).flatMap (fun i => [((2 * i + 1 : Nat) : Int), -((2 * i + 1 : Nat) : Int)])).length = 2 * k := by
                  intro k; induction k with
                  | zero => rfl
                  | succ k' ih' => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih']; rfl
                exact this _
              have ha : (ooOrder ext 1)[i]'hi =
                  if i % 2 = 0 then ((2 * (i / 2) + 1 : Nat) : Int) else -((2 * (i / 2) + 1 : Nat) : Int) := by
                rw [← hget_eq (ooOrder ext 1) i hi]
                simp only [ooOrder, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                exact hget_pair ((ext + 1) / 2) i (fun t => 2 * t + 1) (by omega)
              have hb : (ooOrder ext 1)[j]'hj =
                  if j % 2 = 0 then ((2 * (j / 2) + 1 : Nat) : Int) else -((2 * (j / 2) + 1 : Nat) : Int) := by
                rw [← hget_eq (ooOrder ext 1) j hj]
                simp only [ooOrder, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                exact hget_pair ((ext + 1) / 2) j (fun t => 2 * t + 1) (by omega)
              dsimp only; rw [ha, hb]; split <;> split <;> omega
          -- Filtering preserves relative order (sublist)!
          have hordF_mono : ∀ (i j : Nat) (hi : i < ordF.length) (hj : j < ordF.length),
              i < j →
              let a := ordF[i]'hi
              let b := ordF[j]'hj
              a.natAbs < b.natAbs ∨ (a.natAbs = b.natAbs ∧ 0 < a ∧ b < 0) := by
            have hsub : ordF.Sublist (ooOrder ext p) := by
              rw [show ordF = (ooOrder ext p).filter (fun z => z != d0) from hd1s_fst]
              exact List.filter_sublist
            -- Prove a 6-line helper: `Sublist` preserves strict order of `Pairwise R`!
            have hpw_oo : (ooOrder ext p).Pairwise (fun a b => a.natAbs < b.natAbs ∨ (a.natAbs = b.natAbs ∧ 0 < a ∧ b < 0)) := by
              rw [List.pairwise_iff_getElem]
              exact hord_mono
            have hpw_F := hpw_oo.sublist hsub
            rw [List.pairwise_iff_getElem] at hpw_F
            exact hpw_F
          -- Find index `ix` of `x` in `ordF`, and compare `ix` with `l`:
          match List.getElem_of_mem hx_ordF with
          | ⟨ix, hix, hget_ix⟩ =>
            have hlt_l : ix < l := by
              apply Classical.byContradiction
              intro hge
              have hl_ordF : l < ordF.length := by simp [ordF, hl_lt]
              by_cases heq : ix = l
              · subst heq
                have hd1_eq : ordF[ix]'hix = d1 := by simp [ordF, d1, pair]
                rw [hd1_eq] at hget_ix
                cases hlt with
                | inl h => omega
                | inr h => have := hpair_p.2.2.2.2 h.1; omega
              · have hmono := hordF_mono l ix hl_ordF hix (by omega)
                have hd1_eq : ordF[l]'hl_ordF = d1 := by simp [ordF, d1, pair]
                rw [hd1_eq, hget_ix] at hmono
                cases hlt with
                | inl h => omega
                | inr h => have := hpair_p.2.2.2.2 h.1; omega
            have : x = (ordF.take l)[ix]'(by rw [List.length_take]; omega) := by
              rw [List.getElem_take]; exact hget_ix.symm
            rw [this]; exact List.getElem_mem _
        exact htake x htake_mem
      -- Now build concrete `Nodup` lists `baseD`, `baseS` matching the O(1) formulas!
      let baseD0 := symList prevMax
      let baseD1 := if isNeg && (r != d0) then r :: baseD0 else baseD0
      let baseD := if inSym prevMax p d0 then baseD1.erase d0 else baseD1
      have hr_not_prev : r ∉ baseD0 := by
        intro hr_in
        have := ((maxWithPar_props (r - 1) p hp).2.1 r).mp hr_in; omega
      have hbaseD1_nd : baseD1.Nodup := by
        dsimp only [baseD1]; split
        · exact List.nodup_cons.mpr ⟨hr_not_prev, nodup_symList prevMax⟩
        · exact nodup_symList prevMax
      have hbaseD_nd : baseD.Nodup := by
        dsimp only [baseD]; split; exact hbaseD1_nd.erase d0; exact hbaseD1_nd
      have hd0_in_baseD1 : inSym prevMax p d0 = true ↔ d0 ∈ baseD1 := by
        have h0 := (mem_symList_iff_inSym (r - 1) p hp d0).symm
        dsimp only [baseD1]; split <;> rename_i hc
        · simp only [Bool.and_eq_true, bne_iff_ne] at hc
          simp only [List.mem_cons]; exact ⟨fun h => Or.inr (h0.mp h), fun h => by
            cases h with | inl heq => exact absurd heq.symm hc.2 | inr hm' => exact h0.mpr hm'⟩
        · exact h0
      have hsub_tr : ∀ {a1 b1 c1 a2 b2 c2} (f : Nat → Int → Nat → Nat × Int × Nat),
          (a1, b1, c1) = (a2, b2, c2) → f a1 b1 c1 = f a2 b2 c2 := by
        intro _ _ _ _ _ _ f h; cases h; rfl
      have hbaseD_stats : (baseD.length, sumInt baseD, sumSqN baseD) =
          let (c0, sm0, sq0) := (symCountN prevMax, (0 : Int), symSumSqN prevMax)
          let (c1, sm1, sq1) := addElemN c0 sm0 sq0 (isNeg && (r != d0)) r
          subElemN c1 sm1 sq1 (inSym prevMax p d0) d0 := by
        have h1 := addElemN_cons_eq (L := baseD0) (isNeg && (r != d0)) r
        have h2 := subElemN_erase_eq (L := baseD1) (inSym prevMax p d0) d0 hd0_in_baseD1
        dsimp only [baseD, baseD1, baseD0] at h1 h2 ⊢
        rw [length_symList, sumInt_symList, sumSqN_symList] at h1
        rw [h2]
        exact hsub_tr (fun c sm sq => subElemN c sm sq (inSym prevMax p d0) d0) h1
      have hbaseD_sub : ∀ x ∈ baseD, x ∈ Tp := by
        intro x hx
        have hx1 : x ∈ baseD1 ∧ x ≠ d0 := by
          dsimp only [baseD] at hx; split at hx
          · exact ⟨List.mem_of_mem_erase hx, fun heq => hbaseD1_nd.not_mem_erase (heq ▸ hx)⟩
          · rename_i hno; exact ⟨hx, fun heq => hno (hd0_in_baseD1.mpr (heq ▸ hx))⟩
        dsimp only [baseD1] at hx1
        by_cases hneg : (isNeg && (r != d0)) = true
        · simp only [hneg, ↓reduceIte, List.mem_cons] at hx1
          cases hx1.1 with
          | inl hxr =>
            subst hxr; simp only [Bool.and_eq_true, bne_iff_ne] at hneg
            exact hbefore_in_Tp r (by omega) (by omega) hneg.2 (Or.inr ⟨hneg.1, rfl⟩)
          | inr hprev =>
            have hp' := ((maxWithPar_props (r - 1) p hp).2.1 x).mp hprev
            exact hbefore_in_Tp x (by omega) hp'.2.2 hx1.2 (Or.inl (by omega))
        · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at hx1
          have hp' := ((maxWithPar_props (r - 1) p hp).2.1 x).mp hx1.1
          exact hbefore_in_Tp x (by omega) hp'.2.2 hx1.2 (Or.inl (by omega))
      -- Build `baseS` from `symList limS` minus `{s0, h1, h2}`:
      let limS := maxWithPar (min (uI - r) extI) sPar
      let h1 : Int := (x0 : Int) - uI - d1
      let h2 : Int := (y0 : Int) - uI + d1
      let s0In := inSym limS sPar s0
      let h1In := inSym limS sPar h1 && (h1 != s0)
      let h2In := inSym limS sPar h2 && (h2 != s0) && (h2 != h1)
      let sL0 := symList limS
      let sL1 := if s0In then sL0.erase s0 else sL0
      let sL2 := if h1In then sL1.erase h1 else sL1
      let baseS := if h2In then sL2.erase h2 else sL2
      have hsL0_nd : sL0.Nodup := nodup_symList limS
      have hsL1_nd : sL1.Nodup := by dsimp only [sL1]; split; exact hsL0_nd.erase s0; exact hsL0_nd
      have hsL2_nd : sL2.Nodup := by dsimp only [sL2]; split; exact hsL1_nd.erase h1; exact hsL1_nd
      have hbaseS_nd : baseS.Nodup := by dsimp only [baseS]; split; exact hsL2_nd.erase h2; exact hsL2_nd
      have hs0_iff : s0In = true ↔ s0 ∈ sL0 := (mem_symList_iff_inSym _ sPar hsPar_01 s0).symm
      have hsL1_mem : ∀ x, x ∈ sL1 ↔ x ∈ sL0 ∧ x ≠ s0 := by
        intro x; dsimp only [sL1]; split <;> rename_i hc
        · exact ⟨fun hx => ⟨List.mem_of_mem_erase hx, fun heq => hsL0_nd.not_mem_erase (heq ▸ hx)⟩,
                 fun ⟨hx, hne⟩ => (List.mem_erase_of_ne hne).mpr hx⟩
        · exact ⟨fun hx => ⟨hx, fun heq => hc (hs0_iff.mpr (heq ▸ hx))⟩, fun h => h.1⟩
      have hh1_iff : h1In = true ↔ h1 ∈ sL1 := by
        rw [hsL1_mem]; dsimp only [sL0, limS]; rw [mem_symList_iff_inSym _ sPar hsPar_01]
        simp only [h1In, Bool.and_eq_true, bne_iff_ne]; exact Iff.rfl
      have hsL2_mem : ∀ x, x ∈ sL2 ↔ x ∈ sL0 ∧ x ≠ s0 ∧ x ≠ h1 := by
        intro x; dsimp only [sL2]; split <;> rename_i hc
        · constructor
          · intro hx
            have h1' := (hsL1_mem x).mp (List.mem_of_mem_erase hx)
            exact ⟨h1'.1, h1'.2, fun heq => hsL1_nd.not_mem_erase (heq ▸ hx)⟩
          · intro ⟨hx, hne1, hne2⟩
            exact (List.mem_erase_of_ne hne2).mpr ((hsL1_mem x).mpr ⟨hx, hne1⟩)
        · constructor
          · intro hx
            have h1' := (hsL1_mem x).mp hx
            exact ⟨h1'.1, h1'.2, fun heq => hc (hh1_iff.mpr (heq ▸ hx))⟩
          · intro ⟨hx, hne1, _⟩; exact (hsL1_mem x).mpr ⟨hx, hne1⟩
      have hh2_iff : h2In = true ↔ h2 ∈ sL2 := by
        rw [hsL2_mem]; dsimp only [sL0, limS]; rw [mem_symList_iff_inSym _ sPar hsPar_01]
        simp only [h2In, Bool.and_eq_true, bne_iff_ne, and_assoc]; exact Iff.rfl
      have hbaseS_mem : ∀ x, x ∈ baseS ↔ x ∈ sL0 ∧ x ≠ s0 ∧ x ≠ h1 ∧ x ≠ h2 := by
        intro x; dsimp only [baseS]; split <;> rename_i hc
        · constructor
          · intro hx
            have h2' := (hsL2_mem x).mp (List.mem_of_mem_erase hx)
            exact ⟨h2'.1, h2'.2.1, h2'.2.2, fun heq => hsL2_nd.not_mem_erase (heq ▸ hx)⟩
          · intro ⟨hx, hne1, hne2, hne3⟩
            exact (List.mem_erase_of_ne hne3).mpr ((hsL2_mem x).mpr ⟨hx, hne1, hne2⟩)
        · constructor
          · intro hx
            have h2' := (hsL2_mem x).mp hx
            exact ⟨h2'.1, h2'.2.1, h2'.2.2, fun heq => hc (hh2_iff.mpr (heq ▸ hx))⟩
          · intro ⟨hx, hne1, hne2, _⟩; exact (hsL2_mem x).mpr ⟨hx, hne1, hne2⟩
      have hbaseS_stats : (baseS.length, sumInt baseS, sumSqN baseS) =
          let (cs0, sms0, sqs0) := subElemN (symCountN limS) 0 (symSumSqN limS) s0In s0
          let (cs1, sms1, sqs1) := subElemN cs0 sms0 sqs0 h1In h1
          subElemN cs1 sms1 sqs1 h2In h2 := by
        have e1 := subElemN_erase_eq (L := sL0) s0In s0 hs0_iff
        have e2 := subElemN_erase_eq (L := sL1) h1In h1 hh1_iff
        have e3 := subElemN_erase_eq (L := sL2) h2In h2 hh2_iff
        dsimp only [baseS, sL2, sL1, sL0] at e1 e2 e3 ⊢
        rw [length_symList, sumInt_symList, sumSqN_symList] at e1
        rw [e3]
        refine (hsub_tr (fun c sm sq => subElemN c sm sq h2In h2) e2).trans ?_
        exact hsub_tr (fun c sm sq => subElemN c sm sq h2In h2)
          (hsub_tr (fun c sm sq => subElemN c sm sq h1In h1) e1)
      have hbaseS_sub : ∀ s ∈ baseS, s ∈ Sp := by
        intro s hs
        have ⟨hs0, hne0, hne1, hne2⟩ := (hbaseS_mem s).mp hs
        have hprop := ((maxWithPar_props (min (uI - r) extI) sPar hsPar_01).2.1 s).mp hs0
        exact hcov_S d1 hpair_p.1 hpair_p.2.1 hpair_p.2.2.1 hd1_miss
          s (by dsimp only [extI] at hprop; omega) hprop.2.2
          (by dsimp only [uI, extI, r, rN] at hprop; omega) hne1 hne2 hne0
      have hnd_ns_le : baseD.length + baseS.length ≤ body := by
        have h1' := nodup_length_le_of_subset hbaseD_nd hbaseD_sub
        have h2' := nodup_length_le_of_subset hbaseS_nd hbaseS_sub; omega
      -- Helper for `addHitD` on any missing active hole `h ∈ sL0 \ {s0}` with `h ∉ Sp`:
      have hhitD_spec : ∀ (h : Int), inSym limS sPar h = true → h ≠ s0 → h ∉ Sp →
          ∃ extD : List Int, extD.Nodup ∧ (∀ x ∈ extD, x ∈ Tp) ∧
            (extD.length, sumInt extD, sumSqN extD) =
              let limD := maxWithPar (min (uI - (h.natAbs : Int)) extI) p
              if limD < r then (baseD.length, sumInt baseD, sumSqN baseD)
              else
                let b1 : Int := (x0 : Int) - uI - h
                let b2 : Int := h + uI - (y0 : Int)
                let inBand (x : Int) : Bool :=
                  inSym limD p x && !(inSym prevMax p x) && !(isNeg && x == r)
                let cB := symCountN limD - symCountN prevMax - (if isNeg then 1 else 0)
                let smB : Int := if isNeg then -r else 0
                let sqB : Nat := symSumSqN limD - symSumSqN prevMax - (if isNeg then rN * rN else 0)
                let ex1 := inBand d1
                let ex2 := inBand d0 && d0 != d1
                let ex3 := inBand b1 && b1 != d1 && b1 != d0
                let ex4 := inBand b2 && b2 != d1 && b2 != d0 && b2 != b1
                let (c2, sm2, sq2) := subElemN (baseD.length + cB) (sumInt baseD + smB) (sumSqN baseD + sqB) ex1 d1
                let (c3, sm3, sq3) := subElemN c2 sm2 sq2 ex2 d0
                let (c4, sm4, sq4) := subElemN c3 sm3 sq3 ex3 b1
                subElemN c4 sm4 sq4 ex4 b2 := by
        intro h hh_in hh_nes0 hh_miss
        let limD := maxWithPar (min (uI - (h.natAbs : Int)) extI) p
        by_cases hlt_r : limD < r
        · refine ⟨baseD, hbaseD_nd, hbaseD_sub, ?_⟩; dsimp only [limD] at hlt_r; simp [hlt_r]
        · have hge_r : r ≤ limD := by omega
          have hlimD_nn : 0 ≤ limD := by omega
          have hprev_lt : prevMax < r := by
            dsimp only [prevMax, maxWithPar]; split
            · omega
            · split <;> omega
          have hband := sym_band_stats (limD := limD) (prevMax := prevMax) (r := r) (p := p) (isNeg := isNeg)
            hp (maxWithPar_idem _ p hp).symm (maxWithPar_idem _ p hp).symm
            hlimD_nn (by omega) (by dsimp only [r, rN]; omega) hprev_lt hge_r
          let band := (symList limD).filter (fun x => !(inSym prevMax p x) && !(isNeg && x == r))
          let b1 : Int := (x0 : Int) - uI - h
          let b2 : Int := h + uI - (y0 : Int)
          let inBand (x : Int) : Bool := inSym limD p x && !(inSym prevMax p x) && !(isNeg && x == r)
          have hinBand_iff : ∀ x, inBand x = true ↔ x ∈ band := by
            intro x; rw [hband.2.1]; simp only [inBand, Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, by simpa using h3⟩,
                   fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, by simpa using h3⟩⟩
          -- Remove `d1, d0, b1, b2` from `band`!
          let ex1 := inBand d1
          let ex2 := inBand d0 && d0 != d1
          let ex3 := inBand b1 && b1 != d1 && b1 != d0
          let ex4 := inBand b2 && b2 != d1 && b2 != d0 && b2 != b1
          let B1 := if ex1 then band.erase d1 else band
          let B2 := if ex2 then B1.erase d0 else B1
          let B3 := if ex3 then B2.erase b1 else B2
          let B4 := if ex4 then B3.erase b2 else B3
          have hB0_nd : band.Nodup := hband.1
          have hB1_nd : B1.Nodup := by dsimp only [B1]; split; exact hB0_nd.erase d1; exact hB0_nd
          have hB2_nd : B2.Nodup := by dsimp only [B2]; split; exact hB1_nd.erase d0; exact hB1_nd
          have hB3_nd : B3.Nodup := by dsimp only [B3]; split; exact hB2_nd.erase b1; exact hB2_nd
          have hB4_nd : B4.Nodup := by dsimp only [B4]; split; exact hB3_nd.erase b2; exact hB3_nd
          have hB1_mem : ∀ x, x ∈ B1 ↔ x ∈ band ∧ x ≠ d1 := by
            intro x; dsimp only [B1]; split <;> rename_i hc
            · exact ⟨fun hx => ⟨List.mem_of_mem_erase hx, fun heq => hB0_nd.not_mem_erase (heq ▸ hx)⟩,
                     fun ⟨hx, hne⟩ => (List.mem_erase_of_ne hne).mpr hx⟩
            · exact ⟨fun hx => ⟨hx, fun heq => hc ((hinBand_iff d1).mpr (heq ▸ hx))⟩, fun h => h.1⟩
          have hB2_mem : ∀ x, x ∈ B2 ↔ x ∈ band ∧ x ≠ d1 ∧ x ≠ d0 := by
            intro x; dsimp only [B2]; split <;> rename_i hc
            · exact ⟨fun hx => let h' := (hB1_mem x).mp (List.mem_of_mem_erase hx); ⟨h'.1, h'.2, fun heq => hB1_nd.not_mem_erase (heq ▸ hx)⟩,
                     fun ⟨hx, h1', h2'⟩ => (List.mem_erase_of_ne h2').mpr ((hB1_mem x).mpr ⟨hx, h1'⟩)⟩
            · exact ⟨fun hx => let h' := (hB1_mem x).mp hx; ⟨h'.1, h'.2, fun heq => hc (by
                simp only [ex2, Bool.and_eq_true, bne_iff_ne]; exact ⟨(hinBand_iff d0).mpr (heq ▸ h'.1), heq ▸ h'.2⟩)⟩,
                     fun ⟨hx, h1', _⟩ => (hB1_mem x).mpr ⟨hx, h1'⟩⟩
          have hB3_mem : ∀ x, x ∈ B3 ↔ x ∈ band ∧ x ≠ d1 ∧ x ≠ d0 ∧ x ≠ b1 := by
            intro x; dsimp only [B3]; split <;> rename_i hc
            · exact ⟨fun hx => let h' := (hB2_mem x).mp (List.mem_of_mem_erase hx); ⟨h'.1, h'.2.1, h'.2.2, fun heq => hB2_nd.not_mem_erase (heq ▸ hx)⟩,
                     fun ⟨hx, h1', h2', h3'⟩ => (List.mem_erase_of_ne h3').mpr ((hB2_mem x).mpr ⟨hx, h1', h2'⟩)⟩
            · exact ⟨fun hx => let h' := (hB2_mem x).mp hx; ⟨h'.1, h'.2.1, h'.2.2, fun heq => hc (by
                simp only [ex3, Bool.and_eq_true, bne_iff_ne]; exact ⟨⟨(hinBand_iff b1).mpr (heq ▸ h'.1), heq ▸ h'.2.1⟩, heq ▸ h'.2.2⟩)⟩,
                     fun ⟨hx, h1', h2', _⟩ => (hB2_mem x).mpr ⟨hx, h1', h2'⟩⟩
          have hB4_mem : ∀ x, x ∈ B4 ↔ x ∈ band ∧ x ≠ d1 ∧ x ≠ d0 ∧ x ≠ b1 ∧ x ≠ b2 := by
            intro x; dsimp only [B4]; split <;> rename_i hc
            · exact ⟨fun hx => let h' := (hB3_mem x).mp (List.mem_of_mem_erase hx); ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2, fun heq => hB3_nd.not_mem_erase (heq ▸ hx)⟩,
                     fun ⟨hx, h1', h2', h3', h4'⟩ => (List.mem_erase_of_ne h4').mpr ((hB3_mem x).mpr ⟨hx, h1', h2', h3'⟩)⟩
            · exact ⟨fun hx => let h' := (hB3_mem x).mp hx; ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2, fun heq => hc (by
                simp only [ex4, Bool.and_eq_true, bne_iff_ne]; exact ⟨⟨⟨(hinBand_iff b2).mpr (heq ▸ h'.1), heq ▸ h'.2.1⟩, heq ▸ h'.2.2.1⟩, heq ▸ h'.2.2.2⟩)⟩,
                     fun ⟨hx, h1', h2', h3', _⟩ => (hB3_mem x).mpr ⟨hx, h1', h2', h3'⟩⟩
          -- `baseD` and `B4` are disjoint!
          have hdisj : ∀ a ∈ baseD, ∀ b ∈ B4, a ≠ b := by
            intro a ha b hb heq; subst heq
            have hba := ((hB4_mem a).mp hb).1
            have hbp := (hband.2.1 a).mp hba
            have ha1 : a ∈ baseD1 := by dsimp only [baseD] at ha; split at ha; exact List.mem_of_mem_erase ha; exact ha
            dsimp only [baseD1] at ha1
            by_cases hneg : (isNeg && (r != d0)) = true
            · simp only [hneg, ↓reduceIte, List.mem_cons] at ha1
              cases ha1 with
              | inl har =>
                subst har; simp only [Bool.and_eq_true] at hneg
                simp [hneg.1] at hbp
              | inr hap =>
                have := (mem_symList_iff_inSym (r - 1) p hp a).mp hap
                rw [this] at hbp; cases hbp.2.1
            · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at ha1
              have := (mem_symList_iff_inSym (r - 1) p hp a).mp ha1
              rw [this] at hbp; cases hbp.2.1
          have hB4_sub : ∀ d ∈ B4, d ∈ Tp := by
            intro d hd
            have ⟨hdb, _, hne0, hneb1, hneb2⟩ := (hB4_mem d).mp hd
            have hdp_in := (hband.2.1 d).mp hdb
            have hd_lim := ((maxWithPar_props (min (uI - (h.natAbs : Int)) extI) p hp).2.1 d).mp
              ((mem_symList_iff_inSym _ p hp d).mpr hdp_in.1)
            have hh_prop := ((maxWithPar_props (min (uI - r) extI) sPar hsPar_01).2.1 h).mp
              ((mem_symList_iff_inSym _ sPar hsPar_01 h).mpr hh_in)
            exact hcov_D h (by dsimp only [extI] at hh_prop; omega) hh_prop.2.2 hh_nes0 hh_miss
              d (by dsimp only [extI] at hd_lim; omega) hd_lim.2.2 hne0
              (by dsimp only [uI, extI] at hd_lim; omega) hneb1 hneb2
          -- Compute exact `(length, sumInt, sumSqN)` of `baseD ++ B4` via 4 `subElemN_erase_eq` steps!
          have hst_disj : ∀ (L : List Int) (x : Int), x ∉ baseD →
              ((baseD ++ L).length, sumInt (baseD ++ L), sumSqN (baseD ++ L)) =
                (baseD.length + L.length, sumInt baseD + sumInt L, sumSqN baseD + sumSqN L) := by
            intro L _ _; simp [List.length_append, sumInt_append, sumSqN_append]
          -- Note: `subElemN (cd + c) (smd + s) (sqd + q) b x` shifts linearly in `(cd, smd, sqd)` when `b` implies `x ∈ L`!
          have hshift : ∀ (L : List Int) (b : Bool) (x : Int), (b = true → x ∈ L) →
              subElemN (baseD.length + L.length) (sumInt baseD + sumInt L) (sumSqN baseD + sumSqN L) b x =
                let (c, s, q) := subElemN L.length (sumInt L) (sumSqN L) b x
                (baseD.length + c, sumInt baseD + s, sumSqN baseD + q) := by
            intro L b x hbx; cases b
            · rfl
            · have hxm := hbx rfl
              have hp_er := List.perm_cons_erase hxm
              have hl_ge : 1 ≤ L.length := by have := hp_er.length_eq; simp at this; omega
              have hq_ge : x.natAbs * x.natAbs ≤ sumSqN L := by
                have := sumSqN_perm hp_er; simp only [sumSqN, List.map_cons, sumNat] at this; unfold sumSqN; omega
              simp only [subElemN, ↓reduceIte, Prod.mk.injEq]
              exact ⟨by omega, by omega, by omega⟩
          have e1 := subElemN_erase_eq (L := band) ex1 d1 (hinBand_iff d1)
          have e2 := subElemN_erase_eq (L := B1) ex2 d0 (by
            rw [hB1_mem]; simp only [ex2, Bool.and_eq_true, bne_iff_ne, hinBand_iff])
          have e3 := subElemN_erase_eq (L := B2) ex3 b1 (by
            rw [hB2_mem]; simp only [ex3, Bool.and_eq_true, bne_iff_ne, hinBand_iff, and_assoc])
          have e4 := subElemN_erase_eq (L := B3) ex4 b2 (by
            rw [hB3_mem]; simp only [ex4, Bool.and_eq_true, bne_iff_ne, hinBand_iff, and_assoc])
          refine ⟨baseD ++ B4, List.nodup_append.mpr ⟨hbaseD_nd, hB4_nd, hdisj⟩,
            fun x hx => by rw [List.mem_append] at hx; cases hx with | inl h' => exact hbaseD_sub x h' | inr h' => exact hB4_sub x h', ?_⟩
          change _ = (if limD < r then _ else _)
          simp only [hlt_r, ↓reduceIte]
          have hbl := hband.2.2.1; have hbs := hband.2.2.2.1; have hbq := hband.2.2.2.2
          have hrn_eq : r.natAbs * r.natAbs = rN * rN := rfl
          rw [hrn_eq] at hbq
          change ( (baseD ++ B4).length, sumInt (baseD ++ B4), sumSqN (baseD ++ B4) ) = _
          rw [List.length_append, sumInt_append, sumSqN_append]
          rw [← hbl, ← hbs, ← hbq]
          rw [hshift band ex1 d1 (fun h => (hinBand_iff d1).mp h), ← e1]
          rw [hshift B1 ex2 d0 (fun h => by rw [hB1_mem]; simp only [ex2, Bool.and_eq_true, bne_iff_ne, hinBand_iff] at h; exact h), ← e2]
          rw [hshift B2 ex3 b1 (fun h => by rw [hB2_mem]; simp only [ex3, Bool.and_eq_true, bne_iff_ne, hinBand_iff] at h; exact ⟨h.1.1, h.1.2, h.2⟩), ← e3]
          rw [hshift B3 ex4 b2 (fun h => by rw [hB3_mem]; simp only [ex4, Bool.and_eq_true, bne_iff_ne, hinBand_iff] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩), ← e4]
      -- Helper to lift a leaf from the `(d1, isNeg)` branch into `oo2SideLeaves`:
      have hmem_d1 : ∀ (leaf : Leaf),
          (let (cd, smd, sqd) := (baseD.length, sumInt baseD, sumSqN baseD)
           let (cs, sms, sqs) := (baseS.length, sumInt baseS, sumSqN baseS)
           let addHitD (cd' : Nat) (smd' : Int) (sqd' : Nat) (h : Int) : Nat × Int × Nat :=
             let limD := maxWithPar (min (uI - (h.natAbs : Int)) extI) p
             if limD < r then (cd', smd', sqd')
             else
               let b1 : Int := (x0 : Int) - uI - h
               let b2 : Int := h + uI - (y0 : Int)
               let inBand (x : Int) : Bool := inSym limD p x && !(inSym prevMax p x) && !(isNeg && x == r)
               let cB := symCountN limD - symCountN prevMax - (if isNeg then 1 else 0)
               let smB : Int := if isNeg then -r else 0
               let sqB : Nat := symSumSqN limD - symSumSqN prevMax - (if isNeg then rN * rN else 0)
               let ex1 := inBand d1
               let ex2 := inBand d0 && d0 != d1
               let ex3 := inBand b1 && b1 != d1 && b1 != d0
               let ex4 := inBand b2 && b2 != d1 && b2 != d0 && b2 != b1
               let (c2, sm2, sq2) := subElemN (cd' + cB) (smd' + smB) (sqd' + sqB) ex1 d1
               let (c3, sm3, sq3) := subElemN c2 sm2 sq2 ex2 d0
               let (c4, sm4, sq4) := subElemN c3 sm3 sq3 ex3 b1
               subElemN c4 sm4 sq4 ex4 b2
           let emit (cd' cs' : Nat) (smd' sms' : Int) (sqd' sqs' : Nat) : List Leaf :=
             if cd' + cs' ≤ body then [(cd', cs', body - cd' - cs', smd', sms', sqd' + sqs')] else []
           leaf ∈ match h1In, h2In with
             | false, false => emit cd cs smd sms sqd sqs
             | true, false =>
               let l1 := emit cd (cs + 1) smd (sms + h1) sqd (sqs + h1.natAbs * h1.natAbs)
               let (cd2, smd2, sqd2) := addHitD cd smd sqd h1
               l1 ++ emit cd2 cs smd2 sms sqd2 sqs
             | false, true =>
               let l1 := emit cd (cs + 1) smd (sms + h2) sqd (sqs + h2.natAbs * h2.natAbs)
               let (cd2, smd2, sqd2) := addHitD cd smd sqd h2
               l1 ++ emit cd2 cs smd2 sms sqd2 sqs
             | true, true =>
               let l11 := emit cd (cs + 2) smd (sms + h1 + h2) sqd (sqs + h1.natAbs * h1.natAbs + h2.natAbs * h2.natAbs)
               let (cd_h2, smd_h2, sqd_h2) := addHitD cd smd sqd h2
               let l10 := emit cd_h2 (cs + 1) smd_h2 (sms + h1) sqd_h2 (sqs + h1.natAbs * h1.natAbs)
               let (cd_h1, smd_h1, sqd_h1) := addHitD cd smd sqd h1
               let l01 := emit cd_h1 (cs + 1) smd_h1 (sms + h2) sqd_h1 (sqs + h2.natAbs * h2.natAbs)
               let l00 := if h1.natAbs ≤ h2.natAbs then emit cd_h1 cs smd_h1 sms sqd_h1 sqs else emit cd_h2 cs smd_h2 sms sqd_h2 sqs
               l11 ++ l10 ++ l01 ++ l00) →
          leaf ∈ oo2SideLeaves ext body u x0 y0 d0 s0 p := by
        intro leaf hleaf
        unfold oo2SideLeaves; rw [List.mem_append]; right
        rw [List.mem_flatMap]; refine ⟨(d1, isNeg), hpair_mem, ?_⟩
        dsimp only
        have hz_f : (p == 0 && d0 != 0 && d1 == 0) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
          by_cases h1' : p = 0
          · by_cases h2' : d0 ≠ 0
            · right; intro h3'; exact hnot_zero ⟨h1', h2', h3'⟩
            · left; right; exact Classical.byContradiction (fun h => h2' h)
          · left; left; exact h1'
        rw [hz_f]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hbd := hbaseD_stats
        have hbs := hbaseS_stats
        dsimp only [prevMax, r, rN, limS, uI, extI, sPar, h1, h2, s0In, h1In, h2In] at hbd hbs
        rw [← hbd, ← hbs]
        have hng : ¬(baseD.length + baseS.length > body) := by omega
        simp only [hng, ↓reduceIte]
        exact hleaf
      -- Finally, dispatch the 4 combinations of `(h1In, h2In)`!
      cases hh1 : h1In <;> cases hh2 : h2In
      · -- (false, false)
        refine ⟨baseD, baseS, hbaseD_nd, hbaseS_nd, hbaseD_sub, hbaseS_sub, hmem_d1 _ ?_⟩
        simp [hh1, hh2, hnd_ns_le, body]
      · -- (false, true): split on `h2 ∈ Sp`!
        have hh2_p : inSym limS sPar h2 = true ∧ h2 ≠ s0 := by
          simp only [h2In, Bool.and_eq_true, bne_iff_ne] at hh2; exact hh2.1
        have hh2_not : h2 ∉ baseS := fun h => ((hbaseS_mem h2).mp h).2.2.2 rfl
        by_cases hh2_in : h2 ∈ Sp
        · have hs_nd : (h2 :: baseS).Nodup := List.nodup_cons.mpr ⟨hh2_not, hbaseS_nd⟩
          have hs_sub : ∀ s ∈ h2 :: baseS, s ∈ Sp := fun s hs => by
            cases List.mem_cons.mp hs with | inl h => exact h ▸ hh2_in | inr h => exact hbaseS_sub s h
          have hlen' : baseD.length + (baseS.length + 1) ≤ body := by
            have h1' := nodup_length_le_of_subset hbaseD_nd hbaseD_sub
            have h2' := nodup_length_le_of_subset hs_nd hs_sub; simp at h2'; omega
          refine ⟨baseD, h2 :: baseS, hbaseD_nd, hs_nd, hbaseD_sub, hs_sub, hmem_d1 _ ?_⟩
          simp only [hh1, hh2, List.mem_append]; left
          simp only [hlen', ↓reduceIte, List.length_cons, sumInt, sumSqN, List.map_cons, sumNat,
            List.mem_singleton, Prod.mk.injEq, true_and]
          exact ⟨rfl, by omega, by omega⟩
        · match hhitD_spec h2 hh2_p.1 hh2_p.2 hh2_in with
          | ⟨extD, he_nd, he_sub, he_st⟩ =>
            have hlen' : extD.length + baseS.length ≤ body := by
              have h1' := nodup_length_le_of_subset he_nd he_sub
              have h2' := nodup_length_le_of_subset hbaseS_nd hbaseS_sub; omega
            refine ⟨extD, baseS, he_nd, hbaseS_nd, he_sub, hbaseS_sub, hmem_d1 _ ?_⟩
            simp only [hh1, hh2, List.mem_append]; right
            rw [← he_st]; simp [hlen', body]
      · -- (true, false): split on `h1 ∈ Sp`!
        have hh1_p : inSym limS sPar h1 = true ∧ h1 ≠ s0 := by
          simp only [h1In, Bool.and_eq_true, bne_iff_ne] at hh1; exact hh1
        have hh1_not : h1 ∉ baseS := fun h => ((hbaseS_mem h1).mp h).2.2.1 rfl
        by_cases hh1_in : h1 ∈ Sp
        · have hs_nd : (h1 :: baseS).Nodup := List.nodup_cons.mpr ⟨hh1_not, hbaseS_nd⟩
          have hs_sub : ∀ s ∈ h1 :: baseS, s ∈ Sp := fun s hs => by
            cases List.mem_cons.mp hs with | inl h => exact h ▸ hh1_in | inr h => exact hbaseS_sub s h
          have hlen' : baseD.length + (baseS.length + 1) ≤ body := by
            have h1' := nodup_length_le_of_subset hbaseD_nd hbaseD_sub
            have h2' := nodup_length_le_of_subset hs_nd hs_sub; simp at h2'; omega
          refine ⟨baseD, h1 :: baseS, hbaseD_nd, hs_nd, hbaseD_sub, hs_sub, hmem_d1 _ ?_⟩
          simp only [hh1, hh2, List.mem_append]; left
          simp only [hlen', ↓reduceIte, List.length_cons, sumInt, sumSqN, List.map_cons, sumNat,
            List.mem_singleton, Prod.mk.injEq, true_and]
          exact ⟨rfl, by omega, by omega⟩
        · match hhitD_spec h1 hh1_p.1 hh1_p.2 hh1_in with
          | ⟨extD, he_nd, he_sub, he_st⟩ =>
            have hlen' : extD.length + baseS.length ≤ body := by
              have h1' := nodup_length_le_of_subset he_nd he_sub
              have h2' := nodup_length_le_of_subset hbaseS_nd hbaseS_sub; omega
            refine ⟨extD, baseS, he_nd, hbaseS_nd, he_sub, hbaseS_sub, hmem_d1 _ ?_⟩
            simp only [hh1, hh2, List.mem_append]; right
            rw [← he_st]; simp [hlen', body]
      · -- (true, true): 4 subcases on `(h1 ∈ Sp, h2 ∈ Sp)`!
        have hh1_p : inSym limS sPar h1 = true ∧ h1 ≠ s0 := by
          simp only [h1In, Bool.and_eq_true, bne_iff_ne] at hh1; exact hh1
        have hh2_p : inSym limS sPar h2 = true ∧ h2 ≠ s0 ∧ h2 ≠ h1 := by
          simp only [h2In, Bool.and_eq_true, bne_iff_ne] at hh2; exact ⟨hh2.1.1, hh2.1.2, hh2.2⟩
        have hh1_not : h1 ∉ baseS := fun h => ((hbaseS_mem h1).mp h).2.2.1 rfl
        have hh2_not : h2 ∉ baseS := fun h => ((hbaseS_mem h2).mp h).2.2.2 rfl
        by_cases hh1_in : h1 ∈ Sp
        · by_cases hh2_in : h2 ∈ Sp
          · -- Both `h1, h2 ∈ Sp` -> `l11`!
            have hs_nd : (h1 :: h2 :: baseS).Nodup :=
              List.nodup_cons.mpr ⟨by simp [hh1_not, hh2_p.2.2.symm], List.nodup_cons.mpr ⟨hh2_not, hbaseS_nd⟩⟩
            have hs_sub : ∀ s ∈ h1 :: h2 :: baseS, s ∈ Sp := fun s hs => by
              simp only [List.mem_cons] at hs
              cases hs with
              | inl h => exact h ▸ hh1_in
              | inr hs2 =>
                cases hs2 with
                | inl h => exact h ▸ hh2_in
                | inr hr => exact hbaseS_sub s hr
            have hlen' : baseD.length + (baseS.length + 2) ≤ body := by
              have h1' := nodup_length_le_of_subset hbaseD_nd hbaseD_sub
              have h2' := nodup_length_le_of_subset hs_nd hs_sub; simp at h2'; omega
            refine ⟨baseD, h1 :: h2 :: baseS, hbaseD_nd, hs_nd, hbaseD_sub, hs_sub, hmem_d1 _ ?_⟩
            simp only [hh1, hh2, List.mem_append]; left; left; left
            simp only [hlen', ↓reduceIte, List.length_cons, sumInt, sumSqN, List.map_cons, sumNat,
              List.mem_singleton, Prod.mk.injEq, true_and]
            exact ⟨rfl, by omega, by omega⟩
          · -- `h1 ∈ Sp`, `h2 ∉ Sp` -> `l10`!
            match hhitD_spec h2 hh2_p.1 hh2_p.2.1 hh2_in with
            | ⟨extD, he_nd, he_sub, he_st⟩ =>
              have hs_nd : (h1 :: baseS).Nodup := List.nodup_cons.mpr ⟨hh1_not, hbaseS_nd⟩
              have hs_sub : ∀ s ∈ h1 :: baseS, s ∈ Sp := fun s hs => by
                cases List.mem_cons.mp hs with | inl h => exact h ▸ hh1_in | inr h => exact hbaseS_sub s h
              have hlen' : extD.length + (baseS.length + 1) ≤ body := by
                have h1' := nodup_length_le_of_subset he_nd he_sub
                have h2' := nodup_length_le_of_subset hs_nd hs_sub; simp at h2'; omega
              refine ⟨extD, h1 :: baseS, he_nd, hs_nd, he_sub, hs_sub, hmem_d1 _ ?_⟩
              simp only [hh1, hh2, List.mem_append]; left; left; right
              rw [← he_st]
              simp only [hlen', ↓reduceIte, List.length_cons, sumInt, sumSqN, List.map_cons, sumNat,
                List.mem_singleton, Prod.mk.injEq, true_and]
              exact ⟨rfl, by omega, by omega⟩
        · by_cases hh2_in : h2 ∈ Sp
          · -- `h1 ∉ Sp`, `h2 ∈ Sp` -> `l01`!
            match hhitD_spec h1 hh1_p.1 hh1_p.2 hh1_in with
            | ⟨extD, he_nd, he_sub, he_st⟩ =>
              have hs_nd : (h2 :: baseS).Nodup := List.nodup_cons.mpr ⟨hh2_not, hbaseS_nd⟩
              have hs_sub : ∀ s ∈ h2 :: baseS, s ∈ Sp := fun s hs => by
                cases List.mem_cons.mp hs with | inl h => exact h ▸ hh2_in | inr h => exact hbaseS_sub s h
              have hlen' : extD.length + (baseS.length + 1) ≤ body := by
                have h1' := nodup_length_le_of_subset he_nd he_sub
                have h2' := nodup_length_le_of_subset hs_nd hs_sub; simp at h2'; omega
              refine ⟨extD, h2 :: baseS, he_nd, hs_nd, he_sub, hs_sub, hmem_d1 _ ?_⟩
              simp only [hh1, hh2, List.mem_append]; left; right
              rw [← he_st]
              simp only [hlen', ↓reduceIte, List.length_cons, sumInt, sumSqN, List.map_cons, sumNat,
                List.mem_singleton, Prod.mk.injEq, true_and]
              exact ⟨rfl, by omega, by omega⟩
          · -- Both `h1, h2 ∉ Sp` -> `l00`!
            by_cases hcmp : h1.natAbs ≤ h2.natAbs
            · match hhitD_spec h1 hh1_p.1 hh1_p.2 hh1_in with
              | ⟨extD, he_nd, he_sub, he_st⟩ =>
                have hlen' : extD.length + baseS.length ≤ body := by
                  have h1' := nodup_length_le_of_subset he_nd he_sub
                  have h2' := nodup_length_le_of_subset hbaseS_nd hbaseS_sub; omega
                refine ⟨extD, baseS, he_nd, hbaseS_nd, he_sub, hbaseS_sub, hmem_d1 _ ?_⟩
                simp only [hh1, hh2, List.mem_append]; right
                simp only [hcmp, ↓reduceIte]; rw [← he_st]; simp [hlen', body]
            · match hhitD_spec h2 hh2_p.1 hh2_p.2.1 hh2_in with
              | ⟨extD, he_nd, he_sub, he_st⟩ =>
                have hlen' : extD.length + baseS.length ≤ body := by
                  have h1' := nodup_length_le_of_subset he_nd he_sub
                  have h2' := nodup_length_le_of_subset hbaseS_nd hbaseS_sub; omega
                refine ⟨extD, baseS, he_nd, hbaseS_nd, he_sub, hbaseS_sub, hmem_d1 _ ?_⟩
                simp only [hh1, hh2, List.mem_append]; right
                simp only [hcmp, ↓reduceIte]; rw [← he_st]; simp [hlen', body]

private theorem ceil_div_le_of_le_mul {a d q : Nat} (hd : 0 < d) (h : a ≤ d * q) :
    (a + d - 1) / d ≤ q := by
  have hlt : (a + d - 1) / d < q + 1 :=
    (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q d]; omega)
  omega

private theorem mem_range_min_of_sums {B a s b c t d : Nat}
    (h1 : a + s + c + t = B) (h2 : B - a - b = c + d) :
    c ∈ List.range (min (B - a - s) (B - a - b) + 1) := by
  rw [List.mem_range]; omega

private theorem oo2_sub_lens {B d0 s0 d1 s1 de0 de1 se0 se1 : Nat}
    (h1 : d0 + s0 + de0 + se0 = B) (h2 : d1 + s1 + de1 + se1 = B)
    (h3 : d0 + d1 + (de0 + de1) = B) (_h4 : s0 + s1 + (se0 + se1) = B) :
    (B - d0 - s0 - de0 = se0) ∧
    (B - d0 - d1 - de0 = de1) ∧
    (B - s0 - s1 - (B - d0 - s0 - de0) = se1) ∧
    ((B - d0 - d1 - de0 + (B - s0 - s1 - (B - d0 - s0 - de0)) != B - d1 - s1 ||
      B - d0 - s0 - de0 > B - s0 - s1) = false) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; omega

set_option maxHeartbeats 600000 in
theorem oo2PairExcluded_sound {m x0 y0 : Nat} (hm : 2 ≤ m)
    (hexcl : oo2PairExcluded m (symSumSqN ((2 * m - 2 : Nat) : Int)) x0 y0 = true) :
    ¬ HasOO2At m x0 y0 := by
  intro ⟨D, bodyQ, hxy, hy0_le, hx0_ev, hy0_ev, hpermQ, hbX, hbY⟩
  have hb_len : bodyQ.length = 2 * m - 1 := by
    have := hbX.length_eq; simp [oddIdx] at this; exact this
  have hb_od : ∀ q ∈ bodyQ, q.1 < 4 * m - 1 ∧ q.1 % 2 = 1 ∧ q.2 < 4 * m - 1 ∧ q.2 % 2 = 1 := by
    intro q hq
    have hx := mem_oddIdx_iff.mp (hbX.subset (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have hy := mem_oddIdx_iff.mp (hbY.subset (List.mem_map.mpr ⟨q, hq, rfl⟩))
    exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  have hev_emptyC : ∀ x < 4 * m - 1, x % 2 = 0 → x ≠ x0 → ¬ occCol D x := by
    intro x _ hev hne ⟨q, hq, hqx⟩
    have hq_in := hpermQ.subset hq
    cases List.mem_cons.mp hq_in with
    | inl h => subst h; exact hne hqx.symm
    | inr h => have := hb_od q h; omega
  have hev_emptyR : ∀ y < 4 * m - 1, y % 2 = 0 → y ≠ y0 → ¬ occRow D y := by
    intro y _ hev hne ⟨q, hq, hqy⟩
    have hq_in := hpermQ.subset hq
    cases List.mem_cons.mp hq_in with
    | inl h => subst h; exact hne hqy.symm
    | inr h => have := hb_od q h; omega
  let u : Int := ((2 * m - 1 : Nat) : Int)
  let ext : Nat := 2 * m - 2
  let d0 : Int := ((x0 : Int) - (y0 : Int)) / 2
  let s0 : Int := ((x0 : Int) + (y0 : Int) - 2 * u) / 2
  let T := bodyQ.map (fun q => ((q.1 : Int) - (q.2 : Int)) / 2)
  let S := bodyQ.map (fun q => ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)
  have hT_bnd : ∀ d ∈ T, d.natAbs ≤ ext := by
    intro d hd; rw [List.mem_map] at hd; match hd with | ⟨q, hq, hqd⟩ => have := hb_od q hq; subst hqd; omega
  have hS_bnd : ∀ s ∈ S, s.natAbs ≤ ext := by
    intro s hs; rw [List.mem_map] at hs; match hs with | ⟨q, hq, hqs⟩ => have := hb_od q hq; subst hqs; omega
  have hcov_body : ∀ x y : Nat, x < 4 * m - 1 → x % 2 = 0 → x ≠ x0 →
      y < 4 * m - 1 → y % 2 = 0 → y ≠ y0 →
      ((x : Int) - (y : Int)) / 2 ≠ d0 → ((x : Int) + (y : Int) - 2 * u) / 2 ≠ s0 →
      (((x : Int) - (y : Int)) / 2) ∈ T ∨ (((x : Int) + (y : Int) - 2 * u) / 2) ∈ S := by
    intro x y hx1 hx2 hxne hy1 hy2 hyne hnd hns
    have hcov := empty_intersection_diag_covered D hx1 hy1 (hev_emptyC x hx1 hx2 hxne) (hev_emptyR y hy1 hy2 hyne)
    cases hcov with
    | inl hT =>
      match hT with
      | ⟨q, hq, hqt⟩ =>
        have hq_in := hpermQ.subset hq
        cases List.mem_cons.mp hq_in with
        | inl h => subst h; unfold diagT at hqt; dsimp only [d0] at hnd; omega
        | inr h => have := hb_od q h; left; exact List.mem_map.mpr ⟨q, h, by unfold diagT at hqt; omega⟩
    | inr hS =>
      match hS with
      | ⟨q, hq, hqs⟩ =>
        have hq_in := hpermQ.subset hq
        cases List.mem_cons.mp hq_in with
        | inl h => subst h; unfold diagS at hqs; dsimp only [s0] at hns; omega
        | inr h => have := hb_od q h; right; exact List.mem_map.mpr ⟨q, h, by unfold diagS at hqs; omega⟩
  -- Corner `(4m - 2, 4m - 2)` forces `0 ∈ T` when `d0 ≠ 0`:
  have h0T : d0 ≠ 0 → (0 : Int) ∈ T := by
    intro hne0
    have hne_s0 : (((4 * m - 2 : Nat) : Int) + ((4 * m - 2 : Nat) : Int) - 2 * u) / 2 ≠ s0 := by
      dsimp only [s0, u]; omega
    cases hcov_body (4 * m - 2) (4 * m - 2) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hne_s0 with
    | inl hT => simpa using hT
    | inr hS => have := hS_bnd _ hS; dsimp only [u, ext] at this; omega
  -- Exact moments of `T` and `S` (bijection on `O × O`!):
  have hmom := scaled_diag_moments u bodyQ (fun q hq => by have := hb_od q hq; omega)
  have hX1 : sumInt (bodyQ.map (fun q => (q.1 : Int) - u)) = 0 := by
    have h1 : bodyQ.map (fun q => (q.1 : Int) - u) =
        (bodyQ.map Prod.fst).map (fun (x : Nat) => (x : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumInt_perm (hbX.map _)]; exact sumInt_oddIdx_shift m (by omega)
  have hY1 : sumInt (bodyQ.map (fun q => (q.2 : Int) - u)) = 0 := by
    have h1 : bodyQ.map (fun q => (q.2 : Int) - u) =
        (bodyQ.map Prod.snd).map (fun (y : Nat) => (y : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumInt_perm (hbY.map _)]; exact sumInt_oddIdx_shift m (by omega)
  have hX2 : sumSqN (bodyQ.map (fun q => (q.1 : Int) - u)) = symSumSqN (ext : Int) := by
    have h1 : bodyQ.map (fun q => (q.1 : Int) - u) =
        (bodyQ.map Prod.fst).map (fun (x : Nat) => (x : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumSqN_perm (hbX.map _)]; exact sumSqN_oddIdx_shift m (by omega)
  have hY2 : sumSqN (bodyQ.map (fun q => (q.2 : Int) - u)) = symSumSqN (ext : Int) := by
    have h1 : bodyQ.map (fun q => (q.2 : Int) - u) =
        (bodyQ.map Prod.snd).map (fun (y : Nat) => (y : Int) - u) := by rw [List.map_map]; rfl
    rw [h1, sumSqN_perm (hbY.map _)]; exact sumSqN_oddIdx_shift m (by omega)
  have hT_sum : sumInt T = 0 := by dsimp only [T]; omega
  have hS_sum : sumInt S = 0 := by dsimp only [S]; omega
  have hTS_sq : sumSqN T + sumSqN S = symSumSqN (ext : Int) := by dsimp only [T, S]; omega
  -- Parity split:
  let T0 := T.filter (fun x => x.natAbs % 2 == 0)
  let T1 := T.filter (fun x => x.natAbs % 2 == 1)
  let S0 := S.filter (fun x => x.natAbs % 2 == 0)
  let S1 := S.filter (fun x => x.natAbs % 2 == 1)
  have hT0S1_len : T0.length + S1.length = 2 * m - 1 := by
    have h := filter_map_add_eq_length bodyQ
      (fun q => ((q.1 : Int) - (q.2 : Int)) / 2) (fun q => ((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)
      (fun x => x.natAbs % 2 == 0) (fun x => x.natAbs % 2 == 1)
      (fun q hq => by
        have := hb_od q hq
        have hev : ((((q.1 : Int) - (q.2 : Int)) / 2) +
            (((q.1 : Int) + (q.2 : Int) - 2 * u) / 2)).natAbs % 2 = 0 := by omega
        by_cases h0 : (((q.1 : Int) - (q.2 : Int)) / 2).natAbs % 2 = 0
        · have h1 : (((q.1 : Int) + (q.2 : Int) - 2 * u) / 2).natAbs % 2 = 0 := by omega
          simp [h0, h1]
        · have h1 : (((q.1 : Int) + (q.2 : Int) - 2 * u) / 2).natAbs % 2 = 1 := by omega
          simp [h0, h1])
    rw [hb_len] at h; exact h
  have hT1S0_len : T1.length + S0.length = 2 * m - 1 := by
    have hT := (perm_partition_mod2 T).1.length_eq; have hS := (perm_partition_mod2 S).1.length_eq
    rw [List.length_append] at hT hS
    have hTl : T.length = 2 * m - 1 := by simp [T, hb_len]
    have hSl : S.length = 2 * m - 1 := by simp [S, hb_len]
    dsimp only [T0, T1, S0, S1] at hT0S1_len ⊢; omega
  -- Apply `oo2SideLeaves_sound` to both parities!
  have hside0 := oo2SideLeaves_sound (x0 := x0) (y0 := y0) (d0 := d0) (s0 := s0) hm (Or.inl rfl) hT0S1_len
    (fun _ hne => List.mem_filter.mpr ⟨h0T hne, by decide⟩)
    (fun d _ hdp hnd hdmiss s _ hsp hsle hne1 hne2 hns => by
      have ⟨hx1, hx2, hxne, hy1, hy2, hyne, hd_eq, hs_eq⟩ :=
        oo2_empty_sq_arith hm (Or.inl rfl) hdp hsp hsle hne1 hne2 hnd hns
      cases hcov_body _ _ hx1 hx2 hxne hy1 hy2 hyne (by omega) (by omega) with
      | inl hT => rw [hd_eq, Int.mul_ediv_cancel_left _ (by decide)] at hT
                  exact absurd (List.mem_filter.mpr ⟨hT, by simp [hdp]⟩) hdmiss
      | inr hS => rw [hs_eq, Int.mul_ediv_cancel_left _ (by decide)] at hS
                  exact List.mem_filter.mpr ⟨hS, by simp [hsp]⟩)
    (fun h _ hhp hns hhmiss d _ hdp hnd hdle hne1 hne2 => by
      have ⟨hx1, hx2, hxne, hy1, hy2, hyne, hd_eq, hs_eq⟩ :=
        oo2_empty_sq_arith (x0 := x0) (y0 := y0) hm (Or.inl rfl) hdp hhp (by omega) (by omega) (by omega) hnd hns
      cases hcov_body _ _ hx1 hx2 hxne hy1 hy2 hyne (by omega) (by omega) with
      | inl hT => rw [hd_eq, Int.mul_ediv_cancel_left _ (by decide)] at hT
                  exact List.mem_filter.mpr ⟨hT, by simp [hdp]⟩
      | inr hS => rw [hs_eq, Int.mul_ediv_cancel_left _ (by decide)] at hS
                  exact absurd (List.mem_filter.mpr ⟨hS, by simp [hhp]⟩) hhmiss)
  have hside1 := oo2SideLeaves_sound (x0 := x0) (y0 := y0) (d0 := d0) (s0 := s0) hm (Or.inr rfl) hT1S0_len
    (fun h => by omega)
    (fun d _ hdp hnd hdmiss s _ hsp hsle hne1 hne2 hns => by
      have ⟨hx1, hx2, hxne, hy1, hy2, hyne, hd_eq, hs_eq⟩ :=
        oo2_empty_sq_arith hm (Or.inr rfl) hdp hsp hsle hne1 hne2 hnd hns
      cases hcov_body _ _ hx1 hx2 hxne hy1 hy2 hyne (by omega) (by omega) with
      | inl hT => rw [hd_eq, Int.mul_ediv_cancel_left _ (by decide)] at hT
                  exact absurd (List.mem_filter.mpr ⟨hT, by simp [hdp]⟩) hdmiss
      | inr hS => rw [hs_eq, Int.mul_ediv_cancel_left _ (by decide)] at hS
                  exact List.mem_filter.mpr ⟨hS, by simp [hsp]⟩)
    (fun h _ hhp hns hhmiss d _ hdp hnd hdle hne1 hne2 => by
      have ⟨hx1, hx2, hxne, hy1, hy2, hyne, hd_eq, hs_eq⟩ :=
        oo2_empty_sq_arith (x0 := x0) (y0 := y0) hm (Or.inr rfl) hdp hhp (by omega) (by omega) (by omega) hnd hns
      cases hcov_body _ _ hx1 hx2 hxne hy1 hy2 hyne (by omega) (by omega) with
      | inl hT => rw [hd_eq, Int.mul_ediv_cancel_left _ (by decide)] at hT
                  exact List.mem_filter.mpr ⟨hT, by simp [hdp]⟩
      | inr hS => rw [hs_eq, Int.mul_ediv_cancel_left _ (by decide)] at hS
                  exact absurd (List.mem_filter.mpr ⟨hS, by simp [hhp]⟩) hhmiss)
  match hside0, hside1 with
  | ⟨d0L, s0L, hd0_nd, hs0_nd, hd0_sub, hs0_sub, hl0_mem⟩,
    ⟨d1L, s1L, hd1_nd, hs1_nd, hd1_sub, hs1_sub, hl1_mem⟩ =>
    match exists_perm_append_of_nodup_subset hd0_nd hd0_sub,
          exists_perm_append_of_nodup_subset hd1_nd hd1_sub,
          exists_perm_append_of_nodup_subset hs0_nd hs0_sub,
          exists_perm_append_of_nodup_subset hs1_nd hs1_sub with
    | ⟨dEx0, hpd0⟩, ⟨dEx1, hpd1⟩, ⟨sEx0, hps0⟩, ⟨sEx1, hps1⟩ =>
      have hpermT : T.Perm ((d0L ++ d1L) ++ (dEx0 ++ dEx1)) := by
        have h1 := (perm_partition_mod2 T).1
        have h2 : (T0 ++ T1).Perm ((d0L ++ dEx0) ++ (d1L ++ dEx1)) := hpd0.append hpd1
        have h3 : ((d0L ++ dEx0) ++ (d1L ++ dEx1)).Perm ((d0L ++ d1L) ++ (dEx0 ++ dEx1)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _ ((List.perm_append_comm_assoc _ _ _).trans (List.Perm.refl _))
        exact h1.trans (h2.trans h3)
      have hpermS : S.Perm ((s0L ++ s1L) ++ (sEx0 ++ sEx1)) := by
        have h1 := (perm_partition_mod2 S).1.trans List.perm_append_comm
        have h2 : (S1 ++ S0).Perm ((s0L ++ sEx0) ++ (s1L ++ sEx1)) := hps0.append hps1
        have h3 : ((s0L ++ sEx0) ++ (s1L ++ sEx1)).Perm ((s0L ++ s1L) ++ (sEx0 ++ sEx1)) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _ ((List.perm_append_comm_assoc _ _ _).trans (List.Perm.refl _))
        exact h1.trans (h2.trans h3)
      have hl0_sum : d0L.length + s0L.length + dEx0.length + sEx0.length = 2 * m - 1 := by
        have h1 := hpd0.length_eq; have h2 := hps0.length_eq; rw [List.length_append] at h1 h2; omega
      have hl1_sum : d1L.length + s1L.length + dEx1.length + sEx1.length = 2 * m - 1 := by
        have h1 := hpd1.length_eq; have h2 := hps1.length_eq; rw [List.length_append] at h1 h2; omega
      have hTlen : d0L.length + d1L.length + (dEx0.length + dEx1.length) = 2 * m - 1 := by
        have := hpermT.length_eq; simp only [T, List.length_append, List.length_map, hb_len] at this; omega
      have hSlen : s0L.length + s1L.length + (sEx0.length + sEx1.length) = 2 * m - 1 := by
        have := hpermS.length_eq; simp only [S, List.length_append, List.length_map, hb_len] at this; omega
      let sd := -(sumInt d0L + sumInt d1L)
      let ss := -(sumInt s0L + sumInt s1L)
      let sqSum := (sumSqN d0L + sumSqN s0L) + (sumSqN d1L + sumSqN s1L)
      let targetSq := symSumSqN (ext : Int)
      have hsmD : sumInt (dEx0 ++ dEx1) = sd := by
        have h := sumInt_perm hpermT; rw [hT_sum, sumInt_append, sumInt_append] at h; dsimp only [sd]; omega
      have hsmS : sumInt (sEx0 ++ sEx1) = ss := by
        have h := sumInt_perm hpermS; rw [hS_sum, sumInt_append, sumInt_append] at h; dsimp only [ss]; omega
      have hsqAll : sqSum + sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) = targetSq := by
        have h1 := sumSqN_perm hpermT; have h2 := sumSqN_perm hpermS
        rw [sumSqN_append, sumSqN_append] at h1 h2; dsimp only [sqSum, targetSq]; omega
      have hd0p : ∀ x ∈ dEx0, x.natAbs ≤ ext ∧ x.natAbs % 2 = 0 := fun x hx => by
        have hm' := hpd0.symm.subset (List.mem_append_right _ hx)
        simp only [T0, List.mem_filter, beq_iff_eq] at hm'; exact ⟨hT_bnd x hm'.1, hm'.2⟩
      have hd1p : ∀ x ∈ dEx1, x.natAbs ≤ ext ∧ x.natAbs % 2 = 1 := fun x hx => by
        have hm' := hpd1.symm.subset (List.mem_append_right _ hx)
        simp only [T1, List.mem_filter, beq_iff_eq] at hm'; exact ⟨hT_bnd x hm'.1, hm'.2⟩
      have hs0p : ∀ y ∈ sEx0, y.natAbs ≤ ext ∧ y.natAbs % 2 = 1 := fun y hy => by
        have hm' := hps0.symm.subset (List.mem_append_right _ hy)
        simp only [S1, List.mem_filter, beq_iff_eq] at hm'; exact ⟨hS_bnd y hm'.1, hm'.2⟩
      have hs1p : ∀ y ∈ sEx1, y.natAbs ≤ ext ∧ y.natAbs % 2 = 0 := fun y hy => by
        have hm' := hps1.symm.subset (List.mem_append_right _ hy)
        simp only [S0, List.mem_filter, beq_iff_eq] at hm'; exact ⟨hS_bnd y hm'.1, hm'.2⟩
      have hdBnd : ∀ x ∈ dEx0 ++ dEx1, x.natAbs ≤ ext := fun x hx => by
        rw [List.mem_append] at hx; cases hx with | inl h => exact (hd0p x h).1 | inr h => exact (hd1p x h).1
      have hsBnd : ∀ y ∈ sEx0 ++ sEx1, y.natAbs ≤ ext := fun y hy => by
        rw [List.mem_append] at hy; cases hy with | inl h => exact (hs0p y h).1 | inr h => exact (hs1p y h).1
      have hsq_le : sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) ≤
          ((dEx0 ++ dEx1).length + (sEx0 ++ sEx1).length) * (ext * ext) := by
        have h1 := sumSqN_le (dEx0 ++ dEx1) ext hdBnd
        have h2 := sumSqN_le (sEx0 ++ sEx1) ext hsBnd; rw [Nat.add_mul]; omega
      have hd1_le := sumInt_natAbs_le (dEx0 ++ dEx1) ext hdBnd
      have hs1_le := sumInt_natAbs_le (sEx0 ++ sEx1) ext hsBnd
      have hcsD := cauchy_schwarz_nat (dEx0 ++ dEx1)
      have hcsS := cauchy_schwarz_nat (sEx0 ++ sEx1)
      have hminD_le : (if (dEx0 ++ dEx1).length == 0 then 0
          else (sd.natAbs * sd.natAbs + (dEx0 ++ dEx1).length - 1) / (dEx0 ++ dEx1).length) ≤
          sumSqN (dEx0 ++ dEx1) := by
        cases hdl : (dEx0 ++ dEx1).length with
        | zero => simp
        | succ k =>
          simp only [show (k + 1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          rw [hsmD, hdl] at hcsD
          exact ceil_div_le_of_le_mul (Nat.succ_pos k) hcsD
      have hminS_le : (if (sEx0 ++ sEx1).length == 0 then 0
          else (ss.natAbs * ss.natAbs + (sEx0 ++ sEx1).length - 1) / (sEx0 ++ sEx1).length) ≤
          sumSqN (sEx0 ++ sEx1) := by
        cases hsl : (sEx0 ++ sEx1).length with
        | zero => simp
        | succ k =>
          simp only [show (k + 1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          rw [hsmS, hsl] at hcsS
          exact ceil_div_le_of_le_mul (Nat.succ_pos k) hcsS
      have hsd_par : sd.natAbs % 2 = dEx1.length % 2 := by
        rw [← hsmD]; exact sumInt_mod2_eq_odd_len dEx0 dEx1 (fun x hx => (hd0p x hx).2) (fun x hx => (hd1p x hx).2)
      have hss_par : ss.natAbs % 2 = sEx0.length % 2 := by
        have hp' : (sEx0 ++ sEx1).Perm (sEx1 ++ sEx0) := List.perm_append_comm
        rw [← hsmS, sumInt_perm hp']
        exact sumInt_mod2_eq_odd_len sEx1 sEx0 (fun y hy => (hs1p y hy).2) (fun y hy => (hs0p y hy).2)
      have hc1 : (d0L.length + d1L.length > 2 * m - 1 || s0L.length + s1L.length > 2 * m - 1) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      have hc2 : ¬(sqSum > targetSq) := by omega
      have hremD : 2 * m - 1 - d0L.length - d1L.length = (dEx0 ++ dEx1).length := by rw [List.length_append]; omega
      have hremS : 2 * m - 1 - s0L.length - s1L.length = (sEx0 ++ sEx1).length := by rw [List.length_append]; omega
      have hneed2 : targetSq - sqSum = sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1) := by omega
      have hc3 : ¬(targetSq - sqSum > (2 * m - 1 - d0L.length - d1L.length + (2 * m - 1 - s0L.length - s1L.length)) *
          (ext * ext)) := by rw [hneed2, hremD, hremS]; omega
      have hc4 : (sd.natAbs > (2 * m - 1 - d0L.length - d1L.length) * ext ||
          ss.natAbs > (2 * m - 1 - s0L.length - s1L.length) * ext) = false := by
        rw [hremD, hremS, ← hsmD, ← hsmS]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by omega, by omega⟩
      have hc5 : ¬((if (2 * m - 1 - d0L.length - d1L.length) == 0 then 0
            else (sd.natAbs * sd.natAbs + (2 * m - 1 - d0L.length - d1L.length) - 1) / (2 * m - 1 - d0L.length - d1L.length)) +
          (if (2 * m - 1 - s0L.length - s1L.length) == 0 then 0
            else (ss.natAbs * ss.natAbs + (2 * m - 1 - s0L.length - s1L.length) - 1) / (2 * m - 1 - s0L.length - s1L.length)) >
          targetSq - sqSum) := by rw [hremD, hremS, hneed2]; omega
      have hd0_mem : dEx0.length ∈ List.range (min (2 * m - 1 - d0L.length - s0L.length)
          (2 * m - 1 - d0L.length - d1L.length) + 1) :=
        mem_range_min_of_sums hl0_sum (by rw [List.length_append] at hremD; exact hremD)
      have ⟨hsub1, hsub2, hsub3, hc6⟩ := oo2_sub_lens hl0_sum hl1_sum hTlen hSlen
      have hex_true : existsPairVecN ext (dEx0 ++ dEx1).length sd
          (sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1)) (sEx0 ++ sEx1).length ss
          (List.replicate dEx0.length 0 ++ List.replicate dEx1.length 1)
          (List.replicate sEx0.length 1 ++ List.replicate sEx1.length 0) = true := by
        have h := existsPairVecN_sound ext (dEx0 ++ dEx1) (sEx0 ++ sEx1)
          (List.replicate dEx0.length 0 ++ List.replicate dEx1.length 1)
          (List.replicate sEx0.length 1 ++ List.replicate sEx1.length 0)
          (by simp) (by simp) hdBnd hsBnd
          (by rw [List.map_append, map_mod2_const dEx0 0 (fun x hx => (hd0p x hx).2),
                  map_mod2_const dEx1 1 (fun x hx => (hd1p x hx).2)])
          (by rw [List.map_append, map_mod2_const sEx0 1 (fun y hy => (hs0p y hy).2),
                  map_mod2_const sEx1 0 (fun y hy => (hs1p y hy).2)])
        rw [hsmD, hsmS] at h; exact h
      unfold oo2PairExcluded at hexcl
      have hl0_ok := (List.all_eq_true.mp hexcl) _ hl0_mem
      have hl1_ok := (List.all_eq_true.mp hl0_ok) _ hl1_mem
      change (if (d0L.length + d1L.length > 2 * m - 1 || s0L.length + s1L.length > 2 * m - 1) = true
        then true else _) = true at hl1_ok
      rw [hc1] at hl1_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hl1_ok
      change (if sqSum > targetSq then true else _) = true at hl1_ok
      simp only [hc2, ↓reduceIte] at hl1_ok
      change (if targetSq - sqSum > (2 * m - 1 - d0L.length - d1L.length + (2 * m - 1 - s0L.length - s1L.length)) *
          (ext * ext) then true else _) = true at hl1_ok
      simp only [hc3, ↓reduceIte] at hl1_ok
      change (if (sd.natAbs > (2 * m - 1 - d0L.length - d1L.length) * ext ||
          ss.natAbs > (2 * m - 1 - s0L.length - s1L.length) * ext) = true then true else _) = true at hl1_ok
      rw [hc4] at hl1_ok; simp only [Bool.false_eq_true, ↓reduceIte] at hl1_ok
      change (if (if (2 * m - 1 - d0L.length - d1L.length) == 0 then 0
            else (sd.natAbs * sd.natAbs + (2 * m - 1 - d0L.length - d1L.length) - 1) / (2 * m - 1 - d0L.length - d1L.length)) +
          (if (2 * m - 1 - s0L.length - s1L.length) == 0 then 0
            else (ss.natAbs * ss.natAbs + (2 * m - 1 - s0L.length - s1L.length) - 1) / (2 * m - 1 - s0L.length - s1L.length)) >
          targetSq - sqSum then true else _) = true at hl1_ok
      simp only [hc5, ↓reduceIte] at hl1_ok
      have hsp := (List.all_eq_true.mp hl1_ok) dEx0.length hd0_mem
      change (if (2 * m - 1 - d0L.length - d1L.length - dEx0.length +
          (2 * m - 1 - s0L.length - s1L.length - (2 * m - 1 - d0L.length - s0L.length - dEx0.length)) !=
          2 * m - 1 - d1L.length - s1L.length ||
          2 * m - 1 - d0L.length - s0L.length - dEx0.length > 2 * m - 1 - s0L.length - s1L.length) = true
        then true else _) = true at hsp
      rw [hc6] at hsp; simp only [Bool.false_eq_true, ↓reduceIte] at hsp
      have hc7 : (sd.natAbs % 2 != (2 * m - 1 - d0L.length - d1L.length - dEx0.length) % 2 ||
          ss.natAbs % 2 != (2 * m - 1 - d0L.length - s0L.length - dEx0.length) % 2) = false := by
        rw [hsub1, hsub2]; simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq]; exact ⟨hsd_par, hss_par⟩
      change (if (sd.natAbs % 2 != (2 * m - 1 - d0L.length - d1L.length - dEx0.length) % 2 ||
          ss.natAbs % 2 != (2 * m - 1 - d0L.length - s0L.length - dEx0.length) % 2) = true
        then true else _) = true at hsp
      rw [hc7] at hsp; simp only [Bool.false_eq_true, ↓reduceIte] at hsp
      rw [hsub3, hsub1, hsub2, hremD, hremS, hneed2] at hsp
      change !existsPairVecN ext (dEx0 ++ dEx1).length sd
          (sumSqN (dEx0 ++ dEx1) + sumSqN (sEx0 ++ sEx1)) (sEx0 ++ sEx1).length ss
          (List.replicate dEx0.length 0 ++ List.replicate dEx1.length 1)
          (List.replicate sEx0.length 1 ++ List.replicate sEx1.length 0) = true at hsp
      rw [hex_true] at hsp; cases hsp

theorem oo2All_excluded_of_rows {m : Nat} (hm : 2 ≤ m)
    (hrows : ∀ i < m, oo2RowExcluded m i = true) :
    ∀ x0 y0, ¬ HasOO2At m x0 y0 := by
  intro x0 y0 h
  match h with
  | ⟨_, _, hxy, hy0_le, hx0_ev, hy0_ev, _, _, _⟩ =>
    have hi_lt : x0 / 2 < m := by omega
    have hj_lt : (y0 - x0) / 2 < m - x0 / 2 := by omega
    have hrow := hrows (x0 / 2) hi_lt
    unfold oo2RowExcluded at hrow
    have hpair := (List.all_eq_true.mp hrow) ((y0 - x0) / 2) (List.mem_range.mpr hj_lt)
    have hx_eq : 2 * (x0 / 2) = x0 := by omega
    have hy_eq : 2 * (x0 / 2 + (y0 - x0) / 2) = y0 := by omega
    rw [hx_eq, hy_eq] at hpair
    exact oo2PairExcluded_sound hm hpair h

/-! ### Master composition theorems for all 6 orthodox profiles -/

/-- Master theorem for general `m ≥ 2` (`Q_47, Q_51, Q_59, Q_63`):
    combining the 6 computable checks yields `¬ HasOrthodoxCover m`. -/
theorem no_orthodox_of_checks {m : Nat} (hm : 2 ≤ m)
    (hEE : eeExcluded m = true)
    (hEO0 : eo0Excluded m = true)
    (hEO1 : eo1Excluded m = true)
    (hOO0 : oo0Excluded m = true)
    (hOO1 : oo1Excluded m = true)
    (hOO2 : ∀ i < m, oo2RowExcluded m i = true) :
    ¬ HasOrthodoxCover m := by
  intro horth
  have h6 := orthodox_six_profiles hm horth
  match h6 with
  | Or.inl h => exact eeExcluded_sound hm hEE h
  | Or.inr (Or.inl h) => exact eo0Excluded_sound hm hEO0 h
  | Or.inr (Or.inr (Or.inl h)) => exact eo1Excluded_sound hm hEO1 h
  | Or.inr (Or.inr (Or.inr (Or.inl h))) => exact oo0Excluded_sound hm hOO0 h
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) => exact oo1Excluded_sound hm hOO1 h
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x0, y0, h⟩)))) => exact oo2All_excluded_of_rows hm hOO2 x0 y0 h

/-- Master theorem for `Q_67` (`m = 17`):
    composes `eeQ67OnlyCandidates` + `QueenDom.Q67Orthodox.no_q67_ee_candidate`
    with the 5 remaining profiles to prove `¬ HasOrthodoxCover 17` end-to-end! -/
theorem no_orthodox_q67_of_checks
    (hEE67 : eeQ67OnlyCandidates = true)
    (hEO0 : eo0Excluded 17 = true)
    (hEO1 : eo1Excluded 17 = true)
    (hOO0 : oo0Excluded 17 = true)
    (hOO1 : oo1Excluded 17 = true)
    (hOO2 : ∀ i < 17, oo2RowExcluded 17 i = true) :
    ¬ HasOrthodoxCover 17 := by
  intro horth
  have h6 := orthodox_six_profiles (by omega : 2 ≤ 17) horth
  match h6 with
  | Or.inl h => exact no_ee_q67_of_check hEE67 h
  | Or.inr (Or.inl h) => exact eo0Excluded_sound (by omega) hEO0 h
  | Or.inr (Or.inr (Or.inl h)) => exact eo1Excluded_sound (by omega) hEO1 h
  | Or.inr (Or.inr (Or.inr (Or.inl h))) => exact oo0Excluded_sound (by omega) hOO0 h
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))) => exact oo1Excluded_sound (by omega) hOO1 h
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x0, y0, h⟩)))) => exact oo2All_excluded_of_rows (by omega) hOO2 x0 y0 h

#print axioms eo1Excluded_sound
#print axioms oo1Excluded_sound
#print axioms oo2PairExcluded_sound
#print axioms no_orthodox_of_checks
#print axioms no_orthodox_q67_of_checks

end QueenDom.OddOrthodoxHoleCheckers
