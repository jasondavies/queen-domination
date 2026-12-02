import HalfBound.MonoWeight
import HalfBound.Q870Dual

/-!
# Finite Monochromatic Elimination (`n ≤ 400000`)

Mechanizes Section 3 of the paper (`Theorem~\ref{thm:mono}` finite check):
1. Exhaustive Diophantine enumeration of Weakley's equation
   `3 * (d² + (k - 1) * e²) = k * (k² + 2)` over all odd `3 ≤ k ≤ 200000` (`57` profiles).
2. Exclusion of `49` profiles via Kong's piecewise-affine line-weight test (`HalfBound.MonoWeight`).
3. Exclusion of order `870` (`(435, 251, 309)`) via the integer dual certificate (`HalfBound.Q870Dual`).
4. Proof that order `38` (`(19, 11, 11)`) forces an independent placement (`IndependentI Q`).

Together with Weakley's Theorem 18 & Proposition 19 and Kong's Theorem 2.3, this eliminates
`Internal.mono_finite` completely!
-/

namespace HalfBound.MonoFinite

open HalfBound.MonoWeight
open HalfBound.Q870Dual

/-- All 57 odd triples `(k, e, d)` with `3 ≤ k ≤ 200000` satisfying Weakley's equation. -/
def weakleyProfiles57 : List (Nat × Nat × Nat) := [
  (3, 1, 3), (5, 3, 3), (9, 5, 7), (15, 9, 1),
  (19, 11, 11), (27, 15, 27), (65, 37, 63), (71, 41, 41),
  (117, 67, 115), (119, 69, 1), (265, 153, 153), (363, 209, 363),
  (435, 251, 309), (469, 271, 131), (507, 293, 45), (667, 385, 443),
  (715, 413, 237), (875, 505, 645), (893, 515, 891), (989, 571, 571),
  (1425, 823, 177), (1617, 933, 1615), (2395, 1383, 533), (3015, 1741, 1),
  (3341, 1929, 1669), (3591, 2073, 2871), (3691, 2131, 2131), (4141, 2391, 1381),
  (5043, 2911, 5043), (6493, 3749, 1083), (7803, 4505, 4981), (11845, 6839, 659),
  (12425, 7173, 12423), (13775, 7953, 7953), (17139, 9895, 12957), (17613, 10169, 7547),
  (22509, 12995, 22507), (23183, 13385, 1), (25809, 14901, 9679), (31279, 18059, 16041),
  (38865, 22439, 3471), (40175, 23195, 25015), (49105, 28351, 14321), (51409, 29681, 29681),
  (70227, 40545, 70227), (79731, 46033, 4691), (100399, 57965, 88857), (107635, 62143, 71757),
  (118581, 68463, 31459), (121335, 70053, 37697), (133605, 77137, 59437), (169507, 97865, 81613),
  (173045, 99907, 173043), (176861, 102111, 35371), (191861, 110771, 110771), (194213, 112129, 97107),
  (196589, 113501, 5781)
]

/-- Whether `(k, e, d)` appears in `weakleyProfiles57`. -/
def isListed (k e d : Nat) : Bool :=
  weakleyProfiles57.any fun p => p.1 == k && p.2.1 == e && p.2.2 == d

private theorem isListed_mem {k e d : Nat} (h : isListed k e d = true) :
    (k, e, d) ∈ weakleyProfiles57 := by
  unfold isListed at h
  obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hpeq
  rcases p with ⟨pk, pe, pd⟩
  simp only at hpeq
  rcases hpeq with ⟨⟨rfl, rfl⟩, rfl⟩
  exact hp

/-! ## Step 1: Exhaustive Diophantine enumeration for odd `3 ≤ k ≤ 200000` -/

/-- Unrolled 22-step integer Newton square root starting at `x = k` (witness only; verified inline). -/
def newtonStep (rem x : Nat) : Nat :=
  if x == 0 then 0
  else
    let nx := (x + rem / x) / 2
    if nx < x then nx else x

def fastSqrt (rem k : Nat) : Nat :=
  let x := newtonStep rem k
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  let x := newtonStep rem x
  newtonStep rem x

def qrPass (rem : Nat) : Bool :=
  (((147 >>> (rem % 9)) &&& 1) == 1) &&
  (((19 >>> (rem % 5)) &&& 1) == 1) &&
  (((23 >>> (rem % 7)) &&& 1) == 1) &&
  (((571 >>> (rem % 11)) &&& 1) == 1) &&
  (((5659 >>> (rem % 13)) &&& 1) == 1) &&
  (((107287 >>> (rem % 17)) &&& 1) == 1) &&
  (((199411 >>> (rem % 19)) &&& 1) == 1)

private theorem sq_qr_bit (p mask : Nat) (hp : 0 < p)
    (hall : (List.range p).all (fun r => ((mask >>> ((r * r) % p)) &&& 1) == 1) = true)
    (d : Nat) : ((mask >>> ((d * d) % p)) &&& 1) == 1 := by
  have hmod : (d * d) % p = ((d % p) * (d % p)) % p := by
    rw [Nat.mul_mod]
  rw [hmod]
  exact List.all_eq_true.mp hall (d % p) (List.mem_range.mpr (Nat.mod_lt d hp))

private theorem qrPass_sq (d : Nat) : qrPass (d * d) = true := by
  unfold qrPass
  have h9  : ((147 >>> ((d * d) % 9)) &&& 1) == 1 := sq_qr_bit 9 147 (by omega) (by decide) d
  have h5  : ((19 >>> ((d * d) % 5)) &&& 1) == 1 := sq_qr_bit 5 19 (by omega) (by decide) d
  have h7  : ((23 >>> ((d * d) % 7)) &&& 1) == 1 := sq_qr_bit 7 23 (by omega) (by decide) d
  have h11 : ((571 >>> ((d * d) % 11)) &&& 1) == 1 := sq_qr_bit 11 571 (by omega) (by decide) d
  have h13 : ((5659 >>> ((d * d) % 13)) &&& 1) == 1 := sq_qr_bit 13 5659 (by omega) (by decide) d
  have h17 : ((107287 >>> ((d * d) % 17)) &&& 1) == 1 := sq_qr_bit 17 107287 (by omega) (by decide) d
  have h19 : ((199411 >>> ((d * d) % 19)) &&& 1) == 1 := sq_qr_bit 19 199411 (by omega) (by decide) d
  simp only [h9, h5, h7, h11, h13, h17, h19, Bool.and_self]

private theorem odd_sq_mod8 (d : Nat) (hd : d % 2 = 1) : (d * d) % 8 = 1 := by
  have h : (d * d) % 8 = ((d % 8) * (d % 8)) % 8 := Nat.mul_mod d d 8
  rw [h]
  have hlt : d % 8 < 8 := Nat.mod_lt d (by omega)
  have hodd : (d % 8) % 2 = 1 := by omega
  have hcases : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by omega
  rcases hcases with h1 | h1 | h1 | h1 <;> simp [h1]

/-- Candidate unique odd `e` for odd `k ≥ 5`. -/
def eCand (k : Nat) : Nat :=
  let e0 := (k * 577350269) / 1000000000
  if e0 % 2 == 1 then e0 else e0 + 1

/-- Check one odd `k ≥ 5`: brackets the unique odd `e`, then proves `rem` is either non-square or listed. -/
def checkOddK (k : Nat) : Bool :=
  let e := eCand k
  let rhs := k * (k * k + 2)
  let okLo := if e ≥ 2 then decide (3 * (k * k + (k - 1) * ((e - 2) * (e - 2))) < rhs) else true
  let okHi := decide (rhs < 3 * (1 + (k - 1) * ((e + 2) * (e + 2))))
  if !(okLo && okHi) then false
  else
    let sub := 3 * ((k - 1) * (e * e))
    if rhs < sub then true
    else
      let rem3 := rhs - sub
      if rem3 % 3 != 0 then true
      else
        let rem := rem3 / 3
        if rem == 0 || rem > k * k || rem % 8 != 1 then true
        else if !qrPass rem then true
        else
          let d := fastSqrt rem k
          if d * d == rem then isListed k e d
          else decide (d * d < rem) && decide (rem < (d + 1) * (d + 1))

private theorem checkOddK_ok (k : Nat) (_hk : 5 ≤ k) (hchk : checkOddK k = true) :
    ∀ e' d' : Nat, 1 ≤ e' → e' ≤ k → e' % 2 = 1 →
      1 ≤ d' → d' ≤ k → d' % 2 = 1 →
      3 * (d' * d' + (k - 1) * (e' * e')) = k * (k * k + 2) →
      (k, e', d') ∈ weakleyProfiles57 := by
  intro e' d' he1 hek heo hd1 hdk hdo hdioph
  unfold checkOddK at hchk
  dsimp only at hchk
  generalize hedef : eCand k = e at hchk
  have heo_c : e % 2 = 1 := by
    rw [← hedef]; unfold eCand; dsimp only
    split <;> rename_i h
    · exact beq_iff_eq.mp h
    · have : ((k * 577350269) / 1000000000) % 2 ≠ 1 := by
        intro hc; exact h (beq_iff_eq.mpr hc)
      omega
  have hbr : (if e ≥ 2 then decide (3 * (k * k + (k - 1) * ((e - 2) * (e - 2))) < k * (k * k + 2)) else true) = true ∧
      decide (k * (k * k + 2) < 3 * (1 + (k - 1) * ((e + 2) * (e + 2)))) = true := by
    by_cases hb : ((if e ≥ 2 then decide (3 * (k * k + (k - 1) * ((e - 2) * (e - 2))) < k * (k * k + 2)) else true) &&
        decide (k * (k * k + 2) < 3 * (1 + (k - 1) * ((e + 2) * (e + 2))))) = true
    · exact Bool.and_eq_true _ _ |>.mp hb
    · simp only [hb, Bool.not_false, ↓reduceIte] at hchk; exact absurd hchk (by decide)
  have hbr_and : ((if e ≥ 2 then decide (3 * (k * k + (k - 1) * ((e - 2) * (e - 2))) < k * (k * k + 2)) else true) &&
      decide (k * (k * k + 2) < 3 * (1 + (k - 1) * ((e + 2) * (e + 2))))) = true :=
    Bool.and_eq_true _ _ |>.mpr hbr
  simp only [hbr_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  -- `e' = e` is forced by bracketing!
  have he_eq : e' = e := by
    by_cases hlt : e' < e
    · exfalso
      have he2 : e ≥ 2 := by omega
      have he'le : e' ≤ e - 2 := by omega
      have hlo := hbr.1
      simp only [he2, ↓reduceIte, decide_eq_true_eq] at hlo
      have hsq1 : e' * e' ≤ (e - 2) * (e - 2) := Nat.mul_le_mul he'le he'le
      have hsq2 : d' * d' ≤ k * k := Nat.mul_le_mul hdk hdk
      have hmul : (k - 1) * (e' * e') ≤ (k - 1) * ((e - 2) * (e - 2)) := Nat.mul_le_mul_left _ hsq1
      omega
    · by_cases hgt : e < e'
      · exfalso
        have he'ge : e + 2 ≤ e' := by omega
        have hhi := of_decide_eq_true hbr.2
        have hsq1 : (e + 2) * (e + 2) ≤ e' * e' := Nat.mul_le_mul he'ge he'ge
        have hsq2 : 1 ≤ d' * d' := Nat.mul_pos hd1 hd1
        have hmul : (k - 1) * ((e + 2) * (e + 2)) ≤ (k - 1) * (e' * e') := Nat.mul_le_mul_left _ hsq1
        omega
      · omega
  subst he_eq
  have hsub_le : ¬ (k * (k * k + 2) < 3 * ((k - 1) * (e' * e'))) := by omega
  simp only [hsub_le, ↓reduceIte] at hchk
  have hrem3 : k * (k * k + 2) - 3 * ((k - 1) * (e' * e')) = 3 * (d' * d') := by omega
  have hmod3 : ((k * (k * k + 2) - 3 * ((k - 1) * (e' * e'))) % 3 != 0) = false := by
    rw [hrem3]; simp
  simp only [hmod3, Bool.false_eq_true, ↓reduceIte] at hchk
  have hrem : (k * (k * k + 2) - 3 * ((k - 1) * (e' * e'))) / 3 = d' * d' := by
    rw [hrem3, Nat.mul_div_cancel_left _ (by omega)]
  rw [hrem] at hchk
  have hdd_pos : 1 ≤ d' * d' := Nat.mul_pos hd1 hd1
  have hdd_le : d' * d' ≤ k * k := Nat.mul_le_mul hdk hdk
  have hdd_mod8 : (d' * d') % 8 = 1 := odd_sq_mod8 d' hdo
  have hskip1 : ((d' * d' == 0) || decide (d' * d' > k * k) || ((d' * d') % 8 != 1)) = false := by
    have h1 : (d' * d' == 0) = false := by rw [beq_eq_false_iff_ne]; omega
    have h2 : decide (d' * d' > k * k) = false := by rw [decide_eq_false_iff_not]; omega
    have h3 : ((d' * d') % 8 != 1) = false := by simp [hdd_mod8]
    simp [h1, h2, h3]
  simp only [hskip1, Bool.false_eq_true, ↓reduceIte] at hchk
  have hqr : (!qrPass (d' * d')) = false := by rw [qrPass_sq d']; rfl
  simp only [hqr, Bool.false_eq_true, ↓reduceIte] at hchk
  generalize fastSqrt (d' * d') k = ds at hchk
  by_cases hdeq : ds * ds = d' * d'
  · have hbe : (ds * ds == d' * d') = true := beq_iff_eq.mpr hdeq
    simp only [hbe, ↓reduceIte] at hchk
    have hds_eq : ds = d' := by
      by_cases h1 : ds < d'
      · have := Nat.mul_lt_mul_of_lt_of_lt h1 h1; omega
      · by_cases h2 : d' < ds
        · have := Nat.mul_lt_mul_of_lt_of_lt h2 h2; omega
        · omega
    rw [hds_eq] at hchk
    exact isListed_mem hchk
  · have hbf : (ds * ds == d' * d') = false := beq_eq_false_iff_ne.mpr hdeq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    -- Impossible: `ds² < d'² < (ds + 1)²`!
    exfalso
    rcases hchk with ⟨hlt1, hlt2⟩
    by_cases h1 : d' ≤ ds
    · have := Nat.mul_le_mul h1 h1; omega
    · have h2 : ds + 1 ≤ d' := by omega
      have := Nat.mul_le_mul h2 h2; omega

/-- Balanced binary tree over `2^depth` consecutive odd integers `2*(lo + i) + 5` (depth 13 = 8192). -/
def checkRange : Nat → Nat → Bool
  | 0, lo => checkOddK (2 * lo + 5)
  | d + 1, lo => checkRange d lo && checkRange d (lo + (1 <<< d))

private theorem checkRange_ok : ∀ (d lo : Nat), checkRange d lo = true →
    ∀ m : Nat, lo ≤ m → m < lo + (1 <<< d) → checkOddK (2 * m + 5) = true := by
  intro d
  induction d with
  | zero =>
    intro lo hchk m h1 h2
    have hmeq : m = lo := by simp at h2; omega
    subst hmeq; exact hchk
  | succ d ih =>
    intro lo hchk m h1 h2
    unfold checkRange at hchk
    simp only [Bool.and_eq_true] at hchk
    have hpow : (1 <<< (d + 1)) = (1 <<< d) + (1 <<< d) := by
      simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_succ]; omega
    by_cases hlt : m < lo + (1 <<< d)
    · exact ih lo hchk.1 m h1 hlt
    · exact ih (lo + (1 <<< d)) hchk.2 m (by omega) (by omega)

-- 13 chunks × 8192 = 106,496 odd values of k (`5 ≤ k ≤ 212995`, covering `k ≤ 200000`)
private theorem dioph_c0 : checkRange 13 0 = true := by decide
private theorem dioph_c1 : checkRange 13 8192 = true := by decide
private theorem dioph_c2 : checkRange 13 16384 = true := by decide
private theorem dioph_c3 : checkRange 13 24576 = true := by decide
private theorem dioph_c4 : checkRange 13 32768 = true := by decide
private theorem dioph_c5 : checkRange 13 40960 = true := by decide
private theorem dioph_c6 : checkRange 13 49152 = true := by decide
private theorem dioph_c7 : checkRange 13 57344 = true := by decide
private theorem dioph_c8 : checkRange 13 65536 = true := by decide
private theorem dioph_c9 : checkRange 13 73728 = true := by decide
private theorem dioph_c10 : checkRange 13 81920 = true := by decide
private theorem dioph_c11 : checkRange 13 90112 = true := by decide
private theorem dioph_c12 : checkRange 13 98304 = true := by decide

private theorem checkOddK_all (m : Nat) (hm : m < 100000) : checkOddK (2 * m + 5) = true := by
  have hsplit : m < 8192 ∨ (8192 ≤ m ∧ m < 16384) ∨ (16384 ≤ m ∧ m < 24576) ∨
      (24576 ≤ m ∧ m < 32768) ∨ (32768 ≤ m ∧ m < 40960) ∨ (40960 ≤ m ∧ m < 49152) ∨
      (49152 ≤ m ∧ m < 57344) ∨ (57344 ≤ m ∧ m < 65536) ∨ (65536 ≤ m ∧ m < 73728) ∨
      (73728 ≤ m ∧ m < 81920) ∨ (81920 ≤ m ∧ m < 90112) ∨ (90112 ≤ m ∧ m < 98304) ∨
      (98304 ≤ m ∧ m < 106496) := by omega
  rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact checkRange_ok 13 0 dioph_c0 m (by omega) (by omega)
  · exact checkRange_ok 13 8192 dioph_c1 m (by omega) (by omega)
  · exact checkRange_ok 13 16384 dioph_c2 m (by omega) (by omega)
  · exact checkRange_ok 13 24576 dioph_c3 m (by omega) (by omega)
  · exact checkRange_ok 13 32768 dioph_c4 m (by omega) (by omega)
  · exact checkRange_ok 13 40960 dioph_c5 m (by omega) (by omega)
  · exact checkRange_ok 13 49152 dioph_c6 m (by omega) (by omega)
  · exact checkRange_ok 13 57344 dioph_c7 m (by omega) (by omega)
  · exact checkRange_ok 13 65536 dioph_c8 m (by omega) (by omega)
  · exact checkRange_ok 13 73728 dioph_c9 m (by omega) (by omega)
  · exact checkRange_ok 13 81920 dioph_c10 m (by omega) (by omega)
  · exact checkRange_ok 13 90112 dioph_c11 m (by omega) (by omega)
  · exact checkRange_ok 13 98304 dioph_c12 m (by omega) (by omega)

/-- **Exhaustive Diophantine enumeration** (`eq:weakley`, `3 ≤ k ≤ 200000` odd):
every odd solution `(k, e, d)` belongs to the 57-element list `weakleyProfiles57`. -/
theorem weakley_dioph_enum (k e d : Nat)
    (hk3 : 3 ≤ k) (hk_hi : k ≤ 200000) (hk_odd : k % 2 = 1)
    (he1 : 1 ≤ e) (hek : e ≤ k) (he_odd : e % 2 = 1)
    (hd1 : 1 ≤ d) (hdk : d ≤ k) (hd_odd : d % 2 = 1)
    (hdioph : 3 * (d * d + (k - 1) * (e * e)) = k * (k * k + 2)) :
    (k, e, d) ∈ weakleyProfiles57 := by
  by_cases hk3' : k = 3
  · subst hk3'
    have he' : e = 1 ∨ e = 3 := by omega
    have hd' : d = 1 ∨ d = 3 := by omega
    rcases he' with rfl | rfl <;> rcases hd' with rfl | rfl
    · omega
    · exact List.mem_cons_self ..
    · omega
    · omega
  · have hk5 : 5 ≤ k := by omega
    let m := (k - 5) / 2
    have hkm : k = 2 * m + 5 := by omega
    have hchk : checkOddK k = true := by
      rw [hkm]; exact checkOddK_all m (by omega)
    exact checkOddK_ok k hk5 hchk e d he1 hek he_odd hd1 hdk hd_odd hdioph

/-! ## Step 2: Kong line-weight exclusion of all 49 non-survivors -/

/-- The 9 small excluded profiles needing nonzero exceptional bounds `e1, e2`. -/
def kongSmall9 : List (Nat × Nat × Nat × Int × Nat × Int × Int) := [
  (27, 15, 27, 0, 27, 648000648, 1049111352),
  (71, 41, 41, 0, 71, 1073087040, 1708141056),
  (117, 67, 115, 0, 117, 2808000000, 4456145352),
  (265, 153, 153, 0, 265, 4004059200, 6374789760),
  (363, 209, 363, 1, 362, 7277920224, 1900065600),
  (469, 271, 131, 0, 469, 2119354560, 9070001304),
  (507, 293, 45, 0, 507, 659899872, 9533427408),
  (667, 385, 443, 0, 667, 5047125648, 5504915256),
  (715, 413, 237, 0, 715, 4100738400, 14172351720)
]

/-- The 40 larger excluded profiles (`k > 715`), all failing already with `e1 = e2 = 0`. -/
def kongLarge40 : List (Nat × Nat × Nat × Int × Nat × Int × Int) := [
  (875, 505, 645, 0, 875, 0, 0),
  (893, 515, 891, 0, 893, 0, 0),
  (989, 571, 571, 0, 989, 0, 0),
  (1425, 823, 177, 0, 1425, 0, 0),
  (1617, 933, 1615, 0, 1617, 0, 0),
  (2395, 1383, 533, 0, 2395, 0, 0),
  (3015, 1741, 1, 0, 3015, 0, 0),
  (3341, 1929, 1669, 0, 3341, 0, 0),
  (3591, 2073, 2871, 0, 3591, 0, 0),
  (3691, 2131, 2131, 0, 3691, 0, 0),
  (4141, 2391, 1381, 0, 4141, 0, 0),
  (5043, 2911, 5043, 0, 5043, 0, 0),
  (6493, 3749, 1083, 0, 6493, 0, 0),
  (7803, 4505, 4981, 0, 7803, 0, 0),
  (11845, 6839, 659, 0, 11845, 0, 0),
  (12425, 7173, 12423, 0, 12425, 0, 0),
  (13775, 7953, 7953, 0, 13775, 0, 0),
  (17139, 9895, 12957, 0, 17139, 0, 0),
  (17613, 10169, 7547, 0, 17613, 0, 0),
  (22509, 12995, 22507, 0, 22509, 0, 0),
  (23183, 13385, 1, 0, 23183, 0, 0),
  (25809, 14901, 9679, 0, 25809, 0, 0),
  (31279, 18059, 16041, 0, 31279, 0, 0),
  (38865, 22439, 3471, 0, 38865, 0, 0),
  (40175, 23195, 25015, 0, 40175, 0, 0),
  (49105, 28351, 14321, 0, 49105, 0, 0),
  (51409, 29681, 29681, 0, 51409, 0, 0),
  (70227, 40545, 70227, 0, 70227, 0, 0),
  (79731, 46033, 4691, 0, 79731, 0, 0),
  (100399, 57965, 88857, 0, 100399, 0, 0),
  (107635, 62143, 71757, 0, 107635, 0, 0),
  (118581, 68463, 31459, 0, 118581, 0, 0),
  (121335, 70053, 37697, 0, 121335, 0, 0),
  (133605, 77137, 59437, 0, 133605, 0, 0),
  (169507, 97865, 81613, 0, 169507, 0, 0),
  (173045, 99907, 173043, 0, 173045, 0, 0),
  (176861, 102111, 35371, 0, 176861, 0, 0),
  (191861, 110771, 110771, 0, 191861, 0, 0),
  (194213, 112129, 97107, 0, 194213, 0, 0),
  (196589, 113501, 5781, 0, 196589, 0, 0)
]

def checkKongEntry (t : Nat × Nat × Nat × Int × Nat × Int × Int) : Bool :=
  let (k, e, d, c, H, e1, e2) := t
  kongCheckProfile k e d c H e1 e2

set_option maxRecDepth 2000 in
private theorem kong_small9_ok : kongSmall9.all checkKongEntry = true := by decide
set_option maxRecDepth 2000 in
private theorem kong_large_c0 : (kongLarge40.take 10).all checkKongEntry = true := by decide
set_option maxRecDepth 2000 in
private theorem kong_large_c1 : ((kongLarge40.drop 10).take 10).all checkKongEntry = true := by decide
set_option maxRecDepth 2000 in
private theorem kong_large_c2 : ((kongLarge40.drop 20).take 10).all checkKongEntry = true := by decide
set_option maxRecDepth 2000 in
private theorem kong_large_c3 : (kongLarge40.drop 30).all checkKongEntry = true := by decide

private theorem kong_large40_ok : kongLarge40.all checkKongEntry = true := by
  have hdrop : ∀ (a b : Nat) (l : List (Nat × Nat × Nat × Int × Nat × Int × Int)),
      (l.drop a).take b ++ l.drop (a + b) = l.drop a := by
    intro a b l; rw [← List.drop_drop, List.take_append_drop]
  have h23 : (kongLarge40.drop 20).all checkKongEntry = true := by
    rw [← hdrop 20 10 kongLarge40, List.all_append, Bool.and_eq_true]
    exact ⟨kong_large_c2, kong_large_c3⟩
  have h13 : (kongLarge40.drop 10).all checkKongEntry = true := by
    rw [← hdrop 10 10 kongLarge40, List.all_append, Bool.and_eq_true]
    exact ⟨kong_large_c1, h23⟩
  rw [← List.take_append_drop 10 kongLarge40, List.all_append, Bool.and_eq_true]
  exact ⟨kong_large_c0, h13⟩

private theorem kong_all_49_ok : ∀ t ∈ kongSmall9 ++ kongLarge40, checkKongEntry t = true := by
  intro t ht
  rcases List.mem_append.mp ht with hsm | hlg
  · exact List.all_eq_true.mp kong_small9_ok t hsm
  · exact List.all_eq_true.mp kong_large40_ok t hlg

/-- Every profile in `weakleyProfiles57` is either one of the 8 survivors
`k ∈ [3, 5, 9, 15, 19, 65, 119, 435]` or appears in `kongSmall9 ++ kongLarge40`. -/
def all57Covered : Bool :=
  weakleyProfiles57.all fun p =>
    (p.1 == 3 || p.1 == 5 || p.1 == 9 || p.1 == 15 || p.1 == 19 || p.1 == 65 || p.1 == 119 || p.1 == 435) ||
    (kongSmall9 ++ kongLarge40).any (fun t => t.1 == p.1 && t.2.1 == p.2.1 && t.2.2.1 == p.2.2)

private theorem all57Covered_ok : all57Covered = true := by decide

/-! ## Step 3: Independence of order 38 (`(19, 11, 11)`) -/

/-- Independence of a shifted integer queen list `Q`: all rows, columns, differences, and sums are distinct. -/
def IndependentI (Q : List (Int × Int)) : Prop :=
  (Q.map Prod.fst).Nodup ∧
  (Q.map Prod.snd).Nodup ∧
  (Q.map (fun q => q.2 - q.1)).Nodup ∧
  (Q.map (fun q => q.1 + q.2)).Nodup

private theorem nodup_shifted19 : (shiftedCoords 19).Nodup := by decide
private theorem nodup_diffs38 : (groupDiffs (19 - 11) ++ groupDiffs (19 + 11)).Nodup := by decide
private theorem nodup_sums38 :
    (groupSums (19 - 11) ++ [extraSum 19 11 (19 - 11)] ++
     groupSums (19 + 11) ++ [extraSum 19 11 (19 + 11)]).Nodup := by decide

/-- Any placement realizing Weakley's profile `(19, 11, 11)` (`n = 38`) is independent. -/
theorem profile38_independent (Q : List (Int × Int)) (hP : WeakleyProfile 19 11 11 Q) :
    IndependentI Q :=
  ⟨hP.permX.nodup_iff.mpr nodup_shifted19,
   hP.permY.nodup_iff.mpr nodup_shifted19,
   hP.permT.nodup_iff.mpr nodup_diffs38,
   hP.permS.nodup_iff.mpr nodup_sums38⟩

/-! ## Step 4: Main finite monochromatic elimination theorem -/

private theorem profile19_unique (e d : Nat) (h : (19, e, d) ∈ weakleyProfiles57) :
    e = 11 ∧ d = 11 := by
  have hall : weakleyProfiles57.all (fun p => if p.1 == 19 then p.2.1 == 11 && p.2.2 == 11 else true) = true := by
    decide
  have h1 := List.all_eq_true.mp hall (19, e, d) h
  simpa using h1

private theorem profile435_unique (e d : Nat) (h : (435, e, d) ∈ weakleyProfiles57) :
    e = 251 ∧ d = 309 := by
  have hall : weakleyProfiles57.all (fun p => if p.1 == 435 then p.2.1 == 251 && p.2.2 == 309 else true) = true := by
    decide
  have h1 := List.all_eq_true.mp hall (435, e, d) h
  simpa using h1

/-- **Section 3 Finite Monochromatic Elimination (`n ≤ 400000`)**:
if `n ≡ 2 (mod 4)`, `6 ≤ n ≤ 400000`, and `Q` realizes Weakley's profile `(n/2, e, d)`,
then either `n ∈ [6, 10, 18, 30, 130, 238]` or (`n = 38` and `Q` is independent). -/
theorem mono_finite_elim (n e d : Nat) (hn4 : n % 4 = 2) (hn6 : 6 ≤ n) (hn_hi : n ≤ 400000)
    (Q : List (Int × Int)) (hP : WeakleyProfile (n / 2) e d Q) :
    n ∈ [6, 10, 18, 30, 130, 238] ∨ (n = 38 ∧ IndependentI Q) := by
  have hmem := weakley_dioph_enum (n / 2) e d (by omega) (by omega) hP.hk_odd
    hP.he_lo hP.he_hi hP.he_odd hP.hd_lo hP.hd_hi hP.hd_odd hP.dioph
  have hcov := List.all_eq_true.mp all57Covered_ok (n / 2, e, d) hmem
  simp only [Bool.or_eq_true, beq_iff_eq] at hcov
  rcases hcov with (((((((h3 | h5) | h9) | h15) | h19) | h65) | h119) | h435) | hkong
  · left; have : n = 6 := by omega
    subst this; simp
  · left; have : n = 10 := by omega
    subst this; simp
  · left; have : n = 18 := by omega
    subst this; simp
  · left; have : n = 30 := by omega
    subst this; simp
  · right
    have hn38 : n = 38 := by omega
    refine ⟨hn38, ?_⟩
    rw [h19] at hP hmem
    obtain ⟨rfl, rfl⟩ := profile19_unique e d hmem
    exact profile38_independent Q hP
  · left; have : n = 130 := by omega
    subst this; simp
  · left; have : n = 238 := by omega
    subst this; simp
  · exfalso
    rw [h435] at hP hmem
    obtain ⟨rfl, rfl⟩ := profile435_unique e d hmem
    exact q870_excludes Q hP
  · exfalso
    obtain ⟨t, ht, hteq⟩ := List.any_eq_true.mp hkong
    simp only [Bool.and_eq_true, beq_iff_eq] at hteq
    rcases t with ⟨tk, te, td, tc, tH, te1, te2⟩
    simp only at hteq
    rcases hteq with ⟨⟨hk_eq, he_eq⟩, hd_eq⟩
    have hchk : kongCheckProfile tk te td tc tH te1 te2 = true :=
      kong_all_49_ok (tk, te, td, tc, tH, te1, te2) ht
    rw [hk_eq, he_eq, hd_eq] at hchk
    exact kong_weight_excludes (n / 2) e d tc tH te1 te2 hchk Q hP

end HalfBound.MonoFinite
