import OMAStatements.S_oeis_a357315
import Mathlib

/-! # Exact classification of the squarefree-neighbor sequence A357315

Juri-Stepan Gerasimov proposed finiteness in the OEIS. Amiram Eldar supplied
the last listed term. Giovanni Resta checked that any further term exceeds
20 million. Sai-yr proved finiteness using two prime squares and CRT in
open-math-agents PR 7132. We use that observation, bound the second missing
prime using the primorial, and certify both directions of the exact list.

https://oeis.org/A357315
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7132
-/

namespace SquarefreeNeighbors

/-- The 69 terms tabulated by OEIS, in increasing order. -/
def known : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 30, 32, 36, 42, 44, 48, 50, 52, 54, 56, 62, 64, 66, 70, 72, 78, 84, 90, 96, 126, 132, 140, 144, 150, 156, 168, 180, 198, 210, 216, 228, 240, 246, 264, 270, 360, 378, 390, 414, 420, 450, 510, 546, 630, 780, 840, 1230, 1470, 1680, 5250]

end SquarefreeNeighbors

/-! Sai-yr's proof of finiteness (open-math-agents PR #7132) uses the CRT with
two primes not dividing m. We use the same observation, then bound the second
missing prime directly by the growth of the primorial. -/
namespace SquarefreeNeighbors
open OMA.S_oeis_a357315 Finset

theorem crt_bound {m u v : ℕ} (hm : m∈terms) (hu : u.Prime) (hv : v.Prime)
    (huv : u≠v) (hun : ¬u∣m) (hvn : ¬v∣m) : m < (u*v)^2 := by
  let M := u^2 * v^2
  have hM : 0<M := Nat.mul_pos (pow_pos hu.pos _) (pow_pos hv.pos _)
  let : NeZero M := ⟨hM.ne'⟩
  have hc : m.Coprime M := (hu.coprime_pow_of_not_dvd hun).mul_right (hv.coprime_pow_of_not_dvd hvn)
  let pair := Nat.chineseRemainder (Nat.coprime_pow_primes 2 2 hu hv huv) 1 (v^2-1)
  let k := ((m:ZMod M)⁻¹ * (pair.val:ZMod M)).val
  have hmk : m*k ≡ pair.val [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul]
    simp only [k,ZMod.natCast_zmod_val,←mul_assoc,ZMod.coe_mul_inv_eq_one _ hc,one_mul]
  have ha := (hmk.of_dvd (dvd_mul_right (u^2) (v^2))).trans pair.property.1
  have hb := (hmk.of_dvd (dvd_mul_left (v^2) (u^2))).trans pair.property.2
  have h1 : 1 < u^2 := one_lt_pow₀ hu.one_lt (by decide)
  have h2 : 1 < v^2 := one_lt_pow₀ hv.one_lt (by decide)
  have hk : 0<k := by
    by_contra! h
    have hz : k=0 := by omega
    simp [hz,Nat.ModEq,Nat.mod_eq_of_lt h1] at ha
  by_contra! hge
  have hlt : k< m := (ZMod.val_lt _).trans_le (by simpa [M,mul_pow] using hge)
  rcases hm.2 k hk hlt with hs | hs
  · apply Nat.squarefree_iff_prime_squarefree.mp hs u hu
    simpa [sq] using (Nat.modEq_iff_dvd' (Nat.mul_pos hm.1 hk)).mp ha.symm
  · apply Nat.squarefree_iff_prime_squarefree.mp hs v hv
    have hh := hb.add_right 1
    rw [Nat.sub_add_cancel h2.le] at hh
    simpa [sq] using Nat.modEq_zero_iff_dvd.mp (hh.trans (dvd_refl (v^2)).modEq_zero_nat)

private theorem large_primorial (n : ℕ) (hn : 31≤n) : (2*n+2)^5 ≤ primorial n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n<64
    · have low : 128^5 ≤ primorial 31 := by decide +kernel
      exact (Nat.pow_le_pow_left (by omega : 2*n+2≤128) 5).trans (low.trans (primorial_mono hn))
    · let t := n/2
      have ht : 32≤t := by dsimp [t]; omega
      have htn : t<n := by dsimp [t]; omega
      obtain ⟨p,hp,htp,hpn⟩ := Nat.exists_prime_lt_and_le_two_mul t (by omega)
      have hp' : p≤n := by dsimp [t] at hpn; omega
      have hnot : p ∉ Nat.primesLE t := fun hm => (not_le_of_gt htp) (Nat.mem_primesLE.mp hm).1
      have hd : p*primorial t ∣ primorial n := by
        rw [primorial_eq_prod_primesLE,primorial_eq_prod_primesLE,
          ←Finset.prod_insert (f:=fun x : ℕ => x) hnot]
        apply Finset.prod_dvd_prod_of_subset
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact Nat.mem_primesLE.mpr ⟨hp',hp⟩
        · exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hq).1.trans htn.le,(Nat.mem_primesLE.mp hq).2⟩
      have hstep : 2*n+2≤2*(2*t+2) := by dsimp [t]; omega
      calc
        _ ≤ (2*(2*t+2))^5 := Nat.pow_le_pow_left hstep _
        _ = 32*(2*t+2)^5 := by ring
        _ ≤ p*primorial t := Nat.mul_le_mul (by omega) (ih t htn (by omega))
        _ ≤ primorial n := Nat.le_of_dvd (primorial_pos _) hd

private theorem some_missing (m c : ℕ) (hm : 0< m) : ∃ p, p.Prime ∧ c<p ∧ ¬p∣m := by
  obtain ⟨p,hle,hp⟩ := Nat.exists_infinite_primes (m+c+1)
  exact ⟨p,hp,by omega,fun h => by have := Nat.le_of_dvd hm h; omega⟩

/-- Before the second missing prime v all primes, except u, divide m. -/
theorem finite_shape {m : ℕ} (hm : m∈terms) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u<v ∧ v≤31 ∧ ¬u∣m ∧ ¬v∣m ∧
      m<(u*v)^2 ∧ (primorial (v-1))/u ∣ m := by
  classical
  let hu := some_missing m 0 hm.1
  let u := Nat.find hu
  have hus := Nat.find_spec hu
  change u.Prime ∧ 0<u ∧ ¬u∣m at hus
  let hv := some_missing m u hm.1
  let v := Nat.find hv
  have hvs := Nat.find_spec hv
  change v.Prime ∧ u<v ∧ ¬v∣m at hvs
  have ha : ∀ p∈Nat.primesLE (v-1), p≠u → p∣m := by
    intro p hpm hne
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hpm
    by_contra hmiss
    have huh : u≤p := Nat.find_min' hu ⟨hp,hp.pos,hmiss⟩
    have hvh : v≤p := Nat.find_min' hv ⟨hp,by omega,hmiss⟩
    omega
  have hum : u∈Nat.primesLE (v-1) := Nat.mem_primesLE.mpr ⟨by omega,hus.1⟩
  let d := (∏ p ∈ (Nat.primesLE (v-1)).erase u, p)
  have hd : d∣m := Finset.prod_primes_dvd m
    (fun p h => Nat.prime_iff.mp (Nat.mem_primesLE.mp (Finset.mem_erase.mp h).2).2)
    (fun p h => ha p (Finset.mem_erase.mp h).2 (Finset.mem_erase.mp h).1)
  have he : u*d=primorial (v-1) := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.mul_prod_erase _ (fun x : ℕ => x) hum
  have hcap := crt_bound hm hus.1 hvs.1 hvs.2.1.ne hus.2.2 hvs.2.2
  have hv31 : v≤31 := by
    by_contra! hlarge
    have hlow := large_primorial (v-1) (by omega)
    have hvpow : v^5 ≤ primorial (v-1) :=
      (Nat.pow_le_pow_left (by omega : v≤2*(v-1)+2) 5).trans hlow
    have humul : u*d ≤ v*m := Nat.mul_le_mul hvs.2.1.le (Nat.le_of_dvd hm.1 hd)
    have hbound : v*m < v*(v*v)^2 := Nat.mul_lt_mul_of_pos_left
      (hcap.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_right v hvs.2.1.le) 2)) hvs.1.pos
    rw [←he] at hvpow
    nlinarith only [hvpow,humul,hbound]
  refine ⟨u,v,hus.1,hvs.1,hvs.2.1,hv31,hus.2.2,hvs.2.2,hcap,?_⟩
  simpa [←he, Nat.mul_div_cancel_left _ hus.2.1] using hd

end SquarefreeNeighbors

namespace SquarefreeNeighbors
open OMA.S_oeis_a357315

private def choices (u v : ℕ) : List ℕ :=
  let d := primorial (v-1) / u
  (((List.range (((u*v)^2-1)/d+1)).map (d*·)).filter fun m =>
    decide (0< m) && m%u != 0 && m%v != 0)

def bucket (v : ℕ) : List ℕ :=
  ((List.range v).filter (fun u => decide u.Prime)).flatMap (choices · v)

theorem located {m : ℕ} (hm : m∈terms) :
    ∃ v ∈ ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ), m∈bucket v := by
  obtain ⟨u,v,hu,hv,huv,h31,hum,hvm,hcap,hd⟩ := finite_shape hm
  have small : ∀ j : Fin 32, j.val.Prime → j.val∈([2,3,5,7,11,13,17,19,23,29,31] : List ℕ) := by
    decide +kernel
  refine ⟨v,small ⟨v,by omega⟩ hv,List.mem_flatMap.mpr ⟨u,?_,?_⟩⟩
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr huv,decide_eq_true hu⟩
  · let d := primorial (v-1)/u
    change d∣m at hd
    have hdpos := Nat.pos_of_dvd_of_pos hd hm.1
    obtain ⟨j,hj⟩ := hd
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_map.mpr
      refine ⟨j,List.mem_range.mpr ?_,hj.symm⟩
      change j < ((u*v)^2-1)/d+1
      apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le hdpos).mpr
      rw [Nat.mul_comm,←hj]
      omega
    · simp [hm.1,show m%u≠0 from fun h => hum (Nat.dvd_of_mod_eq_zero h),
        show m%v≠0 from fun h => hvm (Nat.dvd_of_mod_eq_zero h)]

private def rejects (m : ℕ) (r : ℕ × ℕ × ℕ) : Prop :=
  0<r.1 ∧ r.1< m ∧ 1<r.2.1 ∧ 1<r.2.2 ∧
    r.2.1*r.2.1 ∣ m*r.1-1 ∧ r.2.2*r.2.2 ∣ m*r.1+1

private instance (m r) : Decidable (rejects m r) := by unfold rejects; infer_instance

private theorem inadmissible {m r} (h : rejects m r) (hm : m∈terms) : False := by
  rcases h with ⟨hk,hkm,hp,hq,h1,h2⟩
  rcases hm.2 _ hk hkm with hm|hm
  · have := Nat.isUnit_iff.mp (hm _ h1)
    omega
  · have := Nat.isUnit_iff.mp (hm _ h2)
    omega

/-- Read a square-factor witness for each candidate outside the displayed list. -/
def validate : List ℕ → List (ℕ × ℕ × ℕ) → Bool
  | [], rows => rows.isEmpty
  | m::ms, rows =>
    if known.contains m then validate ms rows else
      match rows with
      | [] => false
      | r::rs => decide (rejects m r) && validate ms rs

theorem validate_sound (ms : List ℕ) (rs : List (ℕ × ℕ × ℕ)) (hv : validate ms rs = true)
    {m : ℕ} (hm : m∈terms) (hmem : m∈ms) : m∈known := by
  induction ms generalizing rs with
  | nil => simp at hmem
  | cons a ms ih =>
    by_cases ha : a∈known
    · have hh : known.contains a = true := by simpa using ha
      simp only [validate,hh,if_true] at hv
      rcases List.mem_cons.mp hmem with rfl|hmem
      · exact ha
      · exact ih rs hv hmem
    · have hh : known.contains a = false := by simpa using ha
      cases rs with
      | nil => simp [validate,ha] at hv
      | cons r rs =>
        simp only [validate,hh,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at hv
        rcases List.mem_cons.mp hmem with rfl|hmem
        · exact (inadmissible hv.1 hm).elim
        · exact ih rs hv.2 hmem

end SquarefreeNeighbors

namespace SquarefreeNeighbors

private def rows2 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem audit2 : validate (bucket 2) rows2 = true := by decide +kernel

private def rows3 : List (ℕ × ℕ × ℕ) := [(5,3,2),
  (2,5,3),
  (1,2,3),
  (1,3,2),
  (7,2,3),
  (5,2,3),
  (13,2,3),
  (11,2,3),
  (17,3,2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem audit3 : validate (bucket 3) rows3 = true := by decide +kernel

private def rows5 : List (ℕ × ℕ × ℕ) := [(9,11,2),
  (3,7,2),
  (9,5,2),
  (1,5,2),
  (43,5,2),
  (23,2,5),
  (21,2,5),
  (3,11,2),
  (27,2,5),
  (7,5,2),
  (1,7,2),
  (1,5,3),
  (17,5,3),
  (5,13,3),
  (23,3,5),
  (19,3,5),
  (11,7,3),
  (7,5,3),
  (13,31,3),
  (20,7,3),
  (46,3,7),
  (16,5,3),
  (23,17,3),
  (22,17,3),
  (9,13,11),
  (37,5,3),
  (56,3,5),
  (4,3,5),
  (52,3,5),
  (30,7,59),
  (53,13,3),
  (2,3,7),
  (40,3,11),
  (67,5,3),
  (28,11,3),
  (41,5,13),
  (22,3,5),
  (22,13,3),
  (88,3,5),
  (10,7,3),
  (44,5,3),
  (16,19,3),
  (23,3,7),
  (11,5,3),
  (8,5,3),
  (74,3,5),
  (58,3,5),
  (32,3,5),
  (11,17,3),
  (55,7,3),
  (74,3,7),
  (94,3,5),
  (38,5,3),
  (44,3,7),
  (28,3,5),
  (2,3,5),
  (13,3,11),
  (57,5,17),
  (26,3,5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem audit5 : validate (bucket 5) rows5 = true := by decide +kernel

private def rows7 : List (ℕ × ℕ × ℕ) := [(37,2,7),
  (17,7,2),
  (53,7,2),
  (79,7,2),
  (69,31,2),
  (38,7,3),
  (19,7,3),
  (73,3,7),
  (94,7,3),
  (124,3,7),
  (31,3,11),
  (1,13,3),
  (8,7,3),
  (184,7,3),
  (47,7,3),
  (111,7,11),
  (59,7,3),
  (62,3,7),
  (12,7,59),
  (16,3,11),
  (47,3,13),
  (212,7,3),
  (69,7,11),
  (4,7,3),
  (92,7,3),
  (43,17,3),
  (41,17,3),
  (107,3,23),
  (37,7,5),
  (93,11,7),
  (59,5,31),
  (109,13,7),
  (62,11,7),
  (20,7,59),
  (54,11,7),
  (147,13,5),
  (92,7,137),
  (17,7,5),
  (136,11,5),
  (53,11,5),
  (68,7,137),
  (3,13,11),
  (98,13,5),
  (102,23,7),
  (79,7,157),
  (43,11,5),
  (31,11,7),
  (97,7,5),
  (10,7,59),
  (19,5,31),
  (161,5,11),
  (27,11,7),
  (239,5,7),
  (206,5,29),
  (152,7,11),
  (46,7,137),
  (290,13,11),
  (332,7,5),
  (327,5,7),
  (279,5,13),
  (134,7,11),
  (68,11,5),
  (52,7,157),
  (159,7,5),
  (172,7,5),
  (112,5,17),
  (164,7,5),
  (124,13,7),
  (236,7,353),
  (46,11,17),
  (34,7,137),
  (18,11,7),
  (416,101,5),
  (49,13,5),
  (57,7,5),
  (204,5,7),
  (79,7,5),
  (51,23,7),
  (18,7,5),
  (51,11,5),
  (440,7,23),
  (206,7,11),
  (187,5,7),
  (19,5,17),
  (186,5,13),
  (92,5,7),
  (319,17,7),
  (5,7,59),
  (487,7,5),
  (78,7,5),
  (299,113,5),
  (443,5,23),
  (131,7,11),
  (87,13,7),
  (198,5,31),
  (259,19,13),
  (240,7,431),
  (123,7,11),
  (103,5,29),
  (76,7,11),
  (23,7,137),
  (58,5,7),
  (333,7,5),
  (489,5,7),
  (1,13,11),
  (145,13,11),
  (47,5,7),
  (166,7,5),
  (449,7,5),
  (152,5,43),
  (4,5,7),
  (154,41,5),
  (67,7,11),
  (34,23,7),
  (34,11,5),
  (158,17,107),
  (26,7,157),
  (81,7,5),
  (300,7,17),
  (221,29,7),
  (86,7,5),
  (56,5,17),
  (274,7,11),
  (116,17,5),
  (324,13,5),
  (82,7,5),
  (202,5,127),
  (62,13,7),
  (118,7,353),
  (52,7,5),
  (23,11,17),
  (355,7,11),
  (359,23,5),
  (336,13,11),
  (17,7,137),
  (9,11,7),
  (108,5,7),
  (208,101,5),
  (6,5,23),
  (194,11,7),
  (365,13,23),
  (192,11,7),
  (432,149,5),
  (102,5,7),
  (68,11,7),
  (361,7,23),
  (173,5,127),
  (26,11,5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem audit7 : validate (bucket 7) rows7 = true := by decide +kernel

private def rows11 : List (ℕ × ℕ × ℕ) := [(53,2,11),
  (113,37,2),
  (271,3,13),
  (197,3,19),
  (101,11,3),
  (256,23,3),
  (167,29,3),
  (514,3,127),
  (121,79,29),
  (112,13,5),
  (96,13,5),
  (84,13,5),
  (56,13,5),
  (48,13,5),
  (42,13,5),
  (209,5,13),
  (246,5,11),
  (187,5,13),
  (32,13,5),
  (61,5,11),
  (28,13,5),
  (403,5,11),
  (164,5,11),
  (24,13,5),
  (257,5,11),
  (338,5,11),
  (21,13,5),
  (149,13,29),
  (123,5,11),
  (128,19,13),
  (178,17,13),
  (430,41,11),
  (108,5,11),
  (16,13,5),
  (354,37,5),
  (307,19,5),
  (519,17,11),
  (14,13,5),
  (228,23,5),
  (447,11,5),
  (988,23,11),
  (224,103,5),
  (82,5,11),
  (12,13,5),
  (196,23,5),
  (1341,5,73),
  (83,13,5),
  (23,5,11),
  (169,5,11),
  (794,11,5),
  (74,19,13),
  (559,5,17),
  (421,5,11),
  (325,19,17),
  (107,137,5),
  (122,13,11),
  (58,7,59),
  (29,7,59),
  (290,11,19),
  (387,7,431),
  (344,7,431),
  (325,17,11),
  (145,11,19),
  (37,7,11),
  (258,7,431),
  (116,11,19),
  (360,7,17),
  (4,7,59),
  (226,7,11),
  (761,11,193),
  (953,7,11),
  (648,13,7),
  (172,7,431),
  (23,7,11),
  (586,97,11),
  (602,41,11),
  (243,7,17),
  (144,7,431),
  (216,7,17),
  (249,37,17),
  (236,7,13),
  (129,7,431),
  (58,11,19),
  (432,13,7),
  (692,7,1039),
  (176,7,23),
  (180,7,17),
  (431,7,11),
  (2,7,59),
  (188,7,13),
  (113,7,11),
  (1199,29,7),
  (515,29,7),
  (1557,79,7),
  (95,17,11),
  (442,7,19),
  (324,13,7),
  (166,37,17),
  (58,13,11),
  (86,7,431),
  (193,13,23),
  (412,11,23),
  (159,7,19),
  (293,97,11),
  (301,41,11),
  (803,13,7),
  (502,71,13),
  (120,7,17),
  (1108,37,29),
  (138,37,17),
  (269,11,7),
  (72,7,431),
  (1357,7,19),
  (590,11,7),
  (108,7,17),
  (1473,11,7),
  (778,11,29),
  (118,7,13),
  (65,17,11),
  (677,7,19),
  (708,13,17),
  (29,11,19),
  (349,7,23),
  (216,13,7),
  (65,31,7),
  (346,7,1039),
  (88,7,23),
  (1184,17,13),
  (90,7,17),
  (33,61,59),
  (774,13,11),
  (60,7,11),
  (1652,13,41),
  (273,19,17),
  (1,7,59),
  (362,7,11),
  (94,7,13),
  (81,7,17),
  (722,11,7),
  (936,17,23),
  (992,7,17),
  (375,13,7),
  (878,61,7),
  (813,61,11),
  (48,7,431),
  (860,11,7),
  (44,19,7),
  (221,7,19),
  (72,7,17),
  (162,13,7),
  (1119,11,7),
  (83,37,17),
  (296,17,11),
  (567,59,17),
  (29,13,11),
  (43,7,431),
  (20,11,19),
  (116,11,7),
  (206,11,23),
  (432,11,7),
  (888,7,1999),
  (379,11,13),
  (958,37,13),
  (144,13,7),
  (206,29,7),
  (733,29,7),
  (188,7,941),
  (638,41,37),
  (75,7,19),
  (251,71,13),
  (60,7,17),
  (201,17,7),
  (554,37,29),
  (69,37,17),
  (143,7,17),
  (948,17,7),
  (1213,7,89),
  (307,7,13),
  (36,7,431),
  (146,19,29),
  (1879,7,11),
  (388,13,17),
  (295,11,7),
  (71,7,11),
  (54,7,17),
  (234,7,11),
  (1250,7,31),
  (1435,13,17),
  (482,47,13),
  (389,11,29),
  (59,7,13),
  (634,7,1901),
  (408,7,11),
  (519,79,7),
  (73,13,23),
  (354,13,17),
  (161,19,17),
  (2125,7,41)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem audit11 : validate (bucket 11) rows11 = true := by decide +kernel

private def rows13 : List (ℕ × ℕ × ℕ) := [(146,3,17),
  (298,5,61),
  (149,5,61),
  (666,5,19),
  (687,5,17),
  (333,5,19),
  (1161,13,5),
  (1544,13,5),
  (222,5,19),
  (327,61,59),
  (262,19,7),
  (109,61,59),
  (131,19,7),
  (545,13,19),
  (419,7,13),
  (106,7,23),
  (2481,13,7),
  (1199,17,7),
  (723,7,31),
  (1361,7,17),
  (2304,7,29),
  (53,7,23),
  (635,7,13),
  (1920,7,29),
  (1004,7,13),
  (1728,7,29),
  (545,17,7),
  (1137,17,7),
  (1048,7,43),
  (109,13,19),
  (897,19,17),
  (559,41,11),
  (1269,59,17),
  (2018,29,41),
  (2155,17,11),
  (1294,13,11),
  (299,19,17),
  (2335,23,2801),
  (2543,11,13),
  (2274,11,23),
  (1416,13,41),
  (1009,29,41),
  (1933,13,47),
  (195,19,17),
  (1121,13,41),
  (423,59,17),
  (647,13,11),
  (1831,13,23),
  (862,17,11),
  (5450,11,23),
  (1990,11,13),
  (5600,19,149),
  (2927,17,47),
  (1137,11,23),
  (1371,199,73),
  (708,13,41),
  (934,23,2801),
  (920,13,17),
  (3678,139,17),
  (78,41,11),
  (857,13,11),
  (820,13,17),
  (243,59,17),
  (2056,17,73),
  (871,83,11),
  (2850,13,23),
  (4073,29,11),
  (423,11,37),
  (758,11,23),
  (2036,11,17),
  (472,13,41),
  (2718,17,13),
  (456,13,41),
  (431,17,11),
  (673,11,31),
  (2725,11,23),
  (2452,139,17),
  (995,11,13),
  (226,23,29),
  (2800,19,149),
  (65,19,17),
  (2475,17,29),
  (1614,23,17),
  (1355,11,29),
  (3957,11,17),
  (5075,17,11),
  (1900,13,23),
  (354,13,41),
  (3338,37,47),
  (467,23,2801),
  (141,59,17),
  (460,13,17),
  (1795,11,17),
  (1839,139,17),
  (2240,19,149),
  (39,41,11),
  (967,11,13),
  (796,13,31),
  (1084,11,29),
  (410,13,17),
  (1978,11,17),
  (1142,13,107),
  (1500,13,23),
  (1028,17,73),
  (1622,11,31)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem audit13 : validate (bucket 13) rows13 = true := by decide +kernel

private def rows17 : List (ℕ × ℕ × ℕ) := [(1929,19,5),
  (167,7,17),
  (2117,7,31),
  (467,19,7),
  (258,41,11),
  (129,41,11),
  (86,41,11),
  (1448,11,19),
  (69,19,17),
  (43,41,11),
  (469,83,11),
  (724,11,19),
  (3951,41,107),
  (1018,67,11),
  (2500,17,41),
  (1011,17,13),
  (3209,59,71),
  (337,17,13),
  (6634,13,19),
  (3150,17,29),
  (2625,17,29),
  (633,41,31),
  (3317,13,19),
  (1750,17,29),
  (1575,17,29),
  (4532,17,13),
  (2907,67,23),
  (1125,17,29),
  (1050,17,29),
  (4344,17,12671),
  (875,17,29),
  (1592,47,13),
  (1411,61,13),
  (211,41,31)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem audit17 : validate (bucket 17) rows17 = true := by decide +kernel

private def rows19 : List (ℕ × ℕ × ℕ) := [(1660,61,13),
  (3217,23,29),
  (2063,337,149),
  (9474,17,19)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem audit19 : validate (bucket 19) rows19 = true := by decide +kernel

private def rows23 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem audit23 : validate (bucket 23) rows23 = true := by decide +kernel

private def rows29 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem audit29 : validate (bucket 29) rows29 = true := by decide +kernel

private def rows31 : List (ℕ × ℕ × ℕ) := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem audit31 : validate (bucket 31) rows31 = true := by decide +kernel

theorem mem_known_of_admissible {m : ℕ} (hm : m ∈ OMA.S_oeis_a357315.terms) : m ∈ known := by
  obtain ⟨v, hv, hmem⟩ := located hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact validate_sound _ _ audit2 hm hmem
  · exact validate_sound _ _ audit3 hm hmem
  · exact validate_sound _ _ audit5 hm hmem
  · exact validate_sound _ _ audit7 hm hmem
  · exact validate_sound _ _ audit11 hm hmem
  · exact validate_sound _ _ audit13 hm hmem
  · exact validate_sound _ _ audit17 hm hmem
  · exact validate_sound _ _ audit19 hm hmem
  · exact validate_sound _ _ audit23 hm hmem
  · exact validate_sound _ _ audit29 hm hmem
  · exact validate_sound _ _ audit31 hm hmem

end SquarefreeNeighbors

namespace SquarefreeNeighbors

/-- Check a Boolean predicate throughout a half-open interval. -/
def every (f : ℕ → Bool) (start len : ℕ) : Bool :=
  (List.range len).all fun i => f (start+i)

def Holds (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → f j = true

theorem holds_of_every {f : ℕ → Bool} {lo hi : ℕ} (h : every f lo (hi-lo) = true) :
    Holds f lo hi := by
  intro i hlo hhi
  have hmem : i-lo ∈ List.range (hi-lo) := List.mem_range.mpr (by omega)
  have := List.all_eq_true.mp h (i-lo) hmem
  simpa [show lo + (i-lo) = i by omega] using this

theorem holds_join {f : ℕ → Bool} {lo mid hi : ℕ} (a : Holds f lo mid)
    (b : Holds f mid hi) : Holds f lo hi := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact a i hlo h
  · exact b i (by omega) hhi

def covers (c p : ℕ) : Bool := decide (1 < p.gcd c) && !(c % (p*p) == 0)

def test (c n : ℕ) : Bool := (n / n.gcd c).gcd c == 1

/-- The finite certificate says that c includes every small prime to exactly
the first power. Removing gcd(n,c) strips it once before the second gcd. -/
theorem squarefree_of_test {n c cap : ℕ} (hc : Holds (covers c) 2 (cap+1))
    (hn : 0 < n) (hl : n ≤ cap^2) (ht : test c n = true) : Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hs
  have hpp : p*p ≤ n := Nat.le_of_dvd hn hs
  have hpl : p ≤ cap := by nlinarith
  have h := hc p hp.two_le (by omega)
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h
  have hpC : p ∣ c := by
    by_contra H
    exact (Nat.ne_of_gt h.1) (hp.coprime_iff_not_dvd.mpr H)
  have hnot : ¬p ∣ n / n.gcd c := by
    intro h
    exact hp.not_dvd_one ((beq_iff_eq.mp ht : (n / n.gcd c).gcd c = 1) ▸ Nat.dvd_gcd h hpC)
  have hcop : (p*p).Coprime (n / n.gcd c) :=
    (hp.coprime_iff_not_dvd.mpr hnot).mul_left (hp.coprime_iff_not_dvd.mpr hnot)
  have hh : p*p ∣ n / n.gcd c * n.gcd c := by
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left n c)]
  have hd := hcop.dvd_of_dvd_mul_left hh
  exact h.2 (Nat.mod_eq_zero_of_dvd (hd.trans (Nat.gcd_dvd_right ..)))

end SquarefreeNeighbors

namespace SquarefreeNeighbors.PositiveData


/-- Product of the primes up to 5250. Only its checked gcd and square-divisor
properties are used in proving the numerical rows. -/
def c : ℕ := 0x878a18852105a9d83d33a4ace6c701350734ecccf4080a1d1c801bba60b19636de47457a9f262fa43d338771e08f05bc36b49c3d7638d69503216c3374052050a1eebacb0a4fd5e7bbd3956aa1ac088ba30de3e00e88dd5162e97b00eaba0b373a64b27c6cf4617eda00da6a16cd3bf13f0396c886bfee85e59ad1e9e62ef2f3ae22a9857c021629448eb3b37631563b75a1700bda253ce4f72bd579e0c6ba5e207e8f7cd7285811dec5ce5dbbe1a6a273a693498281fcb7e92fc625a4afa80da359bc194b58c861f01236741abb4c92712783268d00b1b000fc71ce6ba234e601aa58570713297a758862509a830306e63216bb6fa675d49d64d3f17748f597b057172c4ca53a9661223563ebdfdaf652d9c449d818d23695827b4e9004318976c5e03123fd7a9af733b7e5ec5636dce00bab5c8d9be1265bad01c94ac2d71a3fa1359b19447e39bbaa644382aac90b7d893f41cda025c4a44f33b80a0be0425801bd1f700595956b534648305e4be559d8920bdc55601e06caaec21649771c2912a11f5edce48ee8f2799b79a9a6910df310d7a2915203aa5e01ab660af03b02c515649c49111f416dbed9c176befb441b75dfeb352b27a63d54c4d38da1b8a3e4a989669ae2a542caad27f4f7db6ca72c5ead13db0ff53dcceee309eea8db9680d02c9b3ba04c64446b74679456cd569afafdd8a86c955064c2af1de195d9572958767596b067cc5b49529162a17c28b1b3311f81e873fcfeb71c763896fc48a3efc086036e4fee10fa6db9c929de020ec5321041bca8eed6a4d77fa3a1e9f03d916096f48e5c97d81c67fdb9a819e458202d464c77066ee708e335da1f2a930cc7c58557b39d62da05e32d4a730141cacdfaa72305faa0f1f8c222a94bc933f79730c376e9625edf10522c136e36f6686412709329eec520c54380ac80129551236ca9da43c5cccc470541cb8596791c86f9ea0168fcd34b8d9fc9eb85bfaf69ea19645fb1bcc4a4349ec3dfa2bfe2a7e9c92ed99c15b145af507f96f288b11da3623e81cd848f2b83373a6394a375b20c889f35f8179c39e663dfad1e436e9fe43b911e2584e38696cbabb7103c3de441b7b468d0e288b7526f6a25d99a2807eae635d63321b6d5c44ef64bdf0ba70db5165eb3642e4b844c3f3ec9250030892c6f1d003b79921ec5577a2ad1f4553d0584139c98f3e776de2b9275330cb6a9107ac887183518229e5a33e291377e7dd692fd3c7057e69a2534f3cb95820f1e47f8be1bf140f3a2da88802c0a404be9ec413c03720ee9587e44e91d2bb6be

def neighbors (m k : ℕ) : Bool := test c (m*k-1) || test c (m*k+1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_2 : Holds (covers c) 2 98 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_98 : Holds (covers c) 98 194 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_194 : Holds (covers c) 194 290 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_290 : Holds (covers c) 290 386 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_386 : Holds (covers c) 386 482 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_482 : Holds (covers c) 482 578 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_578 : Holds (covers c) 578 674 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_674 : Holds (covers c) 674 770 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_770 : Holds (covers c) 770 866 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_866 : Holds (covers c) 866 962 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_962 : Holds (covers c) 962 1058 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_1058 : Holds (covers c) 1058 1154 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_1154 : Holds (covers c) 1154 1250 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_1250 : Holds (covers c) 1250 1346 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_1346 : Holds (covers c) 1346 1442 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_1442 : Holds (covers c) 1442 1538 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_1538 : Holds (covers c) 1538 1634 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_1634 : Holds (covers c) 1634 1730 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_1730 : Holds (covers c) 1730 1826 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_1826 : Holds (covers c) 1826 1922 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_1922 : Holds (covers c) 1922 2018 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_2018 : Holds (covers c) 2018 2114 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_2114 : Holds (covers c) 2114 2210 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_2210 : Holds (covers c) 2210 2306 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_2306 : Holds (covers c) 2306 2402 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_2402 : Holds (covers c) 2402 2498 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_2498 : Holds (covers c) 2498 2594 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_2594 : Holds (covers c) 2594 2690 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_2690 : Holds (covers c) 2690 2786 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_2786 : Holds (covers c) 2786 2882 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_2882 : Holds (covers c) 2882 2978 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_2978 : Holds (covers c) 2978 3074 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_3074 : Holds (covers c) 3074 3170 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_3170 : Holds (covers c) 3170 3266 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_3266 : Holds (covers c) 3266 3362 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_3362 : Holds (covers c) 3362 3458 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_3458 : Holds (covers c) 3458 3554 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_3554 : Holds (covers c) 3554 3650 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_3650 : Holds (covers c) 3650 3746 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_3746 : Holds (covers c) 3746 3842 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_3842 : Holds (covers c) 3842 3938 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_3938 : Holds (covers c) 3938 4034 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_4034 : Holds (covers c) 4034 4130 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_4130 : Holds (covers c) 4130 4226 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_4226 : Holds (covers c) 4226 4322 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_4322 : Holds (covers c) 4322 4418 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_4418 : Holds (covers c) 4418 4514 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_4514 : Holds (covers c) 4514 4610 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_4610 : Holds (covers c) 4610 4706 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_4706 : Holds (covers c) 4706 4802 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_4802 : Holds (covers c) 4802 4898 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_4898 : Holds (covers c) 4898 4994 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_4994 : Holds (covers c) 4994 5090 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_5090 : Holds (covers c) 5090 5186 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem covered_5186 : Holds (covers c) 5186 5251 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem covered : Holds (covers c) 2 5251 := (holds_join (holds_join (holds_join (holds_join (holds_join (holds_join covered_2 covered_98) (holds_join covered_194 covered_290)) (holds_join (holds_join covered_386 covered_482) (holds_join covered_578 covered_674))) (holds_join (holds_join (holds_join covered_770 covered_866) (holds_join covered_962 covered_1058)) (holds_join (holds_join covered_1154 covered_1250) (holds_join covered_1346 covered_1442)))) (holds_join (holds_join (holds_join (holds_join covered_1538 covered_1634) (holds_join covered_1730 covered_1826)) (holds_join (holds_join covered_1922 covered_2018) (holds_join covered_2114 covered_2210))) (holds_join (holds_join (holds_join covered_2306 covered_2402) (holds_join covered_2498 covered_2594)) (holds_join (holds_join covered_2690 covered_2786) (holds_join covered_2882 covered_2978))))) (holds_join (holds_join (holds_join (holds_join (holds_join covered_3074 covered_3170) (holds_join covered_3266 covered_3362)) (holds_join (holds_join covered_3458 covered_3554) (holds_join covered_3650 covered_3746))) (holds_join (holds_join (holds_join covered_3842 covered_3938) (holds_join covered_4034 covered_4130)) (holds_join (holds_join covered_4226 covered_4322) (holds_join covered_4418 covered_4514)))) (holds_join (holds_join (holds_join covered_4610 covered_4706) (holds_join covered_4802 covered_4898)) (holds_join (holds_join covered_4994 covered_5090) covered_5186))))


end SquarefreeNeighbors.PositiveData

namespace SquarefreeNeighbors.PositiveData


set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_1 : Holds (neighbors 1) 1 1 := by intro k h₁ h₂; omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_2_1 : Holds (neighbors 2) 1 2 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_2 : Holds (neighbors 2) 1 2 := row_2_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_3_1 : Holds (neighbors 3) 1 3 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_3 : Holds (neighbors 3) 1 3 := row_3_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_4_1 : Holds (neighbors 4) 1 4 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_4 : Holds (neighbors 4) 1 4 := row_4_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5_1 : Holds (neighbors 5) 1 5 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_5 : Holds (neighbors 5) 1 5 := row_5_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_6_1 : Holds (neighbors 6) 1 6 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_6 : Holds (neighbors 6) 1 6 := row_6_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_7_1 : Holds (neighbors 7) 1 7 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_7 : Holds (neighbors 7) 1 7 := row_7_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_8_1 : Holds (neighbors 8) 1 8 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_8 : Holds (neighbors 8) 1 8 := row_8_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_9_1 : Holds (neighbors 9) 1 9 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_9 : Holds (neighbors 9) 1 9 := row_9_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_10_1 : Holds (neighbors 10) 1 10 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_10 : Holds (neighbors 10) 1 10 := row_10_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_12_1 : Holds (neighbors 12) 1 12 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_12 : Holds (neighbors 12) 1 12 := row_12_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_14_1 : Holds (neighbors 14) 1 14 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_14 : Holds (neighbors 14) 1 14 := row_14_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_15_1 : Holds (neighbors 15) 1 15 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_15 : Holds (neighbors 15) 1 15 := row_15_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_16_1 : Holds (neighbors 16) 1 16 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_16 : Holds (neighbors 16) 1 16 := row_16_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_18_1 : Holds (neighbors 18) 1 18 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_18 : Holds (neighbors 18) 1 18 := row_18_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_20_1 : Holds (neighbors 20) 1 20 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_20 : Holds (neighbors 20) 1 20 := row_20_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_21_1 : Holds (neighbors 21) 1 21 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_21 : Holds (neighbors 21) 1 21 := row_21_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_22_1 : Holds (neighbors 22) 1 22 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_22 : Holds (neighbors 22) 1 22 := row_22_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_24_1 : Holds (neighbors 24) 1 24 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_24 : Holds (neighbors 24) 1 24 := row_24_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_30_1 : Holds (neighbors 30) 1 30 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_30 : Holds (neighbors 30) 1 30 := row_30_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_32_1 : Holds (neighbors 32) 1 32 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_32 : Holds (neighbors 32) 1 32 := row_32_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_36_1 : Holds (neighbors 36) 1 36 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_36 : Holds (neighbors 36) 1 36 := row_36_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_42_1 : Holds (neighbors 42) 1 42 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_42 : Holds (neighbors 42) 1 42 := row_42_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_44_1 : Holds (neighbors 44) 1 44 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_44 : Holds (neighbors 44) 1 44 := row_44_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_48_1 : Holds (neighbors 48) 1 48 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_48 : Holds (neighbors 48) 1 48 := row_48_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_50_1 : Holds (neighbors 50) 1 50 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_50 : Holds (neighbors 50) 1 50 := row_50_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_52_1 : Holds (neighbors 52) 1 52 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_52 : Holds (neighbors 52) 1 52 := row_52_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_54_1 : Holds (neighbors 54) 1 54 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_54 : Holds (neighbors 54) 1 54 := row_54_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_56_1 : Holds (neighbors 56) 1 56 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_56 : Holds (neighbors 56) 1 56 := row_56_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_62_1 : Holds (neighbors 62) 1 62 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_62 : Holds (neighbors 62) 1 62 := row_62_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_64_1 : Holds (neighbors 64) 1 64 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_64 : Holds (neighbors 64) 1 64 := row_64_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_66_1 : Holds (neighbors 66) 1 66 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_66 : Holds (neighbors 66) 1 66 := row_66_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_70_1 : Holds (neighbors 70) 1 70 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_70 : Holds (neighbors 70) 1 70 := row_70_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_72_1 : Holds (neighbors 72) 1 72 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_72 : Holds (neighbors 72) 1 72 := row_72_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_78_1 : Holds (neighbors 78) 1 78 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_78 : Holds (neighbors 78) 1 78 := row_78_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_84_1 : Holds (neighbors 84) 1 84 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_84 : Holds (neighbors 84) 1 84 := row_84_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_90_1 : Holds (neighbors 90) 1 90 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_90 : Holds (neighbors 90) 1 90 := row_90_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_96_1 : Holds (neighbors 96) 1 96 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_96 : Holds (neighbors 96) 1 96 := row_96_1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_126_1 : Holds (neighbors 126) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_126_97 : Holds (neighbors 126) 97 126 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_126 : Holds (neighbors 126) 1 126 := (holds_join row_126_1 row_126_97)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_132_1 : Holds (neighbors 132) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_132_97 : Holds (neighbors 132) 97 132 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_132 : Holds (neighbors 132) 1 132 := (holds_join row_132_1 row_132_97)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_140_1 : Holds (neighbors 140) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_140_97 : Holds (neighbors 140) 97 140 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_140 : Holds (neighbors 140) 1 140 := (holds_join row_140_1 row_140_97)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_144_1 : Holds (neighbors 144) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_144_97 : Holds (neighbors 144) 97 144 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_144 : Holds (neighbors 144) 1 144 := (holds_join row_144_1 row_144_97)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_150_1 : Holds (neighbors 150) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_150_97 : Holds (neighbors 150) 97 150 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_150 : Holds (neighbors 150) 1 150 := (holds_join row_150_1 row_150_97)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_156_1 : Holds (neighbors 156) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_156_97 : Holds (neighbors 156) 97 156 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_156 : Holds (neighbors 156) 1 156 := (holds_join row_156_1 row_156_97)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_168_1 : Holds (neighbors 168) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_168_97 : Holds (neighbors 168) 97 168 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_168 : Holds (neighbors 168) 1 168 := (holds_join row_168_1 row_168_97)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_180_1 : Holds (neighbors 180) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_180_97 : Holds (neighbors 180) 97 180 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_180 : Holds (neighbors 180) 1 180 := (holds_join row_180_1 row_180_97)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_198_1 : Holds (neighbors 198) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_198_97 : Holds (neighbors 198) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_198_193 : Holds (neighbors 198) 193 198 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_198 : Holds (neighbors 198) 1 198 := (holds_join (holds_join row_198_1 row_198_97) row_198_193)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_210_1 : Holds (neighbors 210) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_210_97 : Holds (neighbors 210) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_210_193 : Holds (neighbors 210) 193 210 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_210 : Holds (neighbors 210) 1 210 := (holds_join (holds_join row_210_1 row_210_97) row_210_193)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_216_1 : Holds (neighbors 216) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_216_97 : Holds (neighbors 216) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_216_193 : Holds (neighbors 216) 193 216 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_216 : Holds (neighbors 216) 1 216 := (holds_join (holds_join row_216_1 row_216_97) row_216_193)


end SquarefreeNeighbors.PositiveData

namespace SquarefreeNeighbors.PositiveData


set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_228_1 : Holds (neighbors 228) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_228_97 : Holds (neighbors 228) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_228_193 : Holds (neighbors 228) 193 228 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_228 : Holds (neighbors 228) 1 228 := (holds_join (holds_join row_228_1 row_228_97) row_228_193)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_240_1 : Holds (neighbors 240) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_240_97 : Holds (neighbors 240) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_240_193 : Holds (neighbors 240) 193 240 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_240 : Holds (neighbors 240) 1 240 := (holds_join (holds_join row_240_1 row_240_97) row_240_193)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_246_1 : Holds (neighbors 246) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_246_97 : Holds (neighbors 246) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_246_193 : Holds (neighbors 246) 193 246 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_246 : Holds (neighbors 246) 1 246 := (holds_join (holds_join row_246_1 row_246_97) row_246_193)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_264_1 : Holds (neighbors 264) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_264_97 : Holds (neighbors 264) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_264_193 : Holds (neighbors 264) 193 264 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_264 : Holds (neighbors 264) 1 264 := (holds_join (holds_join row_264_1 row_264_97) row_264_193)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_270_1 : Holds (neighbors 270) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_270_97 : Holds (neighbors 270) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_270_193 : Holds (neighbors 270) 193 270 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_270 : Holds (neighbors 270) 1 270 := (holds_join (holds_join row_270_1 row_270_97) row_270_193)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_360_1 : Holds (neighbors 360) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_360_97 : Holds (neighbors 360) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_360_193 : Holds (neighbors 360) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_360_289 : Holds (neighbors 360) 289 360 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_360 : Holds (neighbors 360) 1 360 := (holds_join (holds_join row_360_1 row_360_97) (holds_join row_360_193 row_360_289))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_378_1 : Holds (neighbors 378) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_378_97 : Holds (neighbors 378) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_378_193 : Holds (neighbors 378) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_378_289 : Holds (neighbors 378) 289 378 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_378 : Holds (neighbors 378) 1 378 := (holds_join (holds_join row_378_1 row_378_97) (holds_join row_378_193 row_378_289))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_390_1 : Holds (neighbors 390) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_390_97 : Holds (neighbors 390) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_390_193 : Holds (neighbors 390) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_390_289 : Holds (neighbors 390) 289 385 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_390_385 : Holds (neighbors 390) 385 390 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_390 : Holds (neighbors 390) 1 390 := (holds_join (holds_join (holds_join row_390_1 row_390_97) (holds_join row_390_193 row_390_289)) row_390_385)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_414_1 : Holds (neighbors 414) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_414_97 : Holds (neighbors 414) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_414_193 : Holds (neighbors 414) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_414_289 : Holds (neighbors 414) 289 385 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_414_385 : Holds (neighbors 414) 385 414 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_414 : Holds (neighbors 414) 1 414 := (holds_join (holds_join (holds_join row_414_1 row_414_97) (holds_join row_414_193 row_414_289)) row_414_385)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_420_1 : Holds (neighbors 420) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_420_97 : Holds (neighbors 420) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_420_193 : Holds (neighbors 420) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_420_289 : Holds (neighbors 420) 289 385 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_420_385 : Holds (neighbors 420) 385 420 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_420 : Holds (neighbors 420) 1 420 := (holds_join (holds_join (holds_join row_420_1 row_420_97) (holds_join row_420_193 row_420_289)) row_420_385)


end SquarefreeNeighbors.PositiveData

namespace SquarefreeNeighbors.PositiveData


set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_450_1 : Holds (neighbors 450) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_450_97 : Holds (neighbors 450) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_450_193 : Holds (neighbors 450) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_450_289 : Holds (neighbors 450) 289 385 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_450_385 : Holds (neighbors 450) 385 450 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_450 : Holds (neighbors 450) 1 450 := (holds_join (holds_join (holds_join row_450_1 row_450_97) (holds_join row_450_193 row_450_289)) row_450_385)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_510_1 : Holds (neighbors 510) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_510_97 : Holds (neighbors 510) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_510_193 : Holds (neighbors 510) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_510_289 : Holds (neighbors 510) 289 385 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_510_385 : Holds (neighbors 510) 385 481 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_510_481 : Holds (neighbors 510) 481 510 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_510 : Holds (neighbors 510) 1 510 := (holds_join (holds_join (holds_join row_510_1 row_510_97) (holds_join row_510_193 row_510_289)) (holds_join row_510_385 row_510_481))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_546_1 : Holds (neighbors 546) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_546_97 : Holds (neighbors 546) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_546_193 : Holds (neighbors 546) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_546_289 : Holds (neighbors 546) 289 385 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_546_385 : Holds (neighbors 546) 385 481 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_546_481 : Holds (neighbors 546) 481 546 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_546 : Holds (neighbors 546) 1 546 := (holds_join (holds_join (holds_join row_546_1 row_546_97) (holds_join row_546_193 row_546_289)) (holds_join row_546_385 row_546_481))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_630_1 : Holds (neighbors 630) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_630_97 : Holds (neighbors 630) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_630_193 : Holds (neighbors 630) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_630_289 : Holds (neighbors 630) 289 385 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_630_385 : Holds (neighbors 630) 385 481 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_630_481 : Holds (neighbors 630) 481 577 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_630_577 : Holds (neighbors 630) 577 630 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_630 : Holds (neighbors 630) 1 630 := (holds_join (holds_join (holds_join row_630_1 row_630_97) (holds_join row_630_193 row_630_289)) (holds_join (holds_join row_630_385 row_630_481) row_630_577))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_780_1 : Holds (neighbors 780) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_780_97 : Holds (neighbors 780) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_780_193 : Holds (neighbors 780) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_780_289 : Holds (neighbors 780) 289 385 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_780_385 : Holds (neighbors 780) 385 481 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_780_481 : Holds (neighbors 780) 481 577 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_780_577 : Holds (neighbors 780) 577 673 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_780_673 : Holds (neighbors 780) 673 769 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_780_769 : Holds (neighbors 780) 769 780 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_780 : Holds (neighbors 780) 1 780 := (holds_join (holds_join (holds_join (holds_join row_780_1 row_780_97) (holds_join row_780_193 row_780_289)) (holds_join (holds_join row_780_385 row_780_481) (holds_join row_780_577 row_780_673))) row_780_769)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_840_1 : Holds (neighbors 840) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_840_97 : Holds (neighbors 840) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_840_193 : Holds (neighbors 840) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_840_289 : Holds (neighbors 840) 289 385 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_840_385 : Holds (neighbors 840) 385 481 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_840_481 : Holds (neighbors 840) 481 577 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_840_577 : Holds (neighbors 840) 577 673 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_840_673 : Holds (neighbors 840) 673 769 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_840_769 : Holds (neighbors 840) 769 840 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_840 : Holds (neighbors 840) 1 840 := (holds_join (holds_join (holds_join (holds_join row_840_1 row_840_97) (holds_join row_840_193 row_840_289)) (holds_join (holds_join row_840_385 row_840_481) (holds_join row_840_577 row_840_673))) row_840_769)


end SquarefreeNeighbors.PositiveData

namespace SquarefreeNeighbors.PositiveData


set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1230_1 : Holds (neighbors 1230) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1230_97 : Holds (neighbors 1230) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1230_193 : Holds (neighbors 1230) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1230_289 : Holds (neighbors 1230) 289 385 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1230_385 : Holds (neighbors 1230) 385 481 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1230_481 : Holds (neighbors 1230) 481 577 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1230_577 : Holds (neighbors 1230) 577 673 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1230_673 : Holds (neighbors 1230) 673 769 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1230_769 : Holds (neighbors 1230) 769 865 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1230_865 : Holds (neighbors 1230) 865 961 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1230_961 : Holds (neighbors 1230) 961 1057 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1230_1057 : Holds (neighbors 1230) 1057 1153 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1230_1153 : Holds (neighbors 1230) 1153 1230 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_1230 : Holds (neighbors 1230) 1 1230 := (holds_join (holds_join (holds_join (holds_join row_1230_1 row_1230_97) (holds_join row_1230_193 row_1230_289)) (holds_join (holds_join row_1230_385 row_1230_481) (holds_join row_1230_577 row_1230_673))) (holds_join (holds_join (holds_join row_1230_769 row_1230_865) (holds_join row_1230_961 row_1230_1057)) row_1230_1153))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_1 : Holds (neighbors 1470) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_97 : Holds (neighbors 1470) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_193 : Holds (neighbors 1470) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_289 : Holds (neighbors 1470) 289 385 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_385 : Holds (neighbors 1470) 385 481 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_481 : Holds (neighbors 1470) 481 577 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_577 : Holds (neighbors 1470) 577 673 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_673 : Holds (neighbors 1470) 673 769 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_769 : Holds (neighbors 1470) 769 865 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_865 : Holds (neighbors 1470) 865 961 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_961 : Holds (neighbors 1470) 961 1057 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_1057 : Holds (neighbors 1470) 1057 1153 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_1153 : Holds (neighbors 1470) 1153 1249 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_1249 : Holds (neighbors 1470) 1249 1345 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_1345 : Holds (neighbors 1470) 1345 1441 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1470_1441 : Holds (neighbors 1470) 1441 1470 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_1470 : Holds (neighbors 1470) 1 1470 := (holds_join (holds_join (holds_join (holds_join row_1470_1 row_1470_97) (holds_join row_1470_193 row_1470_289)) (holds_join (holds_join row_1470_385 row_1470_481) (holds_join row_1470_577 row_1470_673))) (holds_join (holds_join (holds_join row_1470_769 row_1470_865) (holds_join row_1470_961 row_1470_1057)) (holds_join (holds_join row_1470_1153 row_1470_1249) (holds_join row_1470_1345 row_1470_1441))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_1 : Holds (neighbors 1680) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_97 : Holds (neighbors 1680) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_193 : Holds (neighbors 1680) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_289 : Holds (neighbors 1680) 289 385 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_385 : Holds (neighbors 1680) 385 481 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_481 : Holds (neighbors 1680) 481 577 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_577 : Holds (neighbors 1680) 577 673 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_673 : Holds (neighbors 1680) 673 769 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_769 : Holds (neighbors 1680) 769 865 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_865 : Holds (neighbors 1680) 865 961 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_961 : Holds (neighbors 1680) 961 1057 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_1057 : Holds (neighbors 1680) 1057 1153 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_1153 : Holds (neighbors 1680) 1153 1249 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_1249 : Holds (neighbors 1680) 1249 1345 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_1345 : Holds (neighbors 1680) 1345 1441 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_1441 : Holds (neighbors 1680) 1441 1537 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_1537 : Holds (neighbors 1680) 1537 1633 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_1680_1633 : Holds (neighbors 1680) 1633 1680 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_1680 : Holds (neighbors 1680) 1 1680 := (holds_join (holds_join (holds_join (holds_join (holds_join row_1680_1 row_1680_97) (holds_join row_1680_193 row_1680_289)) (holds_join (holds_join row_1680_385 row_1680_481) (holds_join row_1680_577 row_1680_673))) (holds_join (holds_join (holds_join row_1680_769 row_1680_865) (holds_join row_1680_961 row_1680_1057)) (holds_join (holds_join row_1680_1153 row_1680_1249) (holds_join row_1680_1345 row_1680_1441)))) (holds_join row_1680_1537 row_1680_1633))


end SquarefreeNeighbors.PositiveData

namespace SquarefreeNeighbors.PositiveData


set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_1 : Holds (neighbors 5250) 1 97 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_97 : Holds (neighbors 5250) 97 193 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_193 : Holds (neighbors 5250) 193 289 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_289 : Holds (neighbors 5250) 289 385 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_385 : Holds (neighbors 5250) 385 481 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_481 : Holds (neighbors 5250) 481 577 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_577 : Holds (neighbors 5250) 577 673 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_673 : Holds (neighbors 5250) 673 769 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_769 : Holds (neighbors 5250) 769 865 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_865 : Holds (neighbors 5250) 865 961 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_961 : Holds (neighbors 5250) 961 1057 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_1057 : Holds (neighbors 5250) 1057 1153 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_1153 : Holds (neighbors 5250) 1153 1249 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_1249 : Holds (neighbors 5250) 1249 1345 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_1345 : Holds (neighbors 5250) 1345 1441 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_1441 : Holds (neighbors 5250) 1441 1537 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_1537 : Holds (neighbors 5250) 1537 1633 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_1633 : Holds (neighbors 5250) 1633 1729 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_1729 : Holds (neighbors 5250) 1729 1825 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_1825 : Holds (neighbors 5250) 1825 1921 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_1921 : Holds (neighbors 5250) 1921 2017 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_2017 : Holds (neighbors 5250) 2017 2113 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_2113 : Holds (neighbors 5250) 2113 2209 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_2209 : Holds (neighbors 5250) 2209 2305 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_2305 : Holds (neighbors 5250) 2305 2401 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_2401 : Holds (neighbors 5250) 2401 2497 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_2497 : Holds (neighbors 5250) 2497 2593 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_2593 : Holds (neighbors 5250) 2593 2689 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_2689 : Holds (neighbors 5250) 2689 2785 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_2785 : Holds (neighbors 5250) 2785 2881 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_2881 : Holds (neighbors 5250) 2881 2977 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_2977 : Holds (neighbors 5250) 2977 3073 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_3073 : Holds (neighbors 5250) 3073 3169 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_3169 : Holds (neighbors 5250) 3169 3265 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_3265 : Holds (neighbors 5250) 3265 3361 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_3361 : Holds (neighbors 5250) 3361 3457 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_3457 : Holds (neighbors 5250) 3457 3553 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_3553 : Holds (neighbors 5250) 3553 3649 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_3649 : Holds (neighbors 5250) 3649 3745 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_3745 : Holds (neighbors 5250) 3745 3841 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_3841 : Holds (neighbors 5250) 3841 3937 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_3937 : Holds (neighbors 5250) 3937 4033 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_4033 : Holds (neighbors 5250) 4033 4129 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_4129 : Holds (neighbors 5250) 4129 4225 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_4225 : Holds (neighbors 5250) 4225 4321 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_4321 : Holds (neighbors 5250) 4321 4417 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_4417 : Holds (neighbors 5250) 4417 4513 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_4513 : Holds (neighbors 5250) 4513 4609 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_4609 : Holds (neighbors 5250) 4609 4705 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_4705 : Holds (neighbors 5250) 4705 4801 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_4801 : Holds (neighbors 5250) 4801 4897 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_4897 : Holds (neighbors 5250) 4897 4993 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_4993 : Holds (neighbors 5250) 4993 5089 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_5089 : Holds (neighbors 5250) 5089 5185 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem row_5250_5185 : Holds (neighbors 5250) 5185 5250 := holds_of_every (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem row_5250 : Holds (neighbors 5250) 1 5250 := (holds_join (holds_join (holds_join (holds_join (holds_join (holds_join row_5250_1 row_5250_97) (holds_join row_5250_193 row_5250_289)) (holds_join (holds_join row_5250_385 row_5250_481) (holds_join row_5250_577 row_5250_673))) (holds_join (holds_join (holds_join row_5250_769 row_5250_865) (holds_join row_5250_961 row_5250_1057)) (holds_join (holds_join row_5250_1153 row_5250_1249) (holds_join row_5250_1345 row_5250_1441)))) (holds_join (holds_join (holds_join (holds_join row_5250_1537 row_5250_1633) (holds_join row_5250_1729 row_5250_1825)) (holds_join (holds_join row_5250_1921 row_5250_2017) (holds_join row_5250_2113 row_5250_2209))) (holds_join (holds_join (holds_join row_5250_2305 row_5250_2401) (holds_join row_5250_2497 row_5250_2593)) (holds_join (holds_join row_5250_2689 row_5250_2785) (holds_join row_5250_2881 row_5250_2977))))) (holds_join (holds_join (holds_join (holds_join (holds_join row_5250_3073 row_5250_3169) (holds_join row_5250_3265 row_5250_3361)) (holds_join (holds_join row_5250_3457 row_5250_3553) (holds_join row_5250_3649 row_5250_3745))) (holds_join (holds_join (holds_join row_5250_3841 row_5250_3937) (holds_join row_5250_4033 row_5250_4129)) (holds_join (holds_join row_5250_4225 row_5250_4321) (holds_join row_5250_4417 row_5250_4513)))) (holds_join (holds_join (holds_join row_5250_4609 row_5250_4705) (holds_join row_5250_4801 row_5250_4897)) (holds_join (holds_join row_5250_4993 row_5250_5089) row_5250_5185))))


end SquarefreeNeighbors.PositiveData

namespace SquarefreeNeighbors.PositiveData

theorem all_rows : ∀ m ∈ known, Holds (neighbors m) 1 m := by
  simp only [known, List.forall_mem_cons, List.not_mem_nil, forall_false, implies_true, and_true]
  exact ⟨row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_12, row_14, row_15, row_16, row_18, row_20, row_21, row_22, row_24, row_30, row_32, row_36, row_42, row_44, row_48, row_50, row_52, row_54, row_56, row_62, row_64, row_66, row_70, row_72, row_78, row_84, row_90, row_96, row_126, row_132, row_140, row_144, row_150, row_156, row_168, row_180, row_198, row_210, row_216, row_228, row_240, row_246, row_264, row_270, row_360, row_378, row_390, row_414, row_420, row_450, row_510, row_546, row_630, row_780, row_840, row_1230, row_1470, row_1680, row_5250⟩

end SquarefreeNeighbors.PositiveData

namespace SquarefreeNeighbors

open PositiveData

private theorem known_bounds : known.all (fun m => decide (0 < m ∧ m ≤ 5250)) = true := by
  decide +kernel

/-- Every tabulated candidate has a squarefree neighbor at each positive multiple
below its square. -/
theorem admissible_of_mem_known {m : ℕ} (h : m ∈ known) : m ∈ OMA.S_oeis_a357315.terms := by
  have hb : 0 < m ∧ m ≤ 5250 := of_decide_eq_true (List.all_eq_true.mp known_bounds m h)
  refine ⟨hb.1, fun k hk hkm => ?_⟩
  have ht := all_rows m h k hk hkm
  change (test c (m*k-1) || test c (m*k+1)) = true at ht
  have hpos : 2 ≤ m*k := by
    have := Nat.le_mul_of_pos_right m hk
    omega
  have hub := Nat.mul_lt_mul_of_pos_left hkm hb.1
  have hsq : m*m ≤ 5250*5250 := Nat.mul_le_mul hb.2 hb.2
  simp only [Bool.or_eq_true] at ht
  rcases ht with hleft|hright
  · left
    exact squarefree_of_test (cap := 5250) covered (by omega) (by omega) hleft
  · right
    exact squarefree_of_test (cap := 5250) covered (by omega) (by omega) hright

end SquarefreeNeighbors

/-! # Exact enumeration of the squarefree neighbors in OEIS A357315 -/
namespace SquarefreeNeighbors
open OMA.S_oeis_a357315

theorem classification (m : ℕ) : m ∈ terms ↔ m ∈ known :=
  ⟨mem_known_of_admissible, admissible_of_mem_known⟩

theorem largest_term : IsGreatest terms 5250 := by
  refine ⟨(classification _).mpr (by decide +kernel),?_⟩
  have hmax : ∀ m ∈ known, m ≤ 5250 := by decide +kernel
  exact fun m hm => hmax _ ((classification m).mp hm)

theorem number_of_terms : terms.ncard = 69 := by
  have he : terms = (↑known.toFinset : Set ℕ) := by
    ext m
    simpa using classification m
  rw [he,Set.ncard_coe_finset]
  decide +kernel

end SquarefreeNeighbors

theorem OMA.solution : type_of% @OMA.S_oeis_a357315.main := by
  apply SquarefreeNeighbors.known.toFinset.finite_toSet.subset
  intro m hm
  simpa using (SquarefreeNeighbors.classification m).mp hm
