import Mathlib

/-!
# Primitive sums of powers with coprime bases

Every sufficiently large integer of the permitted parity has a representation by
sums of two fixed coprime bases' powers in which no distinct summand divides another.
This proves the coprime-base instances of Zhi-Wei Sun's Conjecture 3 in OEIS
A362743 and A362861. The finite exception classifications of Conjecture 1 remain
separate questions.

Sources: https://oeis.org/A362743 and https://oeis.org/A362861
Main theorem: SunPrimitiveTheory.primitive_coprime
-/

namespace SunPrimitiveTheory
open Finset

def cell (k m A : ℕ) (z : ℕ × ℕ) : ℕ := k^(A+z.1)+m^z.2

def bankCol (T i j : ℕ) := if i%2=0 then j+1 else T+j+1

private def chosen (T L i d j : ℕ) : ℕ×ℕ :=
  (bankCol T i j, if j<d then L+i+1 else L+i)

private def row (T L i d : ℕ) := (range T).image (chosen T L i d)

def rowBase (k m A L T i : ℕ) :=
  ∑ j ∈ range T, (k^(A+bankCol T i j) + m^(L+i))

def seedBase (k m A L T N : ℕ) := ∑ i ∈ range N, rowBase k m A L T i

private def slot (T L i : ℕ) (x : ℕ×ℕ) : Prop :=
  (x.2=L+i ∨ x.2=L+i+1) ∧
    (if i%2=0 then 1≤x.1 ∧ x.1≤T else T<x.1 ∧ x.1≤2*T)

private theorem in_slot {T L i d : ℕ} {x : ℕ×ℕ} (hx : x∈row T L i d) :
    slot T L i x := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have h := mem_range.mp hj
  simp only [slot,chosen,bankCol]
  split_ifs <;> omega

private theorem disjoint_slots {T L i j : ℕ} (hij : i<j) (x : ℕ×ℕ)
    (hi : slot T L i x) (hj : slot T L j x) : False := by
  obtain ⟨hir,hic⟩ := hi
  obtain ⟨hjr,hjc⟩ := hj
  have he : j=i+1 := by omega
  by_cases hp : i%2=0
  · have hn : j%2≠0 := by omega
    simp [hp] at hic
    simp [hn] at hjc
    omega
  · have hn : j%2=0 := by omega
    simp [hp] at hic
    simp [hn] at hjc
    omega

private theorem row_sum (k m A L T i d : ℕ) (hm : 2≤ m) (hd : d≤T) :
    (∑ x ∈ row T L i d, cell k m A x) =
      rowBase k m A L T i + d*((m-1)*m^(L+i)) := by
  have hinj : ∀ a∈range T, ∀ b∈range T, chosen T L i d a=chosen T L i d b → a=b := by
    intro a _ b _ h
    have he := congrArg Prod.fst h
    change bankCol T i a=bankCol T i b at he
    unfold bankCol at he
    split at he <;> omega
  rw [row,Finset.sum_image hinj]
  have hv (j : ℕ) : cell k m A (chosen T L i d j) =
      (k^(A+bankCol T i j)+m^(L+i))+(if j<d then (m-1)*m^(L+i) else 0) := by
    by_cases hj : j<d
    · simp only [cell,chosen,if_pos hj,pow_succ]
      have he : m=m-1+1 := by omega
      nlinarith only [congrArg (m^(L+i) * ·) he]
    · simp [cell,chosen,hj]
  simp_rw [hv]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [←Finset.sum_filter]
  have he : (range T).filter (·<d)=range d := by ext j; simp; omega
  rw [he]
  simp

private theorem digit_split {q m J t : ℕ} (hq : 0<q) (hm : 2≤ m) (hJ : 0<J)
    (ht : t≤J*(q*m-1)) :
    ∃ d≤J*(m-1), ∃ r≤J*(q-1), t=r+d*q := by
  have big : J*(q*m-1) = J*(q-1)+J*(m-1)*q := by
    have h1 : q-1+1=q := by omega
    have h2 : m-1+1=m := by omega
    have h3 : q*m-1+1=q*m := by have := Nat.mul_pos hq (by omega : 0 < m); omega
    nlinarith only [h3, congrArg (J*·) h3, congrArg (J*·) h1, congrArg (J*q*·) h2]
  have hq1 : q-1 ≤ J*(q-1) := Nat.le_mul_of_pos_left _ hJ
  by_cases h : t/q ≤ J*(m-1)
  · exact ⟨t/q,h,t%q,by have := Nat.mod_lt t hq; omega,
      by simpa [mul_comm] using (Nat.mod_add_div t q).symm⟩
  · have hle : J*(m-1)*q ≤ t := (Nat.le_div_iff_mul_le hq).mp (by omega)
    exact ⟨J*(m-1),le_rfl,t-J*(m-1)*q,by omega,by omega⟩

private theorem switches (k m A L J N : ℕ) (hm : 2≤ m) (hJ : 0<J) :
    ∀ t≤J*(m^N-1), ∃ F : Finset (ℕ×ℕ),
      (∀ x∈F, ∃ i<N, slot (J*(m-1)) L i x) ∧
      (∑ x ∈ F, cell k m A x) = seedBase k m A L (J*(m-1)) N+(m-1)*m^L*t := by
  induction N with
  | zero =>
    intro t ht
    simp at ht
    subst t
    exact ⟨∅,by simp,by simp [seedBase]⟩
  | succ N ih =>
    intro t ht
    rw [pow_succ] at ht
    obtain ⟨d,hd,r,hr,he⟩ := digit_split (pow_pos (by omega) _) hm hJ ht
    obtain ⟨F,hF,hSum⟩ := ih r hr
    let T := J*(m-1)
    let R := row T L N d
    have hn : Disjoint F R := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,hx'⟩ := hF x hx
      exact disjoint_slots hi x hx' (in_slot hy)
    refine ⟨F ∪ R,?_,?_⟩
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨i,hi,hs⟩ := hF x hx
        exact ⟨i,by omega,hs⟩
      · exact ⟨N,by omega,in_slot hx⟩
    · rw [sum_union hn,hSum]
      change _ + (∑ x ∈ row T L N d, cell k m A x) = _
      rw [row_sum k m A L T N d hm hd, he]
      simp only [seedBase,sum_range_succ,T]
      rw [pow_add]
      ring

theorem bank_coverage (k m A L J N : ℕ) (hm : 2≤ m) (hJ : 0<J)
    (t : ℕ) (ht : t≤J*(m^N-1)) : ∃ F : Finset (ℕ×ℕ),
      (∀ x∈F, 1≤x.1 ∧ x.1≤2*(J*(m-1)) ∧ L≤x.2 ∧ x.2≤L+N) ∧
      (∑ x ∈ F, cell k m A x) = seedBase k m A L (J*(m-1)) N+(m-1)*m^L*t := by
  obtain ⟨F,hF,hS⟩ := switches k m A L J N hm hJ t ht
  refine ⟨F,?_,hS⟩
  intro x hx
  obtain ⟨i,hi,hr,hc⟩ := hF x hx
  split at hc <;> omega

theorem seed_bound (k m A L J N : ℕ) (hk : 2≤k) (hm : 2≤ m) :
    let T := J*(m-1)
    seedBase k m A L T N ≤ N*(T*k^(2*T))*k^A + J*m^(L+N) := by
  let T := J*(m-1)
  change seedBase k m A L T N ≤ N*(T*k^(2*T))*k^A + J*m^(L+N)
  induction N with
  | zero => simp [seedBase]
  | succ n ih =>
    have hrow : rowBase k m A L T n ≤ T*(k^A*k^(2*T) + m^(L+n)) := by
      calc
        _ ≤ ∑ _j ∈ range T, (k^A*k^(2*T)+m^(L+n)) := by
          apply sum_le_sum
          intro j hj
          have hcol : bankCol T n j ≤ 2*T := by
            have := mem_range.mp hj
            unfold bankCol
            split <;> omega
          rw [pow_add]
          gcongr
          omega
        _ = _ := by simp
    have hi := Nat.add_le_add ih hrow
    change (∑ i ∈ range (n+1), rowBase k m A L T i) ≤ _
    rw [sum_range_succ]
    change seedBase k m A L T n + _ ≤ _
    have hnext : m^(L+(n+1)) = m^(L+n)*m := by rw [←pow_succ]; congr 1
    rw [hnext]
    calc
      _ ≤ _ := hi
      _ = _ := by
        dsimp only [T]
        have he : m-1+1=m := by omega
        nlinarith only [congrArg (J*m^(L+n)*·) he]

end SunPrimitiveTheory

namespace SunPrimitiveTheory

def parityFactor (k m : ℕ) := if Odd k ∧ Odd m then 2 else 1

theorem parityFactor_pos (k m : ℕ) : 0 < parityFactor k m := by
  unfold parityFactor
  split <;> omega

theorem parityFactor_cell (k m a b : ℕ) : parityFactor k m ∣ k^a+m^b := by
  unfold parityFactor
  split
  · next h => exact even_iff_two_dvd.mp ((h.1.pow : Odd (k^a)).add_odd (h.2.pow : Odd (m^b)))
  · exact one_dvd _

theorem step_gcd {k m A L : ℕ} (hm : 2 ≤ m) (hc : k.Coprime m)
    (hA : 0<A) (htot : (m-1).totient ∣ A) :
    (k^A+m^L).gcd ((m-1)*m^L) = parityFactor k m := by
  have hcM : (m^L).Coprime (k^A+m^L) := Nat.coprime_add_self_right.mpr
    ((hc.pow_left A).pow_right L).symm
  rw [Nat.Coprime.gcd_mul_right_cancel_right _ hcM]
  have hm1 : m^L ≡ 1 [MOD m-1] := by
    simpa using (Nat.modEq_sub (by omega : 1 ≤ m)).pow L
  rw [(hm1.add_left (k^A)).gcd_eq]
  let d := (k^A+1).gcd (m-1)
  have hd1 : d ∣ k^A+1 := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ m-1 := Nat.gcd_dvd_right _ _
  have hkd : k.Coprime d := by
    have hcop : (k^A).Coprime (k^A+1) := by simp
    exact (hcop.coprime_dvd_left (dvd_pow_self k hA.ne')).coprime_dvd_right hd1
  obtain ⟨e,he⟩ := dvd_trans (Nat.totient_dvd_of_dvd hd2) htot
  have htwo : d ∣ 2 := by
    have hp : k^A ≡ 1 [MOD d] := by
      rw [he,pow_mul]
      simpa using (Nat.ModEq.pow_totient hkd).pow e
    exact Nat.modEq_zero_iff_dvd.mp (((hp.add_right 1).symm).trans
      (Nat.modEq_zero_iff_dvd.mpr hd1))
  change d = _
  by_cases hh : Odd k ∧ Odd m
  · have h2d : 2 ∣ d := Nat.dvd_gcd
      (even_iff_two_dvd.mp (by simpa using (hh.1.pow : Odd (k^A)).add_odd (by decide : Odd 1)))
      (by have := Nat.odd_iff.mp hh.2; omega)
    simpa [parityFactor,hh] using Nat.dvd_antisymm htwo h2d
  · have hne : d ≠ 2 := by
      rintro hd
      have h2ka : 2 ∣ k^A+1 := hd ▸ hd1
      have h2m : 2 ∣ m-1 := hd ▸ hd2
      have hmO : Odd m := Nat.odd_iff.mpr (by omega)
      have hkO : Odd k := by
        by_contra ho
        have hke : 2 ∣ k := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
        have hka := dvd_trans hke (dvd_pow_self k hA.ne')
        omega
      exact hh ⟨hkO,hmO⟩
    simpa [parityFactor,hh] using ((Nat.dvd_prime Nat.prime_two).mp htwo).resolve_right hne

end SunPrimitiveTheory

namespace SunPrimitiveTheory

private theorem reverse_ratio {z M t : ℕ} (hz : 2≤z) (ht : 0<t)
    (hM : M≡1 [MOD z]) (he : t*z≡1 [MOD M]) : M<2*t := by
  have hpos : 1≤t*z := Nat.mul_pos ht (by omega)
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hpos).mp he.symm
  have eqn : t*z=1+M*u := by omega
  have huMod : 1+M*u ≡ 1+u [MOD z] := by simpa using (hM.mul_right u).add_left 1
  have hzero : t*z≡0 [MOD z] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left ..)
  rw [eqn] at hzero
  have hd : z∣1+u := Nat.modEq_zero_iff_dvd.mp (huMod.symm.trans hzero)
  have hle := Nat.le_of_dvd (by omega : 0<1+u) hd
  have h2 : z≤2*u := by omega
  have hm := Nat.mul_le_mul_left M h2
  apply Nat.lt_of_mul_lt_mul_right (a:=z)
  nlinarith only [hm,eqn]

/-- Within these bounded rows and columns, divisibility of two entries forces equality of
their coordinates. Only the larger entry needs the upper bound on its column power. -/
theorem rectangle_divides {k m A C L i j b d : ℕ}
    (hk : 2≤k) (hm : 2 ≤ m) (hc : k.Coprime m)
    (hM : 4*k^C < m^L) (hcon : m^L≡1 [MOD k^C])
    (hi : i≤C) (hj : j≤C) (hb : L≤b) (hd : L≤d) (hsize : 4*m^d ≤ m^L*k^A)
    (h : k^(A+i)+m^b ∣ k^(A+j)+m^d) : i=j ∧ b=d := by
  let M := m^L
  obtain ⟨t,ht⟩ := h
  have hkA : 0<k^A := pow_pos (by omega) _
  have htpos : 0<t := by
    by_contra! hneg
    have hp : 0<k^(A+j)+m^d := by positivity
    rw [show t=0 by omega,mul_zero] at ht
    omega
  have hrow : k^A≤k^(A+i)+m^b :=
    (Nat.pow_le_pow_right (by omega : 0<k) (by omega : A≤A+i)).trans (Nat.le_add_right ..)
  have hrat : 2*t<M := by
    have hi' := Nat.mul_le_mul_right t hrow
    rw [←ht] at hi'
    have hj' := Nat.mul_le_mul_left (k^A) (Nat.pow_le_pow_right (by omega : 0<k) hj)
    have hM' := Nat.mul_lt_mul_of_pos_left hM hkA
    rw [pow_add] at hi'
    apply Nat.lt_of_mul_lt_mul_left (a:=2*k^A)
    dsimp [M]
    nlinarith only [hi',hj',hM',hsize]
  have low_mod (u e : ℕ) (hl : L≤e) : k^(A+u)+m^e ≡ k^(A+u) [MOD M] := by
    have h0 : m^e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow m hl)
    simpa using h0.add_left (k^(A+u))
  have hmEq : k^(A+i)*t≡k^(A+j) [MOD M] :=
    ((low_mod i b hb).mul_right t).symm.trans (ht ▸ low_mod j d hd)
  have hcop (e : ℕ) : M.Coprime (k^e) := (hc.symm.pow_left L).pow_right e
  by_cases hx : i≤j
  · let e := j-i
    have hjrow : A+j=A+i+e := by dsimp [e]; omega
    rw [hjrow,pow_add k (A+i) e] at hmEq
    have he := Nat.ModEq.cancel_left_of_coprime (hcop (A+i)).gcd_eq_one hmEq
    have hle : k^e≤k^C := Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)
    have hsmall : k^e < M := by dsimp [M]; omega
    have heq : t=k^e := he.eq_of_lt_of_lt (by omega) hsmall
    rw [hjrow,pow_add k (A+i) e,heq,Nat.add_mul] at ht
    have hpow : m^d=m^b*k^e := by omega
    have hdvd : k^e∣m^d := hpow ▸ dvd_mul_left ..
    have hcop' := (hc.pow_left e).pow_right d
    have hone : k^e=1 := (Nat.gcd_eq_left hdvd).symm.trans hcop'.gcd_eq_one
    have he0 : e=0 := Nat.pow_right_injective hk (by simpa using hone : k^e=k^0)
    have hcol : d=b := Nat.pow_right_injective hm (by simpa [he0] using hpow)
    exact ⟨by dsimp [e] at he0; omega,hcol.symm⟩
  · let e := i-j
    have hirow : A+i=A+j+e := by dsimp [e]; omega
    rw [hirow,pow_add k (A+j) e,Nat.mul_assoc] at hmEq
    have hmm : k^(A+j)*(k^e*t)≡k^(A+j)*1 [MOD M] := by simpa using hmEq
    have he := Nat.ModEq.cancel_left_of_coprime (hcop (A+j)).gcd_eq_one hmm
    have he1 : 1≤e := by dsimp [e]; omega
    have hz : 2≤k^e := hk.trans (by simpa using Nat.pow_le_pow_right (by omega : 0<k) he1)
    have hcond : M≡1 [MOD k^e] := hcon.of_dvd (pow_dvd_pow k (by dsimp [e]; omega : e≤C))
    have herr := reverse_ratio hz htpos hcond (by simpa [mul_comm] using he)
    omega

end SunPrimitiveTheory

namespace SunPrimitiveTheory

/-- Number of switch columns after factoring out the common column power. -/
def columnCount (k m A : ℕ) : ℕ := Nat.log m (k^A/4)

theorem column_bounds {k m A : ℕ} (hm : 2 ≤ m) (hA : 4 ≤ k^A) :
    4*m^(columnCount k m A) ≤ k^A ∧ k^A < 4*m^(columnCount k m A+1) := by
  have h1 := Nat.pow_log_le_self m (show k^A/4 ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (by omega : 1 < m) (k^A/4)
  change 4*m^(Nat.log m (k^A/4)) ≤ k^A ∧ k^A < 4*m^((Nat.log m (k^A/4)).succ)
  omega

/-- A concrete threshold for any prescribed number of switch columns. -/
theorem columnCount_large {k m A n : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (h : 4*m^n ≤ A) : n ≤ columnCount k m A := by
  have hpow : A < k^A := Nat.lt_pow_self (by omega)
  apply Nat.le_log_of_pow_le (by omega)
  omega

theorem columnCount_step {k m A E d : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hA : 4 ≤ k^A) (hd : k^E ≤ m^d) :
    columnCount k m (A+E) ≤ columnCount k m A+d := by
  let N := columnCount k m A
  have hN : k^A < 4*m^(N+1) := (column_bounds hm hA).2
  have hA' := hA.trans (Nat.pow_le_pow_right (by omega : 0 < k) (by omega : A ≤ A+E))
  have hlo := (column_bounds hm hA').1
  have hlim : k^(A+E) < 4*m^(N+d+1) := calc
    k^(A+E) = k^A*k^E := pow_add ..
    _ < (4*m^(N+1))*k^E := Nat.mul_lt_mul_of_pos_right hN (pow_pos (by omega) _)
    _ ≤ (4*m^(N+1))*m^d := Nat.mul_le_mul_left _ hd
    _ = 4*m^(N+d+1) := by
      rw [Nat.mul_assoc,←pow_add]
      congr 2
      omega
  by_contra! hbad
  have hb : N+d+1 ≤ columnCount k m (A+E) := by dsimp [N]; omega
  have hh := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega : 0 < m) hb)
  omega

/-- An explicit sufficient starting length for overlap of two successive scales. -/
theorem scale_overlap {k A C E d G U N X Y : ℕ}
    (hs : k^E*G < k^C) (hn : k^E*(d*G+U) ≤ N)
    (hx : X ≤ ((N+d)*G+U)*k^(A+E)) (hy : (N+1)*k^(A+C) ≤ Y) : X ≤ Y := by
  calc
    X ≤ ((N+d)*G+U)*k^(A+E) := hx
    _ = (N*(k^E*G)+k^E*(d*G+U))*k^A := by rw [pow_add]; ring
    _ ≤ (N*(k^E*G)+N)*k^A := Nat.mul_le_mul_right _ (Nat.add_le_add_left hn _)
    _ = (N*(k^E*G+1))*k^A := by ring
    _ ≤ (N*k^C)*k^A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ = N*k^(A+C) := by rw [pow_add]; ring
    _ ≤ (N+1)*k^(A+C) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ Y := hy

/-- Gluing intervals does not require either sequence of endpoints to be monotone. -/
theorem cover_of_overlapping (X Y : ℕ → ℕ) (g : ℕ) (P : ℕ → Prop)
    (hwin : ∀ a n, X a ≤ n → n ≤ Y a → g ∣ n → P n)
    (hover : ∀ a, X (a+1) ≤ Y a+1) (hunb : ∀ n, ∃ a, n ≤ Y a) :
    ∀ n, X 0 ≤ n → g ∣ n → P n := by
  intro n hn hg
  obtain ⟨a,ha⟩ := hunb n
  induction a with
  | zero => exact hwin 0 n hn ha hg
  | succ a ih =>
    by_cases h : n ≤ Y a
    · exact ih h
    · exact hwin (a+1) n (by have := hover a; omega) ha hg

end SunPrimitiveTheory

namespace SunPrimitiveTheory

/-- Choose the row span and the even lower column exponent after fixing the banks.
The last congruence is used to exclude a divisor from a later rectangle row. -/
theorem choose_parameters (k m D E G : ℕ) (hk : 2≤k) (hm : 2 ≤ m) (cop : k.Coprime m) :
    ∃ C L : ℕ, D<C ∧ 2*k^E*G<k^C ∧ 2≤L ∧ Even L ∧
      4*k^C< m^L ∧ m^L≡1 [MOD k^C] := by
  let C := max (D+1) (2*k^E*G)
  have hDC : D<C := lt_of_lt_of_le (Nat.lt_succ_self D) (Nat.le_max_left _ _)
  have hG : 2*k^E*G<k^C := lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_pow_self (n:=C) hk)
  let φ := Nat.totient (k^C)
  let B := 4*k^C+2
  have hp : 0<φ := Nat.totient_pos.mpr (pow_pos (by omega) _)
  have hmB : 2*B ≤ φ*(2*B) :=
    Nat.le_mul_of_pos_left (2*B) hp
  refine ⟨C,φ*(2*B),hDC,hG,?_,⟨φ*B,by ring⟩,?_,?_⟩
  · exact (by dsimp [B]; omega : 2 ≤ 2*B).trans hmB
  · exact ((by dsimp [B]; omega : 4*k^C < 2*B).trans_le hmB).trans
      (Nat.lt_pow_self (n:=φ*(2*B)) hm)
  · have h := (Nat.ModEq.pow_totient (cop.symm.pow_right C)).pow (2*B)
    simpa only [φ,pow_mul,one_pow] using h

end SunPrimitiveTheory

namespace SunPrimitiveTheory

/-- The switch interval is at least one whole terminal-row cell wider than
the range needed by the reserved prefixes. Here `x = k^A` and `y = m^N`. -/
theorem spare_width {m M x y z S h : ℕ}
    (hM : M ≤ h) (hz : z ≤ h) (hyx : y ≤ x) (hy : 2 ≤ y)
    (hxy : x ≤ 4*m*y) (hS : S ≤ 2*h*x) :
    S + (z*x + M*y) ≤ (32*m)*h*(y-1) := by
  have hy' : y ≤ 2*(y-1) := by omega
  calc
    S + (z*x + M*y) ≤ 2*h*x + (h*x + h*x) :=
      Nat.add_le_add hS (Nat.add_le_add (Nat.mul_le_mul_right x hz) (Nat.mul_le_mul hM hyx))
    _ = 4*h*x := by ring
    _ ≤ 4*h*(4*m*y) := Nat.mul_le_mul_left _ hxy
    _ = (16*m*h)*y := by ring
    _ ≤ (16*m*h)*(2*(y-1)) := Nat.mul_le_mul_left _ hy'
    _ = _ := by ring

/-- A uniform bound on the lower endpoint of the representability interval. -/
theorem left_endpoint_bound {N G J M H x y P S : ℕ}
    (hP : P ≤ N*G*x + J*(M*y)) (hS : S ≤ 2*H*x) (hyx : y ≤ x) :
    P + S ≤ (N*G+(J*M+2*H))*x := by
  calc
    P + S ≤ (N*G*x + J*(M*y)) + 2*H*x := Nat.add_le_add hP hS
    _ ≤ (N*G*x + J*(M*x)) + 2*H*x := by gcongr
    _ = _ := by ring

end SunPrimitiveTheory

namespace SunPrimitiveTheory
open Finset

/-- The unnormalized sum of the first `j` entries in the reserved row. -/
def «prefix» (k m A L j : ℕ) := ∑ i ∈ range j, (k^A + m^(L+i))

theorem prefix_mono (k m A L : ℕ) : Monotone («prefix» k m A L) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) (by intros; omega)

theorem prefix_eq (k m A L j : ℕ) :
    «prefix» k m A L j = j*k^A + ∑ i ∈ range j, m^(L+i) := by
  simp [«prefix»,Finset.sum_add_distrib]

theorem prefix_modEq (k m A L j : ℕ) (hm : 2 ≤ m) :
    «prefix» k m A L j ≡ (k^A+m^L)*j [MOD (m-1)*m^L] := by
  induction j with
  | zero => simp [«prefix»,Nat.ModEq]
  | succ j ih =>
    have h1 := ((Nat.modEq_sub (by omega : 1 ≤ m)).pow j).mul_left' (m^L)
    have h2 : m^(L+j) ≡ m^L [MOD (m-1)*m^L] := by
      simpa [pow_add,mul_comm] using h1
    change (∑ i ∈ range (j+1), (k^A + m^(L+i))) ≡ _ [MOD _]
    rw [sum_range_succ,Nat.mul_succ]
    exact ih.add (h2.add_left _)

/-- The first full cycle of multiples of a unit realizes all residue classes. -/
private theorem unit_cover {v H : ℕ} (hH : 0 < H) (hc : v.Coprime H) (x : ℕ) :
    ∃ j < H, v*j ≡ x [MOD H] := by
  let f (i : Fin H) : Fin H := ⟨(v*i.val)%H,Nat.mod_lt _ hH⟩
  have hi : Function.Injective f := by
    intro i j he
    have hm : v*i.val ≡ v*j.val [MOD H] := congrArg Fin.val he
    have hh := Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one hm
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hh)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hi ⟨x%H,Nat.mod_lt _ hH⟩
  exact ⟨j,j.isLt,congrArg Fin.val hj⟩

/-- These prefixes meet every allowable residue of the full switch modulus. -/
theorem prefix_cover {k m A L g x : ℕ} (hm : 2 ≤ m) (hg : 0 < g)
    (hgcd : (k^A+m^L).gcd ((m-1)*m^L) = g) (hx : g ∣ x) :
    ∃ j < (m-1)*m^L/g, «prefix» k m A L j ≡ x [MOD (m-1)*m^L] := by
  let u := k^A+m^L
  let D := (m-1)*m^L
  have hgu : u.gcd D=g := hgcd
  have h1 : g∣u := hgu ▸ Nat.gcd_dvd_left u D
  have h2 : g∣D := hgu ▸ Nat.gcd_dvd_right u D
  have hu : g*(u/g)=u := Nat.mul_div_cancel' h1
  have hD : g*(D/g)=D := Nat.mul_div_cancel' h2
  have hp : 0<D := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hh : 0<D/g := Nat.div_pos (Nat.le_of_dvd hp h2) hg
  have hc : (u/g).Coprime (D/g) := by
    have hc := Nat.coprime_div_gcd_div_gcd (m:=u) (n:=D) (by omega)
    rwa [hgu] at hc
  obtain ⟨j,hj,he⟩ := unit_cover hh hc (x/g)
  have hs := he.mul_left' g
  rw [←mul_assoc,hu,Nat.mul_div_cancel' hx,hD] at hs
  exact ⟨j,hj,(prefix_modEq k m A L j hm).trans hs⟩

end SunPrimitiveTheory

namespace SunPrimitiveTheory
open Finset

/-- A uniform bound on every prefix needed for one cycle of the modulus. -/
theorem prefix_le {k m A L j H : ℕ} (hm : 0 < m) (hj : j ≤ H)
    (h : m^(L+H) ≤ k^A) : «prefix» k m A L j ≤ 2*H*k^A := by
  calc
    _ ≤ ∑ _i ∈ range j, (k^A+k^A) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact Nat.add_le_add_left ((Nat.pow_le_pow_right hm (by omega : L+i ≤ L+H)).trans h) _
    _ = j*(k^A+k^A) := by simp
    _ ≤ H*(k^A+k^A) := Nat.mul_le_mul_right _ hj
    _ = _ := by ring

/-- The reserved prefix as a point set disjoint from every positive row. -/
theorem prefix_points (k m A L j : ℕ) : ∃ F : Finset (ℕ×ℕ),
    (∀ z ∈ F, z.1 = 0 ∧ L ≤ z.2 ∧ z.2 < L+j) ∧
    (∑ z ∈ F, cell k m A z) = «prefix» k m A L j := by
  let z (i : ℕ) : ℕ×ℕ := (0,L+i)
  refine ⟨(range j).image z,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have := mem_range.mp hi
    exact ⟨rfl,by dsimp [z]; omega,by dsimp [z]; omega⟩
  · have hz : Function.Injective z := by
      intro i i' he
      exact Nat.add_left_cancel (congrArg Prod.snd he)
    rw [sum_image (fun _ _ _ _ he => hz he)]
    simp [z,cell,«prefix»]

end SunPrimitiveTheory

namespace SunPrimitiveTheory
open Finset

def PrimitiveSum (k m n : ℕ) : Prop :=
  ∃ F : Finset ℕ, (∀ x ∈ F, ∃ a b : ℕ, x = k^a+m^b) ∧
    (∀ x ∈ F, ∀ y ∈ F, x ∣ y → x=y) ∧ ∑ x ∈ F, x = n

def CoordRep (k m A : ℕ) (P : ℕ×ℕ → Prop) (n : ℕ) : Prop :=
  ∃ F : Finset (ℕ×ℕ), (∀ z ∈ F, P z) ∧ (∑ z ∈ F, cell k m A z)=n

theorem primitive_of_box {k m A C L N : ℕ} (hk : 2≤k) (hm : 2 ≤ m) (hc : k.Coprime m)
    (hM : 4*k^C< m^L) (hcon : m^L ≡ 1 [MOD k^C]) (hsize : 4*m^N ≤ k^A)
    {n : ℕ} (h : CoordRep k m A (fun z => z.1≤C ∧ L≤z.2 ∧ z.2≤L+N) n) :
    PrimitiveSum k m n := by
  obtain ⟨F,hF,hs⟩ := h
  have hcom (x y : ℕ×ℕ) (hx : x ∈ F) (hy : y ∈ F) (hd : cell k m A x ∣ cell k m A y) :
      x=y := by
    obtain ⟨h1,h2,_⟩ := hF x hx
    obtain ⟨h3,h4,h5⟩ := hF y hy
    have hb : 4*m^y.2 ≤ m^L * k^A := calc
      _ ≤ 4*m^(L+N) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h5)
      _ = m^L*(4*m^N) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsize
    exact Prod.ext (rectangle_divides hk hm hc hM hcon h1 h3 h2 h4 hb hd).1
      (rectangle_divides hk hm hc hM hcon h1 h3 h2 h4 hb hd).2
  refine ⟨F.image (cell k m A),?_,?_,?_⟩
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact ⟨A+z.1,z.2,rfl⟩
  · intro x hx y hy hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact congrArg _ (hcom _ _ ha hb hd)
  · have hi : ∀ x∈F, ∀ y∈F, cell k m A x=cell k m A y → x=y := by
      intro x hx y hy hxy
      exact hcom x y hx hy (dvd_of_eq hxy)
    rw [sum_image hi]
    exact hs

/-- Add successive unused cells from a single row to an interval of subset sums. -/
theorem extend_high_row {k m A C L N g X W : ℕ}
    (seed : ∀ n, g∣n → X≤n → n≤X+W →
      CoordRep k m A (fun z => z.1<C ∧ L≤z.2 ∧ z.2≤L+N) n)
    (hwidth : ∀ j≤N, cell k m A (C,L+j) ≤ W)
    (hdiv : ∀ j≤N, g ∣ cell k m A (C,L+j)) :
    ∀ n, g∣n → X≤n → n≤X+W+(∑ j ∈ range (N+1), cell k m A (C,L+j)) →
      CoordRep k m A (fun z => z.1≤C ∧ L≤z.2 ∧ z.2≤L+N) n := by
  let u (i : ℕ) := cell k m A (C,L+i)
  let P (t : ℕ) (z : ℕ×ℕ) := (z.1<C ∧ L≤z.2 ∧ z.2≤L+N) ∨
    (z.1=C ∧ L≤z.2 ∧ z.2<L+t)
  have h (t : ℕ) (ht : t≤N+1) : ∀ n, g∣n → X≤n → n≤X+W+∑ j ∈ range t, u j →
      CoordRep k m A (P t) n := by
    induction t with
    | zero =>
      intro n hg hn hu
      simp at hu
      obtain ⟨F,hF,hs⟩ := seed n hg hn hu
      exact ⟨F,fun z hz => Or.inl (hF z hz),hs⟩
    | succ i ih =>
      intro n hg hn hu
      have hi : i≤N := by omega
      let U := X+W+∑ j ∈ range i, u j
      have hmono {z} : P i z → P (i+1) z := by
        dsimp [P]; omega
      by_cases hsmall : n≤U
      · obtain ⟨F,hF,hs⟩ := ih (by omega) n hg hn hsmall
        exact ⟨F,fun z hz => hmono (hF z hz),hs⟩
      · have hstep : u i≤W := hwidth i hi
        have hbase : X+W≤U := Nat.le_add_right _ _
        rw [sum_range_succ] at hu
        have hle : n≤U+u i := by dsimp [U]; omega
        obtain ⟨F,hF,hs⟩ := ih (by omega) (n-u i) (Nat.dvd_sub hg (hdiv i hi))
          (by omega) (by omega)
        have hf : (C,L+i) ∉ F := by
          intro hbad
          have := hF _ hbad
          dsimp [P] at this
          omega
        refine ⟨insert (C,L+i) F,?_,?_⟩
        · intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact Or.inr ⟨rfl,by omega,by omega⟩
          · exact hmono (hF z hz)
        · rw [sum_insert hf,hs]
          change u i + (n-u i) = n
          omega
  intro n hg hn hu
  obtain ⟨F,hF,hs⟩ := h (N+1) le_rfl n hg hn hu
  refine ⟨F,?_,hs⟩
  intro z hz
  have := hF z hz
  dsimp [P] at this
  omega

end SunPrimitiveTheory

namespace SunPrimitiveTheory
open Finset

theorem seed_window {k m A L J N C : ℕ} (hm : 2 ≤ m) (hJ : 0<J)
    (hC : 2*(J*(m-1))<C) (hA : 0<A) (hc : k.Coprime m) (htot : (m-1).totient ∣ A)
    (hN : (m-1)*m^L/parityFactor k m ≤ N) :
    let g := parityFactor k m
    let H := (m-1)*m^L/g
    let P := seedBase k m A L (J*(m-1)) N
    let S := «prefix» k m A L H
    ∀ n, g∣n → P+S≤n → n≤P+((m-1)*m^L)*(J*(m^N-1)) →
      CoordRep k m A (fun z => z.1<C ∧ L≤z.2 ∧ z.2≤L+N) n := by
  let g := parityFactor k m
  let h := (m-1)*m^L
  let H := h/g
  let P := seedBase k m A L (J*(m-1)) N
  let S := «prefix» k m A L H
  change ∀ n, g∣n → P+S≤n → n≤P+h*(J*(m^N-1)) → _
  have hg : 0<g := parityFactor_pos _ _
  have hh : 0<h := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hP : g ∣ P := by
    obtain ⟨F,_,hs⟩ := bank_coverage k m A L J N hm hJ 0 (Nat.zero_le _)
    have hd : g ∣ ∑ z ∈ F, cell k m A z := Finset.dvd_sum (fun z _ => parityFactor_cell k m (A+z.1) z.2)
    simpa [P,hs] using hd
  intro n hn hlow hhigh
  obtain ⟨j,hj,hjmod⟩ := prefix_cover hm hg (step_gcd hm hc hA htot) (Nat.dvd_sub hn hP)
  change j<H at hj
  let s := «prefix» k m A L j
  have hsS : s≤S := prefix_mono k m A L (Nat.le_of_lt hj)
  have hsx : s≤n-P := by omega
  change s ≡ n-P [MOD h] at hjmod
  obtain ⟨t,ht⟩ := Nat.modEq_iff_dvd' hsx |>.mp hjmod
  have ht' : t≤J*(m^N-1) := Nat.le_of_mul_le_mul_left (by omega : h*t≤h*(J*(m^N-1))) hh
  obtain ⟨F,hF,hSum⟩ := bank_coverage k m A L J N hm hJ t ht'
  obtain ⟨Z,hZ,hZsum⟩ := prefix_points k m A L j
  have hdis : Disjoint F Z := by
    apply disjoint_left.mpr
    intro z hzF hzZ
    have := (hF z hzF).1
    have := (hZ z hzZ).1
    omega
  refine ⟨F ∪ Z,?_,?_⟩
  · intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨_,h1,h2,h3⟩ := hF z hz
      exact ⟨by omega,h2,h3⟩
    · obtain ⟨hz0,hlo,hhi⟩ := hZ z hz
      have hH : H≤N := hN
      exact ⟨by omega,hlo,by omega⟩
  · rw [sum_union hdis,hSum,hZsum]
    change P+h*t+s=n
    omega

end SunPrimitiveTheory

namespace SunPrimitiveTheory
open Finset

theorem local_coverage {k m g A C L N : ℕ} (hk : 2≤k) (hm : 2 ≤ m) (hc : k.Coprime m)
    (hg : g=(if Odd k ∧ Odd m then 2 else 1)) (hA : 0<A) (htot : (m-1).totient ∣ A)
    (hC : 2*(32*m*(m-1))<C) (hM : 4*k^C < m^L)
    (hcon : m^L ≡ 1 [MOD k^C]) (hsize : 4*m^N ≤ k^A)
    (hsharp : k^A < 4*m*m^N) (hlarge : 8*m ≤ k^A)
    (hN : (m-1)*m^L/g ≤ N) (hprefix : m^(L+(m-1)*m^L/g) ≤ k^A) :
    ∃ X Y, X ≤ (N*((32*m*(m-1))*k^(2*(32*m*(m-1)))) +
                  (32*m*m^L+2*((m-1)*m^L/g)))*k^A ∧
      (N+1)*k^C*k^A ≤ Y ∧
      ∀ n, g∣n → X≤n → n≤Y → PrimitiveSum k m n := by
  change g=parityFactor k m at hg
  subst g
  let g := parityFactor k m
  let M := m^L
  let h := (m-1)*M
  let H := h/g
  let J := 32*m
  let T := J*(m-1)
  let P := seedBase k m A L T N
  let S := «prefix» k m A L H
  let W := h*(J*(m^N-1))-S
  let X := P+S
  let tail := ∑ j ∈ range (N+1), cell k m A (C,L+j)
  have hJ : 0<J := by dsimp [J]; omega
  have hS : S ≤ 2*H*k^A := prefix_le (by omega : 0 < m) le_rfl hprefix
  have hyx : m^N ≤ k^A := by omega
  have hy : 2 ≤ m^N := by
    by_contra! h
    have hv := Nat.mul_le_mul_left (4*m) (by omega : m^N ≤ 1)
    omega
  have hMu : M ≤ h := Nat.le_mul_of_pos_left M (by omega)
  have hSH : S ≤ 2*h*k^A := le_trans hS (by
    have hH : H≤h := Nat.div_le_self _ _
    gcongr)
  have hroom : S+(k^C*k^A+M*m^N) ≤ h*(J*(m^N-1)) := by
    have hz : k^C ≤ h := le_trans (by change k^C ≤ m^L; omega) hMu
    simpa only [J, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      spare_width hMu hz hyx hy hsharp.le hSH
  have hw (j : ℕ) (hj : j≤N) : cell k m A (C,L+j) ≤ W := by
    have hcol : m^j ≤ m^N := Nat.pow_le_pow_right (by omega) hj
    have hmul := Nat.mul_le_mul_left M hcol
    change k^(A+C)+m^(L+j) ≤ h*(J*(m^N-1))-S
    rw [pow_add,pow_add,mul_comm (k^A)]
    change k^C*k^A+M*m^j ≤ h*(J*(m^N-1))-S
    omega
  have hseed (n : ℕ) (hd : g∣n) (hn : X≤n) (hn' : n≤X+W) :
      CoordRep k m A (fun z => z.1<C ∧ L≤z.2 ∧ z.2≤L+N) n := by
    have Hh := seed_window hm hJ hC hA hc htot hN n hd hn
    apply Hh
    change n ≤ P+h*(J*(m^N-1))
    change n ≤ P+S+(h*(J*(m^N-1))-S) at hn'
    omega
  refine ⟨X,X+W+tail,?_,?_,?_⟩
  · have hP : P ≤ N*(T*k^(2*T))*k^A + J*(M*m^N) := by
      simpa only [P,T,M,pow_add] using seed_bound k m A L J N hk hm
    exact left_endpoint_bound hP hS hyx
  · have hlo : (N+1)*k^C*k^A ≤ tail := calc
      _ = ∑ _j ∈ range (N+1), k^(A+C) := by simp [pow_add]; ring
      _ ≤ _ := by apply sum_le_sum; intro j _; exact Nat.le_add_right _ _
    omega
  · intro n hd hn hn'
    apply primitive_of_box hk hm hc hM hcon hsize
    exact extend_high_row hseed hw (fun j _ => parityFactor_cell k m (A+C) (L+j)) n hd hn hn'

end SunPrimitiveTheory

namespace SunPrimitiveTheory

/-- Uniformly glue the local intervals at the permitted multiples of E. -/
theorem complete_from_boxes {k m g E C G U A₀ : ℕ} (P : ℕ → Prop)
    (hk : 2≤k) (hm : 2 ≤ m) (hE : 0<E) (hscale : k^E*G<k^C)
    (boxes : ∀ A : ℕ, 0<A → E∣A → A₀≤A →
      ∃ X Y : ℕ, X≤(columnCount k m A*G+U)*k^A ∧
        (columnCount k m A+1)*k^C*k^A≤Y ∧
        ∀ n, g∣n → X≤n → n≤Y → P n) :
    ∃ B : ℕ, ∀ n≥B, g∣n → P n := by
  let d := k^E
  let v := k^E*(d*G+U)
  let start := A₀+4+4*m^v
  let row (i : ℕ) := E*(start+i)
  have hrow (i : ℕ) : start+i ≤ row i := Nat.le_mul_of_pos_left _ hE
  have hstart : 4≤ start ∧ A₀≤ start ∧ 4*m^v≤ start := by dsimp [start]; omega
  have next (i : ℕ) : row (i+1) = row i + E := by dsimp [row]; ring
  have hboxes (i : ℕ) := boxes (row i) (by have := hrow i; omega) (dvd_mul_right ..)
    (by have := hrow i; omega)
  choose X Y hx hy hw using hboxes
  have hy' (i : ℕ) : (columnCount k m (row i)+1)*k^(row i+C) ≤ Y i := by
    simpa only [pow_add, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hy i
  refine ⟨X 0, cover_of_overlapping X Y g P (fun i n hlo hup hg => hw i n hg hlo hup) ?_ ?_⟩
  · intro i
    have hb := hrow i
    have hcount : v≤columnCount k m (row i) := columnCount_large hk hm (by omega)
    have hpow : row i < k^(row i) := Nat.lt_pow_self hk
    have hstep := columnCount_step (A:=row i) (E:=E) (d:=d) hk hm (by omega)
      (Nat.le_of_lt (Nat.lt_pow_self (n:=d) hm))
    have hbnd := hx (i+1)
    rw [next] at hbnd
    have limit := Nat.mul_le_mul_right (k^(row i+E))
      (Nat.add_le_add_right (Nat.mul_le_mul_right G hstep) U)
    exact (scale_overlap hscale hcount (hbnd.trans limit) (hy' i)).trans (Nat.le_succ _)
  · intro n
    refine ⟨n,?_⟩
    have h1 : n≤row n+C := by have := hrow n; omega
    exact h1.trans ((Nat.lt_pow_self (n:=row n+C) hk).le.trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (hy' n)))

end SunPrimitiveTheory

namespace SunPrimitiveTheory

/-- For coprime bases, all sufficiently large targets of the required parity
have a representation in which no distinct summand divides another. -/
theorem primitive_coprime (k m : ℕ) (hk : 2≤k) (hm : 2 ≤ m) (cop : k.Coprime m) :
    ∃ B : ℕ, ∀ n≥B, (if Odd k ∧ Odd m then 2 else 1) ∣ n → PrimitiveSum k m n := by
  let g := if Odd k ∧ Odd m then 2 else 1
  let E := 2*(m-1).totient
  let T := 32*m*(m-1)
  let G := T*k^(2*T)
  have he : 0<E := Nat.mul_pos (by decide) (Nat.totient_pos.mpr (by omega))
  obtain ⟨C,L,hC,hCG,_,_,hM,hcon⟩ := choose_parameters k m (2*T) E G hk hm cop
  let H := (m-1)*m^L/g
  let U := 32*m*m^L+2*H
  let A₀ := 4+8*m+4*m^H+m^(L+H)
  have hCG' : k^E*G<k^C := by
    rw [show 2*k^E*G = 2*(k^E*G) by ring] at hCG
    omega
  apply complete_from_boxes (g:=g) (A₀:=A₀) (U:=U) (PrimitiveSum k m) hk hm he hCG'
  intro A hA hEA hbound
  have lp := (Nat.lt_pow_self (n:=A) hk).le
  have hx : 4≤k^A ∧ 8*m≤k^A ∧ 4*m^H≤A ∧ m^(L+H)≤k^A := by
    dsimp [A₀] at hbound
    omega
  have hstep := column_bounds (A:=A) hm hx.1
  have hsharp : k^A<4*m*m^(columnCount k m A) := by
    simpa only [pow_succ, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hstep.2
  exact local_coverage (g:=g) hk hm cop rfl hA ((dvd_mul_left ..).trans hEA)
    hC hM hcon hstep.1 hsharp hx.2.1 (columnCount_large hk hm hx.2.2.1) hx.2.2.2

end SunPrimitiveTheory

#print axioms SunPrimitiveTheory.primitive_coprime
