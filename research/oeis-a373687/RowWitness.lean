import LocalWitness

namespace PracticalPentagonal

open PracticalComplements ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem twice_pent (k : ℕ) : 2*pent k = k*(3*k-1) := by
  have he : 2 ∣ k*(3*k-1) := by
    by_cases h : 2 ∣ k
    · exact dvd_mul_of_dvd_left h _
    · have h' : 2 ∣ 3*k-1 := by omega
      exact dvd_mul_of_dvd_right h' _
  exact Nat.mul_div_cancel' he

theorem twice_pent_int (k : ℕ) : 2*(pent k:ℤ) = 3*(k:ℤ)^2-k := by
  cases k with
  | zero => decide
  | succ i =>
    have h := congrArg (fun v : ℕ => (v:ℤ)) (twice_pent (i+1))
    have hi : 1 ≤ 3*(i+1) := by omega
    push_cast [Nat.cast_sub hi] at h ⊢
    linear_combination h

theorem pent_mono : Monotone pent := by
  intro a b h
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem row_witness (n a b c : ℕ) (hb : b≤5) (hc : c=1 ∨ c=7 ∨ c=11)
    (S : ℕ) (hS : S=2^a*3^b*c)
    (hsig : (4*S^2)%5 = signature n)
    (hlo : 54*S^2+1+pent (5*c-1) ≤ n)
    (hhi : n ≤ (5*S)*σ 1 (5*S)) (hp : practical (5*S)) : representations n := by
  have h0 : 0<S := by
    rw [hS]
    have : 0<c := by omega
    positivity
  obtain ⟨j,hj,z,hz,hres⟩ := choose_index n c hc
  let u : ℤ := (n:ℤ)-(pent j:ℤ)
  have sig_cast : (4*(S:ℤ)^2)%5 = (signature n:ℤ) := by exact_mod_cast hsig
  have hs0 : (4*(S:ℤ)^2)%5 ≠ 0 := by
    rw [sig_cast]; unfold signature; split <;> decide
  have hr : ∃ y:ℤ, (2*(S:ℤ)) ∣ eqn u y := by
    rw [hS]; push_cast
    exact dyadic_root u z a b c hb hc hz
  obtain ⟨k,hk,hd⟩ := bounded_root u S h0 hs0 (hres.trans sig_cast.symm) hr
  have hpk : pent k ≤ 54*S^2 := by
    have h_sq := Nat.mul_self_le_mul_self hk
    have hsub := Nat.sub_le (3*k) 1
    have hbnd := Nat.mul_le_mul_left k hsub
    nlinarith only [twice_pent k,h_sq,hbnd]
  have hpj : pent j ≤ pent (5*c-1) := pent_mono (by omega)
  have hsum : pent k + pent j < n := by omega
  let rem := n-(pent k+pent j)
  have hrem : rem + (pent k+pent j) = n := Nat.sub_add_cancel (by omega)
  have hrem0 : 0<rem := by dsimp [rem]; omega
  have he : eqn u k = -2*(rem:ℤ) := by
    have h := congrArg (fun v : ℕ => (v:ℤ)) hrem
    push_cast at h
    unfold eqn u
    linear_combination -(twice_pent_int k) + 2*h
  obtain ⟨v,hv⟩ := hd
  have hdiv : (5*S) ∣ rem := by
    have hz' : (5*(S:ℤ)) ∣ (rem:ℤ) := ⟨-v,by rw [he] at hv; linarith⟩
    exact_mod_cast hz'
  obtain ⟨v,hv⟩ := hdiv
  have hv0 : 0<v := by by_contra! h; simp_all
  have hbound : v ≤ σ 1 (5*S) := by
    have h' : (5*S)*v ≤ (5*S)*σ 1 (5*S) := by rw [←hv]; omega
    exact Nat.le_of_mul_le_mul_left h' (by omega)
  refine ⟨rem,k,j,hrem0, ?_,by omega⟩
  rw [hv]
  exact practical_mul_sigma hp (by omega) hv0 (by omega)

end PracticalPentagonal
