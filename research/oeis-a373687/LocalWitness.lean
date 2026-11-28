import FiniteCover

namespace PracticalPentagonal

def signature (n : ℕ) : ℕ := if n%5 < 2 then 1 else 4

theorem eqn_congr {u v x y m : ℤ} (hn : m ∣ u-v) (hk : m ∣ x-y) :
    m ∣ eqn u x - eqn v y := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hk
  refine ⟨b*(3*(x+y)-1)-2*a, ?_⟩
  unfold eqn
  linear_combination -2*ha + (3*(x+y)-1)*hb

theorem transport_root {u v x y m : ℤ} (hn : m ∣ u-v)
    (hk : m ∣ x-y) (h : m ∣ eqn v y) : m ∣ eqn u x :=
  (dvd_sub_left h).mp (eqn_congr hn hk)

private theorem roots243 :
    ∀ v : Fin 243, ∃ x : Fin 486, (486:ℤ) ∣ eqn v x := by decide +kernel

private theorem root_at_486 (n : ℤ) : ∃ x : ℤ, 486 ∣ eqn n x := by
  let v : Fin 243 := ⟨(n%243).toNat, by omega⟩
  obtain ⟨x,hx⟩ := roots243 v
  have hv : (v:ℤ) = n%243 := by dsimp [v]; omega
  refine ⟨x, (dvd_sub_left hx).mp ?_⟩
  refine ⟨-(n/243), ?_⟩
  unfold eqn
  rw [hv]
  omega

private def SeedTest (c : ℕ) : Prop :=
  ∀ v : Fin (5*c), ∃ j : Fin (5*c), ∃ z : Fin c,
    (c:ℤ) ∣ eqn ((v:ℤ)-(pent j:ℤ)) z ∧
    (24*((v:ℤ)-(pent j:ℤ))+1)%5 = (signature v:ℤ)

private instance (c : ℕ) : Decidable (SeedTest c) := by unfold SeedTest; infer_instance

private theorem seed_1 : SeedTest 1 := by decide +kernel
private theorem seed_7 : SeedTest 7 := by decide +kernel
private theorem seed_11 : SeedTest 11 := by decide +kernel

theorem choose_index (n c : ℕ) (hc : c=1 ∨ c=7 ∨ c=11) :
    ∃ j<5*c, ∃ z : ℤ, (c:ℤ) ∣ eqn ((n:ℤ)-(pent j:ℤ)) z ∧
      (24*((n:ℤ)-(pent j:ℤ))+1)%5 = (signature n:ℤ) := by
  have H : SeedTest c := by rcases hc with h|h|h <;> subst c <;> first | exact seed_1 | exact seed_7 | exact seed_11
  have hc0 : 0 < 5*c := by omega
  let v : Fin (5*c) := ⟨n%(5*c), Nat.mod_lt _ hc0⟩
  obtain ⟨j,z,hr,hs⟩ := H v
  have hv : (v:ℤ) = (n:ℤ)%((5:ℤ)*c) := by simp [v]
  have hn : ((5:ℤ)*c) ∣ (n:ℤ)-v := by rw [hv]; exact Int.dvd_self_sub_emod
  obtain ⟨a,ha⟩ := hn
  have h5 : (n:ℤ)%5 = (v:ℤ)%5 := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(c*a), by linear_combination -ha⟩
  have hsig : signature n = signature v := by
    unfold signature
    have hnat : n%5 = (v:ℕ)%5 := by exact_mod_cast h5
    rw [hnat]
  refine ⟨j,j.isLt,z,transport_root ?_ (by simp) hr, ?_⟩
  · exact ⟨5*a, by linear_combination ha⟩
  · rw [hsig, ← hs]
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(24*c*a), by linear_combination -24*ha⟩

theorem combined_seed (n z : ℤ) (c : ℕ) (hc : c=1 ∨ c=7 ∨ c=11)
    (hz : (c:ℤ) ∣ eqn n z) : ∃ x : ℤ, (486*(c:ℤ)) ∣ eqn n x := by
  obtain ⟨x,hx⟩ := root_at_486 n
  rcases hc with h|h|h <;> subst c
  · exact ⟨x, by simpa using hx⟩
  · let y := x + 486*5*(z-x)
    have h₁ : (486:ℤ) ∣ eqn n y :=
      transport_root (by simp) ⟨5*(z-x), by dsimp [y]; ring⟩ hx
    have h₂ : (7:ℤ) ∣ eqn n y :=
      transport_root (by simp) ⟨347*(z-x), by dsimp [y]; ring⟩ hz
    exact ⟨y,(show IsCoprime (486:ℤ) 7 from ⟨-2,139,by decide⟩).mul_dvd h₁ h₂⟩
  · let y := x + 486*6*(z-x)
    have h₁ : (486:ℤ) ∣ eqn n y :=
      transport_root (by simp) ⟨6*(z-x), by dsimp [y]; ring⟩ hx
    have h₂ : (11:ℤ) ∣ eqn n y :=
      transport_root (by simp) ⟨265*(z-x), by dsimp [y]; ring⟩ hz
    exact ⟨y,(show IsCoprime (486:ℤ) 11 from ⟨-5,221,by decide⟩).mul_dvd h₁ h₂⟩

private def red5 (z : ℤ) : Fin 5 := ⟨(z%5).toNat, by omega⟩

private theorem red5_mod (z : ℤ) : (red5 z:ℤ) ≡ z [ZMOD 5] := by
  have h : (red5 z:ℤ) = z%5 := by dsimp [red5]; omega
  simp [Int.ModEq,h]

private theorem mid_five :
    ∀ u s x : Fin 5, (4*(s:ℤ)^2)%5 ≠ 0 →
      (24*(u:ℤ)+1)%5 = (4*(s:ℤ)^2)%5 →
      ∃ t : Fin 3, (5:ℤ) ∣ eqn u ((x:ℤ)+2*s*t) := by decide +kernel

theorem middle_three (u s x : ℤ) (hs : (4*s^2)%5 ≠ 0)
    (h : (24*u+1)%5 = (4*s^2)%5) :
    ∃ t : Fin 3, (5:ℤ) ∣ eqn u (x+2*s*t) := by
  have hu' := ((Int.ModEq.refl (n:=5) 24).mul (red5_mod u)).add (Int.ModEq.refl 1)
  have hs' := (Int.ModEq.refl (n:=5) 4).mul ((red5_mod s).pow 2)
  obtain ⟨t,ht⟩ := mid_five (red5 u) (red5 s) (red5 x)
    (by rw [show (4*(red5 s:ℤ)^2)%5 = (4*s^2)%5 from hs']; exact hs)
    (hu'.trans ((show 24*u+1 ≡ 4*s^2 [ZMOD 5] from h).trans hs'.symm))
  exact ⟨t,transport_root (red5_mod u).dvd
    ((red5_mod x).add (((Int.ModEq.refl 2).mul (red5_mod s)).mul (Int.ModEq.refl (t:ℤ)))).dvd ht⟩

theorem dyadic_root (u z : ℤ) (a b c : ℕ) (hb : b≤5) (hc : c=1 ∨ c=7 ∨ c=11)
    (hz : (c:ℤ) ∣ eqn u z) :
    ∃ k : ℤ, (2*(2^a*3^b*(c:ℤ))) ∣ eqn u k := by
  obtain ⟨x,hx⟩ := combined_seed u z c hc hz
  obtain ⟨y,_,hy⟩ := lift_dyadic (show (2:ℤ) ∣ 486*c from ⟨243*c,by ring⟩) hx a
  have hpow : (3:ℤ)^b ∣ 3^5 := pow_dvd_pow _ hb
  obtain ⟨w,hw⟩ := hpow
  refine ⟨y, Dvd.dvd.trans ?_ hy⟩
  exact ⟨w,by linear_combination (2*(c:ℤ)*2^a)*hw⟩

theorem bounded_root (u : ℤ) (s : ℕ) (hs0 : 0<s)
    (hs : (4*(s:ℤ)^2)%5 ≠ 0) (he : (24*u+1)%5 = (4*(s:ℤ)^2)%5)
    (hr : ∃ y : ℤ, (2*(s:ℤ)) ∣ eqn u y) :
    ∃ k : ℕ, k≤6*s ∧ (2*(5*(s:ℤ))) ∣ eqn u k := by
  obtain ⟨y,hy⟩ := hr
  let x := y%(2*(s:ℤ))
  obtain ⟨t,ht⟩ := middle_three u s x hs he
  let k : ℤ := x + 2*s*t
  have hpos : 0 < 2*(s:ℤ) := by positivity
  have hx0 : 0 ≤ x := Int.emod_nonneg _ (by omega)
  have hx1 : x < 2*(s:ℤ) := Int.emod_lt_of_pos _ hpos
  have ht' : (t:ℤ) ≤ 2 := by have h := t.isLt; omega
  have ht0 : 0 ≤ (t:ℤ) := by positivity
  have hk0 : 0 ≤ k := by dsimp [k]; positivity
  have hk1 : k ≤ 6*(s:ℤ) := by dsimp [k]; nlinarith [mul_nonneg (le_of_lt hpos) (sub_nonneg.mpr ht')]
  have mod2 : (2*(s:ℤ)) ∣ eqn u k := by
    apply transport_root (by simp) _ hy
    have z : (2*(s:ℤ)) ∣ x-y := Int.dvd_emod_sub_self
    rw [show k-y = (x-y)+(2*(s:ℤ))*(t:ℤ) by dsimp [k]; ring]
    exact dvd_add z (dvd_mul_right (2*(s:ℤ)) (t:ℤ))
  have hnot : ¬ (5:ℤ) ∣ 2*(s:ℤ) := by
    rintro ⟨w,hw⟩
    apply hs
    apply Int.emod_eq_zero_of_dvd
    exact ⟨w*(2*s), by linear_combination 2*(s:ℤ)*hw⟩
  obtain ⟨v,hv⟩ := mod2
  have h5 : (5:ℤ) ∣ (2*(s:ℤ))*v := by rw [← hv]; exact ht
  obtain ⟨w,hw⟩ := ((show Prime (5:ℤ) by norm_num).dvd_mul.mp h5).resolve_left hnot
  refine ⟨k.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hk0, hv, hw]
  exact ⟨w,by ring⟩

end PracticalPentagonal
