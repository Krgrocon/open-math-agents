import CatalogTriage.A336431.Closure.UniversalTail.Arithmetic
import CatalogTriage.A336431.Closure.Lean.Eventual

namespace HeptagonalAnnulus

open ArithmeticFunction PracticalComplements PracticalPentagonal
open scoped ArithmeticFunction.sigma

private theorem residual_congr {w x y : ℤ} (n : ℕ) (h : x ≡ y [ZMOD w]) :
    residual n x ≡ residual n y [ZMOD w] :=
  Int.ModEq.rfl.sub (h.mul ((h.mul_left 5).sub Int.ModEq.rfl))

/-- Pick a root of the desired parity in a single positive master period. -/
private theorem master_phase (n a b : ℕ) (E : Fin 2) {m : ℕ} (hm : m=2^a*5^b) :
    ∃ z : ℤ, 0 ≤ z ∧ z < 2*(m:ℤ) ∧ z%2=E.val ∧ 2*(m:ℤ) ∣ residual n z := by
  have hm0 : 0 < (m:ℤ) := by rw [hm]; positivity
  let W := 2*(m:ℤ)
  obtain ⟨y,hy,_,_,hd⟩ := centered_roots n a b m hm E
  have hsub : W ∣ 2*((2*m:ℕ):ℤ) := by
    have hw : ((2*m:ℕ):ℤ)=W := by simp [W]
    rw [hw]
    exact dvd_mul_left W 2
  have hmod := Int.mod_modEq y W
  have parity : y%W ≡ y [ZMOD 2] := hmod.of_dvd (dvd_mul_right 2 (m:ℤ))
  exact ⟨y%W,Int.emod_nonneg _ (by dsimp [W]; positivity),
    Int.emod_lt_of_pos _ (by positivity),parity.eq.trans hy,
    (residual_congr n hmod).dvd_iff.2 (hsub.trans hd)⟩

private theorem band_one {lo hi A F h n : ℕ} (hlo : 0 < lo) (hband : TailBand lo hi A F)
    (low : 5*(2^h*lo)^2 ≤ 2*n) (high : 2*n ≤ 5*(2^h*hi)^2) (E : Fin 2) :
    ∃ k : ℤ, k%2=E.val ∧ witness n k := by
  let s : ℕ := 2^h
  let Q : ℕ := 2^A*5^F
  have hs : 0 < s := by dsimp [s]; positivity
  have hsR : (0:ℝ) < s := by exact_mod_cast hs
  have hsI : (1:ℤ) ≤ s := by exact_mod_cast hs
  have big : s*Q=2^(h+A)*5^F := by dsimp [s,Q]; rw [pow_add]; ring
  obtain ⟨z,hz,hz',he,hd⟩ := master_phase n (h+A) F E big
  let x : ℝ := (z:ℝ)/s
  have hx : 0 ≤ x := div_nonneg (by exact_mod_cast hz) hsR.le
  have hx' : x ≤ 2*(Q:ℝ) := by
    apply (div_le_iff₀ hsR).2
    have hh : (z:ℝ) < 2*(s*Q:ℕ) := by exact_mod_cast hz'
    push_cast at hh
    linarith only [hh]
  obtain ⟨a,b,r,j,ha,ha',hb,coef,lower,upper⟩ := hband x hx hx'
  let q : ℕ := 2^a*5^b
  have hq : 0 < q := by dsimp [q]; positivity
  let m : ℕ := s*q
  have hm : 0 < m := Nat.mul_pos hs hq
  have hqq : q ∣ Q := Nat.mul_dvd_mul (pow_dvd_pow 2 ha') (pow_dvd_pow 5 hb)
  have hdv : 2*(m:ℤ) ∣ 2*((s*Q:ℕ):ℤ) := by
    exact_mod_cast Nat.mul_dvd_mul_left 2 (Nat.mul_dvd_mul_left s hqq)
  let k : ℤ := z-2*(m:ℤ)*j
  have hc : k ≡ z [ZMOD 2*(m:ℤ)] := Int.modEq_iff_dvd.2 ⟨j,by dsimp [k]; ring⟩
  have hk : 2*(m:ℤ) ∣ residual n k := (residual_congr n hc).dvd_iff.2 (hdv.trans hd)
  have parity : k ≡ z [ZMOD 2] := hc.of_dvd (dvd_mul_right 2 (m:ℤ))
  refine ⟨k,parity.eq.trans he,?_⟩
  have rel : (k:ℝ)=(s:ℝ)*(x-2*(q:ℝ)*(j:ℝ)) := by
    dsimp [k,x,m]
    push_cast
    field_simp
  have ab : ((|k|:ℤ):ℝ)=(s:ℝ)*|x-2*(q:ℝ)*(j:ℝ)| := by
    rw [Int.cast_abs,rel,abs_mul,abs_of_pos hsR]
  have ablo : (s:ℤ)*r ≤ |k| := by
    have hhh := mul_le_mul_of_nonneg_left lower hsR.le
    change (s:ℝ)*r ≤ (s:ℝ)*|x-2*(q:ℝ)*(j:ℝ)| at hhh
    rw [←ab] at hhh
    exact_mod_cast hhh
  have abhi : |k| ≤ (s:ℤ)*((lo:ℤ)-1) := by
    have hhh := mul_le_mul_of_nonneg_left upper hsR.le
    change (s:ℝ)*|x-2*(q:ℝ)*(j:ℝ)| ≤ (s:ℝ)*((lo-1:ℕ):ℝ) at hhh
    rw [←ab,Nat.cast_sub (by omega : 1 ≤ lo),Nat.cast_one] at hhh
    exact_mod_cast hhh
  let cap := smoothSigma a b+1
  have hh := radial_bounds (n:=n) (s:=(s:ℤ)) (l:=(lo:ℤ)) (h:=(hi:ℤ)) (r:=(r:ℤ))
    (q:=(q:ℤ)) (cap:=(cap:ℤ)) hsI (by positivity) (by exact_mod_cast low)
    (by exact_mod_cast high) (by exact_mod_cast coef) ablo abhi
  have hcap : s*cap ≤ σ 1 m+1 := by
    dsimp [cap]
    rw [smoothSigma_eq]
    exact dyadic_capacity h hq
  have hicap : (s:ℤ)*(cap:ℤ) ≤ ((σ 1 m:ℕ):ℤ)+1 := by exact_mod_cast hcap
  have hm' : m=2^(h+a)*5^b := by dsimp [m,q,s]; rw [pow_add]; ring
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ h+a)
  have pm : practical m := hm' ▸ practical_base (h+a) b 5 (by decide) (by omega)
  apply witness_of_capacity hm pm hk hh.1
  have hz1 : (m:ℤ)=(s:ℤ)*q := by simp [m]
  have hmid : residual n k ≤ 2*(m:ℤ)*((s:ℤ)*(cap:ℤ)) := by
    simpa only [←hz1] using hh.2
  exact hmid.trans (mul_le_mul_of_nonneg_left hicap (by positivity : 0 ≤ 2*(m:ℤ)))

/-- A complete phase certificate for one seed band works for every dyadic dilation. -/
theorem tail_band_sound {lo hi A F h n : ℕ} (hlo : 0 < lo) (hband : TailBand lo hi A F)
    (low : 5*(2^h*lo)^2 ≤ 2*n) (high : 2*n ≤ 5*(2^h*hi)^2) : TwoPractical n := by
  obtain ⟨x,hx,t,ht,pt,ex⟩ := band_one hlo hband low high 0
  obtain ⟨y,hy,u,hu,pu,ey⟩ := band_one hlo hband low high 1
  have hxy : x≠y := by rintro rfl; omega
  refine ⟨x,y,t,u,hxy,?_,ht,hu,pt,pu,ex,ey⟩
  rintro rfl
  exact hxy (G_injective (by omega))

end HeptagonalAnnulus
#print axioms HeptagonalAnnulus.tail_band_sound
