import CatalogTriage.A373687.PentagonalLifting

namespace SunPentagonal

open PracticalComplements PracticalPentagonal ArithmeticFunction
open scoped ArithmeticFunction.sigma

def pent (k : ℤ) : ℤ := k * (3*k-1) / 2

def Represented (n : ℕ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ practical t ∧ ∃ k : ℤ, (n : ℤ) = t + pent k

def Roots (m : ℕ) : Prop := ∀ n : ℕ, ∃ k : ℤ, 2*(m : ℤ) ∣ eqn n k

private theorem sigma_double {m : ℕ} (hm : 0 < m) : 2*(σ 1 m)+1 ≤ σ 1 (2*m) := by
  simp only [sigma_one_apply]
  let ds := m.divisors.image (2*·)
  have hsub : insert 1 ds ⊆ (2*m).divisors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by positivity⟩
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hd).1, by positivity⟩
  have hnot : 1 ∉ ds := by
    intro h
    obtain ⟨d,_,hd⟩ := Finset.mem_image.mp h
    omega
  have hsum : (∑ d ∈ ds, d) = 2*∑ d ∈ m.divisors, d := by
    unfold ds
    rw [Finset.sum_image, Finset.mul_sum]
    intro u _ v _ he
    exact Nat.mul_left_cancel (by decide : 0 < 2) he
  calc
    _ = ∑ d ∈ insert 1 ds, d := by rw [Finset.sum_insert hnot, hsum]; omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)

private theorem finite_roots {m : ℕ} (hm : 0 < m)
    (h : ∀ i : Fin m, ∃ j : Fin (2*m), 2*(m:ℤ) ∣ eqn i.val j.val) : Roots m := by
  intro n
  obtain ⟨j,t,ht⟩ := h ⟨n % m, Nat.mod_lt n hm⟩
  have hsplit : (n:ℤ) = (n % m : ℕ) + (m:ℤ)*(n / m : ℕ) := by
    exact_mod_cast (Nat.mod_add_div n m).symm
  refine ⟨j.val,t-(n / m : ℕ),?_⟩
  change eqn (n % m : ℕ) (j.val : ℤ) = _ at ht
  unfold eqn at ht ⊢
  linear_combination ht - 2*hsplit

private theorem roots_double {m : ℕ} (h : Roots m) : Roots (2*m) := by
  intro n
  obtain ⟨k,hk⟩ := h n
  obtain ⟨x,_,hr⟩ := lift_double (dvd_mul_right 2 (m:ℤ)) hk
  exact ⟨x, by simpa using hr⟩

private theorem pent_twice (k : ℤ) : 2*pent k = k*(3*k-1) := by
  have h : 2 ∣ k*(3*k-1) := by
    have h0 := Int.emod_nonneg k (by decide : (2:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos k (by decide : (0:ℤ) < 2)
    by_cases he : k%2 = 0
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero he) _
    · apply dvd_mul_of_dvd_right
      exact ⟨3*(k/2)+1,by omega⟩
  exact Int.mul_ediv_cancel' h

private theorem centered {m n : ℕ} (hm : 0 < m) (hr : Roots m) :
    ∃ k : ℤ, -(m:ℤ) ≤ k ∧ k ≤ m ∧ (m:ℤ) ∣ (n:ℤ)-pent k := by
  obtain ⟨j,t,ht⟩ := hr n
  let M := (m:ℤ)
  let q := (j+M)/(2*M)
  let k := (j+M)%(2*M)-M
  have hM : 0 < M := by dsimp [M]; exact_mod_cast hm
  have he : j = k+2*M*q := by
    have := Int.emod_add_mul_ediv (j+M) (2*M)
    dsimp [k,q]; linarith
  have h0 := Int.emod_nonneg (j+M) (by positivity : 2*M ≠ 0)
  have h1 := Int.emod_lt_of_pos (j+M) (by positivity : 0 < 2*M)
  refine ⟨k,by dsimp [k]; linarith,by dsimp [k]; linarith, ?_⟩
  change eqn n j = 2*M*t at ht
  refine ⟨q*(6*k+6*M*q-1)-t, ?_⟩
  unfold eqn at ht
  rw [he] at ht
  change (n:ℤ)-pent k = M*_
  have hp2 := pent_twice k
  clear_value k q M
  nlinarith only [ht,hp2]

private theorem pent_nonneg (k : ℤ) : 0 ≤ pent k := by
  have hp := pent_twice k
  by_cases h : 0 < k
  · nlinarith [mul_nonneg (by omega : 0≤k) (by omega : 0≤3*k-1)]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (by omega : k≤0) (by omega : 3*k-1≤0)]

def Row (n : ℕ) : Prop := ∃ m : ℕ, 3 ≤ m ∧ practical m ∧ Roots m ∧
  3*m^2+m < 2*n ∧ n ≤ m*(σ 1 m+1)

theorem row_represents {n : ℕ} (h : Row n) : Represented n := by
  obtain ⟨m,hm,hp,hr,hl,hu⟩ := h
  obtain ⟨k,h0,h1,t,ht⟩ := centered (n := n) (by omega : 0 < m) hr
  have hp2 := pent_twice k
  have hk2 : k^2 ≤ (m:ℤ)^2 := by nlinarith [mul_nonneg (by omega : 0≤(m:ℤ)-k) (by omega : 0≤(m:ℤ)+k)]
  have hli : 3*(m:ℤ)^2+m < 2*(n:ℤ) := by exact_mod_cast hl
  have hn : pent k < n := by nlinarith
  have hti : 0 < t := by
    by_contra! hn'
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤(m:ℤ)) hn'
    omega
  have hbound : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
  have hmul : (m:ℤ)*t ≤ n := by have := pent_nonneg k; omega
  have hnat : m*t.toNat ≤ n := by
    rw [← hbound] at hmul
    exact_mod_cast hmul
  have htbound : t.toNat ≤ σ 1 m+1 := Nat.le_of_mul_le_mul_left (hnat.trans hu) (by omega)
  refine ⟨m*t.toNat, Nat.mul_pos (by omega) (by omega),
    practical_mul_sigma hp (by omega) (by omega) htbound,k,?_⟩
  push_cast
  rw [hbound]
  omega

private theorem row_double {t n : ℕ} (h : Row t) (hl : 4*t ≤ n+3) (hu : n ≤ 4*t) :
    Row n := by
  obtain ⟨m,hm,hp,hr,hlo,hhi⟩ := h
  have hsig := sigma_double (by omega : 0 < m)
  have hsigpos := whole_le_sigma (by omega : 0 < m)
  refine ⟨2*m,by omega, by simpa [Nat.mul_comm] using
    (practical_mul_sigma hp (by omega) (by omega : 0 < 2) (by omega)),roots_double hr,?_,?_⟩
  · nlinarith
  · nlinarith [Nat.mul_le_mul_left (2*m) hsig]

set_option maxRecDepth 8192 in
private theorem base_roots {m : ℕ} (h : m=48 ∨ m=54 ∨ m=64 ∨ m=72) : Roots m := by
  rcases h with rfl|rfl|rfl|rfl <;> apply finite_roots (by decide) <;> decide +kernel

private theorem base_rows {n : ℕ} (hn : 3481 ≤ n) (hn' : n ≤ 13924) : Row n := by
  by_cases h1 : n ≤ 6000
  · refine ⟨48,by decide,?_,base_roots (Or.inl rfl),by omega,?_⟩
    · exact practical_base 4 1 3 (by decide) (by decide)
    · change n ≤ 6000; omega
  by_cases h2 : n ≤ 6534
  · refine ⟨54,by decide,?_,base_roots (Or.inr (Or.inl rfl)),by omega,?_⟩
    · exact practical_base 1 3 3 (by decide) (by decide)
    · change n ≤ 6534; omega
  by_cases h3 : n ≤ 8192
  · refine ⟨64,by decide,?_,base_roots (Or.inr (Or.inr (Or.inl rfl))),by omega,?_⟩
    · exact practical_base 6 0 2 (by decide) (by decide)
    · change n ≤ 8192; omega
  · refine ⟨72,by decide,?_,base_roots (Or.inr (Or.inr (Or.inr rfl))),by omega,?_⟩
    · exact practical_base 3 2 3 (by decide) (by decide)
    · change n ≤ 14112; omega

theorem row_of_large (n : ℕ) (hn : 3481 ≤ n) : Row n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 13924
    · exact base_rows hn h
    · exact row_double (ih ((n+3)/4) (by omega) (by omega)) (by omega) (by omega)

end SunPentagonal

#print axioms SunPentagonal.row_represents
#print axioms SunPentagonal.row_of_large
