import Mathlib.Data.Finset.Prod

namespace Erdos396SmallPrimes

def pack (p : ℕ) (z : ℕ × ℕ) : ℕ := z.2 + p * z.1

def appendDigits (p : ℕ) (s : Finset ℕ) (m : ℕ) : Finset ℕ :=
  (s.product (Finset.range m)).image (pack p)

theorem mem_appendDigits {p m n : ℕ} {s : Finset ℕ} (hp : 0 < p) (hm : m ≤ p) :
    n ∈ appendDigits p s m ↔ n / p ∈ s ∧ n % p < m := by
  constructor
  · intro h
    obtain ⟨⟨q, d⟩, hin, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hq, hd⟩ := Finset.mem_product.mp hin
    have hdm : d < m := Finset.mem_range.mp hd
    have hdp := lt_of_lt_of_le hdm hm
    simpa [pack, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hdp,
      Nat.mod_eq_of_lt hdp] using And.intro hq hdm
  · rintro ⟨hq, hd⟩
    exact Finset.mem_image.mpr ⟨(n / p, n % p), Finset.mem_product.mpr
      ⟨hq, Finset.mem_range.mpr hd⟩, Nat.mod_add_div n p⟩

theorem card_appendDigits (p m : ℕ) (s : Finset ℕ) (hp : 0 < p) (hm : m ≤ p) :
    (appendDigits p s m).card = s.card * m := by
  unfold appendDigits
  rw [Finset.card_image_of_injOn]
  · exact (Finset.card_product s (Finset.range m)).trans (by rw [Finset.card_range])
  intro ⟨q,d⟩ hx ⟨t,e⟩ hy h
  have hd := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_product.mp hx).2) hm
  have he := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_product.mp hy).2) hm
  have hq := congrArg (· / p) h
  have hr := congrArg (· % p) h
  apply Prod.ext
  · simpa [pack, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hd, Nat.div_eq_of_lt he] using hq
  · simpa [pack, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt he] using hr

def words (p m : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | j+1 => appendDigits p (words p m j) m

def digitsBelow (p m : ℕ) : ℕ → ℕ → Prop
  | 0, n => n = 0
  | j+1, n => digitsBelow p m j (n / p) ∧ n % p < m

theorem mem_words {p m : ℕ} (hp : 0 < p) (hm : m ≤ p) (j n : ℕ) :
    n ∈ words p m j ↔ digitsBelow p m j n := by
  induction j generalizing n with
  | zero => simp [words, digitsBelow]
  | succ j ih => rw [words, digitsBelow, mem_appendDigits hp hm, ih]

theorem card_words {p m : ℕ} (hp : 0 < p) (hm : m ≤ p) (j : ℕ) :
    (words p m j).card = m ^ j := by
  induction j with
  | zero => simp [words]
  | succ j ih => rw [words, card_appendDigits _ _ _ hp hm, ih, pow_succ]

theorem count_shifted_no_carry_words {p L : ℕ} (hp : 0 < p) (hL : L ≤ p) (j : ℕ) :
    (appendDigits p (words p ((p+1)/2) j) L).card = L * ((p+1)/2)^j := by
  have hm : (p+1)/2 ≤ p := by omega
  rw [card_appendDigits _ _ _ hp hL, card_words hp hm, Nat.mul_comm]

#print axioms count_shifted_no_carry_words
#print axioms mem_appendDigits
#print axioms mem_words

end Erdos396SmallPrimes
