import OMAStatements.S_oeis_a089695

namespace Magnanimous

/-- Interpret a decimal digit block from left to right, allowing leading zeros. -/
def value (w : List ℕ) : ℕ := Nat.ofDigits 10 w.reverse

/-- Every partition into consecutive nonempty digit blocks has a prime sum.
The one-block partition retains the original number. -/
def admissible (w : List ℕ) : Prop :=
  ∀ bs : List (List ℕ), bs.flatten = w → (∀ c ∈ bs, c ≠ []) → ((bs.map value).sum).Prime

end Magnanimous

/-! # Bounding the number of nonzero digits

Joining two adjacent digits d,e changes the singleton sum by 9d.
Greedily take disjoint pairs beginning at each occurrence of one fixed digit.
-/

namespace Magnanimous

private def capacity (d : ℕ) : List ℕ → ℕ
  | [] | [_] => 0
  | x :: y :: xs => if x=d then capacity d xs+1 else capacity d (y::xs)

private theorem count_capacity (d : ℕ) :
    ∀ w : List ℕ, w.count d ≤ 2*capacity d w+1
  | [] => by simp [capacity]
  | [x] => by by_cases hx : x=d <;> simp [capacity,hx]
  | x :: y :: xs => by
    by_cases hx : x=d
    · have ih := count_capacity d xs
      by_cases hy : y=d <;> simp [capacity,hx,hy] <;> omega
    · have ih := count_capacity d (y::xs)
      simpa only [capacity,if_neg hx,List.count_cons,beq_eq_false_iff_ne.mpr hx,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using ih

private def HasSum (w : List ℕ) (s : ℕ) : Prop :=
  ∃ bs : List (List ℕ), bs.flatten=w ∧ (∀ c ∈ bs, c ≠ []) ∧ (bs.map value).sum=s

private theorem singleton_sum (w : List ℕ) : HasSum w w.sum := by
  refine ⟨w.map fun x => [x], ?_, ?_, ?_⟩
  · induction w <;> simp_all
  · simp
  · simp [List.map_map, Function.comp_def,value]

private theorem prepend_block {w : List ℕ} {s : ℕ} (h : HasSum w s)
    (c : List ℕ) (hc : c≠[]) : HasSum (c++w) (value c+s) := by
  obtain ⟨bs,hf,hne,hs⟩ := h
  exact ⟨c::bs, by simp [hf], by simpa [hc] using hne, by simp [hs]⟩

private theorem realizable (d : ℕ) :
    ∀ (w : List ℕ) (j : ℕ), j ≤ capacity d w → HasSum w (w.sum+9*d*j)
  | [], j, hj => by
    have : j=0 := by simpa [capacity] using hj
    simpa [this] using singleton_sum []
  | [x], j, hj => by
    have : j=0 := by simpa [capacity] using hj
    simpa [this] using singleton_sum [x]
  | x::y::xs, j, hj => by
    by_cases hx : x=d
    · subst x
      cases j with
      | zero => simpa using singleton_sum (d::y::xs)
      | succ j =>
        have hj' : j ≤ capacity d xs := by simpa [capacity] using hj
        have he := prepend_block (realizable d xs j hj') [d,y] (by simp)
        convert he using 1 <;> simp [value,Nat.ofDigits] <;> try ring
    · have hj' : j ≤ capacity d (y::xs) := by simpa [capacity,hx] using hj
      have he := prepend_block (realizable d (y::xs) j hj') [x] (by simp)
      simpa [value,Nat.ofDigits,Nat.add_assoc] using he

private theorem count_le_sum (d : ℕ) (hd : 0<d) (w : List ℕ) : w.count d ≤ w.sum := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x=d <;> simp [hx] <;> omega

private theorem modular_choice :
    ∀ d : Fin 10, d.val ≠ 0 → ∀ s : Fin 11,
      ∃ j : Fin 11, (s.val+9*d.val*j.val)%11=0 := by decide +kernel

private theorem digit_count_le {w : List ℕ} (h : admissible w)
    {d : ℕ} (hpos : 0<d) (hsmall : d<10) : w.count d ≤ 21 := by
  by_contra! hmany
  have hc := count_capacity d w
  have hs := count_le_sum d hpos w
  obtain ⟨j,hj⟩ := modular_choice ⟨d,hsmall⟩ hpos.ne' ⟨w.sum%11,Nat.mod_lt _ (by decide)⟩
  change (w.sum%11+9*d*j.val)%11=0 at hj
  have hdiv : 11 ∣ w.sum+9*d*j.val := Nat.dvd_of_mod_eq_zero (by
    simpa only [Nat.mod_add_mod] using hj)
  obtain ⟨bs,hf,hne,hval⟩ := realizable d w j.val (by have := j.isLt; omega)
  have hp := h bs hf hne
  rw [hval] at hp
  rcases (Nat.dvd_prime hp).mp hdiv with hbad|heq <;> omega

private theorem sum_counts (w : List ℕ) (hd : ∀ a∈w, a<10) :
    (w.filter (· != 0)).length =
      w.count 1+w.count 2+w.count 3+w.count 4+w.count 5+
      w.count 6+w.count 7+w.count 8+w.count 9 := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hx : x<10 := hd x (by simp)
    have hxs := ih (by intro a ha; exact hd _ (by simp [ha]))
    interval_cases x <;> simp <;> omega

theorem nonzero_le {w : List ℕ} (h : admissible w) (hd : ∀ a∈w, a<10) :
    (w.filter (· != 0)).length ≤ 199 := by
  rw [sum_counts w hd]
  have H1 := digit_count_le h (by decide : 0<1) (by decide)
  have H2 := digit_count_le h (by decide : 0<2) (by decide)
  have H3 := digit_count_le h (by decide : 0<3) (by decide)
  have H4 := digit_count_le h (by decide : 0<4) (by decide)
  have H5 := digit_count_le h (by decide : 0<5) (by decide)
  have H6 := digit_count_le h (by decide : 0<6) (by decide)
  have H7 := digit_count_le h (by decide : 0<7) (by decide)
  have H8 := digit_count_le h (by decide : 0<8) (by decide)
  have H9 := digit_count_le h (by decide : 0<9) (by decide)
  omega

end Magnanimous

namespace Magnanimous

private def singletonBlocks (l : List ℕ) : List (List ℕ) := l.map (fun n => [n])

private theorem flatten_singletonBlocks (l : List ℕ) : (singletonBlocks l).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [singletonBlocks] using ih

private theorem sum_singletonBlocks (l : List ℕ) : ((singletonBlocks l).map value).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [singletonBlocks, value] using ih

private theorem nonempty_singletonBlocks {l c : List ℕ} (h : c ∈ singletonBlocks l) :
    c ≠ [] := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
  exact List.cons_ne_nil _ _

private theorem prime_merge_zeros {w pre post : List ℕ} {d j : ℕ}
    (h : admissible w) (he : w = pre ++ [d] ++ List.replicate j 0 ++ post)
    {t : ℕ} (ht : t ≤ j) : (pre.sum + 10 ^ t * d + post.sum).Prime := by
  let last := List.replicate (j-t) 0 ++ post
  let chunk := d :: List.replicate t 0
  let bs := singletonBlocks pre ++ [chunk] ++ singletonBlocks last
  have hf : bs.flatten = w := by
    rw [he]
    simp [bs, last, chunk, flatten_singletonBlocks, List.append_assoc]
    rw [← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le ht]
  have hn : ∀ c ∈ bs, c ≠ [] := by
    intro c hc
    simp only [bs, List.mem_append, List.mem_singleton] at hc
    rcases hc with (hc | rfl) | hc
    · exact nonempty_singletonBlocks hc
    · exact List.cons_ne_nil _ _
    · exact nonempty_singletonBlocks hc
  have hp := h bs hf hn
  have hv : value chunk = 10^t * d := by
    simp [chunk, value, Nat.ofDigits_append]
  simpa [bs, last, hv, sum_singletonBlocks, Nat.add_assoc] using hp

/-- All cuts into singleton blocks except for a digit together with some following
zeros are legitimate. Fermat's theorem bounds how many zeros it can be followed by. -/
theorem zero_run_lt {w pre post : List ℕ} {d j : ℕ} (h : admissible w)
    (he : w = pre ++ [d] ++ List.replicate j 0 ++ post) (hd : 0 < d)
    (_hd' : d < 10) : j < w.sum + 9*d + 1 := by
  by_contra! hbad
  let p := pre.sum + 10 * d + post.sum
  have hsum : w.sum = pre.sum + d + post.sum := by simp [he, Nat.add_assoc]
  have hp_le : p ≤ j := by dsimp [p]; omega
  have hj : 1 ≤ j := by omega
  have hprime : p.Prime := by simpa [p] using prime_merge_zeros h he hj
  have hbig := prime_merge_zeros h he hp_le
  have hf : 10 ^ p ≡ 10 [MOD p] := by
    rw [← Int.natCast_modEq_iff, Nat.cast_pow]
    exact Int.ModEq.pow_prime_eq_self hprime 10
  have hm : pre.sum + 10 ^ p * d + post.sum ≡ p [MOD p] :=
    (((hf.mul_right d).add_left pre.sum).add_right post.sum)
  have hdvd : p ∣ pre.sum + 10 ^ p * d + post.sum :=
    Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hpow : 10 < 10 ^ p := by
    simpa using (Nat.pow_lt_pow_right (a := 10) (by decide) hprime.one_lt)
  have hlt := Nat.mul_lt_mul_of_pos_right hpow hd
  rcases (Nat.dvd_prime hbig).mp hdvd with h1 | heq
  · exact hprime.ne_one h1
  · exact (Nat.add_lt_add_right (Nat.add_lt_add_left hlt pre.sum) post.sum).ne heq

end Magnanimous

namespace Magnanimous

private def firstZeros : List ℕ → ℕ
  | [] => 0
  | d :: rest => if d = 0 then firstZeros rest + 1 else 0

private theorem split_firstZeros (xs : List ℕ) :
    ∃ post, xs = List.replicate (firstZeros xs) 0 ++ post := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons d xs ih =>
    by_cases hd : d = 0
    · obtain ⟨post,hpost⟩ := ih
      refine ⟨post,?_⟩
      simpa [hd, firstZeros, List.replicate_succ] using
        congrArg (List.cons 0) hpost
    · exact ⟨d::xs, by simp [firstZeros, hd]⟩

private theorem digit_sum_le (xs : List ℕ) (h : ∀ d ∈ xs, d < 10) :
    xs.sum ≤ 9*(xs.filter (· != 0)).length := by
  induction xs with
  | nil => simp
  | cons d xs ih =>
    have hh := ih (fun a ha => h a (by simp [ha]))
    have hd := h d (by simp)
    by_cases hz : d=0 <;> simp [hz, Nat.mul_add] <;> omega

private theorem suffix_length {w : List ℕ}
    (hzero : ∀ (pre post : List ℕ) (d j : ℕ),
      w = pre ++ [d] ++ List.replicate j 0 ++ post → 0 < d → d < 10 → j < w.sum + 9*d + 1)
    (hdigits : ∀ d ∈ w, d < 10) (xs : List ℕ) (pre : List ℕ) (hw : w = pre ++ xs) :
    xs.length ≤ (xs.filter (· != 0)).length * (w.sum + 100) + firstZeros xs := by
  induction xs generalizing pre with
  | nil => simp [firstZeros]
  | cons d xs ih =>
    have hh := ih (pre++[d]) (by simpa [List.append_assoc] using hw)
    have hd := hdigits d (by rw [hw]; simp)
    by_cases hz : d=0
    · subst d
      simp [firstZeros]
      omega
    · obtain ⟨post,hpost⟩ := split_firstZeros xs
      have hshape : w = pre ++ [d] ++ List.replicate (firstZeros xs) 0 ++ post := by
        simpa [List.append_assoc] using hw.trans (congrArg (fun z => pre ++ d::z) hpost)
      have hzlen := hzero pre post d (firstZeros xs) hshape (Nat.pos_of_ne_zero hz) hd
      simp [hz,firstZeros,Nat.add_mul]
      omega

/-- A word with bounded nonzero-digit count and bounded zero runs has at most 400000 digits. -/
theorem length_le {w : List ℕ} (hnonzero : (w.filter (· != 0)).length ≤ 199)
    (hzero : ∀ (pre post : List ℕ) (d j : ℕ),
      w = pre ++ [d] ++ List.replicate j 0 ++ post → 0 < d → d < 10 → j < w.sum + 9*d + 1)
    (hdigits : ∀ d ∈ w, d < 10) (hfirst : w.head? ≠ some 0) : w.length ≤ 400000 := by
  have hstart : firstZeros w = 0 := by
    cases w with
    | nil => rfl
    | cons d ds =>
      have h : d≠0 := by simpa using hfirst
      simp [firstZeros,h]
  have hs := digit_sum_le w hdigits
  have hl := suffix_length hzero hdigits w [] (by simp)
  rw [hstart, Nat.add_zero] at hl
  have hcap := Nat.mul_le_mul hnonzero (show w.sum+100≤1891 by omega)
  exact hl.trans (hcap.trans (by decide))

end Magnanimous

/-! # There are finitely many decimal integers all of whose partition sums are prime -/

namespace Magnanimous

theorem member_lt {n : ℕ} (hn : 0 < n) (ha : admissible (Nat.digits 10 n).reverse) :
    n < 10 ^ (400000 : ℕ) := by
  let w := (Nat.digits 10 n).reverse
  have hd : ∀ d ∈ w, d < 10 := fun d h => Nat.digits_lt_base (by decide) (List.mem_reverse.mp h)
  have hf : w.head? ≠ some 0 := by
    dsimp [w]
    rw [List.head?_reverse, List.getLast?_eq_some_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')]
    exact fun h => Nat.getLast_digit_ne_zero 10 hn.ne' (Option.some.inj h)
  have hz : ∀ (pre post : List ℕ) (d j : ℕ), w = pre ++ [d] ++ List.replicate j 0 ++ post →
      0 < d → d < 10 → j < w.sum + 9*d + 1 :=
    fun _ _ _ _ he hp hlt => zero_run_lt ha he hp hlt
  exact (Nat.digits_length_le_iff (by decide : 1 < 10) n).mp
    (by simpa [w] using length_le (nonzero_le ha hd) hz hd hf)

theorem finite_all_splits : {n : ℕ | 0 < n ∧ admissible (Nat.digits 10 n).reverse}.Finite := by
  apply (Set.finite_Iio (10 ^ (400000 : ℕ) : ℕ)).subset
  exact fun n hn => member_lt hn.1 hn.2

end Magnanimous

theorem OMA.solution : type_of% @OMA.S_oeis_a089695.main := by
  exact Magnanimous.finite_all_splits
