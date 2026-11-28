import OMAStatements.S_oeis_a089696

namespace MagnanimousProduct

/-- A list of pair labels selected from disjoint adjacent positions of a word. -/
inductive Strip : List ℕ → List (ℕ × ℕ) → Prop
  | empty : Strip [] []
  | digit (a : ℕ) {w l} : Strip w l → Strip (a::w) l
  | pair (a b : ℕ) {w l} : Strip w l → Strip (a::b::w) ((a,b)::l)

end MagnanimousProduct

namespace MagnanimousProduct

/-- Exactly k marked occurrences remain, and rest lists the unmarked digits. -/
inductive Marked (d e : ℕ) : List ℕ → ℕ → List ℕ → Prop
  | empty : Marked d e [] 0 []
  | digit (a : ℕ) {w k rest} : Marked d e w k rest → Marked d e (a::w) k (a::rest)
  | hit {w k rest} : Marked d e w k rest → Marked d e (d::e::w) (k+1) rest

private theorem mark_none (d e : ℕ) (w : List ℕ) : Marked d e w 0 w := by
  induction w with
  | nil => exact .empty
  | cons a w ih => exact .digit a ih

theorem select_pairs {d e k : ℕ} {w : List ℕ} {l : List (ℕ×ℕ)}
    (h : Strip w l) (hk : k ≤ l.count (d,e)) : ∃ rest, Marked d e w k rest := by
  induction h generalizing k with
  | empty =>
    have he : k=0 := by simpa using hk
    subst k
    exact ⟨[],.empty⟩
  | digit a _ ih =>
    obtain ⟨r,hr⟩ := ih hk
    exact ⟨_,.digit a hr⟩
  | @pair a b w l _ ih =>
    cases k with
    | zero => exact ⟨_,mark_none d e _⟩
    | succ k =>
      by_cases same : (a,b)=(d,e)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        have hle : k ≤ l.count (a,b) := by simpa using hk
        obtain ⟨r,hr⟩ := ih hle
        exact ⟨r,.hit hr⟩
      · have hle : k+1 ≤ l.count (d,e) := by simpa [List.count_cons,same] using hk
        obtain ⟨r,hr⟩ := ih hle
        exact ⟨_,.digit a (.digit b hr)⟩

theorem rest_subset {d e k : ℕ} {w rest : List ℕ} (h : Marked d e w k rest) :
    ∀ x ∈ rest, x ∈ w := by
  induction h with
  | empty => simp
  | digit a _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · simp
    · exact List.mem_cons_of_mem _ (ih x h)
  | hit _ ih =>
    exact fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih x hx))

def value (w : List ℕ) : ℕ := Nat.ofDigits 10 w.reverse

theorem realize {d e k t : ℕ} {w rest : List ℕ} (h : Marked d e w k rest) (ht : t ≤ k) :
    ∃ bs : List (List ℕ), bs.flatten=w ∧ (∀ c ∈ bs, c≠[]) ∧
      (bs.map value).prod=(10*d+e)^t*(d*e)^(k-t)*rest.prod := by
  have vs (x : ℕ) : value [x] = x := by simp [value]
  have vp : value [d,e] = 10*d+e := by simp [value,Nat.ofDigits, Nat.add_comm]
  induction h generalizing t with
  | empty =>
    have he : t=0 := by omega
    exact ⟨[],by simp [he]⟩
  | digit a _ ih =>
    obtain ⟨bs,hf,hn,hv⟩ := ih ht
    refine ⟨[a]::bs,by simp [hf],?_,?_⟩
    · simpa using hn
    · simp only [List.map_cons,List.prod_cons,vs,hv]
      ring
  | @hit w k r _ ih =>
    by_cases hlow : t ≤ k
    · obtain ⟨bs,hf,hn,hv⟩ := ih hlow
      refine ⟨[d]::[e]::bs,by simp [hf],?_,?_⟩
      · simpa using hn
      · simp only [List.map_cons,List.prod_cons,vs,hv]
        rw [show k+1-t=(k-t)+1 by omega,pow_succ]
        ring
    · have he : t=k+1 := by omega
      subst t
      obtain ⟨bs,hf,hn,hv⟩ := ih (show k ≤ k from le_rfl)
      refine ⟨[d,e]::bs,by simp [hf],?_,?_⟩
      · simpa using hn
      · simp only [List.map_cons,List.prod_cons,vp,hv,Nat.sub_self,pow_zero,pow_succ]
        ring

end MagnanimousProduct

/-! Finite congruence certificates for products of decimal chunks plus one. -/

namespace MagnanimousProduct.Table

/-- These five ordered pairs do not occur in the finite certificate. -/
def good (d e : ℕ) : Bool :=
  match d, e with
  | 1, 8 | 4, 5 | 4, 9 | 9, 6 | 9, 8 => false
  | _, _ => true

/-- Each four-digit window contains an ordered pair with a certificate. -/
theorem window_good {a b c d : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 10) (hd : d < 10) :
    good a b = true ∨ good b c = true ∨ good c d = true := by
  have all : ∀ a b c d : Fin 10,
      good a b = true ∨ good b c = true ∨ good c d = true := by decide +kernel
  exact all ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩

/-- The first entry is the prime. The six-bit digit at position r in the
second entry gives the number of merges used for the nonzero residue r. -/
private def row (d e : ℕ) : ℕ × ℕ :=
  match d, e with
  | 1, 1 => (13, 0xc1482893470c408b180)
  | 1, 2 => (11, 0x92872c3206085100)
  | 1, 3 => (11, 0x624a0880c71442c0)
  | 1, 4 => (17, 0xc1874034452823492c83ce100)
  | 1, 5 => (17, 0x92c834428e3c7182305403440)
  | 1, 6 => (13, 0x720b244306283142340)
  | 1, 7 => (29, 0x186cb08638415a24f4561d520375731349c51064d280)
  | 1, 9 => (11, 0x81440862c724a0c0)
  | 2, 1 => (59, 0x2d8214d952b19530a1e878dcef20fe5fdd8d056c945deae9b8897d5a09cb25496abb2e49e9ca33b1db0103400)
  | 2, 2 => (17, 0xc38340f14908a44d1c82c6100)
  | 2, 3 => (11, 0x920b1c5282183100)
  | 2, 4 => (17, 0x211118d0c72103cb14e24c280)
  | 2, 5 => (11, 0x52092c7086103280)
  | 2, 6 => (17, 0xd1d044c28e2c318210920f140)
  | 2, 7 => (23, 0x31cd2d04483d750a5493044c6156092380)
  | 2, 8 => (17, 0x818910d1c308a2cf14c44e400)
  | 2, 9 => (13, 0x320b34c10a187142240)
  | 3, 1 => (13, 0x80cc28b1cd144189080)
  | 3, 2 => (17, 0xd2c624a1101cf20c091383140)
  | 3, 3 => (19, 0x415118248a1cc0d04c92cf20e340)
  | 3, 4 => (29, 0x151824db3c910b30a70358844e61a6525dd3454141c0)
  | 3, 5 => (11, 0x82462821c52c40c0)
  | 3, 6 => (11, 0x718914320a10b080)
  | 3, 7 => (11, 0x508b243204187280)
  | 3, 8 => (11, 0x728b0c9108185080)
  | 3, 9 => (37, 0x68c471986254248c6a56d739d7cd2e01494c87a450340f1ca591600)
  | 4, 1 => (11, 0x22c42880c52461c0)
  | 4, 2 => (11, 0xb1051c3202289180)
  | 4, 3 => (17, 0xd1d044c28e2c318210920f140)
  | 4, 4 => (13, 0x80cc28b1cd144189080)
  | 4, 6 => (19, 0x224340628814434e4533c73122c0)
  | 4, 7 => (11, 0xb0890c5288107180)
  | 4, 8 => (11, 0x508b243204187280)
  | 5, 1 => (11, 0x82c210a1491c60c0)
  | 5, 2 => (17, 0xb1463c240425130828738d0c0)
  | 5, 3 => (13, 0xb30334810a087246140)
  | 5, 4 => (11, 0x41421880cb1ca240)
  | 5, 5 => (29, 0xc55d08e2882d25cd4c64435056c91195987103c7680)
  | 5, 6 => (11, 0x91850c708828b100)
  | 5, 7 => (13, 0x81c418b0c914c28d080)
  | 5, 8 => (11, 0x718914320a10b080)
  | 5, 9 => (17, 0x111c634a3080cb40408538f240)
  | 6, 1 => (23, 0x621628708331024f11415738d4952d3440)
  | 6, 2 => (11, 0xa1c61080c92c2140)
  | 6, 3 => (17, 0x1028b10714938644d3cc0c2200)
  | 6, 4 => (13, 0x51891c228420d0cc2c0)
  | 6, 5 => (17, 0x438720344508a3492d03c6300)
  | 6, 6 => (23, 0x101083954970962511942cd3072834cf140)
  | 6, 7 => (41, 0x285991221e168a4157513d321f8179920cc2dc9e3949a6478635b398142500)
  | 6, 8 => (11, 0x82462821c52c40c0)
  | 6, 9 => (11, 0x52092c7086103280)
  | 7, 1 => (11, 0xb20714910a083180)
  | 7, 2 => (11, 0x81ca18424b1420c0)
  | 7, 3 => (17, 0xc38340f14908a44d1c82c6100)
  | 7, 4 => (13, 0x730314420228b246340)
  | 7, 5 => (17, 0x1018d3110cf08a1cb24414e200)
  | 7, 6 => (11, 0x41421880cb1ca240)
  | 7, 7 => (29, 0x100c748a59c15a65b2463dd51734b313388604551080)
  | 7, 8 => (23, 0x32473c635054b3084d758a142444494380)
  | 7, 9 => (13, 0xb18334228420724c140)
  | 8, 1 => (11, 0x720524b184283080)
  | 8, 2 => (17, 0x828730324d3861512c43c2400)
  | 8, 3 => (17, 0x52c24462041cf310389283340)
  | 8, 4 => (23, 0xa40e58d5171924cf1081d130908b0c5540)
  | 8, 5 => (13, 0xc34408914b0c8287180)
  | 8, 6 => (13, 0x83441852432cc287080)
  | 8, 7 => (17, 0x110c814428e1cf18230d40b240)
  | 8, 8 => (17, 0x438f20b24d08a1510d01c6300)
  | 8, 9 => (11, 0x920b1c5282183100)
  | 9, 1 => (17, 0x230d1891cb4080cf44e144280)
  | 9, 2 => (17, 0x1018d3110cf08a1cb24414e200)
  | 9, 3 => (13, 0xc2c82831cd244085180)
  | 9, 4 => (11, 0x81ca18424b1420c0)
  | 9, 5 => (11, 0xa1c61080c92c2140)
  | 9, 7 => (11, 0xb1051c3202289180)
  | 9, 9 => (13, 0x824c2853472c4183080)
  | _, _ => (0,0)

private def exponent (packed r : ℕ) : ℕ := (packed >>> (6*r)) % 64

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem verified : ∀ a b : Fin 10,
    0 < a.val → 0 < b.val → good a b = true →
    let p := (row a b).1
    let w := (row a b).2
    p.Prime ∧ 10 < p ∧ p ≤ 59 ∧ ∀ r : Fin 59, 0 < r.val → r.val < p →
      let t := exponent w r.val
      2 ≤ t ∧ t ≤ 59 ∧ (((10*a.val+b.val)^t * (a.val*b.val)^(59-t)*r.val + 1) % p = 0) := by
  decide +kernel

/-- For an arbitrary product coprime to the indicated prime, some merge
count between 2 and 59 makes the product-plus-one divisible by it. -/
theorem pair_table {d e : ℕ} (hd0 : 0 < d) (hd10 : d < 10) (he0 : 0 < e) (he10 : e < 10)
    (hg : good d e = true) :
    ∃ p : ℕ, p.Prime ∧ 10 < p ∧ p ≤ 59 ∧ ∀ R : ℕ, ¬p ∣ R →
      ∃ t : ℕ, 2 ≤ t ∧ t ≤ 59 ∧ p ∣ (10*d+e)^t * (d*e)^(59-t)*R + 1 := by
  obtain ⟨hp,hlo,hhi,hrow⟩ := verified ⟨d,hd10⟩ ⟨e,he10⟩ hd0 he0 hg
  let p := (row d e).1
  change p.Prime at hp
  change 10 < p at hlo
  change p ≤ 59 at hhi
  refine ⟨p,hp,hlo,hhi,?_⟩
  intro R hR
  have hr : R%p < p := Nat.mod_lt _ hp.pos
  have hneq : R%p ≠ 0 := fun h => hR (Nat.dvd_iff_mod_eq_zero.mpr h)
  obtain ⟨htl,hth,hmod⟩ := hrow ⟨R%p,by omega⟩ (by simpa using Nat.pos_of_ne_zero hneq) hr
  let t := exponent (row d e).2 (R%p)
  let z := (10*d+e)^t*(d*e)^(59-t)
  change (z*(R%p)+1)%p = 0 at hmod
  refine ⟨t,htl,hth,Nat.modEq_zero_iff_dvd.mp ?_⟩
  have hz : z*(R%p)+1 ≡ 0 [MOD p] := by simpa only [Nat.ModEq, Nat.zero_mod] using hmod
  exact (((Nat.mod_modEq R p).symm.mul_left z).add_right 1).trans hz

private theorem rest_ok {p : ℕ} (hp : p.Prime) (hlo : 10 < p) (rest : List ℕ)
    (hrest : ∀ x ∈ rest, 0 < x ∧ x < 10) : 0 < rest.prod ∧ ¬p ∣ rest.prod := by
  induction rest with
  | nil => simpa using hp.not_dvd_one
  | cons x xs ih =>
    have hx := hrest x (by simp)
    have ⟨hpos,hnd⟩ := ih (fun y hy => hrest y (by simp [hy]))
    refine ⟨by simpa only [List.prod_cons] using Nat.mul_pos hx.1 hpos,?_⟩
    rw [List.prod_cons, hp.dvd_mul]
    exact not_or_intro (Nat.not_dvd_of_pos_of_lt hx.1 (by omega)) hnd

/-- 59 disjoint occurrences of a good adjacent pair force a partition
whose block product plus one is composite. -/
theorem composite_choice {d e : ℕ} (hd0 : 0 < d) (hd10 : d < 10) (he0 : 0 < e)
    (he10 : e < 10) (hg : good d e = true)
    (rest : List ℕ) (hrest : ∀ x ∈ rest, 0 < x ∧ x < 10) :
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ 59 ∧ ¬((10*d+e)^t * (d*e)^(59-t)*rest.prod + 1).Prime := by
  obtain ⟨p,hp,hlo,hhi,hcert⟩ := pair_table hd0 hd10 he0 he10 hg
  obtain ⟨hpos,hnd⟩ := rest_ok hp hlo rest hrest
  obtain ⟨t,htl,hth,hdvd⟩ := hcert _ hnd
  refine ⟨t,htl,hth,fun hprime => ?_⟩
  have hx : 11 ≤ 10*d+e := by omega
  have hlarge : 121 ≤ (10*d+e)^t := calc
    121 = 11^2 := by decide
    _ ≤ (10*d+e)^2 := Nat.pow_le_pow_left hx _
    _ ≤ (10*d+e)^t := Nat.pow_le_pow_right (by omega) htl
  have hrest' : 0 < (d*e)^(59-t)*rest.prod := by positivity
  have hbound := Nat.le_mul_of_pos_right ((10*d+e)^t) hrest'
  rw [← Nat.mul_assoc] at hbound
  have heq := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdvd
  omega


end MagnanimousProduct.Table

/-! A good pair in every disjoint window of four digits forces a repeated pair. -/

namespace MagnanimousProduct

private def validPair (z : ℕ × ℕ) : Prop :=
  (0 < z.1 ∧ z.1 < 10) ∧ (0 < z.2 ∧ z.2 < 10) ∧ Table.good z.1 z.2 = true

private theorem no_pairs (w : List ℕ) : Strip w [] := by
  induction w with
  | nil => exact .empty
  | cons a _ ih => exact .digit a ih

private theorem windows : ∀ w : List ℕ, (∀ x ∈ w, 0 < x ∧ x < 10) →
    ∃ l : List (ℕ × ℕ), Strip w l ∧ w.length ≤ 4*l.length+3 ∧ ∀ z ∈ l, validPair z
  | [], _ => ⟨[],no_pairs _,by simp,by simp⟩
  | [_], _ => ⟨[],no_pairs _,by simp,by simp⟩
  | [_,_], _ => ⟨[],no_pairs _,by simp,by simp⟩
  | [_,_,_], _ => ⟨[],no_pairs _,by simp,by simp⟩
  | a::b::c::d::w, hd => by
    obtain ⟨l,hs,hlen,hv⟩ := windows w (fun x hx => hd x (by simp [hx]))
    have ha := hd a (by simp)
    have hb := hd b (by simp)
    have hc := hd c (by simp)
    have he := hd d (by simp)
    have addPair (z : ℕ × ℕ) (hz : validPair z) (h : Strip (a::b::c::d::w) (z::l)) :
        ∃ l : List (ℕ × ℕ), Strip (a::b::c::d::w) l ∧
        (a::b::c::d::w).length ≤ 4*l.length+3 ∧ ∀ z ∈ l, validPair z := by
      refine ⟨z::l,h,?_,?_⟩
      · simp only [List.length_cons]
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact hz
        · exact hv x h
    rcases Table.window_good ha.2 hb.2 hc.2 he.2 with h | h | h
    · exact addPair (a,b) ⟨ha,hb,h⟩ (.pair a b (.digit c (.digit d hs)))
    · exact addPair (b,c) ⟨hb,hc,h⟩ (.digit a (.pair b c (.digit d hs)))
    · exact addPair (c,d) ⟨hc,he,h⟩ (.digit a (.digit b (.pair c d hs)))

/-- A decimal word of at least 23,204 nonzero digits contains 59 mutually
disjoint occurrences of the same ordered pair with a modular certificate. -/
theorem long_strip {w : List ℕ} (hd : ∀ d ∈ w, 0 < d ∧ d < 10) (hl : 23204 ≤ w.length) :
    ∃ l d e, Strip w l ∧ 59 ≤ l.count (d,e) ∧ 0 < d ∧ d < 10 ∧
      0 < e ∧ e < 10 ∧ Table.good d e = true := by
  obtain ⟨l,hs,hlen,hv⟩ := windows w hd
  have hsub : l.toFinset ⊆ (Finset.range 10).product (Finset.range 10) := by
    intro z hz
    have hv' := hv z (List.mem_toFinset.mp hz)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hv'.1.2,Finset.mem_range.mpr hv'.2.1.2⟩
  have hcard : l.toFinset.card ≤ 100 := by
    simpa using Finset.card_le_card hsub
  have high : ∃ z ∈ l.toFinset, 59 ≤ l.count z := by
    by_contra! h
    have hb : (∑ z ∈ l.toFinset, l.count z) ≤ ∑ _z ∈ l.toFinset, 58 := by
      exact Finset.sum_le_sum (fun z hz => by have := h z hz; omega)
    have htotal : (∑ z ∈ l.toFinset, l.count z) = l.length := by
      simpa only [List.count, Bool.beq_eq_decide_eq] using List.sum_toFinset_count_eq_length l
    rw [htotal] at hb
    have hmax : l.length ≤ l.toFinset.card * 58 := by simpa using hb
    omega
  obtain ⟨⟨d,e⟩,hz,hn⟩ := high
  obtain ⟨⟨hd0,hdb⟩,⟨he0,heb⟩,hg⟩ := hv _ (List.mem_toFinset.mp hz)
  exact ⟨l,d,e,hs,hn,hd0,hdb,he0,heb,hg⟩

end MagnanimousProduct

/-! # Finiteness under every decimal cut product followed by addition of one -/

namespace MagnanimousProduct

def admissible (w : List ℕ) : Prop :=
  ∀ bs : List (List ℕ), bs.flatten=w → (∀ c ∈ bs, c≠[]) → ((bs.map value).prod+1).Prime

private theorem flatten_singles (w : List ℕ) : (w.map (fun a => [a])).flatten=w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [List.flatten_cons,ih]

theorem no_zero {w : List ℕ} (h : admissible w) : 0 ∉ w := by
  let bs := w.map (fun a => [a])
  have hf : bs.flatten=w := flatten_singles w
  have hn : ∀ c ∈ bs, c≠[] := by simp [bs]
  have hp := h bs hf hn
  have hmap : bs.map value=w := by simp [bs,List.map_map,Function.comp_def,value]
  rw [hmap] at hp
  intro hz
  have hz' := List.prod_eq_zero hz
  exact Nat.not_prime_one (by simpa [hz'] using hp)

theorem length_lt {w : List ℕ} (ha : admissible w) (hs : ∀ x ∈ w, x<10) :
    w.length < 23204 := by
  by_contra! hl
  have hd : ∀ x ∈ w, 0<x ∧ x<10 := by
    intro x hx
    exact ⟨Nat.pos_of_ne_zero (fun he => no_zero ha (he ▸ hx)),hs x hx⟩
  obtain ⟨l,d,e,hstrip,hcount,hd0,hd10,he0,he10,hg⟩ := long_strip hd hl
  obtain ⟨rest,hm⟩ := select_pairs hstrip hcount
  have hr : ∀ x ∈ rest, 0<x ∧ x<10 := fun x hx => hd x (rest_subset hm x hx)
  obtain ⟨t,_,ht,hbad⟩ := Table.composite_choice hd0 hd10 he0 he10 hg rest hr
  obtain ⟨bs,hf,hn,hval⟩ := realize hm ht
  have hp := ha bs hf hn
  exact hbad (hval ▸ hp)

theorem finite_all_products :
    {n : ℕ | 0 < n ∧ admissible (Nat.digits 10 n).reverse}.Finite := by
  apply (Set.finite_Iio (10^(23204 : ℕ) : ℕ)).subset
  intro n hn
  have hd : ∀ x ∈ (Nat.digits 10 n).reverse, x<10 :=
    fun _ h => Nat.digits_lt_base (by decide) (List.mem_reverse.mp h)
  exact (Nat.digits_length_le_iff (by decide : 1<10) n).mp
    (by simpa using (length_lt hn.2 hd).le)

end MagnanimousProduct

theorem OMA.solution : type_of% @OMA.S_oeis_a089696.main := by
  exact MagnanimousProduct.finite_all_products
