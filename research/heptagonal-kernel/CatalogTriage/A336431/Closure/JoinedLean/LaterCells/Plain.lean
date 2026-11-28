import Init

namespace HeptagonalPlain

abbrev Span := Int × Int
abbrev Row := Int × Int × Int

def strip (l u res m : Int) : List Int :=
  let first := l+(res-l)%m
  (List.range (((u-first)/m+1).toNat)).map (fun (idx : Nat) => first+(idx:Int)*m)

def admit (out : List Row) (l u c : Int) : Bool :=
  !decide (l+(c*((625+1)/2)-l)%625 ≤ u) ||
  out.any fun t => decide (t.2.2=c ∧ t.1≤l ∧ u≤t.2.1)

def start (s T D inv : Int) (zs os : List Span) (ok : Int → Int → Int → Bool) : Bool :=
  zs.all fun x => os.all fun y =>
    (strip (s*x.1+s*y.1) (s*x.2+s*y.2) (3*inv) T).all fun c =>
      let lo := max 0 (max (s*x.1) (c-min (D-1) (s*y.2)))
      let hi := min (D-1) (min (s*x.2) (c-max 0 (s*y.1)))
      if lo ≤ hi then ok lo hi c else true

end HeptagonalPlain
#print axioms HeptagonalPlain.start
