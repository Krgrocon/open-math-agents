import CatalogTriage.A336431.Closure.JoinedLean.LaterCells.Plain

namespace HeptagonalPlain.CRT
abbrev Arc := Int × Int

inductive Tree where
  | empty
  | leaf (v : Arc)
  | node (lower upper : Int) (left right : Tree)

def Tree.lo : Tree → Int
  | .empty => 0
  | .leaf v => v.1
  | .node l _ _ _ => l
def Tree.hi : Tree → Int
  | .empty => 0
  | .leaf v => v.2
  | .node _ u _ _ => u
def merge (l r : Tree) := Tree.node (min l.lo r.lo) (max l.hi r.hi) l r

def linear : List Arc → Tree
  | [] => .empty
  | x::xs => if xs.isEmpty then .leaf x else merge (.leaf x) (linear xs)
def build : Nat → List Arc → Tree
  | 0,xs => linear xs
  | d+1,xs => if xs.length≤1 then linear xs else
    let k := xs.length/2
    merge (build d (xs.take k)) (build d (xs.drop k))

def query (l u : Int) : Tree → List Arc
  | .empty => []
  | .leaf v => if decide (v.1≤u ∧ l≤v.2) then [v] else []
  | .node a b left right => if u<a ∨ b<l then [] else query l u left ++ query l u right

def cuts (Q lo hi : Int) (tree : Tree) : List Arc :=
  let lowerCell := lo/Q
  let upperCell := hi/Q
  let cells := (List.range (upperCell-lowerCell+1).toNat).map (fun i : Nat => lowerCell+(i:Int))
  cells.flatMap fun b =>
    let lower := max 0 (lo-Q*b)
    let upper := min (Q-1) (hi-Q*b)
    (query lower upper tree).filterMap fun arc =>
      let l := max lo (Q*b + max 0 arc.1)
      let u := min hi (Q*b + min (Q-1) arc.2)
      if l≤u then some (l,u) else none

structure Bank where
  period : Int
  modulus : Int
  odd : Int
  zero : Tree
  one : Tree

def makeBank (P Q odd d : Int) (depth : Nat) (zs os : List Arc) : Bank :=
  let scale := fun (v : Arc) => (d*v.1,d*v.2)
  ⟨P,Q,odd,build depth (zs.map scale),build depth (os.map scale)⟩

structure Column where
  digit : Int
  zero : List Arc
  one : List Arc

def column (p : Bank) (l u i : Int) : Column :=
  ⟨i,cuts p.modulus (l+i*p.period) (u+i*p.period) p.zero,
     cuts p.modulus (l+i*p.period) (u+i*p.period) p.one⟩

def meet (c : Int) (xs ys : List Arc) : List Arc :=
  xs.flatMap fun x => ys.filterMap fun y =>
    let l := max x.1 (c-y.2)
    let u := min x.2 (c-y.1)
    if l≤u then some (l,u) else none

def join {α : Type} (mk : Int → Int → Int → α) (c q : Int) (x y : Column) : List α :=
  (meet c x.zero y.one ++ meet c x.one y.zero).filterMap fun v =>
    if v.1+(c*((q+1)/2)-v.1)%q ≤ v.2 then some (mk v.1 v.2 c) else none

def children {α : Type} (mk : Int → Int → Int → α) (p : Bank) (l u c : Int) : List α :=
  let digits := (List.range 5).map (fun i : Nat => (0:Int)+(i:Int))
  let xs := digits.map (column p l u)
  let ys := digits.map (column p (c-u) (c-l))
  xs.flatMap fun x => ys.flatMap fun y => join mk (c+(x.digit+y.digit)*p.period) p.odd x y

structure Line where
  lo : Int
  hi : Int
  sum : Int

def walk (last : Line → Bool) : List Bank → Line → Bool
  | [],r => last r
  | p::ps,r => (children Line.mk p r.lo r.hi r.sum).all (walk last ps)

def last (L U m q inv : Int) (accept : Nat → Bool) (t : Line) : Bool :=
  ((strip t.lo t.hi (t.sum*((q+1)/2)) q).flatMap fun x =>
    let g := x*(5*x-3)/2
    strip L U (g+m*((2-g)*inv)) (m*3)).all fun n=>accept n.toNat

def run (s T D inv5 L U m q inv3 : Int) (zs os : List Arc) (ps : List Bank)
    (accept : Nat → Bool) : Bool :=
  start s T D inv5 zs os fun l u c =>
    !decide (l+(c*313-l)%625≤u) || walk (last L U m q inv3 accept) ps ⟨l,u,c⟩

theorem run_append (s T D inv5 L U m q inv3 : Int) (xs ys os : List Arc) (ps : List Bank)
    (accept : Nat → Bool) :
    run s T D inv5 L U m q inv3 (xs++ys) os ps accept =
      (run s T D inv5 L U m q inv3 xs os ps accept && run s T D inv5 L U m q inv3 ys os ps accept) := by
  simp only [run,start,List.all_append]

end HeptagonalPlain.CRT
#print axioms HeptagonalPlain.CRT.run_append
