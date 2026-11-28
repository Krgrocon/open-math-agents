import CatalogTriage.A336431.Closure.JoinedLean.RawGeometry.CoreOps

namespace HeptagonalBatch
open HeptagonalPlain.CRT

/-- Exactly the fields consumed by the integer CRT evaluator. -/
structure Radial where
  lo : Nat
  hi : Nat
  zeros : List Arc
  ones : List Arc
  deriving Inhabited

structure Lift where
  bank : Nat
  e : Nat
  f : Nat
  deriving Inhabited

def Lift.scale (s : Lift) : Nat := 2^s.e * 5^s.f
def modulus (a b : Nat) : Int := 2^(a+1) * (5:Int)^b

structure Route where
  h : Nat
  first : Nat
  lifts : List Lift
  inv3 : Int
  inv5 : Int
  deriving Inhabited

structure Cell where
  route : Nat
  lo : Nat
  hi : Nat
  deriving Inhabited

def lastLevel (b : Nat) : List Lift → Nat
  | [] => b
  | _::ss => lastLevel (b+1) ss

def makeStages (w : Nat → Radial) (a b : Nat) : List Lift → List Bank
  | [] => []
  | s::ss =>
    let v := w s.bank
    makeBank (modulus a b) ((s.scale:Int)*327680000) ((5:Int)^(b+1)) s.scale 13 v.zeros v.ones
      :: makeStages w a (b+1) ss

def guardSteps (w : Nat → Radial) (a : Nat) (l u : Int) (b : Nat) : List Lift → Bool
  | [] => true
  | s::ss =>
    let v := w s.bank
    let d : Int := s.scale
    decide (5*(d*v.lo)^2 ≤ 2*l ∧ 2*u ≤ 5*(d*v.hi)^2 ∧
      (2:Int) ∣ d*327680000 ∧ d*327680000 ∣ modulus a (b+1)) &&
      guardSteps w a l u (b+1) ss

def Route.guards (w : Nat → Radial) (r : Route) (l u : Nat) : Bool :=
  let a := r.h+18
  let s : Int := (2^r.h:Nat)
  let v := w r.first
  let m := (2:Int)^a * (5:Int)^lastLevel 4 r.lifts
  decide (5*(s*v.lo)^2 ≤ 2*(l:Int) ∧ 2*(u:Int) ≤ 5*(s*v.hi)^2 ∧
    (5*r.inv5) % ((2:Int)^(a+1)) = 1 % ((2:Int)^(a+1)) ∧
    (m*r.inv3)%3=1%3) &&
    guardSteps w a l u 4 r.lifts

def Route.run (w : Nat → Radial) (r : Route) (l u : Nat) (accept : Nat → Bool) : Bool :=
  let a := r.h+18
  let q := (5:Int)^lastLevel 4 r.lifts
  let v := w r.first
  HeptagonalPlain.CRT.run ((2^r.h:Nat):Int) ((2:Int)^(a+1)) (modulus a 4) r.inv5 l u
    ((2:Int)^a*q) q r.inv3 v.zeros v.ones (makeStages w a 4 r.lifts) accept

def Cell.checked (w : Nat → Radial) (routes : Nat → Route) (accept : Nat → Bool) (c : Cell) :=
  let r := routes c.route
  r.guards w c.lo c.hi && r.run w c.lo c.hi accept

end HeptagonalBatch
