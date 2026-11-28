import Init

namespace UnitaryWindow19423

def trial : List Nat := [2,3,5,7,11,13,17,19,23,37,43,61,89,101,103,151]

def cut (z : Nat) : Bool := trial.any fun d =>
  decide (z % d = 0 ∨ (2*z-1) % d = 0 ∨ (4*z-3) % d = 0)

theorem trial_bounds : trial.all (fun d => decide (2 ≤ d ∧ d ≤ 151)) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem covers : (List.range 725).all (fun i => cut (31012+i)) = true := by decide +kernel

end UnitaryWindow19423
#print axioms UnitaryWindow19423.covers
