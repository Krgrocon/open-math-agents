import FiniteCover

namespace PracticalPentagonal

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bitmap_complete : doubleBits ||| 1 = mask := by decide +kernel

theorem all_to_3500000 {n : ℕ} (hn : 0<n) (hu : n≤3500000) : representations n :=
  representations_of_bitmap bitmap_complete hn hu

#print axioms all_to_3500000

end PracticalPentagonal
