import CatalogTriage.A336431.Closure.JoinedLean.RawGeometry.BatchKernel.Model

namespace HeptagonalBatch.Registry

/-- The data contain endpoints in [0,327680000], so two 29-bit fields suffice.
The original geometric certificate separately verifies every decoded endpoint. -/
def unpack : Nat → Nat → List (Int × Int)
  | 0, _ => []
  | k+1, w =>
    ((w % 536870912 : Nat), ((w >>> 29) % 536870912 : Nat)) :: unpack k (w >>> 58)

def arcs (chunks : List (Nat × Nat)) : List (Int × Int) :=
  chunks.flatMap fun chunk => unpack chunk.1 chunk.2

end HeptagonalBatch.Registry
