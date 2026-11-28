import CatalogTriage.A336431.Closure.JoinedLean.RawGeometry.BatchKernel.RegistryCodec
import CatalogTriage.A336431.Closure.JoinedLean.RawGeometry.Core

namespace HeptagonalBatch.Registry

def Backed (r : Radial) : Prop :=
  ∃ c : HeptagonalRawGeometry.Certificate, c.Valid ∧ c.lo = r.lo ∧ c.hi = r.hi ∧
    c.zeros = r.zeros ∧ c.ones = r.ones

theorem backed_cons {r : Radial} {rs : List Radial} (first : Backed r)
    (later : ∀ x ∈ rs, Backed x) : ∀ x ∈ r :: rs, Backed x := by
  intro x member
  rcases List.mem_cons.mp member with same | rest
  · exact same.symm ▸ first
  · exact later x rest

end HeptagonalBatch.Registry
