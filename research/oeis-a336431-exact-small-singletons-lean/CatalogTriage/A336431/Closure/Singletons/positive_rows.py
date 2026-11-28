"""Generate the packed positive certificates for the unlisted inputs through 5591."""
from pathlib import Path
import re
from rows import practical, STATEMENT


HERE = Path(__file__).resolve().parent
LAST = 5591


def main():
    spec = STATEMENT.read_text(encoding="utf8").split("def singletons : Finset ℕ :=", 1)[1]
    targets = list(map(int, re.findall(r"[0-9]+", spec.split("def conjectureOne", 1)[0])))
    if len(targets) != 39 or len(set(targets)) != 39 or max(targets) != LAST:
        raise ValueError("unexpected singleton table")
    excluded = [0, *targets]
    want = ((1 << (LAST + 1)) - 1) ^ sum(1 << t for t in excluded)
    keys = [k for k in range(-75, 76) if k * (5*k-3) // 2 < LAST]
    offsets = sum(1 << (k * (5*k-3)//2) for k in keys)
    candidates = {t: (offsets << t) & want for t in range(1, LAST+1) if practical(t)[0]}
    chosen = []
    any_hit = two_hits = 0
    while two_hits != want:
        d = max(candidates, key=lambda t: (candidates[t] & ~two_hits).bit_count())
        hits = candidates.pop(d)
        if not hits & ~two_hits:
            raise ValueError("found a value with fewer than two distinct shifts")
        chosen.append(d)
        two_hits |= any_hit & hits
        any_hit |= hits
    chosen.sort()
    masks = []
    s = ["import CatalogTriage.A336431.Closure.Singletons.PositiveCore", "",
         "namespace HeptagonalSingletons", "open OMA.S_oeis_a336431 HeptagonalAnnulus",
         "set_option maxRecDepth 64000", "set_option maxHeartbeats 0", ""]
    for j,k in enumerate(range(0,len(chosen),24)):
        batch = chosen[k:k+24]
        lit = [(t, practical(t)[1]) for t in batch]
        mask = sum(1 << t for t in batch)
        s += [f"private def ds{j} : List (ℕ × List ℕ) := "+str(lit).replace(" ",""),
              f"private theorem pm{j} : PracticalMask {hex(mask)} := by",
              f"  have em : valueMask (ds{j}.map Prod.fst) = {hex(mask)} := by decide +kernel",
              f"  rw [← em]", f"  exact practical_mask (ds:=ds{j}) (by decide +kernel)", ""]
        masks.append((hex(mask),f"pm{j}"))
    whole=sum(1 << t for t in chosen)
    s += [f"private def positives : ℕ := {hex(whole)}", ""]
    def tree(rows,index=0):
        if len(rows)==1:
            return rows[0][1]
        mid=len(rows)//2
        return f"(union_practical {tree(rows[:mid])} {tree(rows[mid:])})"
    s += ["private theorem pt : PracticalMask positives := "+tree(masks),"",
          "private def shifts : List ℤ := "+str(keys).replace(" ",""),"",
          "private def exceptions : List ℕ := "+str(excluded).replace(" ",""),"",
          "private theorem exceptions_eq (n : ℕ) : n ∈ exceptions ↔ n = 0 ∨ n ∈ singletons := by",
          "  simp only [exceptions, singletons, List.mem_cons, List.not_mem_nil,",
          "    Finset.mem_insert, Finset.mem_singleton, or_false]", "",
          "theorem two_unlisted {n : ℕ} (hn : 0 < n) (hu : n ≤ 5591) (hnot : n ∉ singletons) :",
          "    TwoPractical n := by", "  apply two_of_mask pt (ks:=shifts) (by decide +kernel)",
          "  exact universe_covered (w:=5592) (xs:=exceptions) (by decide +kernel) (by omega)",
          "    (fun h => ((exceptions_eq n).1 h).elim (by omega) hnot)", "",
          "end HeptagonalSingletons", "", "#print axioms HeptagonalSingletons.two_unlisted", ""]
    (HERE/"Positive.lean").write_text("\n".join(s),encoding="utf8",newline="\n")
    print(f"{len(chosen)} certified practical summands, {len(keys)} signed shifts, {want.bit_count()} unlisted inputs")


if __name__ == "__main__":
    main()
