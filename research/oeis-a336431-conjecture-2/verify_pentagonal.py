"""Check Sun's A336431 Conjecture 2 base cases and its four tail intervals."""

import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent
BLOCK = 64
CUTOFF = 3480


def pent(k):
    return k * (3*k - 1) // 2


def finite_witnesses():
    practical = {}
    for e in range(12):
        m = 2**e
        for j in range(1, min(2*m, CUTOFF//m) + 1):
            practical.setdefault(m*j, (e, j))
    records = []
    for n in range(1, CUTOFF+1):
        for i in range(101):
            k = (i+1)//2 if i % 2 else -(i//2)
            if n-pent(k) not in practical:
                continue
            e, j = practical[n-pent(k)]
            assert 1 <= j <= 2**(e+1) and n == 2**e*j + pent(k)
            assert 0 <= k+50 < 128 and e < 16 and j < 128
            records.append(e + 16*(j + 128*(k+50)))
            break
        else:
            raise ValueError(n)
    return records


def intervals():
    rows = []
    cursor = CUTOFF+1
    for m in (48, 54, 64, 72):
        sigma = sum(i for i in range(1,m+1) if m % i == 0)
        low, high = (3*m*m+m)//2+1, m*(sigma+1)
        assert low <= cursor <= high
        assert {pent(k) % m for k in range(-m,m+1)} == set(range(m))
        rows.append(dict(m=m, sigma=sigma, low=low, high=high))
        cursor = high+1
    assert cursor > 4*(CUTOFF+1)
    return rows


def tables(records):
    lines = ["import CatalogTriage.A336431.Tail", "", "namespace SunPentagonal",
             "", "/-- Each 18-bit record stores the dyadic exponent, multiplier and signed index. -/",
             "def packed : ℕ → ℕ"]
    for start in range(0,len(records),BLOCK):
        words = records[start:start+BLOCK]
        packed = sum(code << (18*j) for j,code in enumerate(words))
        lines.append(f"  | {start//BLOCK} => 0x{packed:x}")
    lines += ["  | _ => 0", "", "end SunPentagonal", "", "#print axioms SunPentagonal.packed", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable every assertion.")
    records = finite_witnesses()
    generated = tables(records)
    result = {"finite_positive_integers": len(records), "tail_rows": intervals()}
    if sys.argv[1:] == ["--write"]:
        (ROOT/"Witnesses.lean").write_text(generated, encoding="utf8")
        (ROOT/"pentagonal-certificate.json").write_text(
            json.dumps(result, indent=2)+"\n", encoding="utf8")
    else:
        assert generated == (ROOT/"Witnesses.lean").read_text(encoding="utf8")
        assert result == json.loads((ROOT/"pentagonal-certificate.json").read_text(encoding="utf8"))
    print(json.dumps(result))
