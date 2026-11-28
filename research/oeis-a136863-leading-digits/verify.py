"""Exclude sparse decimal roots in the indicated normalized prefix intervals."""
from argparse import ArgumentParser
from collections import Counter
import json
from time import monotonic


DIGITS = '0147'


def next_allowed(n):
    chars = list(str(n))
    for i, digit in enumerate(chars):
        if digit in DIGITS:
            continue
        for j in range(i, -1, -1):
            successor = next((u for u in DIGITS if u > chars[j]), None)
            if successor is not None:
                return int(''.join(chars[:j]) + successor + '0' * (len(chars) - j - 1))
        return 10 ** len(chars)
    return n


def scan(prefix, max_nonzero, depth_limit=0):
    assert prefix and prefix[0] != '0' and all(d in DIGITS for d in prefix)
    counts = Counter()
    found = set()
    pending = [(int(prefix),len(prefix),sum(c!='0' for c in prefix))]
    while pending:
        value,length,used = pending.pop()
        counts['visited'] += 1
        counts['max_depth'] = max(length, counts['max_depth'])
        if used > max_nonzero:
            continue
        first = next_allowed(value * value)
        if first == value * value:
            found.add(str(value).rstrip('0'))
        if used == max_nonzero or 81 * first > (9 * value + 7) ** 2:
            continue
        if depth_limit and length >= depth_limit:
            counts['cutoff'] += 1
            continue
        for digit in DIGITS[::-1]:
            pending.append((value * 10 + int(digit), length + 1, used + (digit != '0')))
    return dict(prefix=prefix, nonzero_cap=max_nonzero, counts=dict(counts), solutions=sorted(found))


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('prefix',nargs='+')
    parser.add_argument('--nonzero',type=int,default=7)
    parser.add_argument('--depth',type=int,default=0)
    args=parser.parse_args()
    for prefix in args.prefix:
        then=monotonic()
        result=scan(prefix,args.nonzero,args.depth)
        print(json.dumps({**result,'seconds':round(monotonic()-then,2)}),flush=True)
