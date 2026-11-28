"""Classify leading 4 and short-gap leading 1 roots without a length cutoff."""
from fractions import Fraction
from pathlib import Path
import json

from verify import DIGITS, next_allowed, scan


def perturbation():
    # y is normalized, starts nonzero, and has at most four nonzero digits.
    pending=[(d, 1, 1) for d in (1,4,7)]
    seen=0
    leaves=[]
    while pending:
        value,length,count=pending.pop()
        seen+=1
        unit=10**(length-1)
        low=Fraction(value,unit)
        high=low+(Fraction(7,9*unit) if count<4 else 0)
        # For all k >= 9, 2.142*y + y²*10^(-k) belongs to this interval.
        lo=Fraction(2142,1000)*low
        hi=Fraction(2142,1000)*high+high*high/10**9
        scale=10**(length+10)
        a,b=lo*scale,hi*scale
        if next_allowed(a.numerator//a.denominator)>b.numerator//b.denominator:
            continue
        if count==4:
            leaves.append(value)
            continue
        pending.extend((10*value+int(d),length+1,count+(d!='0')) for d in DIGITS)
    assert leaves==[47017] and seen==27
    return {'prefixes':seen,'terminal_mantissas':leaves}


def main(max_gap=36):
    leading4=scan('4',20)
    assert not leading4['solutions'] and 'cutoff' not in leading4['counts']
    direct=[]
    for gap in range(1,max_gap+1):
        for digit in '147':
            p='1'+'0'*(gap-1)+digit
            group=['1070','1074','1077'] if p=='107' else [p]
            for prefix in group:
                direct.append(scan(prefix,7))
    for k in range(4,9):
        for d in '147':
            direct.append(scan('1071'+'0'*(k-4)+d,7))
    assert all(not r['solutions'] and 'cutoff' not in r['counts'] for r in direct)
    record={'leading4':leading4,'max_second_position':max_gap,'short_prefixes':direct,'long_1071':perturbation()}
    dest=Path(__file__).with_name('classified.json')
    dest.write_text(json.dumps(record,indent=2)+'\n',encoding='utf8')
    print('leading 4',leading4['counts'],'short branches',len(direct),'nodes',sum(r['counts']['visited'] for r in direct),'tail',record['long_1071'],flush=True)


if __name__=='__main__':
    main()
