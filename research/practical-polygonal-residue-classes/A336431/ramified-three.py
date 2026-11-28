"""Reproduce the 17 integer intervals for a ramified or split discriminant at 3."""


START = 54_931_640_625_007_031_250_000_001
ROWS = [(8,14),(15,11),(22,8),(29,5),(36,2),(6,15),(13,12),(20,9),
        (27,6),(34,3),(4,16),(11,13),(18,10),(25,7),(32,4),(39,1),(2,17)]


def bounds(a, b):
    m = 3 * 2**a * 5**b
    sigma = (2**(a+1)-1)*(5**(b+1)-1)
    return (5*m*m+3*m)//2+1, m*(sigma+1)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    end = START-1
    for a, b in ROWS:
        low, high = bounds(a,b)
        assert low <= end+1 <= high
        lo2, hi2 = bounds(a+1,b)
        assert lo2 <= 4*low and hi2 >= 4*high+3
        end = high
    assert end >= 4*START-1
    print(START, end, len(ROWS))
