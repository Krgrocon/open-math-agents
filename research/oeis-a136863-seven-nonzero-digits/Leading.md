# An exclusion for leading 4, and a necessary gap for seven-digit support in A136863

Let $D=\{0,1,4,7\}$. Suppose that the positive integer $N$ and its square both use only digits in $D$. Removing trailing zeros preserves these properties. The following conclusions have no bound on the length of $N$.

* If the leading digit is 4, then $N$ has at least 21 nonzero digits.
* If $N$ has at most seven nonzero digits, either its primitive part is 1 or 1071, or its first two nonzero digits are 1 and 7 with at least 36 zeros between them. Here the primitive part is the integer after removing all trailing zeros.

**Prefix test.** Write $p$ for an initial decimal prefix. In units where the last digit of $p$ occupies the units position, every continuation lies in $[p,p+7/9]$. The integer part of its square must also use allowed digits. A branch can therefore be discarded when the least allowed-digit integer at least $p^2$ exceeds $(9p+7)^2/81$. If the nonzero-digit allowance has been used up, the only possible continuation consists of zeros, and it suffices to test $p^2$. Testing $p^2$ at every node also checks root strings that terminate before the allowance runs out.

Starting with $p=4$ and allowance 20 visits 1,473,757 nodes and stops by prefix length 54. There is no survivor. A leading 7 is excluded directly since the square of a normalized number in $[7,7+7/9]$ lies in $[49,61)$, whose possible first two digits are all forbidden.

For leading 1, let $k$ be the position of the next nonzero digit, taking the leading position to be zero. With allowance seven the certificate checks $1\leq k\leq36$ and each next digit (1,4,7). The prefix 107 is split by its next digit and the 1071 subtree is handled below. The primitive integer 107 itself fails the units-digit test. Together with the finite cases following 1071, the certificate contains 125 finite prefix trees with 7,762,761 visited nodes and no further solutions. The only positive primitive root with one nonzero digit is 1.

**The subtree at 1071.** Normalize the root to have its decimal point after the leading digit. The exact value $A=1.071$ works since $A^2=1.147041$. Any larger continuation of this prefix has the form $x=A+10^{-k}y$, where $k\geq4$, $1\leq y<8$, and $y$ contains at most four nonzero digits. The short cases $4\leq k\leq8$ are included in the preceding finite count. For $k\geq9$, expand

$$
10^k x^2=10^k A^2+f,\qquad f=2.142y+10^{-k}y^2.
$$

The first summand is an integer ending in at least three zeros and $0<f<18$. Consequently the ordinary terminating decimal expansion of $f$ must use allowed digits. For a prefix of $y$ with scaled interval $[u,v]$, test the interval $[2.142u,2.142v+10^{-9}v^2]$ with exact rational arithmetic. At prefix length $j$ the test checks the integer parts after multiplying both endpoints by $10^{j+10}$. At four nonzero digits use $u=v$. This calculation visits 27 prefixes. Only $y=4.7017$ survives. Its final nonzero digit would be the final nonzero digit of $N$, and a primitive integer ending in 7 has a square ending in 9. This exhausts the subtree for every gap $k$.

For the remaining $k\geq37$, write $x=1+10^{-k}y$. The decimal digits of $2y+10^{-k}y^2$ must be allowed by the same separation argument. When $y$ begins with 1 its integer part after this operation is 2 or 3. When $y$ begins with 4 the integer part is 8 or 9. Thus $y$ starts with 7. This leaves at least 36 zeros between the two nonzero digits. The existence of a root in that remaining class is open.

**Reproduction.** Run `python classify.py` and `node independent.js` in this directory. The Python verifier takes the lexicographic successor in the allowed-digit language and explores the tree depth first. The independent JavaScript verifier works breadth first, determines interval intersection from the endpoints' first differing digit, and uses a separate integer implementation of the uniform perturbation test. The two programs compare node counts and terminal depths for every prefix. The unrestricted question is [OEIS A136863](https://oeis.org/A136863).
