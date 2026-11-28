# Restricted decimal squares with seven nonzero root digits

Every positive integer with at most seven nonzero digits whose decimal digits and square digits belong to \(\{0,1,4,7\}\) is \(10^j\) or \(1071\cdot10^j\). The case of eight or more nonzero digits is open. The [proof](LeadingOne/Seven.md) records the earlier six-digit and leading-gap results used here. Two separate C11 programs implement complete searches through the required exponent bound of 960. Each uses elementary integer arithmetic. The [supplementary grading proof](LeadingOne/Proof.md) also bounds every individual seven-digit candidate's largest exponent by 384. [Original entry](https://oeis.org/A136863)

Extract the archive into an empty directory, then run the following with Python 3.10 or newer and a C11 compiler.

~~~sh
python replay.py
~~~

Use `--cc clang` to choose a compiler, or `--loose` to repeat the additional 633,434,655-candidate reference sweep. The release records both complete exponent-960 transcripts. The lower 1071 extension uses a separate Python tree. Source hashes and the two signed input revisions are in `provenance.json`.

## 한국어 요약

십진수의 각 자리와 그 제곱의 각 자리가 모두 0, 1, 4, 7 중 하나이고 원래 수에서 0이 아닌 자리가 일곱 개 이하이면, 양의 해는 \(10^j\)와 \(1071\cdot10^j\)뿐이다. 두 독립된 유한 탐색은 이전 결과에서 얻은 지수 상한 960까지 확인했다. 0이 아닌 자리가 여덟 개 이상인 경우는 아직 열려 있다.
