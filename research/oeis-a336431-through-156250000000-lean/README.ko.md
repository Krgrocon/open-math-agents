# 칠각수와 실용수의 두 표현

10,000,000,001부터 156,250,000,000까지 모든 정수 n에는 서로 다른 두 정수 지수 k가 있어
두 값 n − k(5k−3)/2가 서로 다른 양의 실용수이다. 양 끝점을 포함한 입력은
146,250,000,000개이다. Lean 정리의 이름은 `HeptagonalAnnulus.Joined.LowOctaves.Through28.both_octaves`이다.

앞서 검증한 작은 구간과 연결한 `HeptagonalAnnulus.Joined.LowOctaves.Through28.exact_from_one`은 1부터 156,250,000,000까지
모든 정수에 표현이 있으며, 원 수열에 적힌 39개에서만 표현이 하나임을 보인다.
이 정수들의 집합의 원소 수가 정확히 39임은 `HeptagonalAnnulus.Joined.LowOctaves.Through28.singleton_inputs`에서 확인한다.
쑨즈웨이가 2020년에 제시한 추측의 유한 구간에 해당한다. [OEIS A336431](https://oeis.org/A336431)

29개 반지름 구간에 두 배율을 적용해 얻은 58개 닫힌 구간을 이어 붙였다.
남은 후보들은 소수 17개를 이용한 합동식과 개별 입력 세 개의 직접 표현으로
확인한다. `receipt.json`에는 원본 전체의 SHA-256, 컴파일 순서, 실행 기록과
최종 정리의 공리 출력이 있다. 각 단계의 Lean 출력은 `audit/`에 있다.

마지막 여덟 반지름 구간에서는 두 번째 좌표의 구간을 시작점의 나머지에
따라 16개씩 묶었다. 가능한 세 평행이동 중 어느 것과도 만나지 않는 묶음만
제외한다. 각 원래 구간의 위치 번호를 Lean이 확인해 누락을 방지한다.


압축을 푼 뒤 지정한 Lean과 Lake로 다음 명령을 실행하면 다시 검증할 수 있다.

    lake exe cache get
    lake env python replay.py
