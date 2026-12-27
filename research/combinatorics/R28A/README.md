# R28A · 언제 무엇을 구별할지 정하는 실험

대표 27에서 숨은 모형을 네 개씩 묶는 최적 판독법이 두 가지 나온다. 양쪽 묶음은 한 모형씩 만난다. 어느 판독을 쓸지 두 번째 교환 전에 결정해야 하는 상황에서도 최종 과제는 세 번째 교환 뒤까지 미룰 수 있다.

- [모형과 점 이름 기준의 증명](POINT_KO.md)에서 배정의 도착 가능성을 확인한다.
- [자리 기준의 증명과 공통 판독](READOUT_KO.md)에서 최단 경로와 관측의 최소성을 구분한다.
- [결정 시점](DEADLINE_KO.md)에서 기존 두 임곗값으로 숨은 비트를 읽을 수 있게 하는 교환을 구성한다.
- [실패와 재검토](FAILURES_KO.csv), [실행 조건](run_config.json), [검산 기록](checks)을 함께 둔다.

## 범위와 재현

유한 모형의 서술 증명과 결정적 전수 계산이다. 여기서는 경로가 영비용을 지나갈 수 있다. 자리 실험은 실제 교환이 남긴 자리별 점유자 정보를 추가로 유지한다. 그 정보를 버리는 장치에서 이를 새 배정으로 볼 수 없다. 과거 원고의 정리 범위나 보안 가정에 대한 판단은 바꾸지 않는다.

Python 3.10 이상 표준 라이브러리로 이 폴더에서 `sh replay.sh`를 실행한다. 새 임시 폴더에서 다섯 검산의 출력을 만들고 저장된 기준과 바이트 단위로 비교한다. 핵심 입력은 모형 정의에서 생성한다.

선택적으로 [R25B](https://github.com/ycmath/inkpool-aliquot/tree/0f617fe69b1fb42820583f79d17b5231d75afa64/research/combinatorics/R25B)의 online_data.json과 [R27A](https://github.com/ycmath/inkpool-aliquot/tree/c49879690c99f984635a94f4a8ba65022931e5eb/research/combinatorics/R27A)의 cases.json을 차례로 `python3 -B compare.py`의 두 인수로 주면 원자료의 Git 객체 값, 모형 256개, 응답 행 16개, 열 16개를 확인한다. 실행 당시의 대조 기록은 [compare.out](checks/compare.out)에 있다. 원자료의 대표 선정 과정은 앞선 작업에 의존한다.
