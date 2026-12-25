# 数组 CEGAR 的构建和核验

在仓库根目录按[测试指南](../../README.md)配置独立测试目录。CMake 负责编译和链接，CTest 负责运行和汇总。支持 Unix Makefiles 和 Ninja。下列命令仅运行与原数组 CEGAR 开发相关的测试。

```bash
cmake -S . -B build-test -DBUILD_TESTING=ON -DCMAKE_BUILD_TYPE=Debug -DUSE_LLD=OFF
cmake --build build-test --target check-array-cegar -j 4
```

原入口 `python3 -B tests/wordlevel/array_cegar/run_local.py build-test` 调用同一个目标，传入的构建目录需启用 `BUILD_TESTING`。无需先构建 `carat`，也无需从 `flags.make` 和 `link.txt` 提取参数。切换编译器或构建类型时可另建测试目录。

## 与三层测试的关系

`check-array-cegar` 汇集原来的九组检查和一项静态链接检查。各项只注册一次。执行 `check` 只运行其中的模块部分及其他常规模块测试。

| CTest 标签 | 数组 CEGAR 测试 |
| --- | --- |
| `module` | `static_build`、`mathematics`、`coverage`、`replay`、`representative`、`rewrite`、`selection` |
| `integration` | `precision` |
| `extended` | `differential`、`backends` |

`static_build` 在 Debug 和 Release 中都只链接 `Btor2IR`、`BitVector`、`btorsimbv`、`btorsimrng`、`ArrayAbstraction`、`Builder`、`Formula` 七个实现对象。关闭 LTO 和链接器段回收，避免隐藏对动态精化、字级模拟器或求解器的依赖。

仅 `precision.cpp` 以 `-fno-access-control` 编译。CTest 传入 `models/deadend.btor2`，该程序还从相同目录读取 `boundary.btor2`。要单独观察精度测试的 AIG 规模和重建过程，可运行以下命令。

```bash
cmake --build build-test --target test_array_precision -j 4
(cd build-test && ctest -V -R '^test_array_precision$')
```

## 测试范围

| 测试 | 判据 |
| --- | --- |
| `mathematics` | 用小元素表和布尔函数重算消写、合法见证、常量边界、差异来源、初始化、试删、报警灯与局部传播，对应详细设计附录 C |
| `coverage` | 在实际产生的字级电路上求四种守卫的真值，与独立访问序列算法逐项核对。覆盖短前缀、重复地址、多个序列、DC 饱和及深 DAG |
| `precision` | 原读和比较身份、追加顺序、容量、只增引理、完整组停用、BV80、首拍锁存器共享、SAT 假设隔离、重建失败后的旧模型、无后继的初始反例和 D−1、D 两处的终点反例 |
| `replay` | 动态读值、分支、自由补全、跨组依赖、初值、缺失 next、源候选截短、两遍模拟 32,768 组赋值，含设计 §8.5 |
| `representative` | 逐槽扫描独立确定同组首命中代表，对照原始抽象执行和两次规范化后的空修正回放。检查自由端口、派生单元、普通读、辅助读、见证、环境约束、同拍和迁移引理、守卫及坏条件，覆盖四种编码与 80 位地址 |
| `rewrite` | 设计 §8.2、8.4、8.6、8.7，核对五种精化动作、引理及支撑槽、直接补槽、条件别名和常量边界。对生产引理枚举 3,072 组赋值和合法见证 |
| `selection` | 设计 §8.1、8.3，检查重复引理合并、根对传播、独立冲突、初始化与同拍传播、迁移见证时刻和完整组重算 |
| `differential` | 独立逐址展开为纯标量 BTOR2，另用两元素表枚举全部初始赋值、输入和自由后继直到不动点。交叉检查四种覆盖、独立开关、位级后端、COI、PackageResize、AIG 回放和原生有界入口 |
| `backends` | `backend_fuzz.py` 组合生成初始化、条件、约束、读写、比较及不完整迁移，按独立可达性预期复核各后端。`run_local.py` 抽查 5 个种子，每个交叉 15 种配置。脚本的默认区间包含 19 个无合法初态的 BCAR 回归 |

## 扩展差分

```bash
t=tests/wordlevel/array_cegar
cmake --build build-test --target carat -j 4
bin=build-test/carat
python3 -E -B "$t/differential.py" "$bin" --seeds 256
python3 -E -B "$t/backend_fuzz.py" "$bin"
python3 -E -B "$t/backend_fuzz.py" "$bin" --suite bcar-sat
python3 -E -B "$t/backend_fuzz.py" "$bin" --suite ic3-kissat --start 0 --stop 360
python3 -E -B "$t/backend_fuzz.py" "$bin" --suite fcar --start 0 --stop 180
python3 -E -B "$t/backend_fuzz.py" "$bin" --suite sat --start 310 --stop 350
python3 -E -B "$t/backend_fuzz.py" "$bin" --suite mixed --start 0 --stop 180
```

有界 BMC 在界内没有反例时应为 Unknown。KIND 在指定的归纳界内可能无法证明安全。对于要求无界证明的 IC3、FCAR、BCAR，脚本将 Unknown、超时、错误退出和源核验失败视为失败。测试脚本的超时用于识别工具挂起，检查器自身没有设定精化轮数或反例深度上限。

## ASan 和 UBSan

```bash
b=build/array-tests-asan
t=tests/wordlevel/array_cegar
cmake -S . -B "$b" -DBUILD_TESTING=ON -DCMAKE_BUILD_TYPE=Debug -DENABLE_SANITIZERS=ON -DUSE_LLD=OFF
(
    export ASAN_OPTIONS=detect_leaks=0
    export UBSAN_OPTIONS="halt_on_error=1:suppressions='$PWD/$t/ubsan.supp'"
    cmake --build "$b" --target check-array-cegar -j 4
)
```

以上配置关闭了泄漏检测。UBSan 的抑制文件仅匹配第三方 `aiger.c` 的两类已有报告，分别为零长度缓冲区操作的非空实参约定和写文件时的函数指针类型转换。Carat 的 CEGAR 代码没有抑制项。预构建的外部静态库没有随此配置重新插桩。

## 对照实验与输入范围

```bash
t=tests/wordlevel/array_cegar
bin=build-test/carat
build-test/tests/test_array_precision "$t/models/deadend.btor2" | grep '^fixed '
for mode in dc gc uc oc
do
    "$bin" -a ic3 -v 1 --wl-coverage="$mode" --wl-validate-aig-trace "$t/models/delay2.btor2"
done
"$bin" -a ic3 -v 2 "$t/models/alarm.btor2"
"$bin" -a ic3 -v 2 --wl-no-array-lemmas --wl-no-early-expand "$t/models/alarm.btor2"
"$bin" -a ic3 -v 2 --wl-equality-selection=earliest "$t/models/alarm.btor2"
```

固定成本例采用同一组三位地址、两个一位元素状态根和按顺序追加的延迟 (2, 0, 1)。输出记录预处理前的 AIG 输入、锁存器、AND 和约束数。精度测试会故意触发超出 AIGER 范围的重建失败，并继续验证此前的模型。详细日志将源模型节点写作 `node(id)`，公式子项用 `%序号` 表示，`next` 修饰一步迁移引理的结论。

保留现有平坦位向量数组和单个 `bad` 的 BTOR2 输入范围。一般的常量数组默认值表达式用内部 IR 测试，文件解析沿用 BTOR2 对标量初始化的限制。含数组输入的核验反例保存在 `WLCEGAR::GetTrace()`，现有前端不导出数组见证文件。仅 DC 在位级安全证明后按本轮最大有效延迟 D 补查 0 到 D−1 拍。
