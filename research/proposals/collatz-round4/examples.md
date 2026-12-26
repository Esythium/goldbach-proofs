# 一阶标签能看到什么

[第四辑目录](README.md) · [FC6 题面](guides/integer-single-tag.md) · [隐藏秩条件](guides/integer-hidden-rank.md) · [对数阶恢复](guides/integer-tag-recovery.md)

设 $D=2^n-3^K>0$。在第 $i$ 日开始读一周得到分子 $F_i$。置 $g=\gcd(D,F_0)$，$Q=D/g$，$w_i=F_i/g$。对总和与平移标签定义

$$
 L=\sum_iw_i,\qquad L_t=\sum_i s_{i+t}w_i,\qquad
 Q_0=\frac Q{\gcd(Q,L)},\qquad Q_1=\frac Q{\gcd(Q,L,L_0,\ldots,L_{n-1})}.
$$

三个分母的整除关系为 **$Q_0\mid Q_1\mid Q$**。$Q_1$ 是全部这些读数的最小公分母。FC6 要求 $Q>1$ 时 $Q_1>1$。要求 $Q_1=Q$ 则更强。

### 总和失效的四个小例子

枚举 $2\le n\le26$、$K>0$、$D>0$ 的所有本原二进字，每个旋转类仅取字典序最小的一个，共 4,872,301 类。筛出 $Q>1$ 且 $Q_0=1$ 的恰有下面 4 类。最后两列可单独用表下代码检查，余数使用约分前的 $F_i$。

| 循环字 | $D$ | $Q$ | $Q_1$ | 位移 $t$ | $\sum_i s_{i+t}F_i\bmod D$ |
|---|---:|---:|---:|---:|---:|
| `00010011101` | 1805 | 19 | 19 | 1 | 1235 |
| `00010111001` | 1805 | 95 | 95 | 1 | 1520 |
| `000010010111100110111001` | 16245775 | 259 | 259 | 1 | 9283300 |
| `000010011101100111101001` | 16245775 | 12545 | 12545 | 1 | 3367000 |

枚举方法为依次生成字典序最小旋转代表。给定长度与字重时，用所有同字重二进字的数量减去所有短周期重复字的数量，再除以长度来核对本原旋转类数。计算总和时可同步更新前缀量 $c$，初值为 0，加入下一位前把 $c$ 换成 $2c+3^k$，其中 $k$ 只计已经加入的 1。最终 $cF_0\equiv 2^{n-1}\sum_iF_i\pmod D$，因为 $2^iF_i\equiv 3^{k_i}F_0\pmod D$。只在总和通过时才需展开全部日期。这个有限范围不能决定 FC6。

### 漏掉一个因子的长例子

按下方 `sample` 生成 465 位本原字，含 155 个 1。此时 $Q_0=Q_1=Q/5>1$。一阶读数全部漏掉因子 5，但仍有读数非整。取位移 2、5 的交集筛选，其约分后分子和模 5 余 2。模 5 时分子循环移位秩和标签增广秩均为 228，标签空间的正交补维数为 237。区分所有日期所需的最短连续子字长度为 92。

### Python 3 复算

代码只核对表中四例和长例，不运行全部枚举。Tests here distinguish detecting a nonintegral orbit from recovering its full denominator. The length 465 example refutes the stronger full-denominator assertion only.

```python
from math import gcd

def sample():
    p = []
    a, b, c = 1, 0, 0
    for i in range(31):
        p.append(int(a != 0))
        a, b, c = 2*c % 5, (a+c) % 5, b
    return ''.join('010' if p[(j+int(j%5 == 0))%31] else '100'
                   for j in range(155))

def readings(s):
    n = len(s)
    D = 2**n - 3**s.count('1')
    assert (s+s).find(s, 1) == n and D > 0 and '1' in s
    F = sum(2**i * 3**s[i+1:].count('1')
            for i, bit in enumerate(s) if bit == '1')
    g = gcd(D, F)
    Q, x = D // g, F // g
    w = []
    for b in map(int, s):
        w.append(x)
        assert x % 2 == b
        x = ((1 + 2*b)*x + Q*b) // 2
    assert x == w[0]
    rows = [list(map(int, s[j:]+s[:j])) for j in range(n)]
    L = [sum(x*b for x, b in zip(w, row)) for row in rows]
    Q0 = Q // gcd(Q, sum(w))
    Q1 = Q // gcd(Q, sum(w), *L)
    return D, Q, Q0, Q1, (L[1]*g) % D, w, rows

assert readings('00010011101')[:5] == (1805, 19, 1, 19, 1235)
assert readings('00010111001')[:5] == (1805, 95, 1, 95, 1520)
assert readings('000010010111100110111001')[:5] == (16245775, 259, 1, 259, 9283300)
assert readings('000010011101100111101001')[:5] == (16245775, 12545, 1, 12545, 3367000)

def rank(rows):
    piv = {}
    for r in rows:
        r = [a % 5 for a in r]
        for i in range(len(r)):
            a = r[i]
            if not a:
                continue
            if i not in piv:
                piv[i] = [(v*pow(a, -1, 5)) % 5 for v in r]
                break
            r = [(x-a*y) % 5 for x,y in zip(r, piv[i])]
    return len(piv)

s = sample()
D, Q, Q0, Q1, _, w, rows = readings(s)
n = len(s)
assert n == 465 and s.count('1') == 155
assert Q0 == Q1 > 1 and Q == 5*Q1 and Q1 % 5
assert sum(x*y*z for x,y,z in zip(w, rows[2], rows[5])) % 5 == 2
assert rank([w[i:]+w[:i] for i in range(n)]) == 228
assert rank(rows+[[1]*n]) == 228
assert next(m for m in range(n+1)
            if len({(s+s)[i:i+m] for i in range(n)}) == n) == 92
```
