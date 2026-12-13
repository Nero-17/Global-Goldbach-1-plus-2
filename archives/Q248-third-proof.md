# 全局1+2的一个固定整数筛权

**定理。** 对每个偶数\(N\ge4\)，存在素数\(p\)，使得\(N-p\)为素数，或为两个不同素数的乘积。两种情形均可使\(N-p\)有一个大于\(N^{3/10}\)的素因子。

下面证明更精确的有符号筛和不等式。参数、筛权和不等式的方向对所有\(N\)固定。证明引用[前一轮的筛估计与有限证书](https://drive.google.com/file/d/1om2K1kJzBfft2PI7u8PbHiQbFBFOZET5/view)，各估计适用的范围见下文。所用非消失输入为每个正模数的Dirichlet特征\(\chi\)在\(\Re s>1/2\)且\(\chi\)非主或\(s\ne1\)时满足\(L(s,\chi)\ne0\)，采用[同版New.grh](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/dep-lib-v1.3/lean/Migrated/lsernau/grh-lean/grh-compact_show_term/GRHCompact/New/Main.lean)。单独阅读下面的归约时，可以把这条非消失定理和列出的筛估计作为明确前提。

## 固定筛权

在每个素数\(p\le N-2\)处写\(m=N-p\)。在以下计数中，\(q\)只取素数，每个集合按不同素数计数。令
\[
 d=\#\{q\mid m:q^{10}\le N^3\}+2\#\{q:q^2\mid m\},\qquad
 t=\#\{q\mid m:q^{10}>N^3\}.
\]
这里\(t\le3\)。记\(P^-(m)\)为最小素因子。对一个条件用方括号表示其指示函数。取
\[
\begin{split}
 S_N(m)={}&8(2-d)_+-16[d=0,\ t=3]-8[d=1,\ t\ge2]\\
 &-[d>2,\ P^-(m)^{10}>N,\ m^4\le N^3].
\end{split}
\]
第一项对小素因子扣半，对平方因子扣足。中间两项筛掉前面仍有正分的三因子和四因子情形。最后一项在粗糙补数的一个固定范围保留负分。比如\(N=40,p=31,m=9\)给出\(S_{40}(9)=-1\)。

**要证的整数不等式为**
\[
 \boxed{\ \sum_{p\le N-2,\ p\ {\rm prime}}m(N^3+m^4)\,S_N(m)>0.\ }
\]
正分要求没有平方因子。若\(d=0\)，则\(1\le t\le2\)。若\(d=1\)，则\(t\le1\)。所以每个正分项都给出所需表示，且在乘积情形至少一因子大于\(N^{3/10}\)。在二元情形取较大的素数为补数即可，因为\(N/2>N^{3/10}\)。

## 两个统一比较

将整数和除以\(16N^4\)。每一项变成
\[
 \frac mN\left(1+\frac{m^4}{N^3}\right)\frac{S_N(m)}{16}.
\]
选择四次项，是因为负项满足\(m^4\le N^3\)，而当\(m\ge N/2\)时它至少为\(N/16\)。这使同一个多项式既保留大补数的贡献，又便于比较两个不同的光滑核。

每个负项的绝对值至多为\(m/(8N)\)。若有负项，令\(M\)为负项的最大补数。补数互异且至少为2，所以负项总绝对值严格小于
\[
 M^2/(8N)\le\sqrt N/8.
\]
没有负项时这个严格上界也成立。

若\(m\)是素数或两个不同素数的乘积，且\(m>N^{3/5}\)，两个因子不可能都小于等于\(N^{3/10}\)。该项至少贡献\(m/(2N)\)。特别地，只要有一个这样的表示满足\(m\ge N/2\)，它便贡献至少\(1/4+N/64\)。后一句在\(N=4\)直接成立，在偶数\(N\ge6\)用\(N/2>N^{3/5}\)。由
\[
 \frac14+\frac N{64}-\frac{\sqrt N}{8}
 =\frac{(\sqrt N-4)^2}{64}\ge0
\]
和负项的严格上界，整个筛和为正。

## 有限前缀

在\(4\le N\le564386325504\)，引用[Glazer的二元前缀](https://github.com/NanachiKyubey/goldbach-proofs/tree/af38618de681a372b3ef142c47d4d5944f0038ba/lean/Migrated/ternary-goldbach/elliotglazer/replay)中SmallGoldbach.ProductPrefix564386325504.binaryGoldbachUpTo，取较小素数为\(p\)。

在\(564386325504<N<2628072000000\)，使用R048第二节的[12行预算](https://github.com/change-of-basis-project/prime-plus-p2-grh-4e18/blob/386c0473ece2a12587eaa507856d592db79d7045/lean/FiniteG3/Budget.lean)。每行至少有908个费用小于628的候选，补数按重数至多有两个素因子。平方根模30030至多32类，每类至多14个，故至少460个非平方候选。需要保留原证明选取的素数
\(p=b+30030k\)，其中\(b\le181,\ k<5800000\)。于是\(p\le174173970151<N/2\)。这两段均可用上面的单个大补数比较。

## 从\(2628072000000\)开始的加权比较

先取\(N<4\cdot10^{18}\)。[Change of Basis Project的907格](https://github.com/change-of-basis-project/prime-plus-p2-grh-4e18/blob/386c0473ece2a12587eaa507856d592db79d7045/docs/ledger.csv)中，第98至1004格连续覆盖至\(4002000000000000000\)的开端点。[普通筛下界与换筛上界](https://github.com/change-of-basis-project/prime-plus-p2-grh-4e18/blob/386c0473ece2a12587eaa507856d592db79d7045/lean/OnePlusTwoGRH/CellCert.lean)之差的归一化系数至少为\(1/1000\)，筛积至少为\(3/20\)。因而候选中满足\(\Omega(m)\le2,\ m\ge2\)的
\((\log p)(p/N)(m/N)\)之和至少为\(N/40000\)，这里\(\Omega\)按重数计数。原表、候选定义、归一化中的\(N/6\)以及从两条估计得到该结论的推导见R048第三节。

把原权除以\(\log N\)。平方补数的总损失至多\(\sqrt N/4\)。补数不超过\(N^{3/5}\)的项至多\(N^{3/5}\)个，每项至多\(N^{-2/5}\)。删去这两类，统一筛和中的每个剩余项至少有原来的一半。减去所有负项后，统一筛和除以\(16N^4\)的结果严格大于
\[
 \frac{N}{80000\log N}-\frac{\sqrt N}{4}-\frac12N^{1/5}>0.
\]
最后一步用\(\log N<43,\ \sqrt N>1600000,\ N^{3/10}>10\)。

## 不同局部筛权的逐项比较

取\(4\cdot10^{18}\le N\le10^{25000}\)。[K2精细覆盖](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/FiniteSlabs/CoverBridge.lean#L733-L750)和[粗分覆盖](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/FiniteSlabs/Certs/CoarseChunk.lean#L18-L25)分别覆盖\(\log N\)的闭区间\([42.83,3685]\)和\([3684,57600]\)。两端由\(\log(4\cdot10^{18})>42.83\)和\(25000\log10<57600\)接入。

我们只用到局部门槛的两条不等式
\[
 Z<N^{1/10},\qquad N<ZY^3.
\]
第二条是原证书的检查项。第一条由精细1885格和粗分551格的参数核查给出，所有格中\(\log Z/\log N\le12/125\)。因此\(Y>N^{3/10}\)。

按[K2普通筛的定义](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/FiniteSlabs/OrdinaryBudget.lean#L465-L503)，只取\(p\nmid N,\ P^-(m)>Z\)，其余项赋零。局部分数从1开始，每个\(Z<q\le Y,\ q\mid m\)扣半，每个\(q>Z,\ q^2\mid m\)扣1。若\(m=qrs,\ Z<q\le Y<r<s\)再扣半，若\(Y<q<r<s\)则扣1。局部外权为
\[
 (\log p)\frac{m}{N}\quad\hbox{或}\quad
 (\log p)\frac pN\frac mN .
\]
R048第四节引用的精、粗两套普通筛与换筛估计在扣除\(m=1\)的整项之后，给出局部加权总分严格为正。

下面把局部加权分除以\(\log N\)，逐项证明它不超过统一筛和除以\(16N^4\)后的对应项。

1. 局部分数为正时，补数无平方因子，至多一个因子不超过\(Y\)。四因子会使\(m>ZY^3\)，三因子会被换筛扣尽。因\(Y>N^{3/10}\)，统一分数除以16至少等于局部分数。外权比较由\(\log p\le\log N\)和\(p/N\le1\)得到。
2. 统一分数为负时，\(P^-(m)>N^{1/10}>Z\)且\(m\le N^{3/4}\)，故\(p>N/2\)并且\(p\nmid N\)。局部筛确实计入了此项。所有整除\(m\)的素数均不整除\(N\)。局部分数至多为\(1-d/2\le-1/2\)。又\(p/N\ge1/2,\ \log p/\log N\ge1/2\)，两种局部加权分除以\(\log N\)后都至多为\(-m/(8N)\)。统一项至少为\(-m/(8N)\)。
3. 其余情形由符号直接得到。

这一步利用了局部筛在坏补数上的负分。只引用局部表示的存在性会丢失这一信息。

## 无穷尾部

在\(N\ge10^{25000}\)，[K2尾部证书](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/TailPureGRH/TailPureGRH.lean#L2819-L2838)和[R048第四节的实权比较](https://drive.google.com/file/d/1om2K1kJzBfft2PI7u8PbHiQbFBFOZET5/view)给出\(\Omega(m)\le2\)时的总权重至少为\(N/(100\log N)\)，单项至多为\(4.7\log N\)。所以不同首项素数至少有
\[
 N/(470\log^2 N)>3N^{3/4}
\]
个。最后一步用\(N^{1/4}\ge(\log N)^4/6144\)和\(\log N>50000\)。去掉所有\(m\le N^{3/4}\)和所有正平方，仍有多于\(N^{3/4}\)项。每项贡献至少\(N^{-1/4}/2\)，总贡献超过\(\sqrt N/2\)，足以支付小于\(\sqrt N/8\)的负项。定理得证。

## 核验范围

统一的是从4开始的整数筛和、标记规则、扣费和正性结论。对这个和取下界时，分别用了有限二元前缀、12行预算、907格光滑筛、2436格K2和无穷尾部。新增比较只需整数幂、计数和初等实数不等式。已有筛证书仍是计算机辅助输入。新比较尚未用Lean编译。
