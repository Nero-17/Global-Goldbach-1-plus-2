# 全局1+2的线性加权筛

**定理。** 设\(N\ge4\)为偶数。至少有
\[
              \frac{N}{6\cdot10^{12}(\log N)^2}
\]
个不同的素数\(p\)，使\(N-p\)是素数，或者是两个不同素数的乘积，且在这两种情形下\(N-p\)都有大于\(N^{3/10}\)的素因子。特别地，每个偶数\(N\ge4\)均有表示
\[
          N=p+q\quad\text{或}\quad N=p+qr,\qquad q<r
\]
其中所用字母\(p,q,r\)均为素数，\(q<r\)只适用于乘积。

这是一份使用已发布定量筛估计的证明。下文把原始输入、解析归约和有限覆盖分开。取自然对数。所用非消失输入是对每个正模数的Dirichlet特征\(\chi\)，在\(\Re s>1/2\)且\(\chi\)非主或\(s\ne1\)时有\(L(s,\chi)\ne0\)。引用[同版New.grh](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/dep-lib-v1.3/lean/Migrated/lsernau/grh-lean/grh-compact_show_term/GRHCompact/New/Main.lean)及下列原始筛引理。若把这一输入留作假设，全文相应给出条件证明。

## 1　全域使用同一个整数筛和

每次求和都取素数\(p\le N-2\)，写\(m=N-p\)。下列集合只数不同的素数\(q\)。记
\[
 d=\#\{q:q\mid m,\ q^{10}\le N^3\}
        +2\#\{q:q^2\mid m\},\qquad
 t=\#\{q:q\mid m,\ q^{10}> N^3\}.
\]
四个大因子的乘积超过\(N\)，故\(t\le3\)。用方括号表示指示函数，\(x_+=\max(x,0)\)。取
\[
 \begin{aligned}
 W_N(m)={}&2(2-d)_+ -4[d=0,\ t=3]-2[d=1,\ t\ge2]\\
          &-[d>2,\ m^2\le N].
 \end{aligned}
\]
**共同的筛和不等式是**
\[
 \boxed{\displaystyle\sum_{\substack{p\le N-2\\p\ {\rm prime}}}
     (N-p)W_N(N-p)\ \ge\ \frac{N^2}{4\cdot10^{12}(\log N)^2}.} \tag{1}
\]
外核只有一次，标记、换筛和负项均用整数比较。负项确实出现。例如\(N=82,\ p=73,\ m=9\)，此时\(3^{10}\le82^3,\ 9^2\le82\)，所以得分为\(-1\)。

若得分为正，必有\(d\le1\)，因而没有素数平方整除\(m\)。若\(d=0\)，则\(t\)为1或2。若\(d=1\)，则\(t\)为0或1。反过来，素数和两个不同素数的乘积都至少得2分，唯一例外是两个因子都不超过\(N^{3/10}\)的乘积，其得分为0。二元表示允许交换顺序，取较大的素数为补数，它至少为\(N/2>N^{3/10}\)。

下面将左边除以\(N\)，即每项外权为\(m/N\)。设最大负项补数为\(M\)。不同首素数的补数不同，负项的总绝对值至多为
\[
 \frac1N\sum_{j=2}^M j\le\frac{9M^2}{16N}\le\frac9{16}.
\]
第一条上界等价于\((M-4)^2\ge0\)。没有负项时同样适用。

## 2　一条适用于整个解析半轴的判据

记\(\Omega\)为按重数计算的素因子个数，令
\[
 A(N)=\sum_{\substack{p\le N-2,\ p\ {\rm prime}\\
               m\ {\rm squarefree},\ \Omega(m)\le2}}\frac mN .
\]
我们先说明，只要在\(N\ge2628072000000\)满足
\[
 A(N)\ge
 \max\left\{\frac{N^{1/5}}5,\ 
                  \frac{N}{2\cdot10^{12}(\log N)^2}\right\},                 \tag{2}
\]
就能在整条半轴上同时推出式(1)和定理中的表示数下界。

两个因子均不超过\(N^{3/10}\)的补数至多为\(N^{3/5}\)。若其中有因子2，则\(p=2\)，与\(N-2>N^{3/5}\)矛盾。小于等于\(N^{3/10}\)的奇素数至多有\(N^{3/10}/2\)个，因为第一个奇数1不是素数。取无序互异对至多给出\(N^{3/5}/8\)项。故删掉这类补数总共只损失
\[
 \frac{N^{3/5}}8\,N^{-2/5}=\frac{N^{1/5}}8\le\frac58 A(N).
\]
其余各项得分至少为2。因\(A(N)>3\)，
\[
 \frac1N\sum_p m W_N(m)\ge\frac34A(N)-\frac9{16}\ge\frac12 A(N).
\]
这证明了式(1)。

还余下至少\(3A(N)/8\)的正质量。把二元表示中的大素数放在补数位置，若两个原像给出同一个首素数，它们只能是同一对素数的两个次序，权重之和为1。乘积表示的补数是合数，与二元表示不重合。故不同首素数的个数至少为\(3A(N)/8\)，大于所求下界。

## 3　验证输入(2)

### 光滑筛的有限部分

设\(2628072000000\le N<4\cdot10^{18}\)。[Change of Basis的原目录](https://github.com/change-of-basis-project/prime-plus-p2-grh-4e18/blob/386c0473ece2a12587eaa507856d592db79d7045/docs/ledger.csv)第98至1004格无缝覆盖至\(4002000000000000000\)的开端点。沿用[每格的两条解析估计](https://github.com/change-of-basis-project/prime-plus-p2-grh-4e18/blob/386c0473ece2a12587eaa507856d592db79d7045/lean/OnePlusTwoGRH/CellCert.lean)及[R048第三节的组合证明](https://drive.google.com/file/d/1om2K1kJzBfft2PI7u8PbHiQbFBFOZET5/view)，普通筛与换筛的归一化系数之差至少为\(1/1000\)，筛积至少为\(3/20\)。所取候选均满足\(m\ge2\)，所以
\[
 \sum_{\Omega(m)\le2}(\log p)\frac pN\frac mN
   \ge\frac{N}{6}\frac3{20}\frac1{1000}=\frac N{40000}.
\]
把左边除以\(\log N\)。每个平方补数至多贡献\(1/4\)，其余各项至多为\(m/N\)。从而
\[
 A(N)\ge\frac N{40000\log N}-\frac{\sqrt N}{4}
       >\frac N{80000\log N}>\frac{N^{1/5}}5 .
\]
这里用\(\sqrt N>1600000\)、\(\log N<43\)及\(N^{4/5}>10^9\)。第二个下界也立即成立。

### K2有限范围中的固定精度

令\(4\cdot10^{18}\le N\le10^{25000}\)。[精细覆盖](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/FiniteSlabs/CoverBridge.lean#L733-L750)和[粗分覆盖](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/FiniteSlabs/Certs/CoarseChunk.lean#L18-L25)分别覆盖\(\log N\)的闭区间\([42.83,3685]\)与\([3684,57600]\)。两端由\(\log(4\cdot10^{18})>42.83\)与\(25000\log10<57600\)接通。

取所在格给出的\(1\le Z\le Y\)与\(N<ZY^3\)。按[K2的定义](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/FiniteSlabs/OrdinaryBudget.lean#L465-L503)，只计\(p\nmid N\)且补数没有不超过\(Z\)的素因子的项。局部分数从1起，对每个整除补数的\(Z<q\le Y\)扣半，对每个\(q>Z,\ q^2\mid m\)扣1。若\(m=qrs\)且\(Z<q\le Y<r<s\)再扣半，若\(Y<q<r<s\)则再扣1。整除补数的素数不能整除\(N\)，否则它等于\(p\)且整除\(N\)。因此所有相关扣分都被计入。

[精细段普通筛](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/FiniteSlabs/OrdinaryBudget.lean#L5903-L5919)和[换筛](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/FiniteSlabs/SwAuditChunks/SwitchedAllChunks.lean#L22-L40)，以及[粗分普通筛](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/FiniteSlabs/CoarseOrdinarySoundness.lean#L1112-L1128)和[换筛](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/FiniteSlabs/CoarseSwitchedSoundness.lean#L54-L73)，都已在取差前支付可能的单位补数。外权为\((\log p)m/N\)或\((\log p)pm/N^2\)。由[精细证书的SCALE与正整数检查](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/FiniteSlabs/CertTypes.lean)及[粗分定理](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/FiniteSlabs/CoarseLinearBridge.lean)，净余量为正整数除以\(10^{10}\)，归一化体积为\(N/6\)或\(N/2\)乘以筛积。因而实际总分至少为
\[
 \frac{N}{6\cdot10^{10}}
 \prod_{\substack{q\le Z,\ q\ {\rm prime}\\q\nmid N}}\left(1-\frac1{q-1}\right)>0.
\]
局部正分要求无平方因子，至多一个素因子不超过\(Y\)。若有四个素因子，则\(m>ZY^3>N\)。若恰有三个，切换扣分会把余分扣尽。故每个正分项都进入\(A(N)\)，且其外权除以\(\log N\)至多为\(m/N\)。这也说明\(Z<N\)，因为至少一个补数大于1且所有素因子都大于\(Z\)。

**筛积只需一个初等下界。** 由于\(N\)偶，补入缺失的奇素数只会降低筛积。把它乘以\(\prod_{3\le q\le N}(1+1/q)\)，其中\(q\)取素数，再把合数对应的因子补入，得到下界
\[
 \prod_{j=3}^N\left(1-\frac2{j(j-1)}\right)
       =\frac{N+1}{3(N-1)}>\frac13.
\]
将所乘的乘积展开为各个素数子集的乘积的倒数之和。按这些倒数赋权，子集乘积的对数加权平均为
\[
 \sum_{3\le q\le N}\frac{\log q}{q+1}
 \le\frac2N\sum_{q\le N}\left\lfloor\frac Nq\right\rfloor\log q
 \le\frac2N\log(N!)\le2\log N .
\]
中间的不等式来自每个整数的不同素因子之积不超过自身。故乘积超过\(N^4\)的子集占总权至多一半。其余子集的乘积互异，倒数和至多\(1+4\log N\)。故所乘的乘积至多为\(2+8\log N<9\log N\)。

于是
\[
 A(N)>\frac{N}{162\cdot10^{10}(\log N)^2}
      >\frac{N}{2\cdot10^{12}(\log N)^2}.
\]
最后一个量大于\(N^{1/5}/5\)，因为\(x^{4/5}/(\log x)^2\)在此递增，并且
\[
 (4\cdot10^{18})^4>(4\cdot10^{11}\cdot43^2)^5,\qquad
 \log(4\cdot10^{18})<43.
\]
这一步只需要同一证书检查器对正整数余量的保证，省去了为本证明重新检查每格筛门的步骤。

### 无穷尾部

取\(N\ge10^{25000}\)。由[K2尾部证书](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/TailPureGRH/TailPureGRH.lean#L2819-L2838)和[R048第四节的实权比较](https://drive.google.com/file/d/1om2K1kJzBfft2PI7u8PbHiQbFBFOZET5/view)，\(\Omega(m)\le2\)的总权重至少为\(N/(100\log N)\)，每项至多为\(4.7\log N\)。[Bochner核的支撑引理](https://github.com/Visio-Vanitas/buchstab-switching/blob/9ec62da6f397948f98a60e16ab9a62d982e5eaa2/k2/BuchstabSwitchingK2/External/SmoothExplicitFormula/BochnerKernel.lean#L580)保证有贡献的项满足\(p/N<49/50\)。所以至少有\(N/(470\log^2N)\)个不同首素数满足\(m>N/50\)。去掉全部平方，仍超过\(N/(940\log^2N)\)个，因为
\[
 \sqrt N\ge(\log N)^4/384>940(\log N)^2.
\]
故\(A(N)>N/(47000\log^2N)\)，足以推出式(2)。整个解析半轴的证明完成。

## 4　有限前缀

当\(4\le N\le564386325504\)时，引用[Glazer二元前缀](https://github.com/NanachiKyubey/goldbach-proofs/tree/af38618de681a372b3ef142c47d4d5944f0038ba/lean/Migrated/ternary-goldbach/elliotglazer/replay)的SmallGoldbach.ProductPrefix564386325504.binaryGoldbachUpTo，取较小的素数为首项。

当\(564386325504<N<2628072000000\)时，在[R048第二节](https://drive.google.com/file/d/1om2K1kJzBfft2PI7u8PbHiQbFBFOZET5/view)的[12行预算](https://github.com/change-of-basis-project/prime-plus-p2-grh-4e18/blob/386c0473ece2a12587eaa507856d592db79d7045/lean/FiniteG3/Budget.lean)中取适用的一行。至少908个低费候选有至多两个素因子，平方根模30030至多32类，各至多14个，因此至少460个补数不是平方。保留见证\(p=b+30030k\)，其中\(b\le181,\ k<5800000\)。于是\(p\le174173970151<N/2\)。

以上两段都有一项\(m\ge N/2\)给出严格表示。偶数\(N\ge6\)满足\(N/2>N^{3/5}\)，而\(N=4\)时直接取\(p=m=2\)。该项至少贡献1，扣除负项后至少还有\(7/16\)。在前缀上\(N/(\log N)^2\)于\(N\ge8\)递增，右端以\(\log(2628072000000)>28\)估计，4与6直接计算。因此式(1)除以\(N\)后的右边小于\(7/16\)，而定理所求的个数下界小于1。证毕。

## 5　可选的加强

若保留一次额外的筛门核查，可将定理中表示数的下界提高到
\(N/(18\cdot10^{10}\log^2 N)\)。精细1885格及粗分551格均满足
\(9/101\le\log Z/\log N\le12/125\)，故\(Y>N^{3/10}\)。
把第3节的子集乘积论证中的上限由\(N\)换成\(\lfloor Z\rfloor\)，所乘乘积至多为\(2+8\log Z<\log N\)，于是筛积大于\(1/(3\log N)\)。原正分项至多含一个小于等于\(N^{3/10}\)的因子。按第2节合并二元交换，全部局部正分的归一质量都保留下来。有限光滑段可用第3节的\(A(N)>N/(80000\log N)\)及第2节的\(3/8\)系数，尾部同理。前缀所需下界仍小于1。这个加强仅用于计数，式(1)的证明无需再次核查筛门。
