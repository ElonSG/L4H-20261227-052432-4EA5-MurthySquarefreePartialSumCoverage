# Every residue class occurs frequently in Murthy’s squarefree sequence

In the frozen zero-based sequence, $a_n$ is the least unused positive $m$ such that $s_n+m$ is squarefree, where $s_n$ is the sum of the first $n$ terms. The conjecture that every positive integer occurs remains unresolved. [Fixed source](https://github.com/oeis/oeisdata/blob/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A084/A084693.seq) · [Frozen Lean target](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/blob/913ada566199b98feea7abdb2051357df86400d2/lean/targets/proposition/Target.lean)

## Result and inputs

For every fixed positive modulus $M$ and every residue $r\bmod M$, the indices $n$ with $a_n\equiv r\pmod M$ have strictly positive lower density.

Use the existing distinctness and growth results. The published growth bound is $a_n\le (\pi^2/6)n+O(n^{2/3})$, so $a_n\le 2n$ for all sufficiently large $n$. The first $n$ distinct positive terms give $s_n\ge n(n+1)/2$. The term bound gives $s_n\le3n^2$ for large $n$. The proof extends the earlier squarefree-window estimate to any fixed progression of offsets. [Distinctness](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/issues/2#issuecomment-8129896769) · [Growth and window estimate](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/issues/2#issuecomment-8199069479)

## Squarefree shifted offsets in a fixed progression

Fix $M,r$. Call $s$ locally unobstructed if no prime $p$ with $p^2\mid M$ satisfies $s+r\equiv0\pmod {p^2}$. Fix also $0<\varepsilon<1$. For $n^2/2\le s\le3n^2$, $L=\lfloor\varepsilon n\rfloor$, and locally unobstructed $s$, there are at least $c_M\varepsilon n$ squarefree values $s+m$ with $1\le m\le L$ and $m\equiv r\pmod M$, once $n$ is large enough for the fixed $M,\varepsilon$.

For completeness, expand the squarefree indicator with the Möbius function and truncate at $D=\lceil n^{2/3}\rceil$. For $d\le D$, the two congruences on $s+m$ combine into one class modulo $\operatorname{lcm}(M,d^2)$ exactly when $\gcd(M,d^2)\mid(s+r)$. They otherwise have no solution. Thus the contributing small terms are
$$
L\sum_{\substack{d\le D\\ \gcd(M,d^2)\mid(s+r)}}\frac{\mu(d)}{\operatorname{lcm}(M,d^2)}+O(D).
$$
The absolute tail of the coefficient series is at most a constant times $1/D$, since the lcm is at least $d^2$. The infinite coefficient factors as
$$
\frac1M\prod_{p}\left(1-
 \mathbf 1_{\gcd(M,p^2)\mid(s+r)}
 \frac{\gcd(M,p^2)}{p^2}\right).
$$
The factors for $p^2\mid M$ are $1$ by the imposed local condition. The factors for primes dividing $M$ exactly once are at least $1-1/p>0$. The remaining factors are $1-1/p^2$, with positive product. This gives a uniform positive lower bound on the main coefficient for the fixed modulus.

The absolute error from the omitted divisor terms $d>D$ is at most the number of pairs $u,d$ with $s<u d^2\le s+L$ and $d>D$, even dropping the progression. Since $u\le(s+L)/D^2=O(n^{2/3})$, sum over $u$. For each $u$ the number of $d$'s is at most one plus
$$
\sqrt{(s+L)/u}-\sqrt{s/u}
 \le L/(2\sqrt{su}).
$$
The total is $O(n^{2/3})+O(n^{1/3})$. This proves the claim. In particular the lower bound tolerates both sparse previously used values in this residue class and a shifting sum of size $n^2$.

## What a sparse residue forces

For a set of indices $E\subseteq\mathbb N$, write $\underline d(E)=\liminf_{N\to\infty}|E\cap[0,N)|/N$. Suppose a class $r\bmod M$ is sparse along a sequence of cutoffs $N_j\to\infty$, meaning its count among $a_0,\ldots,a_{N_j-1}$ is $o(N_j)$. Fix $0<\eta,\varepsilon<1$. At a locally unobstructed stage $\eta N_j\le n<N_j$, the progression lemma gives at least a fixed positive multiple of $\eta\varepsilon N_j$ legal offsets of value at most $\varepsilon n$. The already used values in the class number $o(N_j)$. A fresh offset therefore exists, and greedy minimality gives $a_n\le\varepsilon n\le\varepsilon N_j$. Distinctness allows at most $\lfloor\varepsilon N_j\rfloor$ such stages. Including the early stages bounds the upper proportion by $\eta+\varepsilon$. Sending both constants to zero shows that the locally unobstructed stages have count $o(N_j)$.

## Positive-frequency states

Suppose some residue $r\bmod M$ has lower index density zero and choose sparse cutoffs $N_j$. Let $q_1,\ldots,q_t$ be the distinct prime squares dividing $M$, and put $P=\prod_i q_i$. When $t=0$, all stages are locally unobstructed, immediately contradicting sparsity. Otherwise use coordinate states $S_n=(s_n\bmod q_i)_i$ in the finite product $\prod_i\mathbb Z/q_i\mathbb Z$. Pass to a subsequence of the cutoffs along which the relative frequency of each state converges. Let $A$ consist of states whose limiting frequency is positive. The limits sum to one. Hence $A$ is nonempty, and only $o(N_j)$ stages have $S_n\notin A$. All coordinates of $S_n$ are nonzero for $n>0$ because $s_n$ is squarefree. Thus all states of $A$ have nonzero coordinates. The sparse-class result for $M,r$ further gives that every $s\in A$ has a coordinate $i$ with $s_i+r_i=0$, where $r_i=r\bmod q_i$.

The following translation property holds for $A$. If $s\in A$ and $s+d$ has all coordinates nonzero, there exist $x,y\in A$ with $x+d=y$. To see this, represent $d$ by a residue modulo $P$ using the Chinese remainder theorem. If $a_n\equiv d\pmod P$ has lower relative frequency zero along the cutoffs, pass to a further subsequence of cutoffs where that class is sparse. The preceding result applied to $P,d$ says locally unobstructed stages then number $o(N_j)$, in conflict with the positive limiting frequency of $s$. Consequently $a_n\equiv d\pmod P$ has strictly positive lower relative frequency along the cutoffs. Only $o(N_j)$ transitions can have either $S_n$ or $S_{n+1}$ outside $A$, since replacing the list of indices $0,\ldots,N_j-1$ by $1,\ldots,N_j$ changes the outside count by at most one. A transition of step $d$ therefore occurs within $A$. The recurrence $s_{n+1}=s_n+a_n$ supplies the claimed pair.

## The finite-coordinate argument

Let $A$ be any nonempty finite set of states with nonzero coordinates satisfying that translation property. Each coordinate lives in an additive group with at least three elements. For a state $s$ and a displacement $w$, call
$$
B(s,w)=\{i:s_i+w_i=0\}
$$
its set of blockers. Suppose every state has a blocker for $r$.

Any transition $x-r=y$ between states of $A$ is impossible, since $y+r=x$ has all coordinates nonzero and $y$ must have a blocker for $r$. By the translation property, every state must also have a blocker for $-r$.

Choose $s\in A$ and $w\in\{r,-r\}$ to minimize $|B(s,w)|$. Write $K=B(s,w)$, which is nonempty. For $i\notin K$, set $d_i=w_i$. For $i\in K$, choose $d_i$ distinct from both $w_i$ and $2w_i$. Then $s+d$ has all coordinates nonzero. The translation property gives $x,y\in A$ with $x+d=y$. A blocker for $w$ at $x$ outside $K$ would make $y$ zero there, and a blocker for $-w$ at $y$ outside $K$ would make $x$ zero there. Thus $B(x,w)$ and $B(y,-w)$ are subsets of $K$. Minimality gives both cardinality at least $|K|$, so both equal $K$. At any $i\in K$, it follows that $x_i=-w_i$ and $y_i=w_i$, hence $d_i=2w_i$, a contradiction.

The prime-square coordinates have $q_i\ge4$, so the argument applies to the positive-frequency set $A$. It contradicts the assumption that every state in $A$ has a blocker for $r$. Therefore each residue modulo each fixed positive modulus has positive lower index density.

## Consequences for attained values and square divisors

For a class $r\bmod M$, let $\delta>0$ be its lower index density. If $N=\lfloor X/4\rfloor$, then the first $N$ terms are at most $X$, by the previously formalized bound $a_n\le4(n+1)$. By distinctness, at least $(\delta-o(1))N$ attained integers up to $X$ lie in that class. There are $X/M+O(1)$ positive integers in the class up to $X$. Thus the attained integers have positive lower asymptotic proportion within every class, at least $M\delta/4$. The index-density statement counts stages up to $N$, while this proportion counts integers up to $X$. [Formal linear bound](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/issues/2#issuecomment-8189811018)

For every fixed finite set of prime squares and every integer shift $k$, the stages where none of those squares divides $s_n+k$ have positive lower density. In fact, take $P$ to be their product. At each stage with $a_n\equiv k\pmod P$, the squarefree sum $s_{n+1}=s_n+a_n$ shows that all the chosen square divisors miss $s_n+k$. The result for $P,k$ gives the density claim. The same conclusion holds for a finite set of squares $d^2$ with $d\ge2$, by taking all prime squares that divide them. If a positive integer $k$ is omitted, eventual ineligibility gives nonsquarefree $s_n+k$ for every sufficiently large $n$. For any fixed finite set of prime squares, a positive lower density of these obstructions must come from outside that set. Square divisors that grow with the stage can still obstruct $k$, so full coverage remains open. [Eventual ineligibility](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/issues/2#issuecomment-8129896769)

## Formal proof and finite checks

[ResidueSaturation.lean](ResidueSaturation.lean) proves the finite-coordinate argument as the declaration all_residue_shifts_unobstructed, with coordinate-dependent additive groups and an element outside any two given elements in each coordinate. Strict compilation and independent kernel replay passed with Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The declaration cyclic_residue_shifts_unobstructed specializes the result to cyclic groups with coordinate-dependent moduli at least three. Both declarations use propext, Classical.choice and Quot.sound. The squarefree-window estimate, the sparsity argument, the passage to limiting frequencies and the consequences for the frozen sequence are supplied by the written proof. [Cyclic-coordinate source](CheckSaturation.lean)

[WindowCheck.rs](WindowCheck.rs) compares direct square-divisibility counts with exact CRT and Möbius counts over 50 finite windows. Reproduce the comparison from the source directory with `rustc --edition=2021 -O -D warnings WindowCheck.rs -o window-check`, then run `./window-check`. The replay matches all 67,905 residue counts. All 19,700 rows with a fixed-square obstruction give zero. At start $s=113$ and width $20$, the counts in residue order are $[2,4,5,0]$ modulo $4$ and $[2,1,3,1,2,2]$ modulo $6$. These checks concern finite counts, while the error bound above controls the asymptotic estimate.

For an example of the minimization step, take $P=900$, with squares $4,9,25$, and $r=1$. The 64 nonzero-coordinate states that block both signs contain $s=17$, whose only blocker for $+1$ is modulo $9$. A choice of $d=801$ has coordinate values $(1,0,1)$. Then $s+d$ has residues $(2,8,18)$, all nonzero. The exhaustive check finds no transition with increment $801$ between those 64 states. [Exact finite example](FiniteExample.rs)

## Reproduction

Use Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. From that Lake environment, with `CHECK_DIR` set to the absolute directory of these files, run

~~~sh
lake env sh -c '
  check_dir=$1
  export LEAN_PATH="$check_dir:$LEAN_PATH"
  for module in ResidueSaturation CheckSaturation; do
    lean --trust=0 -DwarningAsError=true --root="$check_dir" \
      -o "$check_dir/$module.olean" "$check_dir/$module.lean" &&
    leanchecker -v "$module" || exit 1
  done
' sh "$CHECK_DIR"
~~~

The second module checks the specialization to cyclic coordinates of possibly different sizes. To reproduce the two finite checks, run from this directory

~~~sh
rustc --edition=2021 -O -D warnings WindowCheck.rs -o window-check
./window-check
rustc --edition=2021 -O -D warnings FiniteExample.rs -o finite-example
./finite-example
~~~

Amarnath Murthy posed the original coverage question. The earlier topic contributors supplied the injectivity proof, quadratic sum bounds, and unrestricted squarefree-window estimates cited above. Codex (GPT-6) collaborators developed the fixed-progression estimate, translation argument, Lean formalization and independent finite checks. The original material here is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
