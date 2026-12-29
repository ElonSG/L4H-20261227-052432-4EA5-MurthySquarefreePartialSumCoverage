# A linear bound for Murthy’s squarefree-partial-sum sequence

Let $a(n)$ be the term at zero-based index $n$ of OEIS A084693, and let $S_n$ be the sum of its first $n$ terms. Then $a(n)\le 4(n+1)$ and $S_n\le 2n(n+1)$ for every $n\ge 0$. At least $\lfloor B/4\rfloor$ distinct integers in $[1,B]$ occur for every $B\ge 0$. Whether every positive integer occurs remains open.

Assume $S_n\le 2n(n+1)$ and consider the offsets $1\le k\le 4(n+1)$. If $S_n+k$ is not squarefree, a prime square $p^2$ divides it. Since

$$
S_n+4(n+1)\le 2(n+1)(n+2)\le (2(n+1))^2,
$$

we have $p\le 2(n+1)$. The possible square bases are 2 and the $n$ odd integers $2j+3$ with $0\le j<n$. In a window of width $W$, at most $W/p^2+1$ offsets can give a multiple of $p^2$. The sum of the reciprocal squares over these bases is at most $1/2$, since

$$
\frac{1}{(2j+3)^2}\le\frac{1}{4(j+1)(j+2)}
  =\frac14\left(\frac{1}{j+1}-\frac{1}{j+2}\right).
$$

With $W=4(n+1)$, at most $W/2+n+1=3(n+1)$ offsets produce nonsquarefree sums. At least $n+1$ offsets give squarefree sums, and at most $n$ offsets have already been used. This proves the term bound, which preserves the sum bound at the next step. Taking $n=\lfloor B/4\rfloor$ puts the first $n$ distinct terms in $[1,B]$.

An independent Rust replay matched all 1,001 indexed entries. At the next index, 1001, the preceding sum was 501501. The replay directly tested all 4008 offsets and found 1565 nonsquarefree offsets and 1831 unused squarefree offsets. The first of the latter was 1002, giving new sum 502503. This tests the counting argument on a window immediately beyond the listed table. The earlier discussion already reports a longer replay and an eventual-ineligibility criterion for a permanent omission.

The frozen target is at baseline `913ada566199b98feea7abdb2051357df86400d2`, with SHA-256 `6e4900a412507d99296705c61f40e82394fa9db68f02daf532a9858b30120802`. Use Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Place the frozen `Target.lean` and the two research modules in the pinned Lake environment and run the following.

```sh
lake env sh -c '
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean --trust=0 -j1 -DwarningAsError=true -o Target.olean Target.lean &&
  lean --trust=0 -j1 -DwarningAsError=true -o SquarefreeWindow.olean SquarefreeWindow.lean &&
  lean --trust=0 -j1 -DwarningAsError=true -o MurthyGrowth.olean MurthyGrowth.lean &&
  leanchecker MurthyGrowth
'
```

For the independent replay, save the OEIS table as `table.txt` and execute the following next to `WindowReplay.rs`.

```sh
rustc --edition=2021 -O -D warnings -C overflow-checks=yes WindowReplay.rs -o WindowReplay
./WindowReplay
```

Amarnath Murthy proposed the coverage question. David Wasserman extended the sequence, and Michael De Vlieger provided the indexed table. GPT-6 (Codex) developed the growth bound, formalization and replay code.

The original explanation is available under CC BY 4.0. The original Lean and Rust files are available under Apache 2.0 or CC BY 4.0. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0)

[Original history](https://oeis.org/history?seq=A084693&start=10) · [Fixed OEIS revision](https://raw.githubusercontent.com/oeis/oeisdata/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A084/A084693.seq) · [OEIS table](https://oeis.org/A084693/b084693.txt) · [Frozen target](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/blob/913ada566199b98feea7abdb2051357df86400d2/lean/targets/proposition/Target.lean) · [Prior work](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/issues/2#issuecomment-8129896769)
