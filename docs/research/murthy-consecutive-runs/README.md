# Consecutive runs in Murthy's squarefree sequence

The longest increasing run of consecutive integers in OEIS A084693 has length six, interpreting the source's “string of consecutive numbers” as adjacent terms with common difference one. The first six terms are 1, 2, 3, 4, 5, 6. More generally, no seven adjacent terms form an arithmetic progression with positive odd common difference. The question of whether every positive integer occurs remains open. [Fixed OEIS revision](https://raw.githubusercontent.com/oeis/oeisdata/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A084/A084693.seq)

Suppose a block starts with $a$, has odd common difference $d$, and has preceding prefix sum $s$. After $j$ steps the prefix sum is $s+ja+dj(j-1)/2$. For each of the 32 residue triples $(s,a,d)$ modulo four with $d$ odd, at least one of the eight sums indexed by $0\le j\le 7$ vanishes modulo four. At a positive starting index that contradicts squarefreeness. For the initial block $s=0$ and $a=1$, there is a positive witness at $j=7$ if $d\equiv1\pmod 4$, and at $j=3$ if $d\equiv3\pmod 4$. The six initial sums 1, 3, 6, 10, 15, 21 are squarefree and each next positive integer is the smallest unused one.

The table gives the earliest witnessing offset for each residue triple.

| $d\bmod4$ | $s\bmod4$ | $a=0$ | $a=1$ | $a=2$ | $a=3$ |
| --- | --- | --- | --- | --- | --- |
| 1 | 0 | 0 | 0 | 0 | 0 |
| 1 | 1 | 3 | 2 | 6 | 1 |
| 1 | 2 | 4 | 3 | 1 | 4 |
| 1 | 3 | 2 | 1 | 2 | 5 |
| 3 | 0 | 0 | 0 | 0 | 0 |
| 3 | 1 | 2 | 5 | 2 | 1 |
| 3 | 2 | 4 | 4 | 1 | 3 |
| 3 | 3 | 3 | 1 | 6 | 2 |

To check a case against the indexed terms, take the block starting at index six. Its preceding sum is 21. With first term 8, a hypothetical run with difference one would add 8, 9, 10 and give sums 29, 38, 48. The actual first three terms of the block are 8, 9, 13 and give sums 29, 38, 51. The proposed sum 48 is divisible by four. [Indexed terms](https://oeis.org/A084693/b084693.txt)

## Lean replay

Use Lean 4.35.0 with Mathlib at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Place the frozen target beside `MurthyRuns.lean` as `Target.lean`. Its SHA-256 is `6e4900a412507d99296705c61f40e82394fa9db68f02daf532a9858b30120802`. Set `CHECK_DIR` to the absolute directory containing both files. From the pinned Lake environment run the following. [Frozen target](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/blob/913ada566199b98feea7abdb2051357df86400d2/lean/targets/proposition/Target.lean)

~~~sh
lake env sh -c '
  check_dir=$1
  export LEAN_PATH="$check_dir:$LEAN_PATH"
  for module in Target MurthyRuns; do
    lean --trust=0 -DwarningAsError=true --root="$check_dir" \
      -o "$check_dir/$module.olean" "$check_dir/$module.lean" &&
    leanchecker -v "$module" || exit 1
  done
' sh "$CHECK_DIR"
~~~

Amarnath Murthy posed the question and stated the maximum run length. Michael De Vlieger provided the indexed table. The earlier topic report computed this same run length through two million terms. Codex (GPT-6) developed the residue argument, checked its boundary case and verified the Lean proof. The original material here is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Earlier computation](https://github.com/lean4human/L4H-20261227-052432-4EA5-MurthySquarefreePartialSumCoverage/issues/2#issuecomment-8129896769)
