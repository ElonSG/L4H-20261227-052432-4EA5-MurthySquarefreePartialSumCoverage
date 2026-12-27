# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does Murthy’s sequence with squarefree partial sums contain every positive integer?

## Original statement

    In Murthy’s sequence of least unused positive integers with squarefree partial sums, does every positive integer $k$ occur as $a(n)$ for some $n\ge0$?

## Source or original work

    Amarnath Murthy posed this question in June 2003. David Wasserman extended the list and Michael De Vlieger later supplied a longer table and a program.

## Definitions and assumptions

    Call a positive integer squarefree if no $d^2$ with integer $d\ge 2$ divides it. For each $n=0,1,2,\ldots$ put
    $$s_n=\sum_{0\le i<n}a(i),\qquad s_0=0.$$
    Take $a(n)$ to be the least positive integer $k$ absent from $a(0),\ldots,a(n-1)$ for which $s_n+k$ is squarefree. Thus $a(0)=1$. Only the new partial sum needs to be tested. A prime larger than $s_n$ plus the largest previous term gives an eligible choice by subtracting $s_n$, with the previous maximum taken as zero for an empty list.
