# Does Murthy’s sequence with squarefree partial sums contain every positive integer?

## Original statement

In Murthy’s sequence of least unused positive integers with squarefree partial sums, does every positive integer $k$ occur as $a(n)$ for some $n\ge0$?

## Source or original work

Amarnath Murthy posed this question in June 2003. David Wasserman extended the list and Michael De Vlieger later supplied a longer table and a program.

## Definitions and assumptions

Call a positive integer squarefree if no $d^2$ with integer $d\ge 2$ divides it. For each $n=0,1,2,\ldots$ put
$$s_n=\sum_{0\le i<n}a(i),\qquad s_0=0.$$
Take $a(n)$ to be the least positive integer $k$ absent from $a(0),\ldots,a(n-1)$ for which $s_n+k$ is squarefree. Thus $a(0)=1$. Only the new partial sum needs to be tested. A prime larger than $s_n$ plus the largest previous term gives an eligible choice by subtracting $s_n$, with the previous maximum taken as zero for an empty list.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Amarnath Murthy on a greedy sequence with squarefree partial sums

https://raw.githubusercontent.com/oeis/oeisdata/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A084/A084693.seq

Paper 6b307d89e12f3bcc6364069a / 5 / root

SHA-256: a31269937e84ebfb34973eff530f871e21277f4726f1fe2e7dcc6ceda364f283

Amarnath Murthy, OEIS A084693, revision thirteen, lines five and six, the squarefree sum rule and coverage question.

%N A084693 a(n) is smallest positive integer not already in the sequence such that every partial sum is squarefree.
%C A084693 Does every positive integer occur in the sequence?
