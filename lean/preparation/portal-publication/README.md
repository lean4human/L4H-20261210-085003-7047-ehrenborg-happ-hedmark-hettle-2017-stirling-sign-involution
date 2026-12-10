# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ehrenborg–Happ–Hedmark–Hettle Question 9.5 on a sign-reversing involution

## Original statement

    Let $\mathcal{P}_{q,b}$ be the set of partitions of $[q]$ into exactly $b$ blocks, and put $S(q,b)=|\mathcal{P}_{q,b}|$. Let $T_{q,b}$ count the members of $\mathcal{P}_{q,b}$ whose blocks all have odd size. Corollary 4.7 gives the identity
    $$
    T_{m+2r,2r}=2^m\sum_{k=0}^m(-1)^k S(k+r,r)S(m-k+r,r).
    $$
    
    For each pair of nonnegative integers $m,r$, give the following sign-reversing involution proof of the identity. Consider the signed set
    $$
    X_{m,r}=\bigsqcup_{k=0}^{m}
     \mathcal{P}_{k+r,r}\times\mathcal{P}_{m-k+r,r}\times\{0,1\}^{m}.
    $$
    The sign of an element in the summand indexed by $k$ is $(-1)^k$. Construct an involution on $X_{m,r}$ that reverses the sign of every element it moves. Show that every fixed point has sign $+1$, and give a bijection between the fixed points and the partitions of $[m+2r]$ into $2r$ odd-sized blocks.

## Source or original work

    Richard Ehrenborg, Alex Happ, Dustin Hedmark and Cyrus Hettle, Box polynomials and the excedance matrix, arXiv:1708.09804v1 (31 August 2017), DOI 10.48550/arXiv.1708.09804. §9, Question 9.5 (p. 21), and §4, Corollary 4.7 (p. 12).

## Definitions and assumptions

    Here $[q]=\{1,\ldots,q\}$ for $q\ge 1$ and $[0]=\varnothing$. Blocks are nonempty and unordered. The empty set has one partition with zero blocks. The number of blocks in Corollary 4.7 is the even integer $n=2r$.
