# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    El Zein and Mortada's Conjecture Six on packing coloring with independent heavy vertices

## Original statement

    Every finite, simple, undirected $(3,0)$-saturated subcubic graph $G$ with $g_3(G)=3$ admits a $(1,1,2)$-packing coloring.
    
    In other words, there exist three pairwise disjoint color classes $V_1,V_2,V_3$ with $V(G)=V_1\cup V_2\cup V_3$ such that for any two distinct vertices $u,v$ in the same class $V_i$,
    $$\operatorname{dist}_G(u,v)>s_i,\qquad (s_1,s_2,s_3)=(1,1,2).$$
    Thus the first two classes are independent sets, and distinct vertices in the third class are at distance greater than two.

## Source or original work

    Ayman El Zein and Maidoun Mortada (2026), DOI 10.48550/arXiv.2603.25113, arXiv version one. Section Five, Conjecture Six, page twenty-eight.

## Definitions and assumptions

    The graph is subcubic, meaning that $d_G(v)\le 3$ for every vertex $v$. A vertex $v$ is heavy if $d_G(v)=3$ and every neighbor of $v$ has degree three. The graph is $(3,0)$-saturated when no two heavy vertices are adjacent.
    
    The local girth $g(v)$ is the length of a shortest cycle containing $v$, and is $\infty$ if $v$ belongs to no cycle. The source defines
    $$g_3(G)=\max\{g(v):d_G(v)=3\}.$$
    Consequently $g_3(G)=3$ means that there is at least one degree-three vertex and every degree-three vertex belongs to a triangle.
    
    The graph may be disconnected. The distance between vertices in different components is infinite. The three color classes are distinguished even when two prescribed radii are equal, and classes may be empty.
