# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ambient-coordinate reconstruction of BKM finite-gap solutions (Problem 35)

## Original statement

    Find the transformation $u(q)$ for all $n$ components in the ambient Cartesian coordinates on the sphere (Problem 35). Establish the following explicit formula using the given real polynomials and the ambient coordinates alone.
    
    Write $D=n+2N$ and let $[t^r]P$ denote the coefficient of $t^r$ in a polynomial $P$. For rows and columns $0\le r,j<D$, form the real matrix $A$ and vector $b$. Let $A^{(j)}$ denote $A$ with column $j$ replaced by $b$.
    
    $$A_{rj}=\begin{cases}[t^r](t^{n-1-j}W_X^2),&0\le j<n,\\{}[t^r](-m t^{j-n}),&n\le j<D,\end{cases}\qquad b_r=[t^r](c-t^nW_X^2),$$
    
    $$d_j=\frac{\det A^{(j)}}{\det A},\qquad u^{j+1}=-d_j\quad(0\le j<n),\qquad Q(t)=\sum_{k=0}^{2N-1}d_{n+k}t^k.$$
    
    Prove that $\det A\ne 0$ and that these formulas satisfy the reconstruction identity
    
    $$(t^n-\sum_{j=0}^{n-1}u^{j+1}t^{n-1-j})W_X(t)^2-m(t)Q(t)=c(t).$$
    
    The formula is to hold for every choice of the parameters and coordinates satisfying the assumptions, including repeated roots of $m$ and $\deg m<n$.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1 (28 November 2026). §5.2, Problem 35, p. 39; sphero-ellipsoidal coordinate identity on p. 38; §2.3 and §2.4 Step 3, pp. 12–15.

## Definitions and assumptions

    Let $N,n\ge 1$ be integers. Consider the Benenti system for the $N$-gap reduction of an $n$-component BKM system, in the region with real distinct eigenvalues $q_1<\cdots<q_N$ of the operator $M$. Let $m\in\mathbb R[t]$ be nonzero with $\deg m\le n$, and let $c\in\mathbb R[t]$ be monic of degree $2N+n$. In the BKM IV normalization used in §5.2, the coefficient of $t^{2N+n-1}$ in $c$ is zero.
    
    Choose real parameters $a_0<\cdots<a_N$ (the roots of $f(t)=-4\prod_{\alpha=0}^N(t-a_\alpha)$) and ambient Cartesian coordinates $X=(X_0,\ldots,X_N)$ on the unit sphere, with $\sum_{\alpha=0}^N X_\alpha^2=1$. The sphero-ellipsoidal coordinates are related to $X$ by the polynomial identity obtained by clearing denominators in the identity on p. 38,
    
    $$\prod_{i=1}^N(t-q_i)=W_X(t):=\sum_{\alpha=0}^N X_\alpha^2\prod_{\substack{0\le\beta\le N\\\beta\ne\alpha}}(t-a_\beta).$$
    
    Work on the domain of the reconstruction map from §2.3 and §2.4, where $m$ and $W_X$ are relatively prime. In the companion coordinates of §2.4, the reconstructed components are defined by the unique pair of polynomials
    
    $$\rho(t)=t^n-\sum_{j=0}^{n-1}u^{j+1}t^{n-1-j},\qquad \deg Q\le 2N-1,$$
    
    satisfying $\rho(t)W_X(t)^2-m(t)Q(t)=c(t)$. The zero polynomial is allowed for $Q$.
