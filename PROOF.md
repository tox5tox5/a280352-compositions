# The proof

*Drafted by an AI model (Claude). The Lean files are the checked version. This text explains them.*

Let $T_k=k(k+1)/2$ and

$$a(n)=\sum_{k\ge1}\binom{n-1}{T_k-1},\qquad b(n)=\frac{a(n)\sqrt n}{2^{n-1}} .$$

**Theorem.** $|b(n)-1|<0.015$ for every $n>781$, and $b(n)$ has no limit.

Write $N=n-1$ and $r=\sqrt{n+\frac54}$. Let $y_k=k+\frac12-r$ for every integer $k$.

## Where the oscillation comes from

Since $2T_k=(k+\frac12)^2-\frac14$, the position of the $k$-th term relative to the middle of the row is

$$(T_k-1)-\frac N2=\frac{(k+\frac12)^2-r^2}2=r\,y_k+\frac{y_k^2}2 .$$

The normal approximation $\sqrt n\,2^{-N}\binom Nj\approx\sqrt{2/\pi}\;e^{-2(j-N/2)^2/N}$ then gives

$$b(n)\approx\sqrt{\frac2\pi}\sum_{k\in\mathbb Z}e^{-2y_k^2}.$$

This is a sum of a fixed bell curve over the integers shifted by $\frac12-r$. By Poisson summation it equals

$$1-2e^{-\pi^2/2}\cos(2\pi r)+\varepsilon,\qquad|\varepsilon|\le2\cdot10^{-8}. \tag{1}$$

As $n$ grows, $r$ passes close to every residue modulo 1, and $b(n)$ swings between about $1-0.01438$ and $1+0.01438$.
The bound $0.015$ is only slightly larger, so the errors have to be controlled explicitly.

## Large n

Let $N\ge45000$.

**Terms near the middle** ($y_k^2\le r$). Stirling's formula with explicit error terms gives (`local_limit`)

$$\left|\frac{\sqrt n}{2^N}\binom N{T_k-1}-\sqrt{\frac2\pi}\,e^{-2y_k^2}\Bigl(1-\frac{2r\,y_k^3}N\Bigr)\right|
\le\sqrt{\frac2\pi}\cdot\frac{3.3}N\,e^{-y_k^2/2}.$$

**Terms far from the middle** ($y_k^2>r$). By a Chernoff bound the binomial terms contribute at most
$2\sqrt n\,e^{-r/2}\le10^{-6}$ in total (`p_tail`). The Gaussian terms outside are at most
$\sqrt{2/\pi}\cdot\frac{3.301}N\,e^{-y_k^2/2}$ (`gauss_out`).

**Sum of the errors.** Poisson summation gives $\sum_ke^{-y_k^2/2}\le1.001\sqrt{2\pi}$. So these errors add up to at most $0.000148$.

**The cubic term.** Its size is of order $r/N\approx1/\sqrt n$, which is too large to ignore. But the terms $y_k^3e^{-2y_k^2}$ nearly cancel (`cubic`):

$$\Bigl|\sum_ky_k^3e^{-2y_k^2}\Bigr|\le0.054 .$$

To prove this, let $D(s)=\sum_ke^{-2y_k^2}(e^{sy_k}-e^{-sy_k})$. Poisson summation evaluates $D(s)$ up to a tiny error.
The combination $D(\frac15)-2D(\frac1{10})$ equals $\frac1{500}\sum_ky_k^3e^{-2y_k^2}$ up to a small remainder, because the linear terms cancel.
Hence the cubic term contributes at most $0.000407$.

Together with (1) this gives (`main_est`)

$$\bigl|b(n)-\bigl(1-2e^{-\pi^2/2}\cos(2\pi r)\bigr)\bigr|\le0.00056. \tag{2}$$

Since $e^{-\pi^2/2}\le0.0072$, we get $|b(n)-1|\le0.0144+0.00056<0.015$.

## Values of n up to 45181

For $782\le n\le45181$ the Lean kernel checks the inequality. For each $n$ it adds nine terms around the middle exactly, as integers.
The omitted terms lie at distance at least $\sqrt{10N}$ from $N/2$, so by the Chernoff bound they are at most $2e^{-20}\cdot2^N<2^{-27}\cdot2^N$ in total.
The program is proved correct in `OscCore.lean` (`start_good`, `good_bound`).
Going from $n$ to $n+1$ needs one multiplication and one division for each term, so the whole range is fast.

The number 781 cannot be lowered: $b(781)=0.98496\ldots$ (this remark is not in the Lean files).

## No limit

Use (2) along two sequences, with $m\ge300$.

- For $n=m^2$ we have $r=\sqrt{m^2+\frac54}$, which is within $0.01$ of the integer $m$. So $\cos(2\pi r)\ge0.9$ and $b(n)\le0.993$.
- For $n=m^2+m$ we have $r=\sqrt{(m+\frac12)^2+1}$, which is within $0.01$ of $m+\frac12$. So $\cos(2\pi r)\le-0.9$ and $b(n)\ge1.007$.

A limit would have to be both at most $0.993$ and at least $1.007$. $\square$
