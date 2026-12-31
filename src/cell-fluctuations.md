# Fluctuations of the energy in small cells

Can the spin preparation alone hide the duration of every local normal pulse? Consider the sum of cell variances at the **initial time**, in the copy limit. For cells of side $a\asymp M^{-1}$ the proposed bound is $o(a^{-2})$.

* The product preparation of [Section 3.3](../gravity.pdf#page=7) has **order $a^{-4}$** already at the flat vacuum.
* [Theorem J.4](../gravity.pdf#page=32) controls smooth tests. Its tolerance allows different cell variances even at that same vacuum.
* One can choose a covariance for the cell readings in the same spin space to obtain **$O(a^{-1})$** for the sum, without using a constraint algebra. This estimate also holds for generators with a readable local clock. To retain the full conclusion of Theorem J.4 as well, one can get $o(a^{-2})$ at the initial time using the paper's additional bracket estimates.

We use the normal energy of [Appendix C.2](../gravity.pdf#page=15). The autonomous Hamiltonian (3.5) evolves eleven pairs. Its integral alone leaves the partition into local terms undetermined. Adding a spatial divergence would preserve its integral and change the cell readings. We also check the particular time density of (3.1) below.

## What is measured

Take the normalized volume on the periodic box in Section 3.1. Use $n=8M+2$ and $N=n^3$ congruent cubes. Their side $a$ is proportional to $h=1/n$. Write $e_x$ for a cell indicator and set

$$
h_x=\widehat H[e_x],\qquad
C_{xy}=J^{-1}\operatorname{Re}\langle\Delta h_x\Psi,\Delta h_y\Psi\rangle,\qquad
S_M=\lim_{J\to\infty}\sum_x C_{xx}.
$$

Here $\Delta h_x=h_x-\langle h_x\rangle$. Each $h_x$ **integrates** the filtered normal density over its cell, with the volume weight included. Filter the canonical fields before changing variables, as in Appendix C.2. At fixed cutoff the density is smooth in the fields, so cell integration defines a smooth symbol, also obtainable by smoothing the indicator and passing to the limit at fixed $M$. Use a common extension as in (3.5). These cells test the decoded field independently of the auxiliary graph of Section 4.2. All estimates take $J\to\infty$ first. A limsup suffices for each upper bound.

## The product state at the flat vacuum

At $q=I$, unit lapse, zero shift, constant zero scalar and vanishing momenta, only the curvature term contributes a first variation. With $\gamma$ the spatial metric perturbation and $F_M$ the filter,

$$
dH_M[f]= -B\int f\,(\partial_i\partial_j-\delta_{ij}\Delta)F_M\gamma_{ij}.
$$

The squared norm of the matrix multiplying a mode of wave vector $\xi=2\pi c k$ before filtering is $2B^2|\xi|^4$. Its projection on $I/\sqrt3$ alone has squared norm $4B^2|\xi|^4/3$. This trace component is orthogonal to both transverse traceless polarizations.

For any position coordinate in the $T_0$ block of [Appendix A](../gravity.pdf#page=13), the linear decoder is $\sqrt{2/h}\operatorname{Re}z_e$. The one-row observable for $\operatorname{Re}z_e$ at the reference vector is $(|e\rangle\langle\chi_0|+|\chi_0\rangle\langle e|)/2$ and has variance $1/4$. Averaging $nJ$ independent rows and multiplying the variance by $J$ gives $1/(2nh)=1/2$. Distinct pairs have zero symmetrized cross covariance. This linearization suffices by the fixed-cutoff Taylor estimate in [Proposition J.2](../gravity.pdf#page=30).

The trace direction belongs to this block for every choice of the two tensor polarizations. More generally (3.3) gives position variance $\|T_P\|^2/h$ in the same units. Indeed, at zero the derivative of the symplectic change of chart takes $T_0$ to $T$, so the decoder is the symplectic left inverse in (3.3). For a calibrated tensor polarization the variance is $2g^2/(h Q_h^2)$, bounded by $C M/|k|^2$ on the retained nonzero modes. This upper bound also covers a rotation of the transverse frame relative to the continuum wave vector. The scalar column does not enter.

The sum over cells of squared Fourier coefficients of $e_x$ at $k$ equals $s_k^2/N$, where $s_k=\prod_i\operatorname{sinc}(\pi k_i/n)$ and $\operatorname{sinc}(z)=\sin(z)/z$. The same sum holds for each normalized real sine or cosine, since $2k$ does not alias zero. Consequently, with constants independent of $M$,

$$
\frac{2B^2}{3N}\sum_{0<|k|\le M}s_k^2|\xi|^4
\le S_M\le
\frac{C}{N}\sum_{0<|k|<2M} |k|^4(1+M/|k|^2).
$$

The inner shell $M/2\le |k|\le M$ has order $M^3$ modes, unit filter and $s_k$ bounded away from zero. Both bounds have order $M^4$. The lower bound has the same order for smooth cell windows whose Fourier coefficients have magnitude at least a fixed positive multiple of $1/N$ on a fixed fraction of that shell. For the constant pulse the gradient vanishes. The total normal energy therefore has zero limiting information even as the sum of the cell variances grows.

### What if the cells integrate the time Hamiltonian instead?

Keep the precise density $K$ of (2.12) and (3.1). At the constant flat vacuum its first variation vanishes and so does the product-state variance in the copy limit. Even for this convention the proposed bound fails in general.

Use the same flat spacetime with unit spatial metric and zero shift on the initial slice, but let the lapse be $L(x)=1+\epsilon\sin x_1$ in period $2\pi$ units, $0<\epsilon<1$. These are regular harmonic data. Starting in Minkowski coordinates $(T,X)$, retain the spatial coordinates and solve the flat wave equation for $t$ with $t=0$ and $t_T=1/L(X)$ at $T=0$. This gives a chart on a short interval. Initially $\dot g_{01}=-L\partial_1 L$, the other time derivatives vanish and the only nonzero connection entries are $\Gamma^0_{01}=\Gamma^0_{10}=\partial_1 L/L$.

Vary the spatial metric by $\gamma=v I/\sqrt3$ at fixed canonical momentum. In (2.11) the derivative of the contracted connection in direction 1 contributes $-\partial_1 v/(2\sqrt3)$ to $\delta C^1$. The derivative of the first connection product has no $\partial v$ term in this direction. Since the Legendre transform gives $K_d=-\mathcal L_d$ at the matching velocity, the variation of the density has the form

$$
\delta K=-\frac{B\partial_1 L}{2\sqrt3}\partial_1 v + b(x)v .
$$

The coefficients for the filtered data converge smoothly to these coefficients, and the test variation is filtered as well. Initially only the lapse metric entry and a shift momentum are excited in the raw canonical coordinates. Both lie in the $T_0$ block, and the row displacement is $O(\sqrt h)$, so the interpolation in Appendix A.2 stays inside the inner ball. The trace directions remain orthogonal to this row. For a decoded symbol with linearized one-row observable $O$, its derivative along a trace coordinate is $2\sqrt{h/2}\operatorname{Re}\langle e,O\chi\rangle$ with $e$ a unit vector orthogonal to $\chi$. These vectors are orthonormal over the modes. Projecting $(O-\langle O\rangle)\chi$ on them and dividing its squared norm by $n$ gives a lower bound of $1/2$ times the sum of squared trace derivatives.

Take modes $|k|\le M$ with $|k_1|\ge M/2$ and cells where $|\partial_1 L|$ stays above a fixed positive constant. These occupy fixed positive fractions of the modes and cells. In a complex Fourier mode the leading cell integral has magnitude at least $c M/N$ for a constant $c>0$ at large $M$. Indeed freezing the derivative coefficient at the centre gives the cell sinc factor above, with $O(aM/N)$ error. The zeroth-order term is $O(1/N)$. Pairing real sines and cosines gives the same sum of squares. Summing over cells and modes therefore gives **at least order $M^2$** for the time density. The spacetime remains flat. The energy reading depends on the coordinates.

## What the regularization in Appendix J permits

Here is an explicit check using the **single-time normal tests** of Theorem J.4, part 1, on the whole flat torus. Use the $H^6$ test norm and the canonical quadratures of (J.10). For each real mode, the unweighted gradient has norm $d_k=\sqrt2 B|\xi|^2\chi(k/M)$. Rotate the positions to align the gradient with one coordinate. The eigenvalue of the test Gram matrix on that coordinate is

$$
b_k=d_k^2(1+|\xi|^2)^{-6}.
$$

In this pair, $\mathsf A$ in (J.10) is diagonal with entries $b_k+\delta,\delta$. Hence the variance of the position is $\tfrac12\sqrt{\delta/(b_k+\delta)}$. Before occupation truncation,

$$
S_M(\delta)=\frac{1}{2N}\sum_k s_k^2 d_k^2
  \sqrt{\frac{\delta}{b_k+\delta}}.
$$

All normal gradients lie in the position subspace, so the limiting target for the weighted information at each fixed cutoff is zero. The upper bound $2\operatorname{Tr}|\mathsf S|$ in (J.10) is at most $C(M^3\delta+\sqrt\delta)$ because $\sum_k\sqrt{b_k}$ is uniformly bounded in three dimensions. This includes the unused canonical pairs.

* With $\delta=c_0 M^{-5}$ for any fixed $c_0>0$ this bound is eventually below $1/M$. Yet $b_k=O(M^{-8})$ on the inner shell, so $S_M(\delta)=\Theta(M^4)$.
* With $\delta=M^{-14}$ the same tolerance holds and $S_M(\delta)\le C M^8\sqrt\delta=O(M)$. For this bound use $d_k^2\sqrt{\delta/(b_k+\delta)}\le d_k(1+|\xi|^2)^3\sqrt\delta$.

At fixed $M$ there are finitely many cell quadratures. The occupation truncation on [page 34](../gravity.pdf#page=34) can approximate both the weighted information and the sum of their variances to within $1/M$. Thus these two choices give actual sequences of spin preparations. This example concerns the initial normal tests only. An $H^6$ bound does not by itself allow cell indicators as tests.

### The joint construction on a flat time interval

The freedom persists if one includes both families and all times in Theorem J.4, part 2. This paragraph uses the paper's flat-solution bracket calculation. On each Fourier block the filtered linear flow at the stationary vacuum is the unfiltered one at time $\chi^2 t$, because the Hessian acquires two filters. The constraint gradient acquires one filter and the clock-rate gradient acquires three, since the vacuum velocity vanishes. Thus the transported gradients and their time derivatives are mutually symplectically orthogonal at finite $M$ by the unequal-time identity of [page 32](../gravity.pdf#page=32). Different frequency blocks are independent.

In one block, the unweighted transported gradients have norm $O(\langle k\rangle^2)$ and their time derivatives have norm $O(\langle k\rangle^3)$, with $\langle k\rangle=(1+|k|^2)^{1/2}$. Indeed $J_0$ times a gradient has this first bound in $H^1\times L^2$ by the fixed-coefficient wave estimate. One time derivative costs at most one more power of frequency in that norm. With the $H^6$ test weight the eigenvalues $b$ of $\mathscr L_M\mathscr L_M^\top$ in this block are therefore $O(\langle k\rangle^{-6})$. Take orthonormal eigenvectors for its positive eigenvalues. Their $J_0$ partners are orthonormal and lie in the kernel by symplectic orthogonality. Each resulting pair has the same two-by-two formula as above.

Now $2\operatorname{Tr}|\mathsf S|=O(M^3\delta+\sqrt\delta\log(2M))$. For $\delta=M^{-5}$ this meets the paper's tolerance, but on the inner shell every covariance eigenvalue tends uniformly to $1/2$ since $b/\delta=O(M^{-1})$. The initial normal cell sum is again of order $M^4$. With $\delta=M^{-20}$ the weighted information is $O(M^{-10}\log(2M))$. Evaluation at time zero costs a fixed time Sobolev constant. Dropping the spatial weights costs at most $O(M^{12})$ in the sum of variances and cell integration contributes $1/N$. Thus the initial normal cell sum is $O(M^{-1}\log(2M))$ before truncation. In both cases approximate the two sums at fixed cutoff accurately enough to preserve these estimates. This is a flat-background argument, separate from the general construction below.

## Choosing the covariance for all initial cells

This construction changes which observables enter the minimization in (J.10). It uses no assumption on correlation length. Let $R_M$ map a canonical perturbation to the first variation of the filtered normal density at smooth initial data. In the coordinates of Section 3, the normal energy involves at most two spatial derivatives of positions and no derivatives of momenta. The translation in Appendix C.2 adds only first derivatives of positions. Thus componentwise

$$
R_M=(D F_M,A F_M),\qquad
D_i=\sum_{|\alpha|\le 2} b_{i\alpha}(x)\partial^\alpha,\qquad
A_i=a_i(x).
$$

These are real coefficients with uniform smooth bounds on the regular range, since the filtered initial fields converge smoothly. Extend $F_M$ by zero on omitted modes. Let $E$ send an array of weights to $\sum_x f_x e_x$, so $\|E\|=N^{-1/2}$. The cell gradients are the columns of $W=R_M^*E$.

### Cancellation at order two

Write $J_0$ for the canonical symplectic matrix. We claim

$$
\|R_M J_0 R_M^*\|_{L^2\to L^2}=O(M).
$$

Terms of order at most one satisfy this directly. Each second-order term, up to a sign, has the form

$$
b T a-a T b=b[T,a]-a[T,b],\qquad
T=\partial^\alpha F_M^2,\quad |\alpha|=2 .
$$

Here $a,b$ denote multiplication operators. The smooth multiplier $t(k)$ of $T$ has Lipschitz constant $O(M)$ on the entire frequency space, including the transition of the cutoff. The absolute Fourier kernel of $[T,a]$ is bounded by $C M|k-l||\widehat a(k-l)|$. The uniform first absolute Fourier moment of $a$ and convolution on $\ell^2$ give the claim. This cancellation uses only the scalar output and the differential orders.

For the trace norm it follows that

$$
\|W^\top J_0 W\|_1\le N\|E\|^2\|R_M J_0 R_M^*\|=O(M).
$$

Apply (J.10) to $W$. For each $M$, choose a sufficiently small regularizer and then a sufficiently high occupation cutoff so the total information of the cell pulses is at most $2\|W^\top J_0 W\|_1+1$ in the copy limit. For clarity, with $V$ the Gaussian covariance the sum of pulse informations is $4\operatorname{Tr}(W^\top V W)$. Formula (J.10) bounds this by $2\operatorname{Tr}|\mathsf S|$, tending to $2\|W^\top J_0 W\|_1$ by polar decomposition. The finite occupation approximation can use any fixed positive tolerance at each $M$. This gives $S_M=O(M)$.

One can simultaneously make the constant pulse unreadable. Append the column $M v$, where $v=R_M^*1$. The new off-diagonal block has rank at most one and norm at most $M N^{-1/2}\|R_M J_0 v\|_2=O(M N^{-1/2})$ since the constant test produces uniformly smooth coefficients. The same construction now gives

$$
4 S_M+M^2\lim_{J\to\infty} I^*[1]=O(M).
$$

No normal-displacement law was used. There is no estimate here on how many copies suffice as a function of resolution.

### Keeping the full smooth-test conclusion of Theorem J.4

For the Hamiltonian and solutions of part 2, let $\mathscr L_M$ be the paper's joint map including the time derivatives. Use the concatenated map $[W,M\mathscr L_M]$ in (J.10). The new diagonal block has trace norm $M^2\|\mathscr L_M^\top J_0\mathscr L_M\|_1=o(M^2)$ by the **known brackets** in Appendix J. The cross term satisfies

$$
\|W^\top J_0\mathscr L_M\|_1
\le\sqrt N\|E\|\,\|R_M J_0\mathscr L_M\|_{\mathrm{HS}}=o(M).
$$

To see the last step, $R_M/M$ is uniformly bounded from $E^0=H^1\times L^2$ to $L^2$ and tends strongly to zero there. This follows on smooth vectors first, then by density. Also $J_0\mathscr L_M$ converges in Hilbert–Schmidt norm with output in $E^0$. Indeed the transported vectors $T_M^{-1}X_{D_M}$ and their time derivatives in the [cutoff estimates](../gravity.pdf#page=33) are bounded from $H^4$ to $E^0$. For the derivative use the $E^1$ bound on $X_{D_M}$ before applying $DX_{H_M}$. Smooth convergence and the Hilbert–Schmidt inclusion $H^6\hookrightarrow H^4$ give the assertion by dominated convergence, including integration in time. The product estimate now follows by finite-rank approximation. For a single time omit the time derivatives.

The whole trace norm is therefore $o(M^2)$. Choosing the two finite-cutoff tolerances as before gives $S_M=o(M^2)$ and joint smooth-test information $o(1)$ after dividing the latter term by $M^2$ and using the same time Sobolev estimate as in the paper. This is a choice of states with an **initial** cell bound. It does not bound cell fluctuations uniformly in time or supply an independent explanation of the brackets.

## Why the cell estimate does not select a generator

For the actual grid pulses on a pure state let $I(f)=4f^\top C f$, $d_{xy}$ be periodic distance, and $B_-=\sum_{x,y}d_{xy}^2\max(-C_{xy},0)$. There is an elementary bound

$$
I(f)\le 2\|f\|_\infty^2 I(1)+4\operatorname{Lip}(f)^2 B_- .
$$

Normalize $\|f\|_\infty=1$ and put $u_x=\sqrt{2-f_x^2}$. Then $|u_x-u_y|\le |f_x-f_y|$. In $I(f)+I(u)$ expand $f_x f_y+u_x u_y$ as $2-[(f_x-f_y)^2+(u_x-u_y)^2]/2$ and use $I(u)\ge0$. If negative covariances connect at most a bounded number of neighbours per site at distance $O(a)$, positivity gives $B_-\le C a^2\sum_x C_{xx}$. The spin encoding supplies no such spatial range bound.

### A trace coefficient test

Work in units with curvature coefficient one. Let $r=\sqrt{\det q}$, $P^{ij}=\pi^{ij}/r$, $T=q_{ij}P^{ij}$ and $s=p/r$. Take a trial normal energy

$$
H_\lambda[f]=\int fr\left[P_{ij}P^{ij}-\lambda T^2-R[q]
 +\tfrac12\left(s^2+|\nabla\phi|^2\right)\right],\qquad \lambda>1/3 .
$$

On the torus of period $2\pi$ set $x=x_1$, $b=1+\epsilon\sin x$, $q=I$, $\phi=0$ and

$$
\pi=\operatorname{diag}(1,b,b),\qquad
p=\sqrt{2[\lambda(1+2b)^2-1-2b^2]} .
$$

For sufficiently small positive $\epsilon$ these are analytic data with zero normal energy and zero spatial momentum density. The previous $O(M)$ construction applies at these data for **every** such $\lambda$.

Compute the bracket directly. At flat $q$, the curvature term contributes $\delta^{ij}\Delta f-\partial_i\partial_j f$ to the metric derivative. The momentum derivative is $2f(\pi_{ij}-\lambda T\delta_{ij})$. Terms without derivatives of the tests cancel. For profiles depending only on $x$,

$$
\{H_\lambda[f],H_\lambda[g]\}
=4\int[b-\lambda(1+2b)](g f''-f g'')
=4(1-2\lambda)\int b'(fg'-gf').
$$

For $f=1$ and $g=\sin x$ this gives $2\epsilon(1-2\lambda)$. In this calculation $g$ may also be sampled at cell centres and extended piecewise constantly. Indeed the first entry of the filtered bracket is smooth, and $R_M J_0 R_M^*1$ converges smoothly, so the pairing needs only $L^2$ convergence of the second test.

For the spin quantization (3.5) of these trial pulses, concentration and the commutator calculation in Appendix C.3 give this bracket in the ordered limits. At each cutoff Cauchy–Schwarz yields

$$
\sqrt{I(f)I(g)}\ \ge\ \frac{2}{J}|\langle[\widehat H[f],\widehat H[g]]\rangle|.
$$

Thus for $\lambda\ne1/2$ the construction with $I(1)=O(M^{-1})$ forces $I(g)\gtrsim M$ in the copy limit, and hence $B_-\gtrsim M$ despite $S_M=O(M)$. Requiring bounded information for this one smooth mode in addition to vanishing constant-pulse information would select $1/2$ in this family. The cell bound alone cannot do so. This test needs only the initial data and does not posit consistent constraint propagation for the trial theory.

### Identical initial fluctuations, different evolution

Even a successful initial clock test leaves the scalar ambiguity in [Appendix H.4](../gravity.pdf#page=25). At the matched homogeneous data $X=-1$, the added density $X^{2m}(1+X)^2/8$ and its first derivative vanish. On the regular Legendre branch, differentiation of $p y-rL$ cancels the implicit variation of $y$ since $rL_y=p$. Thus the normal Hamiltonians agree in value and **all first derivatives** there, including the metric derivatives. Filtering preserves the constant data. The same cell gradients, covariance and leading copy-limit information apply to both interactions.

At these homogeneous data the normal gradients have zero pairwise symplectic products already at fixed cutoff. In spatial canonical coordinates each real Fourier mode contributes just one normal covector, with only even derivatives of its test. Distinct modes are symplectically orthogonal. The linearized canonical translation commutes with the scalar Fourier filter at a constant background. Thus one can squeeze all those covectors in a common preparation to arbitrarily small variance at each fixed cutoff. The initial proper-time scalar accelerations still differ by a factor of two. The nine null tests distinguish these interactions. The example concerns selection of the coupled dynamics from initial information, not uniqueness within the class already passing those tests.

### Changing the curvature coupling at fixed metric readout

One can also vary the gravitational prediction for the **specified** metric observable. This test keeps the logical readout of $q$ and the proper time defined by its lapse fixed. Start with the explicit energy (2.9) in barred variables, optionally adding $\bar r\,\mu\phi^4$ with $\mu\ge0$. For $\omega(\phi)=\alpha\phi^3$ put

$$
\bar q=e^{2\omega}q,\quad
\bar\pi^{ij}=e^{-2\omega}\pi^{ij},\quad
\bar\phi=\phi,\quad
\bar p=p-2\omega' q_{ij}\pi^{ij},\qquad
H_{\alpha,\mu}[f]=\bar H_\mu[e^\omega f].
$$

The canonical one-form is unchanged by substitution. The curvature term is
$-B r e^{2\omega}(R[q]-4\Delta_q\omega-2|\nabla\omega|_q^2)$, so the same differential-order estimate applies. The quartic potential has no derivatives and cancels in the antisymmetrized bracket. In the direct calculation of (4.2), differentiating the lapse factor through $\phi$ adds only terms proportional to $fg$, which cancel too. The remaining displacement vector is

$$
\bar q^{-1}\left(e^\omega f\,d(e^\omega g)-e^\omega g\,d(e^\omega f)\right)
=q^{-1}(f\,dg-g\,df).
$$

The spatial momentum map is unchanged because the change of variables commutes with spatial pullback. This verifies the bracket for these candidates without postulating it as a law for arbitrary generators.

At the expanding homogeneous data of Appendix H.4 with $\phi=0$, both $\omega'$ and $\omega''$ vanish. The normal densities and all first derivatives therefore agree with the original ones. This includes the variation of $\Delta_q\omega$ because the field is constant. Use the same canonical embedding for the initial pulses. The preceding common squeezing argument applies. More generally, on any smooth constrained data of each candidate, the smooth normal bracket vanishes. On the regular chart the single-time argument of Appendix J with the appended cells then gives both vanishing smooth information and the initial cell bound for each candidate separately. Here the map $\mathscr L_M$ contains only the normal gradients. Their transported-vector estimates at time zero follow directly from the differential orders of $D,A$.

Let $A_0(t)$ be the original scale factor, with $A_0(0)=1$ and initial scalar speed one. In barred proper time $\tau$ the quartic potential changes neither $\partial_\tau\phi$ nor its next two derivatives at zero, since the force and its first derivative vanish there. The barred scale factor agrees with $A_0(\tau)$ through cubic order by $\partial_\tau\bar H_{\mathrm{Hub}}=-g^2(\partial_\tau\phi)^2/2$ for the expansion rate. In the specified proper time $d\tau=e^\omega dt$, one has $\phi=t+O(t^2)$ and $\tau=t+O(t^4)$. The measured scale factor is therefore

$$
A_{\alpha,\mu}(t)=e^{-\omega}\bar A(\tau(t))=A_0(t)-\alpha t^3+O(t^4).
$$

With $\mu=0$ this is a frame change if all observables are transformed along with the fields. The distinction requires the fixed metric readout. Taking $\mu>0$ also changes the barred scalar equation. These examples need not obey the shift symmetry and detector assumptions of the paper. They expose what initial fluctuation data leave open, without establishing inequivalent pure vacuum gravities or a full spin evolution theorem for the alternatives.

## Checks

Run `python src/reproduce.py entanglement --verbose` from the repository root. The [cell check](python/check_cell_fluctuations.py) evaluates the row decoder, the linearized curvature, and the time density at fixed momentum. It compares the two single-time regularizations with $c_0=0.002$ and $M=8,16,32,64$ in period $2\pi$ units. It also tests the filtered commutator, the trace and scalar examples, and the first three derivatives of the homogeneous scale factor. [CellFluctuations.lean](lean/Gravity/CellFluctuations.lean) proves the finite shell estimate given its counting and mode bounds, the finite covariance inequality, and the lower bound on the second pulse given the uncertainty inequality. The continuum and state preparation arguments above are written proofs.
