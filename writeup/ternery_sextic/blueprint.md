# Theorem

Interpret a **ternary sextic** as a homogeneous form in
[
S=\mathbb R[x,y,z],
\qquad
V=S_3,\quad \dim V=10,
\qquad
W=S_6.
]

Fix any positive-definite inner product on (W). For (p\in W), define
[
f_p(u_1,\ldots,u_r)
===================

\left|\sum_{i=1}^r u_i^2-p\right|^2 ,
\qquad u_i\in V.
]

Then, for every (p) and every (r\ge 5), every second-order critical point of (f_p) is a global minimizer.

---

## 1. First- and second-order conditions

Fix (u=(u_1,\ldots,u_r)), and write
[
R=\sum_{i=1}^r u_i^2-p\in W.
]
Let
[
\lambda(q)=\langle R,q\rangle ,
\qquad q\in W,
]
and define the middle catalecticant bilinear form
[
C_\lambda(a,b)=\lambda(ab),
\qquad a,b\in V.
]
Let
[
K=\operatorname{rad} C_\lambda
==============================

{a\in V:C_\lambda(a,V)=0}.
]

For (v=(v_1,\ldots,v_r)\in V^r),
[
Df_p(u)[v]
==========

4\sum_{i=1}^r C_\lambda(u_i,v_i).
]
Consequently,
[
Df_p(u)=0
\quad\Longleftrightarrow\quad
u_i\in K\quad\text{for every }i.
\tag{1.1}
]

The Hessian is
[
D^2f_p(u)[v,v]
==============

8\left|\sum_{i=1}^r u_i v_i\right|^2
+
4\sum_{i=1}^r C_\lambda(v_i,v_i).
\tag{1.2}
]

### The linearly dependent case

Suppose the (u_i) are linearly dependent. An orthogonal change of coordinates in the factor index leaves (\sum u_i^2) invariant and may be used to make one factor, say (u_r), equal to zero.

Taking (v_i=0) for (i<r) and (v_r=h), (1.2) becomes
[
D^2f_p(u)[v,v]=4C_\lambda(h,h).
]
Second-order criticality therefore implies
[
C_\lambda(h,h)\ge 0
\qquad\text{for every }h\in V.
]
Thus (C_\lambda\succeq0). We will see in Section 6 that this already implies global optimality.

Hence it remains to consider the case in which (u_1,\ldots,u_r) are linearly independent. By (1.1),
[
r\le \dim K,
]
and therefore
[
\operatorname{rank}C_\lambda
============================

10-\dim K
\le 10-r
\le 5.
\tag{1.3}
]

Choose any five of the factors, still denoted (u_1,\ldots,u_5), and put
[
L=\operatorname{span}{u_1,\ldots,u_5}\subset K.
]

For an exact syzygy
[
\sum_{i=1}^5 u_i v_i=0,
\tag{1.4}
]
the Hessian condition gives
[
Q_\lambda(v):=\sum_{i=1}^5C_\lambda(v_i,v_i)\ge0.
\tag{1.5}
]

We also need the following strictness consequence.

### Hessian-null exact syzygies are trivial modulo (K)

Suppose (1.4) holds and (Q_\lambda(v)=0). Then (1.2) gives
[
D^2f_p(u)[v,v]=0.
]
Because the Hessian is positive semidefinite, its polarization satisfies
[
D^2f_p(u)[v,w]=0
\qquad\text{for every }w.
]
The exact-syzygy condition makes the norm term vanish, so
[
\sum_{i=1}^5C_\lambda(v_i,w_i)=0
\qquad\text{for every }w.
]
Taking only one (w_i) nonzero gives
[
v_i\in K\qquad(i=1,\ldots,5).
\tag{1.6}
]

Thus the quadratic form (Q_\lambda) is nonnegative on exact syzygies, and equality is possible only when every coefficient belongs to (K).

The rest of the proof establishes that these two properties force
[
C_\lambda\succeq0.
\tag{1.7}
]

---

# 2. A small-rank apolar-scheme lemma

For a functional (\lambda\in S_6^*), define its apolar ideal
[
I=\operatorname{Ann}(\lambda),
]
where
[
I_j
===

{a\in S_j:\lambda(aS_{6-j})=0}.
]
Then (A=S/I) is an Artinian Gorenstein graded algebra with socle degree (6), and
[
I_3=K,
\qquad
\dim A_3=\operatorname{rank}C_\lambda=:k.
]

We require the following fact.

## Lemma 2.1

If (0<k\le5), then there is a real zero-dimensional saturated scheme
[
Z\subset\mathbb P^2
]
of length (k) such that
[
I_Z\subset I,
\qquad
(I_Z)_3=I_3=K.
\tag{2.1}
]
Moreover, the functional induced by (\lambda) on the finite coordinate algebra of (Z) is Frobenius; in particular, each local component of (Z) is Artin Gorenstein.

### Proof

Let
[
h_j=\dim A_j.
]
The Hilbert vector is symmetric:
[
(h_0,\ldots,h_6)
================

(1,e,a,k,a,e,1),
]
where (e=h_1\le3).

### Essential dimension one

If (e=1), then (I) contains two independent linear forms. Their common zero is a point (Z), and (k=1). Its ideal is contained in (I), and its degree-three part is (I_3).

### Essential dimension two

If (e=2), then (I) contains one linear form (\ell). Modulo (\ell), the apolar algebra is a codimension-two Artinian Gorenstein algebra, hence a complete intersection
[
\mathbb R[s,t]/(g_\alpha,h_\beta),
\qquad
\alpha+\beta=8,
\qquad
2\le\alpha\le\beta.
]
Thus
[
\alpha\in{2,3,4},
\qquad
k=\alpha.
]
The ideal
[
I_Z=(\ell,g_\alpha)
]
defines a length-(\alpha) divisor on the line (\ell=0). It is contained in (I), and both ((S/I_Z)_3) and (A_3) have dimension (\alpha), proving (2.1).

### Essential dimension three

Suppose (e=3). The numerical form of the codimension-three Gorenstein Hilbert-function theorem says that the first half is an SI-sequence. Hence
[
(1,2,a-3,k-a)
]
is an (O)-sequence. Since (k\le5), the only possibilities are
[
(a,k)=(3,3),\ (4,4),\ (4,5),\ (5,5).
\tag{2.2}
]

We construct (Z) case by case.

---

### Case ((a,k)=(3,3))

Here
[
\dim I_2=3,\qquad \dim I_3=7.
]
The three quadrics in (I_2) cannot have a common linear factor (\ell), because then
[
I_2=\ell S_1
]
and hence
[
\ell S_5=(\ell S_1)S_4\subset I_6,
]
which would imply (\ell\in I_1), contradicting (e=3).

They also cannot have height three: three independent quadrics of height three have no linear syzygies, so their degree-three multiples would span a nine-dimensional subspace of (I_3), whereas (\dim I_3=7).

Thus they have height two. Hilbert–Burch gives
[
0\longrightarrow S(-3)^2
\longrightarrow S(-2)^3
\longrightarrow I_Z
\longrightarrow0.
]
This is a saturated length-three scheme, and
[
(I_Z)_3=I_3.
]

---

### Case ((a,k)=(4,4))

Now
[
\dim I_2=2,\qquad \dim I_3=6.
]

If the two quadrics (q_1,q_2) have no common factor, then they form a complete intersection of length four. Their six linear multiples fill (I_3), and we take
[
I_Z=(q_1,q_2).
]

Suppose instead that
[
q_1=\ell l_1,\qquad q_2=\ell l_2,
]
where (l_1,l_2) are independent. Their linear multiples span a five-dimensional subspace of (I_3). Choose
[
c\in I_3\setminus (I_2S_1).
]
Let
[
P=V(l_1,l_2).
]
We claim (c(P)=0). Otherwise, choosing a linear form (m) with (m(P)\ne0), we have modulo ((l_1,l_2))
[
c\equiv \alpha m^3,\qquad \alpha\ne0.
]
Multiplying by (\ell m^2) gives
[
\ell m^5\in I_6.
]
Every other element of (\ell S_5) is already in
[
(\ell l_1,\ell l_2)S_4\subset I_6.
]
Hence (\ell S_5\subset I_6), so (\ell\in I_1), a contradiction.

Therefore (c\in(l_1,l_2)), say
[
c=l_1A+l_2B,
\qquad A,B\in S_2.
]
Moreover (c) is not divisible by (\ell); otherwise the six-dimensional space (I_3) would equal (\ell S_2), again implying (\ell\in I_1).

Thus
[
I_Z=(\ell l_1,\ell l_2,c)
]
is a height-two Hilbert–Burch ideal with resolution
[
0\longrightarrow S(-3)\oplus S(-4)
\longrightarrow S(-2)^2\oplus S(-3)
\longrightarrow I_Z
\longrightarrow0.
]
Its length is four, and its degree-three component is (I_3).

---

### Case ((a,k)=(4,5))

Again (\dim I_2=2), but now (\dim I_3=5). The two quadrics must therefore have a common factor:
[
I_2=\operatorname{span}{\ell l_1,\ell l_2},
]
because otherwise their six linear multiples could not lie in the five-dimensional space (I_3). In fact
[
I_3=I_2S_1.
]

We have
[
\dim I_4=15-h_4=11,
]
whereas
[
\dim(I_2S_2)
============

\dim\bigl(\ell(l_1,l_2)S_2\bigr)
=9.
]
Thus (I_4/I_2S_2) is two-dimensional.

Let (P=V(l_1,l_2)). We can choose
[
c\in I_4
]
such that

[
c(P)=0,\qquad
c\notin \ell S_3+I_2S_2.
\tag{2.3}
]

Indeed, the subspace of classes represented by forms divisible by (\ell) has dimension at most one. If (\ell(P)\ne0), its nonzero class does not vanish at (P), so (2.3) follows by taking the kernel of evaluation at (P). If (\ell(P)=0), every element of (I_4) must vanish at (P): otherwise, multiplying a form nonzero at (P) by a suitable quadratic produces (\ell m^5\in I_6), and again (\ell\in I_1). Since (I_4/I_2S_2) is two-dimensional, one can then choose a class outside the one-dimensional divisible-by-(\ell) subspace.

Write
[
c=l_1A+l_2B,\qquad A,B\in S_3.
]
Then
[
I_Z=(\ell l_1,\ell l_2,c)
]
has Hilbert–Burch resolution
[
0\longrightarrow S(-3)\oplus S(-5)
\longrightarrow S(-2)^2\oplus S(-4)
\longrightarrow I_Z
\longrightarrow0.
]
Its length is five, and
[
(I_Z)_3=I_3.
]

---

### Case ((a,k)=(5,5))

Here
[
\dim I_2=1,\qquad \dim I_3=5.
]
Write
[
I_2=\operatorname{span}{q}
]
and choose cubics (c_1,c_2) such that
[
I_3=qS_1+\operatorname{span}{c_1,c_2}.
]
Let
[
J=(q,c_1,c_2).
]

Since (\dim I_4=10), the twelve-dimensional multiplication space
[
S_2\oplus S_1\oplus S_1
\longrightarrow I_4,
\qquad
(A,B,C)\longmapsto Aq+Bc_1+Cc_2,
]
has a kernel of dimension at least two. Thus (q,c_1,c_2) have at least two independent syzygies of total degree four.

They cannot have a common factor. A common quadratic factor would make (I_3=qS_1), which has dimension three. Suppose they have a common linear factor (\ell):
[
q=\ell m,
\qquad
c_i=\ell a_i.
]
After factoring out (\ell), the five-dimensional quadratic space
[
H=\operatorname{span}{mS_1,a_1,a_2}\subset S_2
]
contains (mS_1). Modulo (m), its image is a two-dimensional subspace (U) of the binary quadratics.

If the two binary quadratics in (U) are relatively prime, then
[
U\cdot \mathbb R[s,t]_3=\mathbb R[s,t]_5.
]
If they share a linear factor (n), then
[
U\cdot \mathbb R[s,t]_3=n\mathbb R[s,t]_4.
]
In either case, for some linear form (n) independent of (m),
[
nS_4\subset HS_3.
]
It follows that
[
\ell n S_4\subset \ell H S_3\subset I_6,
]
so (\ell n\in I_2), contradicting (\dim I_2=1).

Thus (J) has height two. The two degree-four syzygies give a Hilbert–Burch matrix and
[
0\longrightarrow S(-4)^2
\longrightarrow S(-2)\oplus S(-3)^2
\longrightarrow I_Z
\longrightarrow0.
]
Its length is
[
\frac12\left(4^2+4^2-2^2-3^2-3^2\right)=5,
]
and ((I_Z)_3=I_3).

This completes the construction of (Z).

Finally, choose a real linear form (t) not vanishing on (Z). Since (H_Z(3)=\operatorname{length}Z=k), the quotient (S_3/(I_Z)*3) identifies with the finite coordinate algebra of (Z). The perfect pairing induced by (C*\lambda) becomes
[
(a,b)\longmapsto \tau(ab)
]
for a linear functional (\tau) on that algebra. Hence the algebra is Frobenius, so each local component is Artin Gorenstein. ∎

---

# 3. Five gcd-free cubics: exact interpolation of local relations

We next prove the geometric mechanism that replaces the missing generic-deformation argument.

Let (L\subset S_3) be five-dimensional and suppose its elements have no common factor. Let
[
J_L=(L)
]
and let (X\subset\mathbb P^2) be the scheme defined by its saturation.

Because the cubics vanish on the apolar scheme (Z), the base locus is nonempty, and the absence of a common factor implies (X) is zero-dimensional.

## Lemma 3.1

If (\gcd(L)=1), then
[
\operatorname{length}X\le5,
\qquad
\operatorname{reg} I_X\le3.
\tag{3.1}
]
Moreover, every subscheme (Z\subset X) satisfies
[
\operatorname{reg} I_Z\le3.
\tag{3.2}
]

### Proof

Since (L\subset (I_X)_3),
[
H_X(3)=\dim S_3/(I_X)_3\le 10-5=5.
\tag{3.3}
]

For a zero-dimensional scheme in (\mathbb P^2), the first difference of its Hilbert function is an (O)-sequence in two variables. If (\operatorname{length}X>5) while (H_X(3)\le5), the only possible continuing first-difference patterns are

[
(1,1,1,1,\ldots)
\quad\text{or}\quad
(1,2,1,1,\ldots).
]

In the first case (X) lies on a line (\ell), and
[
(I_X)_3=\ell S_2.
]
In the second case (H_X(2)=4), so ((I_X)_2) consists of two quadrics. Since (X) has length greater than four, these quadrics share a line (\ell). Their linear multiples have dimension five, equal to (\dim(I_X)_3), and consequently every cubic in ((I_X)_3) is divisible by (\ell).

Both alternatives contradict (\gcd(L)=1). Thus (\operatorname{length}X\le5).

If (\operatorname{reg}I_X>3), the Hilbert function has not stabilized by degree two. With length at most five, the only possibilities are again a length-four or length-five scheme on a line, or the first-difference sequence
[
(1,2,1,1).
]
In each case all cubics in ((I_X)_3) share a line. Thus (\operatorname{reg}I_X\le3).

Finally, (Z\subset X). Since (\operatorname{reg}I_X\le3), the restriction map
[
S_2\longrightarrow H^0(X,\mathcal O_X(2))
]
is surjective. Composing with (H^0(\mathcal O_X)\to H^0(\mathcal O_Z)) shows that degree-two forms already interpolate every function on (Z). Hence (\operatorname{reg}I_Z\le3). ∎

---

## Lemma 3.2: socle-localized syzygies

Let (u_1,\ldots,u_5) be a basis of (L). Suppose (\gcd(L)=1), and let (Z\subset X) be as in Lemma 2.1.

For every local component (Z_P), every nonzero socle element
[
\sigma\in\operatorname{Soc}\mathcal O_{Z,P},
]
and a suitable nonzero vector (c=(c_1,\ldots,c_5)) over the residue field of (P), there are cubics (v_i\in S_3\otimes\mathbb C) such that
[
\sum_{i=1}^5u_iv_i=0
\tag{3.4}
]
and whose restrictions to (Z) are
[
v_i|*{Z_P}=c_i\sigma,
\qquad
v_i|*{Z\setminus Z_P}=0.
\tag{3.5}
]

### Proof

Let
[
0\longrightarrow\mathcal E
\longrightarrow\mathcal O_{\mathbb P^2}(-3)^5
\overset{(u_1,\ldots,u_5)}{\longrightarrow}
\mathcal I_X
\longrightarrow0
\tag{3.6}
]
be the syzygy sequence. Since (X) is zero-dimensional in a smooth surface, (\mathcal E) is locally free.

From Lemma 3.1 and the standard regularity inequalities applied to (3.6),
[
\operatorname{reg}\mathcal E\le
\max{3,\operatorname{reg}I_X+1}\le4.
\tag{3.7}
]

Because (\operatorname{reg}I_Z\le3), a minimal resolution of (I_Z) has generator shifts at most (3) and first-syzygy shifts at most (4). Tensoring that resolution by the locally free sheaf (\mathcal E) gives
[
\operatorname{reg}(\mathcal E\otimes I_Z)\le7.
]
Consequently,
[
H^1\bigl(\mathcal E(6)\otimes I_Z\bigr)=0.
\tag{3.8}
]
The restriction map is therefore surjective:
[
H^0(\mathbb P^2,\mathcal E(6))
\longrightarrow
H^0(Z,\mathcal E(6)|_Z).
\tag{3.9}
]

It remains to construct the desired local relation on (Z).

At (P), put
[
A_P=\mathcal O_{Z,P},
\qquad
M_P=(I_X/I_ZI_X)*P.
]
The five cubics define an (A_P)-linear map
[
\phi_P:A_P^5\longrightarrow M_P.
]
Modulo the maximal ideal of (A_P), the image has dimension at most
[
\mu(I*{X,P}),
]
the minimal number of local generators of (I_X).

A colength-at-most-five ideal in a two-dimensional regular local ring has at most three minimal generators. Indeed, after passing to an initial monomial ideal, four minimal generators would require a staircase containing at least
[
1+2+3=6
]
standard monomials. Thus
[
\dim\ker\bigl(\phi_P\otimes\kappa(P)\bigr)\ge5-3=2.
]
Choose (c\ne0) in this kernel. Then
[
\phi_P(c)\in\mathfrak m_PA_P,M_P.
]
Because (\sigma) is a socle element,
[
\mathfrak m_P\sigma=0,
]
and hence
[
\phi_P(\sigma c)=0.
]
Extend (\sigma c) by zero on the other components of (Z). This gives an element of the kernel of
[
\mathcal O_Z(3)^5
\longrightarrow
I_X(6)\otimes\mathcal O_Z.
]
Tensoring (3.6) with (\mathcal O_Z) shows that it lifts to a section of (\mathcal E(6)|_Z). Surjectivity (3.9) then lifts it to a global section of (\mathcal E(6)).

Under the inclusion
[
\mathcal E(6)\hookrightarrow\mathcal O(3)^5,
]
this global section is precisely a tuple of cubics (v_i) satisfying (3.4) and (3.5). ∎

---

# 4. Consequences for the catalecticant in the gcd-free case

Return to the bilinear form (C_\lambda), its radical (K), and the apolar scheme (Z).

Suppose first that (\gcd(L)=1).

The induced functional on the finite coordinate algebra of (Z) will be denoted (\tau), so that
[
C_\lambda(a,b)=\tau(ab).
]

Consider a local component (Z_P).

### Nonreduced components are impossible

If (Z_P) is nonreduced, a nonzero socle element (\sigma) lies in the maximal ideal. Since the maximal ideal annihilates (\sigma),
[
\sigma^2=0.
]
Lemma 3.2 gives a nonzero exact syzygy whose restrictions are (c_i\sigma). Therefore
[
Q_\lambda(v)
============

\tau(\sigma^2)\sum_i c_i^2
=0.
]
At least one (v_i) has nonzero restriction to (Z), so not every (v_i) belongs to (K=(I_Z)_3). This contradicts (1.6).

Thus every local component is reduced.

### Nonreal points are impossible

Suppose (P) is a nonreal point and (\bar P) its conjugate. Lemma 3.2 over (\mathbb C) gives a complex exact syzygy (v) supported at (P). Its conjugate is supported at (\bar P).

For (\alpha\in\mathbb C),
[
w_\alpha=\alpha v+\bar\alpha,\bar v
]
is a real exact syzygy. Writing
[
\gamma
======

\tau_P(1)\sum_i c_i^2,
]
we obtain
[
Q_\lambda(w_\alpha)
===================

2\operatorname{Re}(\alpha^2\gamma).
]
If (\gamma\ne0), choose the phase of (\alpha) so that this is negative, contradicting (1.5). If (\gamma=0), it is zero for a nontrivial syzygy class, contradicting (1.6).

Thus every point of (Z) is real.

### All weights are positive

We have shown that (Z) is a reduced collection of (k) real points. Hence
[
\lambda(f)=\sum_{P\in Z}w_P f(P)
]
after choosing harmless projective normalizations, where each (w_P\ne0) because the Frobenius pairing is nondegenerate.

If (w_P<0), Lemma 3.2 gives a real exact syzygy supported at (P), and
[
Q_\lambda(v)
============

w_P\sum_i c_i^2<0,
]
contradicting (1.5).

Therefore all (w_P>0), and
[
C_\lambda(q,q)
==============

\sum_{P\in Z}w_P q(P)^2
\ge0
\qquad\text{for every }q\in V.
]
Thus
[
C_\lambda\succeq0
]
whenever (\gcd(L)=1).

---

# 5. The common-factor case

It remains to handle the case in which the five cubics in (L) have a common factor.

Since they are linearly independent, the common factor can only be linear. Thus
[
u_i=g h_i,
\qquad h_i\in S_2,
]
and (h_1,\ldots,h_5) form a basis of a hyperplane
[
H\subset S_2.
\tag{5.1}
]

The common zero locus of (H) is either empty or a single real point (P). Indeed, if (P) is a common zero, then
[
H=\ker(\operatorname{ev}_P:S_2\to\mathbb R).
]

We consider the possibilities separately.

---

## 5.1. The quadratic system (H) is basepoint-free

Let (\ell=V(g)). Since the (h_i) generate the unit ideal sheaf, the inclusion
[
gH\subset I_Z
]
implies (g\in I_Z). Thus (Z\subset\ell), scheme-theoretically. Consequently (C_\lambda) depends only on the restriction of cubics to (\ell).

Let
[
0\longrightarrow\mathcal E_H
\longrightarrow\mathcal O(-2)^5
\longrightarrow\mathcal O
\longrightarrow0
\tag{5.2}
]
be the syzygy sequence of (h_1,\ldots,h_5). It gives
[
\operatorname{reg}\mathcal E_H\le2.
]
Hence
[
H^1(\mathcal E_H(4))=0,
]
and every syzygy on (\ell) with cubic coefficients lifts to a global cubic-coefficient syzygy.

The restriction map
[
H\longrightarrow H^0(\ell,\mathcal O_\ell(2))
]
has a nonzero kernel because its source has dimension five and its target dimension three. Choose
[
0\ne c=(c_1,\ldots,c_5)
]
in this kernel. For any binary cubic (q) on (\ell),
[
(c_1q,\ldots,c_5q)
]
is a syzygy among the restricted quadrics. Lift it to a global exact syzygy (v). Since (C_\lambda) sees only restrictions to (\ell),
[
Q_\lambda(v)
============

\left(\sum_i c_i^2\right)C_\lambda(q,q).
]
By (1.5),
[
C_\lambda(q,q)\ge0
]
for every cubic on (\ell). Hence (C_\lambda\succeq0).

---

## 5.2. (H) has a base point (P) off the line (g=0)

Choose coordinates
[
P=[0:0:1],
\qquad
g=z.
]
A convenient basis of (H=I_P(2)) is
[
\widetilde h
============

(x^2,xy,xz,y^2,yz).
\tag{5.3}
]
The corresponding canonical cubic generators are
[
\widetilde u=z\widetilde h.
]

The equations
[
C_\lambda(\widetilde u_j,S_3)=0
]
kill every mixed sextic monomial except the purely binary monomials in (x,y) and (z^6). Therefore
[
C_\lambda=C_{\rm bin}\oplus[\gamma]
]
on
[
\mathbb R[x,y]_3\oplus\mathbb R z^3,
]
with the remaining cubics in the radical.

The original basis (u_i) differs from (\widetilde u_j) by an invertible matrix:
[
u=A\widetilde u.
]
A canonical syzygy (\widetilde v) corresponds to the original syzygy
[
v=A^{-T}\widetilde v.
]
Thus
[
Q_\lambda(v)
============

\sum_{j,k}G_{jk}C_\lambda(\widetilde v_j,\widetilde v_k),
\qquad
G=A^{-1}A^{-T}\succ0.
\tag{5.4}
]

The identity
[
x^2z^3-xz\cdot xz^2=0
]
gives the canonical syzygy
[
\widetilde v_1=z^3,\qquad
\widetilde v_3=-xz^2,
]
with all other entries zero. Since (xz^2\in L\subset K), (5.4) gives
[
Q_\lambda(v)=G_{11}\gamma.
]
Hence (\gamma\ge0).

For any binary cubic (q(x,y)), write
[
q=xA+yB,
\qquad A,B\in\mathbb R[x,y]*2.
]
Then
[
\widetilde v_1=zA,\qquad
\widetilde v_2=zB,\qquad
\widetilde v_3=-q
]
is an exact syzygy, since
[
x^2zA+xyzB-xz(xA+yB)=0.
]
The first two coefficients belong to (K). Hence
[
Q*\lambda(v)=G_{33}C_{\rm bin}(q,q).
]
Thus (C_{\rm bin}\succeq0), and therefore (C_\lambda\succeq0).

---

## 5.3. (H) has a base point (P) on the line (g=0)

Choose coordinates
[
P=[0:0:1],
\qquad
g=x,
]
and again use
[
\widetilde h=(x^2,xy,xz,y^2,yz).
]
Then
[
\widetilde L
============

\operatorname{span}
{x^3,x^2y,x^2z,xy^2,xyz}.
]

The condition (\widetilde L\subset K) kills every sextic monomial involving (x), except (xz^5). Consequently
[
\lambda
=======

\lambda_0\big|_{\mathbb R[y,z]_6}
+
t,\eta,
\tag{5.5}
]
where (\eta) extracts the coefficient of (xz^5).

Let
[
w=xz^2.
]
Then
[
C_\lambda(w,w)=0,
\qquad
C_\lambda(w,q)=0
\quad\text{for }q\in\mathbb R[y,z]*3,\ q\ne z^3,
]
and
[
C*\lambda(w,z^3)=t.
\tag{5.6}
]

As above, let (G\succ0) be the index-space matrix arising from the change from the canonical basis to the actual factors.

For every (a\in\mathbb R), the tuple
[
\widetilde v_1=z^3+a xz^2,
\qquad
\widetilde v_3=-xz^2-a x^2z,
\tag{5.7}
]
with the remaining entries zero, is an exact syzygy:
[
x^2(z^3+axz^2)+xz(-xz^2-ax^2z)=0.
]
Since (x^2z\in K), equations (5.4)–(5.6) give
[
Q_\lambda(v)
============

G_{11}C_{\lambda_0}(z^3,z^3)
-2G_{13}t
+
2aG_{11}t.
]
This must be nonnegative for every (a\in\mathbb R). Because (G_{11}>0), it follows that
[
t=0.
\tag{5.8}
]

Now let (q(y,z)) be any binary cubic and write
[
q=yA+zB,
\qquad A,B\in\mathbb R[y,z]*2.
]
Then
[
\widetilde v_1=q,\qquad
\widetilde v_2=-xA,\qquad
\widetilde v_3=-xB
]
is an exact syzygy:
[
x^2q-xy(xA)-xz(xB)=0.
]
After (5.8), the non-(K) parts of (xA) and (xB) are multiples of (w), and (w) is now in the radical of (C*\lambda). Hence
[
Q_\lambda(v)
============

G_{11}C_{\lambda_0}(q,q).
]
Thus (C_{\lambda_0}\succeq0), and (5.5), (5.8) imply (C_\lambda\succeq0).

This completes the common-factor case.

---

# 6. Positive semidefinite residual catalecticants give global minima

We have now proved, in every case, that a second-order critical point with five independent factors satisfies
[
C_\lambda\succeq0.
]

Let
[
s_u=\sum_{i=1}^r u_i^2.
]
First-order criticality gives
[
\lambda(s_u)
============

\sum_i C_\lambda(u_i,u_i)
=0.
\tag{6.1}
]

For any other factor tuple (w=(w_1,\ldots,w_r)), write
[
s_w=\sum_{i=1}^r w_i^2.
]
Then
[
\begin{aligned}
f_p(w)-f_p(u)
&=
|R+(s_w-s_u)|^2-|R|^2\
&=
2\lambda(s_w-s_u)+|s_w-s_u|^2\
&=
2\sum_{i=1}^r C_\lambda(w_i,w_i)
+|s_w-s_u|^2,
\end{aligned}
]
where (6.1) was used in the last line. Because (C_\lambda\succeq0),
[
f_p(w)-f_p(u)\ge0.
]
Thus (u) is a global minimizer.

Combining this with the linearly dependent case proves:

[
\boxed{
r\ge5
\quad\Longrightarrow\quad
\text{every second-order critical point of }f_p
\text{ is globally minimizing.}
}
]

In particular, every local minimizer is global.
