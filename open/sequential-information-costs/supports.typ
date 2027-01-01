#let title = "A Representation Theorem for Sequential Information Costs"
#let author = "Yifan Zhu"
#set document(title: title, author: author, keywords: ("information acquisition", "posterior separability", "sequential learning", "exact sampling"))
#set page(paper: "a4", margin: (x: 27mm, top: 25mm, bottom: 24mm), numbering: "1", number-align: center,
  header: context if counter(page).get().first() > 1 [
    #set text(size: 9pt, fill: rgb("555555"))
    Yifan Zhu #h(1fr) Sequential information costs
    #v(-4pt)
    #line(length: 100%, stroke: .4pt + rgb("bbbbbb"))
  ])
#set text(size: 11.5pt, font: "Libertinus Serif", lang: "en")
#set par(justify: true, leading: .63em, spacing: .85em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#show link: set text(fill: rgb("194f72"))
#let bz = "https://gtcenter.org/wp-content/uploads/2022/03/Bloedel_Zhong_StonyBrook22.pdf"
#let rev = "https://arxiv.org/pdf/2511.05466v1"

#align(center)[
  #text(size: 19pt, weight: "bold")[A Representation Theorem for\ Sequential Information Costs]
  #v(6pt)
  #author
  #v(2pt)
  #text(size: 10pt)[2 January 2027]
]
#v(5pt)
#block(inset: (x: 12pt))[
  #set text(size: 10.5pt)
  *Abstract.* When can the cost of an experiment be measured by the expected change in a convex function of beliefs? We prove that every sequential learning-proof cost on bounded experiments over a finite state space is the pointwise maximum of a convex family of uniformly posterior-separable costs. The same family works at every full-support prior. This resolves the conjecture in the June 2021 draft of Bloedel and Zhong and establishes attainment. The proof extends an idea from exact sampling by comparing changes in information against a common background of signals. We also give a proof without continuity on the interior and a counterexample on the closed simplex.

  _Keywords:_ information acquisition, posterior separability, sequential learning, exact sampling.
]

= Introduction

A decision maker can buy a signal outright or first acquire a coarse signal and then decide what else to learn. If no such sequence can lower the cost of obtaining the original information, what restrictions does this impose on prices?

Bloedel and Zhong (2021, #link(bz+"#page=23")[p. 22, n. 34]) conjecture that these prices admit a common family of convex functions of beliefs. Each function assigns a value to an experiment by the expected increase from the prior to the posterior. We show that for any chosen experiment, one function prices it exactly while giving a lower bound on the cost of *every* experiment, even at other priors. This last requirement is the force of the representation. The maximizing function may change with the experiment.

Our approach grew out of a question in _A Mathematical Theory of Generation_ (Zen Independent Inference Research Group, 2026). How much data must a computer read to draw one sample from a distribution specified by a model? Suppose the sampler knows a table of output probabilities but must pay to learn which row applies. It need only produce one draw from that row. An economist can view the draw as a signal about the hidden row. Both descriptions lead to the same test for a lower bound. At every belief the procedure can reach, the expected gain from the next observation must be no greater than its price.

In the finite query model, the best such bound equals the minimum expected query cost at a given prior (Zhu, 2027, eq. 7 and Lemma 2). Here the cost of an experiment can itself depend on the prior. We obtain a supporting function by repeatedly using the same auxiliary mass of signals in a sequence of comparisons. Its cost per comparison vanishes. This cancellation argument replaces the finite decision-tree optimization and allows general bounded experiments.

#pagebreak()
= Experiments and the representation theorem

Let $D$ be the relative interior of the probability simplex on a nonempty finite state set. Write $cal(P)$ for the Borel probability laws supported on compact subsets of $D$. Different laws may use different compact sets. Write
$ p_mu = integral q thin d mu(q), quad j_mu = mu - delta_(p_mu), quad
 J_F (mu) = integral F thin d mu - F(p_mu). $
For any full-support prior, the bounded experiments of #link(bz+"#page=13")[Bloedel and Zhong (2021, §2.1)] have state-conditional laws with all pairwise likelihood ratios bounded above and away from zero. Their posterior laws lie in $cal(P)$. Conversely, with prior $p_mu$ and state $i$, the signal law $frac(q_i thin d mu(q), (p_mu)_i)$ realizes $mu$. The posterior is sufficient. Given it, one can resample the original Polish signal by its regular conditional law independently of the state.

The cost $C:cal(P) -> [0,infinity)$ is finite, vanishes on point masses, and is weakly continuous on laws supported in $D_eta = {q in D : min_i q_i >= eta}$ for each $eta>0$, allowing the mean to vary. It is sequential learning-proof (SLP) if the cost of any target is bounded above by the cost of any two-step experiment Blackwell dominating it, with the second cost averaged at the intermediate posteriors. This is #link(bz+"#page=15")[Definition 1], since immediate acquisition followed by inaction is feasible. A uniformly posterior-separable (UPS) cost is $J_F$ for a finite convex $F:D -> RR$ (#link(bz+"#page=21")[Definition 7]).

*Theorem 1.* For any SLP cost define $cal(F)_C$ to consist of all finite convex $F$ on $D$ such that $J_F (nu) <= C(nu)$ for every $nu in cal(P)$. Then
#math.equation(block: true, numbering: "(1)")[$ C(mu) = max_(F in cal(F)_C) J_F (mu) quad (mu in cal(P)). $] <representation>
The image of $cal(F)_C$ under $F mapsto J_F$ is convex by linearity. In the revised framework, #link(rev+"#page=18")[Bloedel and Zhong (2025, Corollary 1)] take a maximum over sequential learning-proof minorants. Theorem 1 shows that uniformly posterior-separable minorants suffice on the original domain.

To see why such a representation implies the two-step inequality, fix a potential $F$. Its expected gains over the two stages add to the gain from the joint signal by iterated expectation. Garbling the joint signal can only reduce that gain by Jensen's inequality. Each stage costs at least its gain under $F$, so maximizing over $F$ gives the desired inequality. The proof below establishes the converse.

*Example (a noisy report).* A hidden sign is equally likely to be positive or negative. A sampler must report the sign correctly with probability $2/3$ in each state. The posterior probability of a positive sign is $2/3$ after a positive report and $1/3$ after a negative report. Both reports occur with probability $1/2$. The cost of the signal is therefore
$ max_(F in cal(F)_C) (frac(F(1/3)+F(2/3),2)-F(1/2)). $
The output probabilities determine the posterior beliefs and their weights. The acquisition technology determines which functions are admissible. The theorem compares this signal with experiments at other priors even though the example uses only the uniform prior.

#pagebreak()
= Comparing moves in the presence of other signals

Let $K$ be the cone of finite positive Borel measures of compact support in $D$, including zero. Extend the cost homogeneously by $H(0)=0$ and
$ H(A)= |A| C(frac(A, abs(A))), quad |A|= A(D) > 0. $
Let $V$ be the real vector space of compactly supported finite signed measures on $D$ with mass and first moment zero. For $v in V$ call a number $c >= 0$ an admissible bound if there are $A,B in K$ with $B-A=v$ and
$ H(Z+B) <= H(Z+A)+c quad "for every" Z in K. $ 
The freedom to choose the same background $Z$ on each side is essential. The prior is always the barycenter of the normalized total measure on either side.

*Splitting.* The move $delta_(p_mu) -> mu$ has admissible bound $C(mu)$. Indeed, normalize $Z+delta_(p_mu)$ by $L=|Z|+1$. Label its two components separately. Even at a shared posterior the labels are legitimate. For the labeled law $M(d i,d q)$, use conditional signal law $frac(q_j M(d i,d q), p_j)$ in state $j$, with $p$ the total mean. Forgetting the label preserves the posterior and hence the cost. On the distinguished label run the experiment for $mu$, doing nothing elsewhere. The final law is $(Z+mu)/L$ and the expected continuation cost is $C(mu)/L$. Apply the two-step inequality and multiply by $L$.

*Disposal.* If $Q ∼ lambda$ and $R ∼ kappa$ are coupled with $bb(E)[Q bar.v R]=R$, then $lambda -> kappa$ has bound zero. On the distinguished label, draw $R$ conditionally on $Q$ using the coupling. Bayes' rule gives posterior $R$. This is a garbling of the first signal and the second experiment can be trivial. In particular $-j_mu$ has bound zero. Both comparisons use bounded experiments. The finite collection of compact supports in each comparison stays away from all faces.

*Lemma 1 (reserve cancellation).* If $c$ is admissible for $v=Y-X$ with $X,Y in K$, then $H(Y)-H(X)<= c$.

_Proof._ Fix witnesses $A,B$. As $B+X=A+Y$, the comparison with background $(n-k-1)X+k Y$ replaces one copy of $X$ by $Y$, restoring $A$. Explicitly,
$ H(A+(n-k-1)X+(k+1)Y) <= H(A+(n-k)X+k Y)+c. $
Summing for $k=0,dots,n-1$ gives
$ H(A+n Y) <= H(A+n X)+n c. $
Divide by $n$. Homogeneity gives $H(A/n+Y)$ on the left. For $Y!=0$, the normalized laws converge weakly to $frac(Y, abs(Y))$ within a common $D_eta$, so this tends to $H(Y)$. For zero the limit follows from homogeneity alone. The same argument applies to $X$. #h(1fr) $square$

The comparison uses a finite sequence of two-step inequalities. Each starts afresh from a law with the right labels. No observer must reconstruct forgotten information. Algebraic cancellation without the reserve could require a split at a posterior which has yet to occur.

#pagebreak()
= Supporting prices and recovering the potential

Set $P(v)$ equal to the infimum of the admissible bounds for $v$. Bounds add. Given witnesses $A_i,B_i$ for two moves, use background $Z+A_2$ for the first and $Z+B_1$ for the second. The resulting witnesses are $A_1+A_2,B_1+B_2$. Bounds also scale by every $t>0$, by applying the unscaled comparison at $Z/t$ and multiplying by $t$.

The function $P$ is finite. If $v!=0$, its Jordan parts have the same positive mass $h$ and the same first moment. Normalizing them gives laws $mu,nu$ of the same mean. Thus $v=h(j_mu-j_nu)$ has bound $h C(mu)$ by splitting and disposal. Zero has bound zero. Taking infima and using inverse scaling proves sublinearity. Splitting, disposal and Lemma 1 now give
$ P(j_mu)=C(mu), quad P(-j_mu)=0. $

Fix a target $tau$. On the line spanned by $j_tau$, take the linear functional $t j_tau mapsto t P(j_tau)$. It is dominated by $P$ even on the negative ray because $P>=0$. For $j_tau=0$ take zero. Algebraic Hahn–Banach yields $ell: V -> RR$ linear with $ell<=P$ and $ell(j_tau)=C(tau)$.

Choose an affine basis $z_1,dots,z_d$ in $D$ and its affine coordinate functions $beta_i$. For finite signed $rho$ of compact support in $D$ define
$ L(rho)=ell(rho - sum_i (integral beta_i thin d rho) delta_(z_i)), quad F(q)=L(delta_q). $
The argument of $ell$ belongs to $V$, and $L$ extends $ell$. Every free disposal above satisfies $L(kappa)<=L(lambda)$. Applying this to a two-point law and its mean shows that $F$ is convex. It is real-valued and convex, hence continuous on the relatively open simplex. Linearity gives $L(mu)=integral F thin d mu$ for finitely supported laws.

*Lemma 2 (integration).* The last identity holds for all $mu in cal(P)$.

_Proof._ In affine Euclidean coordinates use a half-open grid of cubes of diameter at most $epsilon$. Only finitely many meet the support. For all sufficiently fine grids their closures lie in one fixed compact subset of $D$. For $Q ∼ mu$, let $R$ be the conditional mean in its cell. Also, given $Q$, round its coordinates independently to the endpoints of that cell with probabilities preserving their means. The resulting vertex $U$ satisfies
$ bb(E)[Q bar.v R]=R, quad bb(E)[U bar.v Q]=Q, quad
 norm(R-Q), norm(U-Q)<=epsilon. $
Both outer laws have finite support. Disposal gives
$ bb(E) F(R) <= L(mu) <= bb(E) F(U). $
Uniform continuity on the fixed compact set proves the assertion. The upper inequality uses the conditional law of $Q$ given $U$ for disposal. No weak continuity of the algebraic functional has been assumed. #h(1fr) $square$

_Proof of Theorem 1._ We have $J_F(mu)=ell(j_mu)<=C(mu)$ with equality at $tau$. Convexity gives nonnegativity. Each $J_F$ vanishes on point masses and is weakly continuous on every common $D_eta$ by compactness, including when the mean changes. Thus it is a UPS cost in the required sense. #h(1fr) $square$

#pagebreak()
= Scope and sharpness

*Removing continuity.* Keep finite costs and require the two-step inequalities only for measurable branches with only finitely many distinct nontrivial second-stage posterior laws. The splitting and disposal bounds still hold. We only need Lemma 1 for $X=delta_p$, $Y=mu$ with $p=p_mu$. Dilution gives
$ H(a mu + b delta_p) = a C(mu) quad (a,b>=0). $
Indeed, an independent coin followed by acquisition on the first branch gives the upper bound. Starting instead with the labeled diluted experiment, acquire $mu$ on the second branch. This gives $(a+b) C(mu) <= H(a mu + b delta_p)+b C(mu)$, hence the converse.

For any bound with witnesses $A,B$, add the same point mass to both so that the new $A$ has mean $p$. If $A$ has mass $h$ and first moment $u$, add mass $r$ at $p+(h p-u)/r$. For sufficiently large $r$ this point is in $D$. The comparison remains valid by enlarging its background. Repeat as before. At the end collapse the reserve to its mean for free. Dilution at both ends gives
$ n C(mu) <= H(A+n mu) <= H(A+n delta_p)+n c = H(A)+n c. $
Taking arbitrarily large integers proves the required equality $P(j_mu)=C(mu)$. The rest of the proof applies unchanged. In particular, the argument covers the rich domain of #link(rev+"#page=21")[Bloedel and Zhong (2025, Remark 3)] by extending each potential by $+infinity$ on the boundary and using their convention of zero cost on trivial laws.

*Failure across faces.* On the full closed simplex of three states, set
$ C(mu)=bold(1)_{(p_mu)_3=0} "Var"_mu(q_1). $
This cost is Blackwell monotone at each prior. On the indicated face all posteriors stay there, so the two-step inequality follows by total variance. Elsewhere its left side vanishes. It is therefore SLP under the revised definitions. Any globally dominated UPS cost has zero Jensen gap for full revelation at the uniform prior. Its potential is finite at every vertex by #link(rev+"#page=18")[Definition 5]. Subtract the affine interpolant of the vertex values. The result is convex, nonpositive and zero at the uniform prior. Writing that prior as a nondegenerate mixture of any point and another point shows it is zero everywhere. Yet $C((delta_(e_1)+delta_(e_2))/2)=1/4$. This discontinuous example lies outside the original question.

#block[
  #set text(size: 9.8pt)
  #set par(leading: .5em, spacing: .65em)
  *Supplementary material and disclosure.* The Lean file `Reserve.lean` formalizes cancellation, supporting functionals and recovery given two finite approximations. The measure model, admissible comparisons and construction of the approximations are justified in the text. AI systems assisted with mathematical derivations, proof checking, formalization and drafting.

  #heading(numbering: none)[References]
  Bloedel, A. W., and W. Zhong (2021). _The Cost of Optimally Acquired Information._ #link(bz)[June 24 draft], §§2–3, especially p. 22, n. 34.

  Bloedel, A. W., and W. Zhong (2025). _The Cost of Optimally Acquired Information._ #link(rev)[arXiv:2511.05466v1].

  Zen Independent Inference Research Group (2026). _A Mathematical Theory of Generation._ Vol. I, _The Information Cost of Exact Sampling._ Unpublished manuscript, December 31.

  Zhu, Y. (2027). _The Acuity of Exact Generation._ Unpublished manuscript, second English version, §§2–3.
]
