# Polynomial Degree Gaps and a Sharp Periodicity Threshold for Integer Sequences

The polynomials $X$ and $\binom{X}{N-1}$ both take integer values between $0$ and $N$ at $0,1,\ldots,N$. Their degrees are $1$ and $N-1$. Can a polynomial with the same sample bounds have degree near $N/2$?

**For large $N$, the entire middle range disappears.** This persists even if the height grows as any fixed power of $N$.

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean entry point](PolynomialDegreeGaps.lean) · [Project repository](https://github.com/ixixi/polynomial-degree-gaps)

**Lean 4 formalization.** Every theorem, lemma and corollary in this paper has a Lean proof under its stated hypotheses. The proofs assume no unproved external theorems. The [axiom checks](checks/Audit.lean) report no transitive axiom dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

## How wide is the gap?

Fix $M>0$ and $\gamma\ge0$. Let $P$ be a nonzero complex polynomial of degree $k\le N$ with integer samples of absolute value at most $MN^\gamma$ at $0,\ldots,N$. No conditions are imposed outside the sample interval. With $g=\lfloor\gamma\rfloor$, Corollary 1.2 gives, for all sufficiently large $N$,

$$
k\le g\qquad\text{or}\qquad
k\ge N-264192(g+2)\frac{N\log\log N}{\log N}.
$$

Example 1.3 extends the opening pair to every fixed exponent. For $N\ge\max\lbrace 1,g\rbrace$, the polynomials $\binom{X}{g}$ and $\binom{X}{N-g}$ share the maximum sample $\binom{N}{g}\le N^\gamma$. The first attains the low endpoint. The second lies in the high range for large $N$. Its deficit of $g$ leaves open how large the deficit can be there.

For a variable positive integer height bound $B$, put $L=\log N$ and $A=(\log B)/L$, using natural logarithms. When $L\ge128$, Theorem 1.1 gives

$$
k\le\frac{\log B}{L-8\log L}
\qquad\text{or}\qquad
k\ge N-264192(1+A)\frac{N\log L}{L}.
$$

The constant comes from an explicit parameter choice. The second lower bound can be nonpositive, in which case the formula excludes no degrees.

## Forced periodicity

Write $`(\Delta_s c)_i=c_{i+s}-c_i`$. Period $s$ means $\Delta_s c=0$, allowing a smaller period. Fix $0<\rho<1$ and let $s,a$ be positive integers with $sa\le(1-\rho)N$. Once $N/s$ is sufficiently large in terms of $\rho$, the following test holds for every integer $B\ge0$.

**Every** integer sequence $c_0,\ldots,c_N$ with $|c_i|\le B$ and $\Delta_s^a c=0$ at every valid start has period $s$ exactly when

$$
a=1 \qquad\text{or}\qquad N+1\ge s(2B+2).
$$

For $a\ge2$ this counts the samples in the shortest residue class. The gap forces each class to be an arithmetic progression under the count, and a nonconstant integer progression in $[-B,B]$ has at most $2B+1$ terms. If the count fails, put $c_{s-1+sj}=j-B$ on the last class and zero elsewhere. The first stride difference is nonzero, but all higher ones vanish. Sufficiency requires $N/s$ to be large. At $N=5$, $s=1$, $a=3$, $B=2$, $\rho=2/5$, the sequence $(1,-1,-2,-2,-1,1)$ meets the count and has zero third differences.

The proof first obtains a finite recurrence from divisibility at nearby strides. In the other direction, Newton interpolation and the degree gap bound the degree on each residue class. For integer sequences, sufficiency also holds for complex recurrence symbols dividing $(X^s-1)^a$, with the same length condition on $sa$.

Theorem 7.1 treats integer sequences of height at most $M(N/s)^\gamma$ for any fixed $M>0$ and $\gamma\ge0$. Under the same margin and for $N/s$ sufficiently large in terms of $M,\gamma,\rho$, each residue class agrees with a polynomial of degree at most $\lfloor\gamma\rfloor$. Integrality matters even for $\gamma=0$. The real sequence $c_i=i/N$ has height one and vanishing second differences, yet is nonconstant.

For the periodicity implication alone, [Cohen, Shpilka and Tal, Theorem 1 in the authors’ manuscript](https://www.cs.tau.ac.il/~shpilka/publications/CST10.pdf) also suffices. On each class with last index $n$, adding $B$ to the rational Newton polynomial puts its samples in $[0,2B]$ with $2B<n$. The formalization derives the needed degree bound independently from Corollary 1.2.

## Version and licenses

YURI ODAGIRI · Preprint · December 26, 2026

[Version DOI 10.5281/zenodo.25648257](https://doi.org/10.5281/zenodo.25648257) · [Hexagon 2612.08199v1](https://hexagonmath.org/abs/2612.08199v1) · [Formalization metadata](formalization.yaml)

The Lean code and registration files are licensed under [Apache 2.0](LICENSE). The preprint and its TeX source remain under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Checking the proofs

The project pins Lean 4.35.0 and Mathlib at revision 56a005855ea17e0b0958f73ec801ae140b0a1679. With Elan installed, run the following commands in the project root. The cache step retrieves prebuilt Mathlib dependencies.

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true checks/Audit.lean
~~~

The final command prints the types, axiom dependencies and bodies of all explicit declarations in the proof library.

## Comparing the statements with the proofs

The [Challenge](DegreeGapReview/Challenge.lean) states six results using only Mathlib. It has one deliberate placeholder per statement. The [Solution](DegreeGapReview/Solution.lean) imports the proof library and proves all six independently of the Challenge. In a Linux checkout with bubblewrap available, run

~~~sh
lake build DegreeGapReview.Solution
lake comparator
~~~

The [configuration](comparator.json) selects the declarations below in the namespace **DegreeGapReview**. These comparison modules use the [proof library accompanying the preprint](https://github.com/ixixi/polynomial-degree-gaps/tree/3a31223345e59a159cd3db5ad108f4521a359e3d) without changing its statements or proofs.

| Paper | Compared declaration | What it checks |
|---|---|---|
| Theorem 1.1 | `uniform_degree_gap` | The two explicit degree bounds for every positive integral height bound |
| Corollary 1.2 | `fixed_power_gap` | The eventual gap at each fixed power, including the zero polynomial with natural degree zero |
| Example 1.3 | `both_degrees` | Polynomials on opposite sides of the gap with complementary degrees and the same maximum sample |
| Theorem 1.4 | `forced_period_iff` | Both directions of the universal periodicity test, including order one and height zero |
| Theorem 7.1 | `stride_rigidity` | An interpolating polynomial of bounded degree on **each** residue class and vanishing of the lower order difference |
| Corollary 7.7 | `divisor_difference` | The transfer from a complex recurrence to a stride difference equation at every valid start |

The sequences in these statements are functions on the natural numbers. Only values through $N$ occur in a valid difference window. Integer heights let the proofs round a real bound down to its floor. For Theorem 7.1 the margin $\rho=1$ is allowed, in which case no positive stride and order meet the length condition. The transfer in Corollary 7.7 gives the rigidity and periodicity implications by the two preceding theorems. Necessity in Theorem 1.4 concerns the full difference equation.

## Finding the results

Declarations below are in the namespace **PolynomialDegreeGaps**.

| Paper | File | Declaration |
|---|---|---|
| Theorem 1.1 | [Dichotomy](PolynomialDegreeGaps/Parameters/Dichotomy.lean) | degree_dichotomy_of_log |
| Corollary 1.2 and Example 1.3 | [Fixed](PolynomialDegreeGaps/Fixed.lean) | fixed_power, sharp_at_power |
| Example 1.3 | [Witnesses](PolynomialDegreeGaps/Witnesses.lean) | high_binomial, both_branches |
| Theorem 1.4, Lemma 7.5 and Example 7.6 | [Periodicity](PolynomialDegreeGaps/Periodicity.lean) | forced_period_iff, period_obstruction, small_sample_failure |
| Comparison in Section 1 | [Comparison](PolynomialDegreeGaps/Comparison.lean) | center_interval, range_growth |
| Theorem 2.2 | [Window](PolynomialDegreeGaps/Window.lean) | window_congruence |
| Theorem 3.1 | [Recurrence](PolynomialDegreeGaps/Recurrence.lean) | short_recurrence |
| Theorem 4.1 | [Gap](PolynomialDegreeGaps/Gap.lean) | finite_gap |
| Lemma 5.2 | [Selection](PolynomialDegreeGaps/Parameters/Selection.lean) | Params.parameters |
| Theorems 7.1 and 1.4 | [Progressions](PolynomialDegreeGaps/Progressions.lean) | stride_rigidity, period_of_count |
| Section 7, integrality and alternative proof | [LinearRange](PolynomialDegreeGaps/LinearRange.lean) | real_obstruction, shifted_newton, affine_gap, affine_on_slice, period_via_affine |
| Corollary 7.7 | [Divisors](PolynomialDegreeGaps/Divisors.lean) | Kills.vanish |

## Rebuilding the preprint

The diagram is drawn directly in the source with TikZ. Use a TeX distribution with latexmk, pdfLaTeX, Latin Modern, TikZ and the standard AMS packages.

~~~sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
~~~

## AI assistance

Yuri Odagiri directed the research and checked and understood parts of the paper. AI generated most of the text. OpenAI Codex (GPT-6.3 Astra) helped develop the arguments, implemented and checked the Lean proofs, consulted the literature, and prepared the manuscript and diagram. Gemini provided manuscript feedback. Only AI agents reviewed the Lean content. The author has not checked the Lean formalization personally.
