# When conservation forces a gravitational action

**Jan Vorel** · [jan.vorel@evolvion.com](mailto:jan.vorel@evolvion.com) · 31 December 2026, 04:38 UTC

[Complete paper with Appendices A–I (PDF)](Gravity-Action.pdf) · [Interactive guide](https://evolvion.github.io/Gravity-Action/) · [Annotated paper](https://evolvion.github.io/Gravity-Action/letter.html) · [Lean explorer](https://evolvion.github.io/Gravity-Action/lean.html) · [LaTeX source](paper/article.tex)

Does a conserved equation for the metric necessarily come from an action? The paper proves a positive result through fourth differential order in dimensions three and four. An explicit fifth-order example in four-dimensional spacetime shows the limit of that guarantee.

The hypotheses matter. The equation is a smooth natural symmetric tensor of the metric alone, of finite differential order, defined on all metric jets of a fixed signature. Its divergence vanishes **before** imposing any field equation. The conclusions concern local actions.

## Three ways to count derivatives

| Bound | What counts | Conclusion |
|---|---|---|
| Differential order | Highest derivative on any single metric factor | [Theorem 1](letter.html#th-four) guarantees an action through order four in dimensions three and four. |
| Weight | Sum of derivatives above two per factor | [Theorem 2](letter.html#th-weight) gives a sufficient bound below D + 2. At equality in dimension four [Theorem A1](letter.html#th-basic) classifies the possible defects. |
| Total derivative count | Every derivative across all metric factors | [Theorem 12](letter.html#th-total) applies through 3D + 5. In four dimensions it covers all terms through count 19, with odd counts absent. [Section 7](letter.html#sec-example) supplies a counterexample at count 30. |

The weight argument assumes polynomial dependence on derivatives above order two. The total-count argument assumes polynomial dependence on positive-order metric jets. Neither assumption is needed as an extra hypothesis for Theorem 1.

## Interactive guide

Read [online](https://evolvion.github.io/Gravity-Action/) or open [index.html](index.html) with the folder intact. All three readers work offline. In [the annotated paper](letter.html), select a passage for notes, exact source lines and PDF pages. The [Lean explorer](lean.html) has a searchable list of theorems. Local notes can be exported from the reader.

| Question | Where to start | Key step |
|---|---|---|
| Why is the order bound sharp? | [Sections 3–7](letter.html#sec-weight) | An affine choice of momenta makes the quotient quadratic. [Three directions in a plane](https://evolvion.github.io/Gravity-Action/#planes) force it to vanish at the required inputs. |
| Is the full exchange test necessary? | [Theorem 6](letter.html#th-scale) | One variation may be a uniform rescaling if the test holds at every metric, including smooth approach to flat jets. |
| Can one trace determine gravity? | [Theorem 8](letter.html#th-trace) · [Corollary 10](letter.html#cor-trace-test) | The off-shell trace fixes a four-dimensional variational tensor up to the Weyl-square variation. [One timelike coefficient](letter.html#eq-TT) fixes this freedom. |
| Why does the 18-derivative case close? | [Sections 10–11](letter.html#lem-basic) | Check the zero-momentum limits in [Lemma 13](letter.html#lem-low) and the two rotation algebras in [Lemma 14](letter.html#lem-linear). |
| Can changing the equation restore an action? | [Theorem B1](letter.html#th-projection) · [Theorem G1](letter.html#th-tt) | First-order removal at weight six and a higher-weight obstruction on twelve vacuum waves have different hypotheses. The latter is a formal coefficient test, with no claimed experimental signal. |

The [three-direction demonstration](https://evolvion.github.io/Gravity-Action/#planes) shows why the fourth-order proof works at a single tuple. In the [exact checks](checks/identities.py) both placements give rank 430 out of 450. When two directions coincide the rank drops to 424, and an explicit polynomial leaves a nonzero mixed term. The [supplementary proof](lean.html#Specialization) treats that case using a family of inputs.

## Reproduce the results

Run the following commands at the repository root. The arithmetic checks use Python 3.9 or later and its standard library.

```sh
python3 -B verify.py
python3 -B build.py --offline --check
python3 -B guide/generate.py --check
```

[build.py](build.py) compiles the paper in an isolated directory and checks the numbering of all sections, appendices, results and equations. Install Tectonic and omit `--offline` once if the TeX resources have not yet been cached. To regenerate the PDF, omit `--check`. The two web readers also require Pandoc. Byte comparisons depend on tool versions, fonts and platform.

With Git and elan installed, prepare the dependencies pinned in [lean](lean) and check the Lean sources.

```sh
cd lean
lake exe cache get
python3 -B replay.py -j 2
```

The [coverage map](lean/COVERAGE.md) links each of the 23 numbered statements to checked components and lists the remaining written steps. None has a complete Lean derivation from its geometric hypotheses. The [proof guide](lean/README.md) covers 486 named theorems and lemmas in 61 mathematical modules. The kernel replay checks those modules and the umbrella import. [Appendix I](letter.html#sec-verification) explains the distinction between Lean proofs, written arguments and the 11 groups of [exact calculations](checks).

## Citation and licence

[Zenodo DOI for all versions](https://doi.org/10.5281/zenodo.25817787) · [BibTeX](CITATION.bib) · [Citation File Format](CITATION.cff)

The article, its LaTeX source, the PDF and the explanatory guide text use
[CC BY 4.0](LICENSE-CC-BY-4.0.md). The software and Lean proofs use the
[MIT licence](LICENSE). The reading and verification tools adapt Jan Vorel’s
earlier companion repositories for Graviton Reconstruction and Bell Detector Scaling.
