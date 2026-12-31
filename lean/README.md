# GravityAction in Lean 4

[Paper](../Gravity-Action.pdf) · [Coverage by result](COVERAGE.md) · [Theorem index](../lean.html) · [Annotated text](../letter.html#sec-verification)

The library contains 486 named theorems and lemmas in 61 mathematical modules. [GravityAction.lean](GravityAction.lean) imports them all. Each of the 23 numbered statements uses a formally checked component. The [coverage map](COVERAGE.md) pairs each component with the part that still requires a written proof. None of the 23 statements is formally derived in full from its geometric hypotheses.

## Replay

From this directory, with elan, Git and Python 3.9 or later installed, run

```sh
lake exe cache get
python3 -B replay.py -j 2
```

[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json) pin Lean and the nine dependency checkouts. For offline replay against a previously built matching installation, supply `--packages /path/to/lean/.lake/packages`. The external path is read only. The optional `--prefix` takes the installation root of the pinned Lean toolchain.

[replay.py](replay.py) checks dependency revisions and builds fresh project objects with warnings treated as errors. It cross-checks the source inventory against [Audit.lean](Audit.lean), which collects transitive axioms for every declaration in the project modules, including generated and private declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Finally `leanchecker` replays the project modules using the installed Lean kernel and the imported dependency objects.

## Reading the proofs

Start with [Converse](GravityAction/Converse.lean) for the fourth-order implication, [Reconstruction](GravityAction/Reconstruction.lean) for the rescaling criterion and [Residual](GravityAction/Residual.lean) for closedness at weight six. Read the structures in each file before the theorem. They describe exactly which data the geometric calculation must provide. In particular a scalar potential on a parameter space does not by itself establish the existence of a spacetime-local Lagrangian.

A clean replay audits 1,966 declarations in 62 modules including the umbrella. That count includes definitions and automatically generated declarations. The [proof explorer](../lean.html) indexes only named theorems and lemmas.

## Module guide

| Source | Paper | Scope |
|---|---|---|
| [Converse](GravityAction/Converse.lean) | [Theorem 1](../letter.html#th-four) | Follow the deduction from the two dimension-specific symbol reductions to a local potential. The hypotheses spell out the passage required from metric jets to those reductions. |
| [Anchor](GravityAction/Anchor.lean) | [Section 3](../letter.html#sec-weight) | Move each derivative off the chosen test. Terms that differentiate a coefficient lose a power of momentum. The two full expansions give the same maximum degree and the same symbol on closed momenta. |
| [Horizontal](GravityAction/Horizontal.lean) | [Lemma 3](../letter.html#lem-ward) | Infinitesimal covariance and conservation give horizontality on an open domain. Ordered derivatives put the gauge insertion in every slot. |
| [Ward](GravityAction/Ward.lean) | [Lemma 3](../letter.html#lem-ward) | Extract the gauge and momentum identities from full polynomial evaluations on finite test families. Construct the vector field jet in normal coordinates. |
| [Selection](GravityAction/Selection.lean) | [Theorem 2](../letter.html#th-weight) | A nonnegative integer slack selects the least maximizing arity without truncating the sequence of degrees. |
| [Transverse](GravityAction/Transverse.lean) | [Theorem 2](../letter.html#th-weight) | Differentiate a transverse symmetric slot on closed momenta. Its constant and linear terms vanish when that momentum is zero. |
| [Divisibility](GravityAction/Divisibility.lean) | [Theorem 2](../letter.html#th-weight) | Convert the two vanishing coefficients into polynomial divisibility by the square of a scale coordinate. |
| [Momenta](GravityAction/Momenta.lean) | [Theorem 2](../letter.html#th-weight) | Perturb momenta at fixed sum. Prove independence on generic subsets and the coordinate isomorphisms on the scale kernel. |
| [Degrees](GravityAction/Degrees.lean) | [Theorem 2](../letter.html#th-weight) | Combine the polynomial factors using coprimality. Compare their total degree with the available weight and total derivative counts. |
| [Symbol](GravityAction/Symbol.lean) | [Theorem 2](../letter.html#th-weight) | Choose a generic nonzero evaluation and combine the two test squares with the background powers to obtain the arity and degree inequalities. |
| [Weight](GravityAction/Weight.lean) | [Theorem 2](../letter.html#th-weight) | The finite expansion data and derivative budget force weight at least D + 2. Equality fixes both the arity and the degree. |
| [Mixed](GravityAction/Mixed.lean) | [Lemma 4](../letter.html#lem-weights) | Derive all seven vanishing cases from the polarized divergence equations, allowing dependent tuples by continuity. |
| [Truncation](GravityAction/Truncation.lean) | [Lemma 4](../letter.html#lem-weights) | An identically vanishing derivative gives an exact polynomial. Descending in fourth-jet degree controls the remaining third-jet terms. |
| [Jets](GravityAction/Jets.lean) | [Lemma 4](../letter.html#lem-weights) | Use the principal equation, spanning and the mixed identities to truncate the smooth function of the two highest jets. |
| [Pure](GravityAction/Pure.lean) | [Lemma 4](../letter.html#lem-weights) | Pure powers span the actual symmetric jet coordinates. Apply the Taylor argument to a matrix density satisfying the differentiated equations. |
| [Minors](GravityAction/Minors.lean) | [Lemma 5](../letter.html#lem-planes) | Cramer's rule gives a common ratio. An omitted column in each minor excludes polynomial denominators, leaving degree twelve in four dimensions. |
| [Planes](GravityAction/Planes.lean) | [Lemma 5](../letter.html#lem-planes) | Shear invariance, the polynomial evaluations and homogeneity make the quotient constant on a closed representative space. |
| [PlaneCharts](GravityAction/PlaneCharts.lean) | [Lemma 5](../letter.html#lem-planes) | Prove that the partners span the space. Shift momenta along those partners to close the sum without changing any bivector. |
| [Quadratic](GravityAction/Quadratic.lean) | [Lemma 5](../letter.html#lem-planes) | Use the affine representatives and the scaling laws to extract the quadratic by polynomial coefficients, including at the origin. |
| [Polarization](GravityAction/Polarization.lean) | [Lemma 11](../letter.html#lem-basic) | Check the gauge cancellation, the explicit four-plane test and the factor of three in the curvature polarization. |
| [PlaneRank](GravityAction/PlaneRank.lean) | [Theorem 1](../letter.html#th-four) | Compute a nonzero determinant for ten evaluations. Show that these values determine a quadratic on four-dimensional space. |
| [Coefficients](GravityAction/Coefficients.lean) | [Theorem 1](../letter.html#th-four) | Use degree sixteen, the per-leg bounds and transversality to derive the coefficient equations before testing an output partner. |
| [Fourth](GravityAction/Fourth.lean) | [Theorem 1](../letter.html#th-four) | The distinguished covector is in the kernel. Three diagonal identities on the quotient kill the remaining mixed term at a single tuple. |
| [Placement](GravityAction/Placement.lean) | [Theorem 1](../letter.html#th-four) | Only the orders (4, 3, 3, 3, 3) contribute. Extract the coefficient in both placements and evaluate the shifted quadratic at the negative momentum. |
| [Intersection](GravityAction/Intersection.lean) | [Theorem 1](../letter.html#th-four) | Split a shared momentum along three lines, preserve the three bivectors and put both output partners in the same three-dimensional space. |
| [Frames](GravityAction/Frames.lean) | [Theorem 1](../letter.html#th-four) | Exhibit nonzero determinant tests and prove that every open neighborhood contains one frame satisfying all four restrictions at once. |
| [Relabel](GravityAction/Relabel.lean) | [Theorem 1](../letter.html#th-four) | Carry the permutation sign, the determinant and the four squared partner factors through the comparison of the two placements. |
| [Exclusion](GravityAction/Exclusion.lean) | [Theorem 1](../letter.html#th-four) | Test two generators and their sum on each determining plane. Extend the vanishing of the original polynomial from the dense set of frames. |
| [Specialization](GravityAction/Specialization.lean) | [Theorem 1](../letter.html#th-four) | A polynomial with six monomials leaves a contraction of two at a single tuple. Recover the missing identity for a continuous family. The proof of Theorem 1 is independent of this comparison. |
| [Witness](GravityAction/Witness.lean) | [Theorem 1](../letter.html#th-four) | Explicit right inverses prove surjectivity of the two displayed variation matrices. Exact arithmetic derives the matrices from the curvature data. |
| [Action](GravityAction/Action.lean) | [Theorem 6](../letter.html#th-scale) | Prove the local potential criterion on an open domain and derive radial invariance of the exterior derivative on a cone. |
| [Reconstruction](GravityAction/Reconstruction.lean) | [Theorem 6](../letter.html#th-scale) | Compute the error in the Euler equation, then exclude a nonzero critical defect under the stated symbol expansion hypothesis. |
| [Scaling](GravityAction/Scaling.lean) | [Corollary 7](../letter.html#cor-integral) | Recover every noncritical Taylor coefficient, prove convergence and integrate the remaining Euler equation exactly. |
| [Variation](GravityAction/Variation.lean) | [Corollary 7](../letter.html#cor-integral) | A compact interval gives uniform local bounds on a continuously differentiable integrand with finite-dimensional parameters. |
| [Spatial](GravityAction/Spatial.lean) | [Theorem 8](../letter.html#th-trace) | Verify the proper rotations and their action on diagonal and off-diagonal symmetric matrices. |
| [Calibration](GravityAction/Calibration.lean) | [Theorem 8](../letter.html#th-trace) | Classify a rotation-equivariant rest-frame response. Recover its two coefficients from the trace and one traceless probe. |
| [Electric](GravityAction/Electric.lean) | [Theorem 8](../letter.html#th-trace) | Contract the linearized curvature in signature (−+++) and derive the signs and factors of the two quadratic actions. |
| [Rigidity](GravityAction/Rigidity.lean) | [Theorem 8](../letter.html#th-trace) | A divergence identity on two exchangeable pairs kills the output on four independent covectors. Perturb one input to cover dependent tuples. |
| [Sectional](GravityAction/Sectional.lean) | [Theorem 8](../letter.html#th-trace) | Construct rank-one curvature symbols, prove they span the Bianchi subspace and use them to eliminate the quadratic remainder. |
| [Trace](GravityAction/Trace.lean) | [Corollary 10](../letter.html#cor-trace-test) | Recover the scalar-square coefficient and evaluate the regularized Einstein action in all dimensions above two. |
| [Closure](GravityAction/Closure.lean) | [Lemma 11](../letter.html#lem-basic) | Generic closed momenta and spanning show that the determinant symbol determines a multilinear curvature form. |
| [Total](GravityAction/Total.lean) | [Theorem 12](../letter.html#th-total) | Connect arity selection to the flat estimate and the linear six-form argument under the specified normal-coordinate reductions. |
| [Flat](GravityAction/Flat.lean) | [Lemma 13](../letter.html#lem-low) | A shear-invariant biquadratic fixed by rotations is determined by one coordinate value. Alternating exchange forces the double coefficient to vanish. |
| [FlatDegree](GravityAction/FlatDegree.lean) | [Lemma 13](../letter.html#lem-low) | Extract a separate rotation from the weighted identity. The boundary and polynomial data of the plane chart then force the degree bound. |
| [Blocks](GravityAction/Blocks.lean) | [Lemma 13](../letter.html#lem-low) | A polynomial of low degree vanishing whenever two of the indicated coordinate blocks vanish is identically zero. |
| [Orbit](GravityAction/Orbit.lean) | [Lemma 14](../letter.html#lem-linear) | Prove a contraction rank of at least six for a nonzero alternating form. Also check the abstract argument using invariant summands. |
| [Axes](GravityAction/Axes.lean) | [Lemma 14](../letter.html#lem-linear) | Use complementary pairs of generators and the polarized horizontal identity to force the linear family of six-forms to vanish. |
| [Curvature](GravityAction/Curvature.lean) | [Lemma 14](../letter.html#lem-linear) | Construct the projection of symmetric products onto algebraic curvature tensors and prove the projected products span. |
| [Rotations](GravityAction/Rotations.lean) | [Lemma 14](../letter.html#lem-linear) | Verify the skew generators of a nondegenerate diagonal metric and compute their action on the six bivector coordinates. |
| [Bianchi](GravityAction/Bianchi.lean) | [Lemma 14](../letter.html#lem-linear) | The four-index infinitesimal action agrees with the generator calculation. In these coordinates horizontality alone forces the linear six-form to vanish. |
| [Homotopy](GravityAction/Homotopy.lean) | [Theorem A1](../letter.html#th-basic) | Take the time contraction, differentiate on the base and compute the endpoint terms with their signs. |
| [Pullback](GravityAction/Pullback.lean) | [Theorem A1](../letter.html#th-basic) | Prove regularity of a parameter-dependent pullback and preservation of closedness. |
| [Transgression](GravityAction/Transgression.lean) | [Theorem A1](../letter.html#th-basic) | On a parameter family over a coordinate cube with matching boundary values, four integrations commute with exterior differentiation. |
| [Residual](GravityAction/Residual.lean) | [Theorem A1](../letter.html#th-basic) | Exclude the degree-eighteen residual without assuming it closed. Deduce closedness from the cyclic symbol formula, then eliminate the remaining defect. |
| [Primitive](GravityAction/Primitive.lean) | [Theorem B1](../letter.html#th-projection) | Integrate from the origin or from an affine projection. Compute the exterior derivative and show the projected primitive vanishes on the fixed slice. |
| [WeylOrbit](GravityAction/WeylOrbit.lean) | [Theorem B1](../letter.html#th-projection) | In self-dual Weyl coordinates the complex commutator has real rank six on a dense set. A continuous horizontal six-form therefore restricts to zero. |
| [Killing](GravityAction/Killing.lean) | [Proposition C1](../letter.html#prop-killing) | At a regular point use independent evaluations on Killing directions to eliminate the leading coefficient. Differentiate the radial primitive at each homogeneous degree. |
| [Assignments](GravityAction/Assignments.lean) | [Proposition C2](../letter.html#prop-regular) | An alternating sum of assignments gives one determinant. Consecutive scalar rows give a Vandermonde determinant, including the numerical test in Appendix E. |
| [Brackets](GravityAction/Brackets.lean) | [Lemma D2](../letter.html#lem-rank) | Reduce the closure constraint to triples of axes, verify independence of the six stated rows and find simultaneous nonvanishing weights. |
| [Multiplier](GravityAction/Multiplier.lean) | [Proposition F1](../letter.html#prop-remove) | Finite convolutions show the first order changed by a multiplier and verify both compositions of the truncated inverse. |
| [Exchange](GravityAction/Exchange.lean) | [Theorem G1](../letter.html#th-tt) | Extract the square-free coefficient after ordinary differentiation. Under the vacuum and free-normalization hypotheses only the constant multiplier contributes. |
