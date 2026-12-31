"""Produce a static proof reader with stable source links and a searchable index."""
from html import escape as esc
from pathlib import Path
import re
import sys

from reader import require

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT / "lean"))
import replay

ROUTE = {
    "Converse": ("The fourth-order implication", "letter.html#th-four", "Theorem 1",
        "Follow the deduction from the two dimension-specific symbol reductions to a local potential. The hypotheses spell out the passage required from metric jets to those reductions."),
    "Anchor": ("Independence of the anchor", "letter.html#sec-weight", "Section 3",
        "Move each derivative off the chosen test. Terms that differentiate a coefficient lose a power of momentum. The two full expansions give the same maximum degree and the same symbol on closed momenta."),
    "Horizontal": ("Differentiating conservation", "letter.html#lem-ward", "Lemma 3",
        "Infinitesimal covariance and conservation give horizontality on an open domain. Ordered derivatives put the gauge insertion in every slot."),
    "Ward": ("Two leading identities", "letter.html#lem-ward", "Lemma 3",
        "Extract the gauge and momentum identities from full polynomial evaluations on finite test families. Construct the vector field jet in normal coordinates."),
    "Selection": ("Choosing the number of inputs", "letter.html#th-weight", "Theorem 2",
        "A nonnegative integer slack selects the least maximizing arity without truncating the sequence of degrees."),
    "Transverse": ("A vanishing momentum", "letter.html#th-weight", "Theorem 2",
        "Differentiate a transverse symmetric slot on closed momenta. Its constant and linear terms vanish when that momentum is zero."),
    "Divisibility": ("A square on each test leg", "letter.html#th-weight", "Theorem 2",
        "Convert the two vanishing coefficients into polynomial divisibility by the square of a scale coordinate."),
    "Momenta": ("Closing the momenta", "letter.html#th-weight", "Theorem 2",
        "Perturb momenta at fixed sum. Prove independence on generic subsets and the coordinate isomorphisms on the scale kernel."),
    "Degrees": ("Counting derivatives", "letter.html#th-weight", "Theorem 2",
        "Combine the polynomial factors using coprimality. Compare their total degree with the available weight and total derivative counts."),
    "Symbol": ("From test legs to a bound", "letter.html#th-weight", "Theorem 2",
        "Choose a generic nonzero evaluation and combine the two test squares with the background powers to obtain the arity and degree inequalities."),
    "Weight": ("The weight obstruction", "letter.html#th-weight", "Theorem 2",
        "The finite expansion data and derivative budget force weight at least D + 2. Equality fixes both the arity and the degree."),
    "Mixed": ("Mixed derivatives", "letter.html#lem-weights", "Lemma 4",
        "Derive all seven vanishing cases from the polarized divergence equations, allowing dependent tuples by continuity."),
    "Truncation": ("Finite Taylor expansion", "letter.html#lem-weights", "Lemma 4",
        "An identically vanishing derivative gives an exact polynomial. Descending in fourth-jet degree controls the remaining third-jet terms."),
    "Jets": ("The highest derivative", "letter.html#lem-weights", "Lemma 4",
        "Use the principal equation, spanning and the mixed identities to truncate the smooth function of the two highest jets."),
    "Pure": ("Symmetric metric jets", "letter.html#lem-weights", "Lemma 4",
        "Pure powers span the actual symmetric jet coordinates. Apply the Taylor argument to a matrix density satisfying the differentiated equations."),
    "Minors": ("Signed minors", "letter.html#lem-planes", "Lemma 5",
        "Cramer's rule gives a common ratio. An omitted column in each minor excludes polynomial denominators, leaving degree twelve in four dimensions."),
    "Planes": ("Choice of representatives", "letter.html#lem-planes", "Lemma 5",
        "Shear invariance, the polynomial evaluations and homogeneity make the quotient constant on a closed representative space."),
    "PlaneCharts": ("An affine choice of momenta", "letter.html#lem-planes", "Lemma 5",
        "Prove that the partners span the space. Shift momenta along those partners to close the sum without changing any bivector."),
    "Quadratic": ("A quadratic polynomial", "letter.html#lem-planes", "Lemma 5",
        "Use the affine representatives and the scaling laws to extract the quadratic by polynomial coefficients, including at the origin."),
    "Polarization": ("Polarization identities", "letter.html#lem-basic", "Lemma 11",
        "Check the gauge cancellation, the explicit four-plane test and the factor of three in the curvature polarization."),
    "PlaneRank": ("Four determining planes", "letter.html#th-four", "Theorem 1",
        "Compute a nonzero determinant for ten evaluations. Show that these values determine a quadratic on four-dimensional space."),
    "Coefficients": ("The undivided symbol", "letter.html#th-four", "Theorem 1",
        "Use degree sixteen, the per-leg bounds and transversality to derive the coefficient equations before testing an output partner."),
    "Fourth": ("Three directions in a plane", "letter.html#th-four", "Theorem 1",
        "The distinguished covector is in the kernel. Three diagonal identities on the quotient kill the remaining mixed term at a single tuple."),
    "Placement": ("The coefficient of four cubes", "letter.html#th-four", "Theorem 1",
        "Only the orders (4, 3, 3, 3, 3) contribute. Extract the coefficient in both placements and evaluate the shifted quadratic at the negative momentum."),
    "Intersection": ("Three intersection lines", "letter.html#th-four", "Theorem 1",
        "Split a shared momentum along three lines, preserve the three bivectors and put both output partners in the same three-dimensional space."),
    "Frames": ("Meeting all four plane tests", "letter.html#th-four", "Theorem 1",
        "Exhibit nonzero determinant tests and prove that every open neighborhood contains one frame satisfying all four restrictions at once."),
    "Relabel": ("Relabeling and rescaling", "letter.html#th-four", "Theorem 1",
        "Carry the permutation sign, the determinant and the four squared partner factors through the comparison of the two placements."),
    "Exclusion": ("Eliminating the quotient", "letter.html#th-four", "Theorem 1",
        "Test two generators and their sum on each determining plane. Extend the vanishing of the original polynomial from the dense set of frames."),
    "Specialization": ("When two directions coincide", "letter.html#th-four", "Theorem 1",
        "A polynomial with six monomials leaves a contraction of two at a single tuple. Recover the missing identity for a continuous family. The proof of Theorem 1 is independent of this comparison."),
    "Witness": ("Two fifth-order examples", "letter.html#th-four", "Theorem 1",
        "Explicit right inverses prove surjectivity of the two displayed variation matrices. Exact arithmetic derives the matrices from the curvature data."),
    "Action": ("Local actions and scaling", "letter.html#th-scale", "Theorem 6",
        "Prove the local potential criterion on an open domain and derive radial invariance of the exterior derivative on a cone."),
    "Reconstruction": ("The rescaling test", "letter.html#th-scale", "Theorem 6",
        "Compute the error in the Euler equation, then exclude a nonzero critical defect under the stated symbol expansion hypothesis."),
    "Scaling": ("The subtracted integral", "letter.html#cor-integral", "Corollary 7",
        "Recover every noncritical Taylor coefficient, prove convergence and integrate the remaining Euler equation exactly."),
    "Variation": ("Differentiating the integral", "letter.html#cor-integral", "Corollary 7",
        "A compact interval gives uniform local bounds on a continuously differentiable integrand with finite-dimensional parameters."),
    "Spatial": ("Three spatial rotations", "letter.html#th-trace", "Theorem 8",
        "Verify the proper rotations and their action on diagonal and off-diagonal symmetric matrices."),
    "Calibration": ("Reading two coefficients", "letter.html#th-trace", "Theorem 8",
        "Classify a rotation-equivariant rest-frame response. Recover its two coefficients from the trace and one traceless probe."),
    "Electric": ("The timelike normalization", "letter.html#th-trace", "Theorem 8",
        "Contract the linearized curvature in signature (−+++) and derive the signs and factors of the two quadratic actions."),
    "Rigidity": ("A quadratic remainder", "letter.html#th-trace", "Theorem 8",
        "A divergence identity on two exchangeable pairs kills the output on four independent covectors. Perturb one input to cover dependent tuples."),
    "Sectional": ("Simple curvature squares", "letter.html#th-trace", "Theorem 8",
        "Construct rank-one curvature symbols, prove they span the Bianchi subspace and use them to eliminate the quadratic remainder."),
    "Trace": ("Restoring the trace", "letter.html#cor-trace-test", "Corollary 10",
        "Recover the scalar-square coefficient and evaluate the regularized Einstein action in all dimensions above two."),
    "Closure": ("Detecting a curvature form", "letter.html#lem-basic", "Lemma 11",
        "Generic closed momenta and spanning show that the determinant symbol determines a multilinear curvature form."),
    "Total": ("Total derivative count", "letter.html#th-total", "Theorem 12",
        "Connect arity selection to the flat estimate and the linear six-form argument under the specified normal-coordinate reductions."),
    "Flat": ("Separate infinitesimal rotations", "letter.html#lem-low", "Lemma 13",
        "A shear-invariant biquadratic fixed by rotations is determined by one coordinate value. Alternating exchange forces the double coefficient to vanish."),
    "FlatDegree": ("The flat degree estimate", "letter.html#lem-low", "Lemma 13",
        "Extract a separate rotation from the weighted identity. The boundary and polynomial data of the plane chart then force the degree bound."),
    "Blocks": ("Pairs of missing blocks", "letter.html#lem-low", "Lemma 13",
        "A polynomial of low degree vanishing whenever two of the indicated coordinate blocks vanish is identically zero."),
    "Orbit": ("The rank of a six-form", "letter.html#lem-linear", "Lemma 14",
        "Prove a contraction rank of at least six for a nonzero alternating form. Also check the abstract argument using invariant summands."),
    "Axes": ("Complementary bivectors", "letter.html#lem-linear", "Lemma 14",
        "Use complementary pairs of generators and the polarized horizontal identity to force the linear family of six-forms to vanish."),
    "Curvature": ("The Bianchi subspace", "letter.html#lem-linear", "Lemma 14",
        "Construct the projection of symmetric products onto algebraic curvature tensors and prove the projected products span."),
    "Rotations": ("Rotations in any signature", "letter.html#lem-linear", "Lemma 14",
        "Verify the skew generators of a nondegenerate diagonal metric and compute their action on the six bivector coordinates."),
    "Bianchi": ("Horizontal six-forms", "letter.html#lem-linear", "Lemma 14",
        "The four-index infinitesimal action agrees with the generator calculation. In these coordinates horizontality alone forces the linear six-form to vanish."),
    "Homotopy": ("Integration on a cylinder", "letter.html#th-basic", "Theorem A1",
        "Take the time contraction, differentiate on the base and compute the endpoint terms with their signs."),
    "Pullback": ("Pulling back a form", "letter.html#th-basic", "Theorem A1",
        "Prove regularity of a parameter-dependent pullback and preservation of closedness."),
    "Transgression": ("Four spatial integrals", "letter.html#th-basic", "Theorem A1",
        "On a parameter family over a coordinate cube with matching boundary values, four integrations commute with exterior differentiation."),
    "Residual": ("Closedness at weight six", "letter.html#th-basic", "Theorem A1",
        "Exclude the degree-eighteen residual without assuming it closed. Deduce closedness from the cyclic symbol formula, then eliminate the remaining defect."),
    "Primitive": ("The two primitives", "letter.html#th-projection", "Theorem B1",
        "Integrate from the origin or from an affine projection. Compute the exterior derivative and show the projected primitive vanishes on the fixed slice."),
    "WeylOrbit": ("The Einstein slice", "letter.html#th-projection", "Theorem B1",
        "In self-dual Weyl coordinates the complex commutator has real rank six on a dense set. A continuous horizontal six-form therefore restricts to zero."),
    "Killing": ("The symmetry rank", "letter.html#prop-killing", "Proposition C1",
        "At a regular point use independent evaluations on Killing directions to eliminate the leading coefficient. Differentiate the radial primitive at each homogeneous degree."),
    "Assignments": ("Assigning gradient columns", "letter.html#prop-regular", "Proposition C2",
        "An alternating sum of assignments gives one determinant. Consecutive scalar rows give a Vandermonde determinant, including the numerical test in Appendix E."),
    "Brackets": ("Generating rotations", "letter.html#lem-rank", "Lemma D2",
        "Reduce the closure constraint to triples of axes, verify independence of the six stated rows and find simultaneous nonvanishing weights."),
    "Multiplier": ("A formal inverse", "letter.html#prop-remove", "Proposition F1",
        "Finite convolutions show the first order changed by a multiplier and verify both compositions of the truncated inverse."),
    "Exchange": ("Twelve-wave exchange", "letter.html#th-tt", "Theorem G1",
        "Extract the square-free coefficient after ordinary differentiation. Under the vacuum and free-normalization hypotheses only the constant multiplier contributes."),
}


class Library:
    def __init__(self):
        graph,statements=replay.project()
        self.modules={}
        self.proofs={}
        self.count=len(statements)
        for tag in [*ROUTE, replay.PROJECT]:
            path=Path("lean")/(replay.PROJECT+".lean" if tag==replay.PROJECT else
                               f"{replay.PROJECT}/{tag}.lean")
            source=(ROOT/path).read_text().splitlines()
            decls={}
            for n,line in enumerate(source,1):
                m=re.match(r"^(?:theorem|lemma) (\S+)",line)
                if m:
                    name=m[1]
                    slug=tag+"-L"+str(n)
                    self.proofs[tag+"."+name]=(slug,name)
                    decls[n]=name
            self.modules[tag]=(path,source,decls)
        require(len(self.modules)==len(graph) and len(self.proofs)==self.count,"Lean inventory mismatch")
        require({f"{replay.PROJECT}.{key}" for key in self.proofs} == statements,"Unregistered theorem")

    def target(self,key):
        if key in self.modules:
            return key,None
        require(key in self.proofs,"Unknown formal result "+key)
        return key.split(".")[0],self.proofs[key]

    def render(self,header):
        nav,sections=[],[]
        for tag,(path,lines,decls) in self.modules.items():
            title,context,caption,summary=ROUTE.get(tag,("Library imports","lean/README.md",
                       "Proof guide","The umbrella module imports the source modules listed above."))
            nav.append(f'<div class="group" data-topic="{esc(caption)}"><a class="groupname" href="#{tag}">{esc(title)}</a>')
            sections.append(f'<section class="source" id="{tag}"><p class="kicker">{esc(tag)}'
                            f'<span>{len(decls)} results</span></p><h2>{esc(title)}</h2><p>{esc(summary)}</p>'
                            f'<p class="links"><a href="{context}">{esc(caption)} ↗</a>'
                            f'<a href="{path}">{path.name} ↗</a></p>'
                            f'<pre tabindex="0" aria-label="{tag} Lean source"><code>')
            depth=0
            for n,line in enumerate(lines,1):
                slug=tag+"-L"+str(n)
                comment=depth>0 or line.lstrip().startswith(("/-","--"))
                depth+=line.count("/-")-line.count("-/")
                kind="comment" if comment else "normal"
                if n in decls:
                    name=decls[n]
                    kind="declaration"
                    nav.append(f'<a href="#{slug}" data-module="{tag}">{esc(name)}</a>')
                code=esc(line) if comment else re.sub(
                    r"\b(theorem|def|structure|namespace|import|end|where|by|have|let|obtain|exact|apply|intro|inductive|abbrev|open|variable)\b",
                    r"<b>\1</b>",esc(line))
                sections.append(f'<span class="line {kind}" id="{slug}"><a tabindex="-1" aria-hidden="true" '
                                f'href="#{slug}" data-n="{n}"></a>{code}</span>\n')
            sections.append('</code></pre><a class="return" href="#scope">Back to the index ↑</a></section>')
            nav.append('</div>')
        top=f"""<main class="tg-wrap" id="content" tabindex="-1">
<section class="intro" id="scope">
<div><p class="kicker">Lean 4 <span>{self.count} theorems and lemmas</span></p><h1>Inside the <em>proofs</em></h1></div>
<div class="lead"><p>Read the hypotheses next to the conclusions. Follow a result to its exact source line or return to its place in the paper.</p>
<p>The {self.count} results include helper lemmas. Each of the 23 numbered statements has a checked step and also relies on written mathematics. The <a href="lean/COVERAGE.md">coverage map</a> lists the assumptions and remaining steps. <a href="checks/curvature.py">Exact arithmetic</a> checks the rotation ranks and principal responses.</p>
<p class="links"><a href="lean/README.md">Proof guide ↗</a><a href="#replay">Run the audit ↓</a></p></div></section>
<div class="proof-layout"><nav class="index" aria-label="Proof index" id="proof-index">
<div class="filter"><label for="find">Find a theorem or module</label>
<input type="search" id="find" placeholder="e.g. scaling" autocomplete="off">
<p role="status" id="total"></p></div>{''.join(nav)}</nav><div class="proof-text">"""
        end="""<section class="source" id="replay"><p class="kicker">Verification</p><h2>Replay the proofs</h2>
<p>With the pinned toolchain and dependencies, run the following from the repository root.</p>
<pre tabindex="0"><code>cd lean
lake exe cache get
python3 -B replay.py -j 2</code></pre>
<p>The replay compiles from source in a temporary directory, audits project declarations, then checks the modules again with the Lean kernel.</p>
<p class="links"><a href="lean/Audit.lean">Audit.lean</a><a href="lean/replay.py">replay.py</a><a href="lean/README.md">Assumptions and scope</a></p></section>
</div></div></main><footer class="tg-wrap"><a href="#scope">Back to the beginning ↑</a><a href="index.html">Interactive guide</a></footer>
</body></html>"""
        return header+top+"".join(sections)+end
