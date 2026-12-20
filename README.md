# A Counterexample to Pestov's Conjecture via the Automorphism Group of the Binary Canopy Tree (Lean 4)

Standalone Lean 4 (`v4.35.0` over Mathlib `v4.35.0`) formalization refuting **Pestov's Conjecture** (Pestov 1998, Conjecture 11.5; Bartošová–Zucker 2019, Conjecture 1.1):

> For a Hausdorff topological group $G$, the canonical morphism of pointed right $G$-flows $S(G) \to E(M(G))$ from the greatest ambit to the enveloping ambit of the universal minimal flow is an isomorphism if and only if $G$ is precompact.

The companion mathematical exposition is available at Hexagon: [`hexagon:2612.03748v1`](https://hexagonmath.org/2612.03748v1).

## Formalized Statements

All definitions and compared theorem statements live in [`Challenge.lean`](Challenge.lean) (and verbatim in [`PestovCounterexample/ChallengeDefs.lean`](PestovCounterexample/ChallengeDefs.lean)), and are proved without `sorry` in [`Solution.lean`](Solution.lean) (re-exporting [`PestovCounterexample.lean`](PestovCounterexample.lean)).

Following Bartošová–Zucker (2019, pp. 1–3), `Action G X` models continuous right actions $X \times G \to X$, `Precompact G` expresses left-uniformity total boundedness (`∀ U ∈ 𝓝 (1 : G), ∃ F : Finset G, (F : Set G) * U = Set.univ`), `Action.Greatest` and `Action.UniversalMinimal` state the universal properties of the greatest ambit and universal minimal flow over compact Hausdorff test flows in an arbitrary universe `v`, `Action.Envelope` is the pointwise-convergence closure $E(X) = \overline{\{\rho_g : g \in G\}} \subseteq X^X$ with right action `Action.envelopeAction` and embedding `Action.embed`, and `Canonical a s b F` specifies a continuous equivariant map $F : X \to E(Y)$ sending $s \mapsto \mathrm{embed}(1)$.

The group `Tree` is the subgroup `treeGroup` of level-preserving automorphisms of the binary canopy tree on `Vertex = ℕ × ℕ` (parent $(n, k) \mapsto (n + 1, \lfloor k/2 \rfloor)$), equipped with the topology of pointwise convergence via `coord`.

The four theorems checked by [`comparator.json`](comparator.json) are:

1. **`PestovCounterexample.tree_topological_properties`** ([`Challenge.lean`](Challenge.lean)):
   `Tree` is a Hausdorff, locally compact, second countable, non-discrete, non-precompact topological group:
   `IsTopologicalGroup Tree ∧ T2Space Tree ∧ LocallyCompactSpace Tree ∧ SecondCountableTopology Tree ∧ ¬ DiscreteTopology Tree ∧ ¬ Precompact Tree`.
2. **`PestovCounterexample.tree_has_greatest_ambit_and_universal_minimal_flow`** ([`Challenge.lean`](Challenge.lean)):
   `Tree` admits a compact Hausdorff greatest `Tree`-ambit and a compact Hausdorff universal minimal flow (both living in `Type 0` and universal over compact Hausdorff test flows at every universe level `v`).
3. **`PestovCounterexample.tree_canonical_iso`** ([`Challenge.lean`](Challenge.lean)):
   For every compact Hausdorff greatest `Tree`-ambit `(X, s)` (with `Action.Greatest.{w} a s`) and every compact Hausdorff universal minimal flow `(Y, b)` (with `Action.UniversalMinimal.{0} b`), there exists a unique canonical morphism `e : X → b.Envelope`, which is a homeomorphism `X ≃ₜ b.Envelope` satisfying `e (a.act s g) = b.embed g` for all `g : Tree`.
4. **`PestovCounterexample.counterexample_to_pestov_conjecture`** ([`Challenge.lean`](Challenge.lean)):
   Existential refutation of Pestov's conjecture combining (1)–(3) for a topological group `G : Type`.

## Scope and Definition Notes

- **Precompactness**: `Precompact G` is stated directly as finite covering by left translates of identity neighborhoods (total boundedness in the left uniformity). Standard equivalences with compact completion (Bartošová–Zucker 2019, p. 3), right precompactness, and non-compactness for locally compact Hausdorff groups are outside the formal declarations.
- **Universe levels**: In `tree_canonical_iso` and `counterexample_to_pestov_conjecture`, the hypothesis `Action.UniversalMinimal.{0} b` quantifies over compact Hausdorff minimal test flows in `Type 0`. Because `tree_has_greatest_ambit_and_universal_minimal_flow` supplies a `Type 0` minimal `Tree`-flow universal at every universe level `v`, for `Tree` this `Type 0` hypothesis is equivalent to `Action.UniversalMinimal.{v} b` at any universe `v`.
- **Expository remarks not formalized**: Two expository remarks from `hexagon:2612.03748v1`—Corollary 1.2 (point separation of $S(G)$ by minimal flows via Pestov 1998, Corollary 11.3) and Remark 1.3 (graph-theoretic identification of `Tree` with the full automorphism group of the unrooted binary canopy tree)—as well as Remark 1.4 (Polishness) are not stated as separate compared Lean declarations.
- **Relation to prior literature**: Pestov's conjecture was confirmed for $\mathbb{Z}$ by Glasner–Weiss (1983), for $S_\infty$ and several Fraïssé automorphism groups by Bartošová–Zucker (2019), and for all infinite discrete groups by Glasner–Tsankov–Weiss–Zucker (2021; see also Bernshteyn 2020). This repository does not claim exhaustive verification of global mathematical priority across all literature.

## Module and Declaration Index

| File | Lines | Key Declarations |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 238 | Verbatim specification definitions (`Precompact`, `Action`, `Action.Hom`, `Action.IsMinimal`, `Action.Greatest`, `Action.UniversalMinimal`, `Action.Envelope`, `Action.embed`, `Action.envelopeAction`, `Canonical`, `Vertex`, `treeGroup`, `Tree`, `coord`) and the 4 compared theorems (`by sorry`) |
| [`Solution.lean`](Solution.lean) | 9 | Comparator solution entry point (`public import PestovCounterexample`) |
| [`PestovCounterexample.lean`](PestovCounterexample.lean) | 74 | Proofs of the 4 compared theorems (`tree_topological_properties`, `tree_has_greatest_ambit_and_universal_minimal_flow`, `tree_canonical_iso`, `counterexample_to_pestov_conjecture`) |
| [`PestovCounterexample/ChallengeDefs.lean`](PestovCounterexample/ChallengeDefs.lean) | 154 | Verbatim definitions shared across internal proof modules |
| [`PestovCounterexample/Dynamics.lean`](PestovCounterexample/Dynamics.lean) | 46 | `hom_of_dense`, `onto_of_dense` |
| [`PestovCounterexample/Envelope.lean`](PestovCounterexample/Envelope.lean) | 48 | `embed_dense`, `embed_one`, `embed_mul`, `orbit_embed`, `envelope_ambit` |
| [`PestovCounterexample/Minimal.lean`](PestovCounterexample/Minimal.lean) | 93 | `Invariant`, `restrict`, `minimal_subflow`, `universal_subflow` |
| [`PestovCounterexample/Graph.lean`](PestovCounterexample/Graph.lean) | 55 | `graph`, `visit`, `extend_graph` |
| [`PestovCounterexample/Tree.lean`](PestovCounterexample/Tree.lean) | 95 | `coord_embedding`, `stabilizer_basis`, `T2Space Tree`, `IsTopologicalGroup Tree` |
| [`PestovCounterexample/Stabilizer.lean`](PestovCounterexample/Stabilizer.lean) | 111 | `fixLeaf`, `image_bound`, `compact_stabilizer`, `LocallyCompactSpace Tree`, `SecondCountableTopology Tree` |
| [`PestovCounterexample/Ordering.lean`](PestovCounterexample/Ordering.lean) | 110 | `Orders`, `label`, `child`, `label_unique`, `pull`, `label_pull`, `pull_continuous` |
| [`PestovCounterexample/Matching.lean`](PestovCounterexample/Matching.lean) | 59 | `liftLayer`, `matching`, `matching_spec`, `pull_dense` |
| [`PestovCounterexample/Nonprecompact.lean`](PestovCounterexample/Nonprecompact.lean) | 83 | `leaf_unbounded`, `not_precompact`, `not_discrete` |
| [`PestovCounterexample/Coding.lean`](PestovCounterexample/Coding.lean) | 108 | `base`, `flipAt`, `readAt`, `readAt_spec`, `Tracks`, `triangle`, `copy_tuple`, `copy_near` |
| [`PestovCounterexample/Greatest.lean`](PestovCounterexample/Greatest.lean) | 61 | `graph_unique`, `greatest_of_readout` |
| [`PestovCounterexample/Readout.lean`](PestovCounterexample/Readout.lean) | 65 | `ordering`, `ordering_minimal`, `envelope_of_factor`, `ordering_greatest`, `universal_greatest` |
| [`PestovCounterexample/Isomorphism.lean`](PestovCounterexample/Isomorphism.lean) | 59 | `on_orbit`, `canonical_iso` |
| [`PestovCounterexample/Counterexample.lean`](PestovCounterexample/Counterexample.lean) | 62 | `pestov_counterexample` |

## Building and Verification

Requires Lean `v4.35.0` (pinned in [`lean-toolchain`](lean-toolchain)) and Mathlib `v4.35.0` (pinned in [`lake-manifest.json`](lake-manifest.json)).

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

All four compared theorems depend exclusively on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` outside `Challenge.lean`, zero `native_decide`, and zero `_private` constants exported by `Challenge`.

## References

- **Companion preprint**: T. Tanaka, *A Counterexample to Pestov's Conjecture via the Automorphism Group of the Binary Canopy Tree*, Hexagon preprint [`hexagon:2612.03748v1`](https://hexagonmath.org/2612.03748v1) (2026).
- V. G. Pestov, *Some universal constructions in abstract topological dynamics*, Contemp. Math. **215** (1998), 83–99, [doi:10.1090/conm/215/02932](https://doi.org/10.1090/conm/215/02932).
- V. G. Pestov, *On free actions, minimal flows, and a problem by Ellis*, Trans. Amer. Math. Soc. **350** (1998), no. 10, 4149–4165, [doi:10.1090/S0002-9947-98-02329-0](https://doi.org/10.1090/S0002-9947-98-02329-0).
- D. Bartošová and A. Zucker, *Fraïssé structures and a conjecture of Furstenberg*, Comment. Math. Univ. Carolin. **60** (2019), no. 1, 1–24, [doi:10.14712/1213-7243.2015.276](https://doi.org/10.14712/1213-7243.2015.276).
- E. Glasner, T. Tsankov, B. Weiss, and A. Zucker, *Bernoulli disjointness*, Duke Math. J. **170** (2021), no. 4, 615–651, [doi:10.1215/00127094-2020-0093](https://doi.org/10.1215/00127094-2020-0093).
- A. Bernshteyn, *A short proof of Bernoulli disjointness via the local lemma*, Proc. Amer. Math. Soc. **148** (2020), no. 12, 5235–5240, [doi:10.1090/proc/15151](https://doi.org/10.1090/proc/15151).
- E. Glasner and B. Weiss, *Interpolation sets for subalgebras of $\ell^\infty(\mathbb{Z})$*, Israel J. Math. **44** (1983), no. 4, 345–360, [doi:10.1007/BF02761993](https://doi.org/10.1007/BF02761993).
- A. S. Kechris, V. G. Pestov, and S. Todorcevic, *Fraïssé limits, Ramsey theory, and topological dynamics of automorphism groups*, Geom. Funct. Anal. **15** (2005), no. 1, 106–189, [doi:10.1007/s00039-005-0503-1](https://doi.org/10.1007/s00039-005-0503-1).
- R. B. Brook, *A construction of the greatest ambit*, Math. Systems Theory **4** (1970), no. 2, 243–248, [doi:10.1007/BF01691107](https://doi.org/10.1007/BF01691107).
- P. Samuel, *Ultrafilters and compactification of uniform spaces*, Trans. Amer. Math. Soc. **64** (1948), no. 1, 100–132, [doi:10.1090/S0002-9947-1948-0025717-6](https://doi.org/10.1090/S0002-9947-1948-0025717-6).
- H. Furstenberg, *Disjointness in ergodic theory, minimal sets, and a problem in Diophantine approximation*, Math. Systems Theory **1** (1967), no. 1, 1–49, [doi:10.1007/BF01692494](https://doi.org/10.1007/BF01692494).
- R. Ellis, *Lectures on Topological Dynamics*, W. A. Benjamin, New York, 1969.

## Authorship, AI Disclosure, and License

- **Human sponsor and maintainer**: Toru Tanaka ([ORCID 0009-0000-1892-9641](https://orcid.org/0009-0000-1892-9641)).
- **AI disclosure**: AI systems (OpenAI Codex, Google Gemini, and Anthropic Claude) materially contributed across proof discovery, Lean 4 formalization, standalone packaging, and pre-submission auditing under human supervision. No independent human mathematical peer review has been completed; verification rests on Lean 4.35.0 kernel checking and Palomar Comparator.
- **License**: Released under the MIT License; see [`LICENSE`](LICENSE).
