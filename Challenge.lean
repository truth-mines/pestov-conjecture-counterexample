/-
Copyright (c) 2026 Toru Tanaka. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.Order
public import Mathlib.Topology.Separation.Hausdorff

/-!
# A Counterexample to Pestov's Conjecture via the Automorphism Group of the Binary Canopy Tree

Pestov conjectured (*Some universal constructions in abstract topological dynamics*, Contemp. Math.
**215**, 1998, Conjecture 11.5; see also Bartošová–Zucker, *Comment. Math. Univ. Carolin.* **60**,
2019, Conjecture 1.1) that for a Hausdorff topological group `G`, the canonical morphism of pointed
right `G`-flows `S(G) → E(M(G))` from the greatest ambit to the enveloping ambit of the universal
minimal flow is an isomorphism if and only if `G` is precompact.

This challenge specifies the textbook notions of precompactness (left-uniformity total
boundedness), continuous right `G`-flows, greatest `G`-ambits, universal minimal flows, enveloping
ambits, canonical pointed morphisms, and the level-preserving automorphism group `Tree` of the
binary canopy tree (`ℕ × ℕ` with parent `(n, k) ↦ (n + 1, k / 2)` under pointwise convergence),
and states four theorems refuting Pestov's conjecture:

1. `tree_topological_properties`: `Tree` is a Hausdorff, locally compact, second countable,
   non-discrete, non-precompact topological group.
2. `tree_has_greatest_ambit_and_universal_minimal_flow`: `Tree` admits a compact Hausdorff
   greatest `Tree`-ambit and a compact Hausdorff universal minimal flow (universal at any
   universe level `v`).
3. `tree_canonical_iso`: for every compact Hausdorff greatest `Tree`-ambit `(X, s)` and every
   compact Hausdorff universal minimal flow `(Y, b)`, there exists a unique canonical morphism
   `e : X → b.Envelope`, which is a homeomorphism `X ≃ₜ b.Envelope` satisfying
   `e (a.act s g) = b.embed g` for all `g : Tree`.
4. `counterexample_to_pestov_conjecture`: pure existential formulation combining (1)–(3) for a
   topological group `G`.

## Scope and Definition Notes

- Following Bartošová–Zucker (2019, pp. 1–3), `G`-flows are continuous right actions `X × G → X`.
- `Precompact G` is defined directly by finite coverings by left translates of identity
  neighborhoods (`∀ U ∈ 𝓝 1, ∃ F : Finset G, (F : Set G) * U = Set.univ`), i.e. total
  boundedness in the left uniformity.
- In `tree_canonical_iso` and `counterexample_to_pestov_conjecture`, the hypothesis
  `Action.UniversalMinimal.{0} b` quantifies over `Type 0` compact Hausdorff minimal test flows
  (which is implied by `Action.UniversalMinimal.{v} b` at any universe `v`, and for `Tree`
  coincides with it because `Tree` admits a `Type 0` minimal flow universal at every level `v`).
- Two expository remarks from the companion preprint `hexagon:2612.03748v1` (the graph-theoretic
  identification of `Tree` with the full automorphism group of the unrooted canopy tree, and the
  corollary on point separation of `S(G)` by minimal flows via Pestov 1998, Corollary 11.3) are
  not stated as separate compared Lean declarations.
-/

@[expose] public noncomputable section

open scoped Classical Pointwise
open Finset Set Filter Topology

namespace PestovCounterexample

universe u v w

/-- Precompactness expressed by finite coverings by left translates of identity neighborhoods
(total boundedness in the left uniformity of a topological group). -/
def Precompact (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ F : Finset G, (F : Set G) * U = Set.univ

/-- A continuous right action of a topological group `G` on a topological space `X`. -/
structure Action (G X : Type*) [Group G] [TopologicalSpace G] [TopologicalSpace X] where
  act : X → G → X
  unit : ∀ x, act x 1 = x
  mul : ∀ x g h, act x (g * h) = act (act x g) h
  cont : Continuous (fun p : X × G => act p.1 p.2)

namespace Action

variable {G X Y : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous `G`-equivariant map between right `G`-flows. -/
def Hom (a : Action G X) (b : Action G Y) (f : X → Y) : Prop :=
  Continuous f ∧ ∀ x g, f (a.act x g) = b.act (f x) g

/-- A `G`-flow is minimal if it is nonempty and every orbit is dense. -/
def IsMinimal (a : Action G X) : Prop :=
  Nonempty X ∧ ∀ x : X, DenseRange (a.act x)

/-- A distinguished point `s : X` has dense orbit and maps continuously, equivariantly,
surjectively, and pointedly onto every compact Hausdorff `G`-ambit in `Type v`. -/
def Greatest (a : Action G X) (s : X) : Prop :=
  DenseRange (a.act s) ∧
  ∀ {Z : Type v} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (b : Action G Z) (z : Z), DenseRange (b.act z) →
      ∃ f : X → Z, a.Hom b f ∧ Function.Surjective f ∧ f s = z

/-- A minimal `G`-flow mapping continuously, equivariantly, and surjectively onto every compact
Hausdorff minimal `G`-flow in `Type v`. -/
def UniversalMinimal (a : Action G X) : Prop :=
  a.IsMinimal ∧
  ∀ {Z : Type v} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (b : Action G Z), b.IsMinimal →
      ∃ f : X → Z, a.Hom b f ∧ Function.Surjective f

variable (a : Action G X)

theorem cont_at_group (g : G) : Continuous fun x => a.act x g :=
  a.cont.comp (continuous_id.prodMk continuous_const)

/-- Right translation by `g`. -/
def shift (g : G) : X → X := fun x => a.act x g

/-- The enveloping ambit (enveloping semigroup) `E(X) = closure {ρ_g | g ∈ G} ⊆ X → X` equipped
with the subspace topology of pointwise convergence. -/
abbrev Envelope := ↥(closure (Set.range a.shift))

instance [CompactSpace X] : CompactSpace a.Envelope :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

/-- Canonical map sending `g : G` to its right-translation operator `ρ_g ∈ E(X)`. -/
def embed (g : G) : a.Envelope := ⟨a.shift g, subset_closure (Set.mem_range_self g)⟩

theorem post_mem (q : a.Envelope) (g : G) :
    (fun x => a.act (q.val x) g) ∈ closure (Set.range a.shift) := by
  let f : (X → X) → X → X := fun u x => a.act (u x) g
  have hc : Continuous f :=
    continuous_pi fun x => (a.cont_at_group g).comp (continuous_apply x)
  have he : f '' Set.range a.shift ⊆ Set.range a.shift := by
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨h * g, funext (fun x => a.mul x h g)⟩
  exact closure_mono he (image_closure_subset_closure_image hc ⟨q.val, q.property, rfl⟩)

/-- The canonical continuous right `G`-action on the enveloping ambit `E(X)`. -/
def envelopeAction : Action G a.Envelope where
  act q g := ⟨_, a.post_mem q g⟩
  unit q := Subtype.ext (funext fun x => a.unit (q.val x))
  mul q g h := Subtype.ext (funext fun x => a.mul (q.val x) g h)
  cont := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    have h₁ : Continuous fun p : a.Envelope × G => p.1.val :=
      continuous_subtype_val.comp continuous_fst
    exact a.cont.comp (((continuous_apply x).comp h₁).prodMk continuous_snd)

end Action

/-- A pointed morphism of right `G`-flows from `(X, s)` into the enveloping ambit
`(E(Y), embed 1)`. -/
def Canonical {G X Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y]
    (a : Action G X) (s : X) (b : Action G Y) (F : X → b.Envelope) : Prop :=
  a.Hom b.envelopeAction F ∧ F s = b.embed 1

/-- Vertices `(level, index)` of the binary canopy tree; leaves sit at level `0` and the parent
of `(n, k)` is `(n + 1, k / 2)`. -/
abbrev Vertex := ℕ × ℕ

/-- The subgroup of level-preserving automorphisms of the binary canopy tree. -/
def treeGroup : Subgroup (ℕ → Equiv.Perm ℕ) where
  carrier := {g | ∀ n k, g n k / 2 = g (n + 1) (k / 2)}
  one_mem' := by intro n k; rfl
  mul_mem' := by
    intro g h hg hh n k
    change g n (h n k) / 2 = g (n + 1) (h (n + 1) (k / 2))
    rw [hg, hh]
  inv_mem' := by
    intro g hg n k
    change (g n).symm k / 2 = (g (n + 1)).symm (k / 2)
    apply (g (n + 1)).injective
    rw [← hg, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The level-preserving automorphism group of the binary canopy tree. -/
abbrev Tree := ↥treeGroup

/-- Evaluation of a binary canopy tree automorphism at a vertex `(n, k)`. -/
def coord (g : Tree) (v : Vertex) : ℕ := g.val v.1 v.2

/-- The topology of pointwise convergence on the discrete vertex set `ℕ × ℕ`. -/
instance : TopologicalSpace Tree := TopologicalSpace.induced coord inferInstance

/-! ### Compared Theorems -/

/-- The binary canopy tree automorphism group `Tree` is Hausdorff, locally compact,
second countable, non-discrete, and non-precompact. -/
theorem tree_topological_properties :
    IsTopologicalGroup Tree ∧ T2Space Tree ∧ LocallyCompactSpace Tree ∧
    SecondCountableTopology Tree ∧ ¬ DiscreteTopology Tree ∧ ¬ Precompact Tree := by sorry

/-- `Tree` admits a compact Hausdorff greatest `Tree`-ambit and a compact Hausdorff universal
minimal flow (universal at any universe level `v`). -/
theorem tree_has_greatest_ambit_and_universal_minimal_flow :
    (∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
        (a : Action Tree S) (s : S), Action.Greatest.{v} a s) ∧
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : CompactSpace M) (_ : T2Space M)
        (b : Action Tree M), Action.UniversalMinimal.{v} b) := by sorry

/-- For every compact Hausdorff greatest `Tree`-ambit `(X, s)` and every compact Hausdorff
universal minimal flow `(Y, b)`, the unique canonical morphism `X → b.Envelope` is a
homeomorphism sending `a.act s g` to `b.embed g`. -/
theorem tree_canonical_iso {X : Type u} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {a : Action Tree X} {s : X} (ha : Action.Greatest.{w} a s)
    {b : Action Tree Y} (hb : Action.UniversalMinimal.{0} b) :
    ∃ e : X ≃ₜ b.Envelope,
      Canonical a s b e ∧
      (∀ g : Tree, e (a.act s g) = b.embed g) ∧
      ∀ F : X → b.Envelope, Canonical a s b F → F = e := by sorry

/-- Existential disproof of Pestov's conjecture: there exists a Hausdorff, locally compact,
second countable, non-discrete, non-precompact topological group `G` admitting a compact Hausdorff
greatest ambit and universal minimal flow for which every canonical morphism `S(G) → E(M(G))`
is uniquely determined and is a homeomorphism. -/
theorem counterexample_to_pestov_conjecture :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧ LocallyCompactSpace G ∧
      SecondCountableTopology G ∧ ¬ DiscreteTopology G ∧ ¬ Precompact G ∧
      (∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
          (a : Action G S) (s : S), Action.Greatest.{v} a s) ∧
      (∃ (M : Type) (_ : TopologicalSpace M) (_ : CompactSpace M) (_ : T2Space M)
          (b : Action G M), Action.UniversalMinimal.{v} b) ∧
      (∀ {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
          [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
          {a : Action G X} {s : X} {b : Action G Y},
          Action.Greatest.{w} a s → Action.UniversalMinimal.{0} b →
          ∃ e : X ≃ₜ b.Envelope,
            Canonical a s b e ∧
            (∀ g : G, e (a.act s g) = b.embed g) ∧
            ∀ F : X → b.Envelope, Canonical a s b F → F = e) := by sorry

end PestovCounterexample
