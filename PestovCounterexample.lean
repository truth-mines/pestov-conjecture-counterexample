/-
Copyright (c) 2026 Toru Tanaka. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/

module

public import PestovCounterexample.ChallengeDefs
public import PestovCounterexample.Counterexample

/-!
# Proof of the Compared Theorems for Pestov's Conjecture Counterexample

Exports the four compared theorems matching `Challenge.lean` directly from the verified
`PestovCounterexample` development.
-/

@[expose] public noncomputable section

namespace PestovCounterexample

universe u v w

theorem tree_topological_properties :
    IsTopologicalGroup Tree ∧ T2Space Tree ∧ LocallyCompactSpace Tree ∧
    SecondCountableTopology Tree ∧ ¬ DiscreteTopology Tree ∧ ¬ Precompact Tree :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, not_discrete, not_precompact⟩

theorem tree_has_greatest_ambit_and_universal_minimal_flow :
    (∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S)
        (a : Action Tree S) (s : S), Action.Greatest.{v} a s) ∧
    (∃ (M : Type) (_ : TopologicalSpace M) (_ : CompactSpace M) (_ : T2Space M)
        (b : Action Tree M), Action.UniversalMinimal.{v} b) := by
  obtain ⟨_, _, _, _, _, _, _, _, hG, M, _, _, b, hU, _⟩ := pestov_counterexample.{v}
  exact ⟨⟨ordering.Envelope, inferInstance, inferInstance, inferInstance,
      ordering.envelopeAction, ordering.embed 1, hG⟩,
    ⟨↥M, inferInstance, inferInstance, inferInstance, b, hU⟩⟩

theorem tree_canonical_iso {X : Type u} {Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {a : Action Tree X} {s : X} (ha : Action.Greatest.{w} a s)
    {b : Action Tree Y} (hb : Action.UniversalMinimal.{0} b) :
    ∃ e : X ≃ₜ b.Envelope,
      Canonical a s b e ∧
      (∀ g : Tree, e (a.act s g) = b.embed g) ∧
      ∀ F : X → b.Envelope, Canonical a s b F → F = e := by
  obtain ⟨e, he, huniq⟩ := canonical_iso.{u, w} ha hb
  exact ⟨e, he, on_orbit he, huniq⟩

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
            ∀ F : X → b.Envelope, Canonical a s b F → F = e) := by
  have htop := tree_topological_properties
  have hex := tree_has_greatest_ambit_and_universal_minimal_flow.{v}
  exact ⟨Tree, inferInstance, inferInstance,
    htop.1, htop.2.1, htop.2.2.1, htop.2.2.2.1, htop.2.2.2.2.1, htop.2.2.2.2.2,
    hex.1, hex.2, fun ha hb => tree_canonical_iso.{u, w} ha hb⟩

end PestovCounterexample
