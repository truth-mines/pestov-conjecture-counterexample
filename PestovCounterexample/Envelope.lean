/-
Copyright (c) 2026 Toru Tanaka. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/

module

public import PestovCounterexample.Dynamics

/-! # Lemmas for the enveloping ambit of a compact flow -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace PestovCounterexample

variable {G X Y : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y]

namespace Action

variable (a : Action G X)

theorem embed_dense : DenseRange a.embed := by
  intro p
  apply closure_subtype.mpr
  refine closure_mono ?_ p.property
  rintro _ ⟨g, rfl⟩
  exact ⟨a.embed g, Set.mem_range_self g, rfl⟩

theorem embed_one : (a.embed 1).val = id := funext a.unit

theorem embed_mul (g h : G) :
    a.envelopeAction.act (a.embed g) h = a.embed (g * h) :=
  Subtype.ext (funext fun x => (a.mul x g h).symm)

theorem orbit_embed (g : G) : a.envelopeAction.act (a.embed 1) g = a.embed g := by
  rw [embed_mul, one_mul]

theorem envelope_ambit : DenseRange (a.envelopeAction.act (a.embed 1)) := by
  rw [funext a.orbit_embed]
  exact a.embed_dense

end Action

end PestovCounterexample
