/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Physlib.ClassicalMechanics.PointParticle.NewtonianSystem.KineticEnergy

/-!
# Kinetic energy of a system of particles

Physlib splits the kinetic energy of a `NewtonianSystem` into the part of the centre of mass and the
part of the motion relative to it. The second part is a sum of squares, so the first is a lower bound.
-/

namespace PhyslibClassicalMechanics

open ClassicalMechanics.PointParticle

/-- The kinetic energy of a system of particles is at least `M ‖V‖² / 2`, with `M` the total mass and
`V` the velocity of the centre of mass. No condition on the forces is needed. -/
theorem centerOfMass_kineticEnergy_le {d : ℕ} (S : NewtonianSystem d) (t : ℝ) :
    S.mass * ‖deriv S.centerOfMass t‖ ^ 2 / 2 ≤ S.kineticEnergy t := by
  have h : S.kineticEnergy t = S.mass * ‖deriv S.centerOfMass t‖ ^ 2 / 2 +
      ∑ p : S.Particle, p.mass.val * ‖p.velocity t - deriv S.centerOfMass t‖ ^ 2 / 2 :=
    S.kineticEnergy_eq_centerOfMass_add_relative t
  rw [h]
  exact le_add_of_nonneg_right <| Finset.sum_nonneg fun p _ =>
    div_nonneg (mul_nonneg p.mass.property.le (sq_nonneg _)) zero_le_two

end PhyslibClassicalMechanics
