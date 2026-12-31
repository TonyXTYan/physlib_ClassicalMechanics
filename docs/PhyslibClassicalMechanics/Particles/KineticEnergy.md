# Kinetic energy of a system of particles

Module `PhyslibClassicalMechanics.Particles.KineticEnergy`, source [`PhyslibClassicalMechanics/Particles/KineticEnergy.lean`](../../../PhyslibClassicalMechanics/Particles/KineticEnergy.lean).

Physlib splits the kinetic energy of a `NewtonianSystem` into the part of the centre of mass and the
part of the motion relative to it. The second part is a sum of squares, so the first is a lower bound.

### `PhyslibClassicalMechanics.centerOfMass_kineticEnergy_le`

The kinetic energy of a system of particles is at least `M ‖V‖² / 2`, with `M` the total mass and
`V` the velocity of the centre of mass. No condition on the forces is needed.

```lean
theorem PhyslibClassicalMechanics.centerOfMass_kineticEnergy_le {d : ℕ}
  (S : ClassicalMechanics.PointParticle.NewtonianSystem d) (t : ℝ) :
  S.mass * ‖deriv S.centerOfMass t‖ ^ 2 / 2 ≤ S.kineticEnergy t
```
