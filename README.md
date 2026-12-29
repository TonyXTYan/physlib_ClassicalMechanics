# physlib_ClassicalMechanics

Lean 4 extensions for classical mechanics, building on Physlib.

> **Status:** Just started. One small result shows that the build works. The shared repository, UI, documentation and build architecture of PhysicsKits and PhysLib Extensions is being reorganized, so more structure waits until the shared conventions settle.

## Planned scope

- Inventory existing Physlib and PhyslibAlpha definitions and theorems
- Formalize genuinely missing results used by CMKit
- Document exact hypotheses, proof dependencies and numerical verification boundaries

A candidate first result is the nonlinear pendulum trajectory/period correspondence, subject to checking current upstream work.

## What Physlib already has

At the revision used here, Physlib covers
[systems of Newtonian particles, Lagrangian and Hamiltonian mechanics, oscillators, pendulums, rigid bodies and waves](https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/ClassicalMechanics).
It [states the elliptic-integral formula](https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3/Physlib/ClassicalMechanics/Pendulum/SimplePendulum/PeriodFormula.lean)
for the period of a simple pendulum and leaves open that a pendulum released from rest has that period, which is the
candidate named above.
PhyslibAlpha, its area for newer work, adds
[central forces, moment maps and orbital transfers](https://github.com/TonyXTYan/physlib/tree/9e41c325e7102c87ca15c8f293f622672c34a3e3/PhyslibAlpha/ClassicalMechanics), among others.
This library uses those definitions and results, and is for what they don't cover yet.

## What is proved

| Result | Lean | Conditions |
| --- | --- | --- |
| The kinetic energy of a system of particles is at least `M‖V‖²/2`, with `M` the total mass and `V` the velocity of the centre of mass. | `centerOfMass_kineticEnergy_le` (`Particles/KineticEnergy`) | Any `NewtonianSystem` of Physlib, at any time. A corollary of Physlib's split of the kinetic energy. |

## Build

Lean and Mathlib are pinned to v4.36.0 and Physlib to one commit, as in the other `physlib_*` libraries.

```sh
lake exe cache get                      # prebuilt Mathlib
lake build
lake env lean scripts/CheckAxioms.lean  # no sorry, standard axioms only
```

## Related projects

- [PhysicsKits](https://github.com/TonyXTYan/PhysicsKits)
- [PhysLib Extensions](https://github.com/TonyXTYan/physlib_Extensions)
- [PhysLib](https://github.com/leanprover-community/physlib)
- [CMKit](https://github.com/TonyXTYan/CMKit), the companion kit for teaching and simulation
- [physlib_MathematicalPhysics](https://github.com/TonyXTYan/physlib_MathematicalPhysics), for mathematics that several
  fields of physics share

Notes for contributors: [docs/contributing.md](docs/contributing.md). Still to be decided:
[open questions](.ai/memory/project_open-questions.md). Released under the [Apache 2.0 licence](LICENSE).
