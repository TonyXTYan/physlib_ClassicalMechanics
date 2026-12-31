# physlib_ClassicalMechanics

Lean 4 extensions for classical mechanics, building on Physlib.

> **Status:** The first results cover particle systems, the inverted oscillator and coupled oscillators. The shared repository, UI, documentation and build architecture of PhysicsKits and PhysLib Extensions is being reorganized, so more structure waits until the shared conventions settle.

**Look a result up** in the [plain-text reference](docs/README.md), which gives every statement with all of its
hypotheses, or search the [list of declarations](docs/declarations.tsv).

The [documentation website](https://tonyxtyan.github.io/physlib_ClassicalMechanics/) is made from the same
compiled library when `main` changes.

## Planned scope

- Inventory existing Physlib and PhyslibAlpha definitions and theorems
- Formalize genuinely missing results used by CMKit
- Document exact hypotheses, proof dependencies and numerical verification boundaries

A candidate further result is the nonlinear pendulum trajectory/period correspondence, subject to checking current upstream work.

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
| A bounded control can take an inverted oscillator to its stable line in finite time exactly when `∣G₀∣ < B`. The least time is `−log(1 − ∣G₀∣/B)/a`. | [`Inverted.capture_iff`, `Inverted.least_captureTime`](PhyslibClassicalMechanics/Oscillators/Inverted.lean) | Positive growth rate and force limit. The reduced trajectory is continuous on the closed interval and obeys the controlled differential equation at every interior point. |
| For two damped oscillators the strict quartic Hurwitz inequalities reduce to one interval for the product of the cross couplings. A purely imaginary pair occurs at the lower end and a zero root at the upper end. | [`Coupled.determinant`, `hurwitz_iff`, `imaginary_pair`, `zero_root`](PhyslibClassicalMechanics/Oscillators/Coupled.lean) | Positive diagonal stiffnesses and damping rates, real instantaneous position coupling. The general Routh–Hurwitz theorem connecting the inequalities with decay is taken from outside this library. |

### Inverted oscillator

For unit mass, use `x″ = a²x − F` with `a > 0` in inverse seconds and `∣F∣ ≤ M` in metres per second squared.
The growing coordinate `G = (x + x′/a)/2` and bound `B = M/(2a²)` are lengths. The projection
theorems give `G′ = aG − u` and `∣u∣ ≤ aB` with `u = F/(2a)`. The control may vary with time.

The proof bounds `exp(−at)(G − B)` by differentiating it and applies the same argument after reflection.
Full opposition attains the least time in the reduced equation. At the edge it can only hold the growing
coordinate fixed. Beyond the edge even full opposition leaves exponential growth. The file checks a
zero start and a start at half the threshold. The target is the stable line `G = 0`. The proof leaves
the decaying coordinate free and puts no bound on earlier displacement. The
[CMKit lab](https://github.com/TonyXTYan/CMKit/blob/main/docs/inverted-oscillator.md)
illustrates the distinction and checks numerical trajectories separately.

### Coupled oscillators

For `x″ + 2g x′ + a x + b y = 0` and `y″ + 2h y′ + c x + d y = 0`, set
`Ω² = (g d + h a)/(g + h)`. The interval is

    −g h [((a − d)/(g + h))² + 4 Ω²] < b c < a d.

With time in seconds and both displacements in metres, the two damping rates are in s⁻¹,
the four stiffnesses per unit mass in s⁻² and the bounds in s⁻⁴. In particular, for
`a = 1`, `d = 4`, `g = 1/2` and `h = 1` the interval is `(−6, 4)`. The proof includes
an example with `b = 1` and `c = −3`.

## Build

Lean and Mathlib are pinned to v4.36.0 and Physlib to one commit, as in the other `physlib_*` libraries.

```sh
lake exe cache get                      # prebuilt Mathlib
lake build
lake env lean scripts/CheckAxioms.lean  # no sorry, standard axioms only
```

After a change to a statement or a docstring, run `lake env lean --run scripts/AgentDocs.lean` and commit `docs/`.

## Related projects

- [PhysicsKits](https://github.com/TonyXTYan/PhysicsKits)
- [PhysLib Extensions](https://github.com/TonyXTYan/physlib_Extensions)
- [PhysLib](https://github.com/leanprover-community/physlib)
- [CMKit](https://github.com/TonyXTYan/CMKit), the companion kit for teaching and simulation
- [physlib_MathematicalPhysics](https://github.com/TonyXTYan/physlib_MathematicalPhysics), for mathematics that several
  fields of physics share

Notes for contributors: [CONTRIBUTING.md](CONTRIBUTING.md). Still to be decided:
[open questions](.ai/memory/project_open-questions.md). Released under the [Apache 2.0 licence](LICENSE).
