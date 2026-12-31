# Catching an inverted oscillator

Module `PhyslibClassicalMechanics.Oscillators.Inverted`, source [`PhyslibClassicalMechanics/Oscillators/Inverted.lean`](../../../PhyslibClassicalMechanics/Oscillators/Inverted.lean).

For a unit mass, write `x'' = a² x − F` with `a > 0` in inverse seconds and control
acceleration `−F` in metres per second squared. The growing coordinate `G = (x + v/a)/2`
obeys `G' = a G − u`, where `u = F/(2a)`. Both `G` and the threshold `B = Fmax/(2a²)`
are lengths. Reaching `G = 0` means reaching the stable line, with no constraint on
the other coordinate or on earlier excursions of the position.

The comparison uses the mean value theorem on an integrating factor, so continuity
through the endpoints and the pointwise differential equation in the interior suffice.

### `PhyslibClassicalMechanics.Inverted.growing_derivative`

Project the position and velocity equations onto the growing coordinate.

```lean
theorem PhyslibClassicalMechanics.Inverted.growing_derivative {a t : ℝ} {x v : ℝ → ℝ} {F : ℝ} (ha : 0 < a)
  (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (a ^ 2 * x t - F) t) :
  HasDerivAt (fun s => (x s + v s / a) / 2) (a * ((x t + v t / a) / 2) - F / (2 * a)) t
```

Hypotheses:

- `ha : 0 < a`
- `hx : HasDerivAt x (v t) t`
- `hv : HasDerivAt v (a ^ 2 * x t - F) t`

### `PhyslibClassicalMechanics.Inverted.control_bound`

Convert an absolute acceleration limit to the bound on the reduced control.

```lean
theorem PhyslibClassicalMechanics.Inverted.control_bound {a F M : ℝ} (ha : 0 < a) (hF : |F| ≤ M) :
  |F / (2 * a)| ≤ a * (M / (2 * a ^ 2))
```

Hypotheses:

- `ha : 0 < a`
- `hF : |F| ≤ M`

### `PhyslibClassicalMechanics.Inverted.Arc`

A controlled arc through time `t`. The input may vary with time.
Only the growing coordinate of the motion is prescribed.

```lean
structure PhyslibClassicalMechanics.Inverted.Arc (a B t : ℝ) (G u : ℝ → ℝ) : Prop
```

Definition:

```lean
structure Arc (a B t : ℝ) (G u : ℝ → ℝ) : Prop where
  time : 0 ≤ t
  continuous : ContinuousOn G (Icc 0 t)
  equation : ∀ s ∈ Ioo 0 t, HasDerivAt G (a * G s - u s) s
  bound : ∀ s ∈ Ioo 0 t, |u s| ≤ a * B
```

### `PhyslibClassicalMechanics.Inverted.Arc.reflect`

Reflection covers the opposite side of the stable line.

```lean
theorem PhyslibClassicalMechanics.Inverted.Arc.reflect {a B t : ℝ} {G u : ℝ → ℝ}
  (h : PhyslibClassicalMechanics.Inverted.Arc a B t G u) :
  PhyslibClassicalMechanics.Inverted.Arc a B t (-G) (-u)
```

Hypotheses:

- `h : PhyslibClassicalMechanics.Inverted.Arc a B t G u`

### `PhyslibClassicalMechanics.Inverted.Arc.comparison`

Maximum opposition minimises the growing coordinate for a positive launch.

```lean
theorem PhyslibClassicalMechanics.Inverted.Arc.comparison {a B t : ℝ} {G u : ℝ → ℝ}
  (h : PhyslibClassicalMechanics.Inverted.Arc a B t G u) : G 0 - B ≤ Real.exp (-(a * t)) * (G t - B)
```

Hypotheses:

- `h : PhyslibClassicalMechanics.Inverted.Arc a B t G u`

### `PhyslibClassicalMechanics.Inverted.Arc.distance`

The excess distance outside the strip grows at least exponentially.
At the boundary the absolute coordinate can never drop below `B`.

```lean
theorem PhyslibClassicalMechanics.Inverted.Arc.distance {a B t : ℝ} {G u : ℝ → ℝ}
  (h : PhyslibClassicalMechanics.Inverted.Arc a B t G u) :
  |G 0| - B ≤ Real.exp (-(a * t)) * (|G t| - B)
```

Hypotheses:

- `h : PhyslibClassicalMechanics.Inverted.Arc a B t G u`

### `PhyslibClassicalMechanics.Inverted.Arc.outside`

No admissible input takes a launch on or beyond the edge into the open strip.

```lean
theorem PhyslibClassicalMechanics.Inverted.Arc.outside {a B t : ℝ} {G u : ℝ → ℝ}
  (h : PhyslibClassicalMechanics.Inverted.Arc a B t G u) (hg : B ≤ |G 0|) : B ≤ |G t|
```

Hypotheses:

- `h : PhyslibClassicalMechanics.Inverted.Arc a B t G u`
- `hg : B ≤ |G 0|`

### `PhyslibClassicalMechanics.Inverted.brake`

Full positive control. At the positive edge this is the constant path `B`.

```lean
def PhyslibClassicalMechanics.Inverted.brake (a B g s : ℝ) : ℝ
```

Definition:

```lean
def brake (a B g s : ℝ) : ℝ := B + (g-B) * exp (a*s)
```

### `PhyslibClassicalMechanics.Inverted.brake_arc`

```lean
theorem PhyslibClassicalMechanics.Inverted.brake_arc {a B t : ℝ} (ha : 0 < a) (hB : 0 < B) (ht : 0 ≤ t)
  (g : ℝ) :
  PhyslibClassicalMechanics.Inverted.Arc a B t (PhyslibClassicalMechanics.Inverted.brake a B g)
    fun x => a * B
```

Hypotheses:

- `ha : 0 < a`
- `hB : 0 < B`
- `ht : 0 ≤ t`

### `PhyslibClassicalMechanics.Inverted.brake_boundary`

```lean
theorem PhyslibClassicalMechanics.Inverted.brake_boundary (a B s : ℝ) :
  PhyslibClassicalMechanics.Inverted.brake a B B s = B
```

### `PhyslibClassicalMechanics.Inverted.captureTimes`

All non-negative durations for which some admissible control reaches the stable line.

```lean
def PhyslibClassicalMechanics.Inverted.captureTimes (a B g : ℝ) : Set ℝ
```

Definition:

```lean
def captureTimes (a B g : ℝ) : Set ℝ :=
  {t | ∃ G u : ℝ → ℝ, Arc a B t G u ∧ G 0 = g ∧ G t = 0}
```

### `PhyslibClassicalMechanics.Inverted.finite_bound`

An arrival at time `t` imposes a sharper limit than the infinite-time threshold.

```lean
theorem PhyslibClassicalMechanics.Inverted.finite_bound {a B g t : ℝ}
  (ht : t ∈ PhyslibClassicalMechanics.Inverted.captureTimes a B g) :
  |g| ≤ B * (1 - Real.exp (-(a * t)))
```

Hypotheses:

- `ht : t ∈ PhyslibClassicalMechanics.Inverted.captureTimes a B g`

### `PhyslibClassicalMechanics.Inverted.captureTime`

The expression represents a physical time only in the open strip.

```lean
def PhyslibClassicalMechanics.Inverted.captureTime (a B g : ℝ) : ℝ
```

Definition:

```lean
def captureTime (a B g : ℝ) : ℝ := -log (1 - |g|/B) / a
```

### `PhyslibClassicalMechanics.Inverted.least_captureTime`

Fastest possible arrival. Full opposition attains this time on either side.

```lean
theorem PhyslibClassicalMechanics.Inverted.least_captureTime {a B g : ℝ} (ha : 0 < a) (hB : 0 < B)
  (hg : |g| < B) :
  IsLeast (PhyslibClassicalMechanics.Inverted.captureTimes a B g)
    (PhyslibClassicalMechanics.Inverted.captureTime a B g)
```

Hypotheses:

- `ha : 0 < a`
- `hB : 0 < B`
- `hg : |g| < B`

### `PhyslibClassicalMechanics.Inverted.capture_iff`

A finite arrival exists exactly for launches strictly inside the strip.

```lean
theorem PhyslibClassicalMechanics.Inverted.capture_iff {a B g : ℝ} (ha : 0 < a) (hB : 0 < B) :
  (PhyslibClassicalMechanics.Inverted.captureTimes a B g).Nonempty ↔ |g| < B
```

Hypotheses:

- `ha : 0 < a`
- `hB : 0 < B`

### `PhyslibClassicalMechanics.Inverted.captureTime_zero`

```lean
theorem PhyslibClassicalMechanics.Inverted.captureTime_zero (a B : ℝ) :
  PhyslibClassicalMechanics.Inverted.captureTime a B 0 = 0
```

### `PhyslibClassicalMechanics.Inverted.captureTime_half`

```lean
theorem PhyslibClassicalMechanics.Inverted.captureTime_half {B : ℝ} (a : ℝ) (hB : 0 < B) :
  PhyslibClassicalMechanics.Inverted.captureTime a B (B / 2) = Real.log 2 / a
```

Hypotheses:

- `hB : 0 < B`
