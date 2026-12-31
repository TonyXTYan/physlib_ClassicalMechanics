# Two damped oscillators with independent cross couplings

Module `PhyslibClassicalMechanics.Oscillators.Coupled`, source [`PhyslibClassicalMechanics/Oscillators/Coupled.lean`](../../../PhyslibClassicalMechanics/Oscillators/Coupled.lean).

In an inertial frame take two displacements in metres with
`x'' + 2g x' + a x + b y = 0`, `y'' + 2h y' + c x + d y = 0`.
The rates `g,h` have units s⁻¹ and the mass-normalised stiffnesses `a,b,c,d`
have units s⁻². The two cross couplings need not agree.

We compute the determinant for an exponential mode, reduce the quartic
Routh–Hurwitz inequalities to an open interval and exhibit imaginary-axis
roots at the two boundaries. The general Routh–Hurwitz theorem relating
the inequalities to decay is external to this calculation.

### `PhyslibClassicalMechanics.Coupled.dynamicMatrix`

The matrix multiplying the two mode amplitudes at exponent `z`.

```lean
def PhyslibClassicalMechanics.Coupled.dynamicMatrix (a b c d g h : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
def dynamicMatrix (a b c d g h : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z^2 + 2*g*z + a, (b : ℂ); (c : ℂ), z^2 + 2*h*z + d]
```

### `PhyslibClassicalMechanics.Coupled.determinant`

Coefficients of the monic quartic for the mode exponents.

```lean
theorem PhyslibClassicalMechanics.Coupled.determinant (a b c d g h : ℝ) (z : ℂ) :
  (PhyslibClassicalMechanics.Coupled.dynamicMatrix a b c d g h z).det =
    z ^ 4 + 2 * (↑g + ↑h) * z ^ 3 + (↑a + ↑d + 4 * ↑g * ↑h) * z ^ 2 + 2 * (↑g * ↑d + ↑h * ↑a) * z +
      ↑(a * d - b * c)
```

### `PhyslibClassicalMechanics.Coupled.omegaSq`

The squared angular frequency at the oscillatory boundary.

```lean
def PhyslibClassicalMechanics.Coupled.omegaSq (a d g h : ℝ) : ℝ
```

Definition:

```lean
def omegaSq (a d g h : ℝ) : ℝ := (g*d + h*a)/(g+h)
```

### `PhyslibClassicalMechanics.Coupled.lower`

The lower limit on the product `b*c`, in s⁻⁴.

```lean
def PhyslibClassicalMechanics.Coupled.lower (a d g h : ℝ) : ℝ
```

Definition:

```lean
def lower (a d g h : ℝ) : ℝ :=
  -(g*h) * (((a-d)/(g+h))^2 + 4 * omegaSq a d g h)
```

### `PhyslibClassicalMechanics.Coupled.Hurwitz`

The positive-coefficient form of the strict Routh–Hurwitz inequalities
for `z⁴ + A z³ + B z² + C z + D`.

```lean
def PhyslibClassicalMechanics.Coupled.Hurwitz (A B C D : ℝ) : Prop
```

Definition:

```lean
def Hurwitz (A B C D : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ C < A*B ∧ 0 < A*B*C - C^2 - A^2*D
```

### `PhyslibClassicalMechanics.Coupled.third_minor`

The last nontrivial Hurwitz determinant is linear in the coupling product.

```lean
theorem PhyslibClassicalMechanics.Coupled.third_minor {g h : ℝ} (hs : 0 < g + h) (a b c d : ℝ) :
  2 * (g + h) * (a + d + 4 * g * h) * (2 * (g * d + h * a)) - (2 * (g * d + h * a)) ^ 2 -
      (2 * (g + h)) ^ 2 * (a * d - b * c) =
    4 * (g + h) ^ 2 * (b * c - PhyslibClassicalMechanics.Coupled.lower a d g h)
```

Hypotheses:

- `hs : 0 < g + h`

### `PhyslibClassicalMechanics.Coupled.hurwitz_iff`

The two strict inequalities on the cross couplings, with either sign allowed.

```lean
theorem PhyslibClassicalMechanics.Coupled.hurwitz_iff {a d g h : ℝ} (ha : 0 < a) (hd : 0 < d) (hg : 0 < g)
  (hh : 0 < h) (b c : ℝ) :
  PhyslibClassicalMechanics.Coupled.Hurwitz (2 * (g + h)) (a + d + 4 * g * h) (2 * (g * d + h * a))
      (a * d - b * c) ↔
    PhyslibClassicalMechanics.Coupled.lower a d g h < b * c ∧ b * c < a * d
```

Hypotheses:

- `ha : 0 < a`
- `hd : 0 < d`
- `hg : 0 < g`
- `hh : 0 < h`

### `PhyslibClassicalMechanics.Coupled.zero_root`

At the upper limit the dynamic matrix is singular already at zero frequency.

```lean
theorem PhyslibClassicalMechanics.Coupled.zero_root {a b c d : ℝ} (hb : b * c = a * d) (g h : ℝ) :
  (PhyslibClassicalMechanics.Coupled.dynamicMatrix a b c d g h 0).det = 0
```

Hypotheses:

- `hb : b * c = a * d`

### `PhyslibClassicalMechanics.Coupled.imaginary_root`

Both choices of the sign of the angular frequency give a root.

```lean
theorem PhyslibClassicalMechanics.Coupled.imaginary_root {a b c d g h : ℝ} (hs : 0 < g + h)
  (hb : b * c = PhyslibClassicalMechanics.Coupled.lower a d g h) {w : ℝ}
  (hw : w ^ 2 = PhyslibClassicalMechanics.Coupled.omegaSq a d g h) :
  (PhyslibClassicalMechanics.Coupled.dynamicMatrix a b c d g h (Complex.I * ↑w)).det = 0
```

Hypotheses:

- `hs : 0 < g + h`
- `hb : b * c = PhyslibClassicalMechanics.Coupled.lower a d g h`
- `hw : w ^ 2 = PhyslibClassicalMechanics.Coupled.omegaSq a d g h`

### `PhyslibClassicalMechanics.Coupled.imaginary_pair`

A nonzero imaginary pair at the lower limit, under the same positivity
assumptions as the interval test.

```lean
theorem PhyslibClassicalMechanics.Coupled.imaginary_pair {a b c d g h : ℝ} (ha : 0 < a) (hd : 0 < d)
  (hg : 0 < g) (hh : 0 < h) (hb : b * c = PhyslibClassicalMechanics.Coupled.lower a d g h) :
  ∃ w,
    0 < w ∧
      w ^ 2 = PhyslibClassicalMechanics.Coupled.omegaSq a d g h ∧
        (PhyslibClassicalMechanics.Coupled.dynamicMatrix a b c d g h (Complex.I * ↑w)).det = 0 ∧
          (PhyslibClassicalMechanics.Coupled.dynamicMatrix a b c d g h (Complex.I * ↑(-w))).det = 0
```

Hypotheses:

- `ha : 0 < a`
- `hd : 0 < d`
- `hg : 0 < g`
- `hh : 0 < h`
- `hb : b * c = PhyslibClassicalMechanics.Coupled.lower a d g h`
