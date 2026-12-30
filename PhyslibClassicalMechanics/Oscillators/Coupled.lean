/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two damped oscillators with independent cross couplings

In an inertial frame take two displacements in metres with
`x'' + 2g x' + a x + b y = 0`, `y'' + 2h y' + c x + d y = 0`.
The rates `g,h` have units s⁻¹ and the mass-normalised stiffnesses `a,b,c,d`
have units s⁻². The two cross couplings need not agree.

We compute the determinant for an exponential mode, reduce the quartic
Routh–Hurwitz inequalities to an open interval and exhibit imaginary-axis
roots at the two boundaries. The general Routh–Hurwitz theorem relating
the inequalities to decay is external to this calculation.
-/

namespace PhyslibClassicalMechanics.Coupled

noncomputable section

variable {a b c d g h : ℝ}

/-- The matrix multiplying the two mode amplitudes at exponent `z`. -/
def dynamicMatrix (a b c d g h : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z^2 + 2*g*z + a, (b : ℂ); (c : ℂ), z^2 + 2*h*z + d]

/-- Coefficients of the monic quartic for the mode exponents. -/
theorem determinant (a b c d g h : ℝ) (z : ℂ) :
    (dynamicMatrix a b c d g h z).det =
      z^4 + 2*(g+h)*z^3 + (a+d+4*g*h)*z^2 + 2*(g*d+h*a)*z + (a*d-b*c : ℝ) := by
  rw [dynamicMatrix, Matrix.det_fin_two_of]
  push_cast
  ring

/-- The squared angular frequency at the oscillatory boundary. -/
def omegaSq (a d g h : ℝ) : ℝ := (g*d + h*a)/(g+h)

/-- The lower limit on the product `b*c`, in s⁻⁴. -/
def lower (a d g h : ℝ) : ℝ :=
  -(g*h) * (((a-d)/(g+h))^2 + 4 * omegaSq a d g h)

/-- The positive-coefficient form of the strict Routh–Hurwitz inequalities
for `z⁴ + A z³ + B z² + C z + D`. -/
def Hurwitz (A B C D : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ C < A*B ∧ 0 < A*B*C - C^2 - A^2*D

/-- The last nontrivial Hurwitz determinant is linear in the coupling product. -/
theorem third_minor (hs : 0 < g+h) (a b c d : ℝ) :
    (2*(g+h))*(a+d+4*g*h)*(2*(g*d+h*a)) - (2*(g*d+h*a))^2 -
        (2*(g+h))^2*(a*d-b*c) =
      4*(g+h)^2 * (b*c - lower a d g h) := by
  unfold lower omegaSq
  field_simp
  ring

/-- The two strict inequalities on the cross couplings, with either sign allowed. -/
theorem hurwitz_iff (ha : 0 < a) (hd : 0 < d) (hg : 0 < g) (hh : 0 < h) (b c : ℝ) :
    Hurwitz (2*(g+h)) (a+d+4*g*h) (2*(g*d+h*a)) (a*d-b*c) ↔
      lower a d g h < b*c ∧ b*c < a*d := by
  have hs := add_pos hg hh
  have hp : 0 < 4*(g+h)^2 := by positivity
  have h₂ : 2*(g*d+h*a) < (2*(g+h))*(a+d+4*g*h) := by
    rw [← sub_pos, show 2*(g+h)*(a+d+4*g*h) - 2*(g*d+h*a) =
      2*(g*a + h*d + 4*g*h*(g+h)) by ring]
    positivity
  rw [Hurwitz, third_minor hs, mul_pos_iff_of_pos_left hp, sub_pos, sub_pos]
  exact ⟨fun H => ⟨H.2.2.2.2.2, H.2.2.2.1⟩,
    fun H => ⟨by positivity, by positivity, by positivity, H.2, h₂, H.1⟩⟩

/-- At the upper limit the dynamic matrix is singular already at zero frequency. -/
theorem zero_root (hb : b*c = a*d) (g h : ℝ) :
    (dynamicMatrix a b c d g h 0).det = 0 := by
  rw [determinant, hb, sub_self]
  simp

/-- Both choices of the sign of the angular frequency give a root. -/
theorem imaginary_root (hs : 0 < g+h) (hb : b*c = lower a d g h)
    {w : ℝ} (hw : w^2 = omegaSq a d g h) :
    (dynamicMatrix a b c d g h (Complex.I * w)).det = 0 := by
  have hr : (a - w^2)*(d - w^2) - 4*g*h*w^2 - b*c = 0 := by
    rw [hw, hb]
    unfold lower omegaSq
    field_simp
    ring
  have hi : g*d + h*a - (g+h)*w^2 = 0 := by
    rw [hw, omegaSq, mul_div_cancel₀ _ hs.ne', sub_self]
  rw [dynamicMatrix, Matrix.det_fin_two_of, mul_pow, Complex.I_sq]
  calc
    _ = (((a - w^2)*(d - w^2) - 4*g*h*w^2 - b*c : ℝ) : ℂ) +
        Complex.I * (2*w * (g*d + h*a - (g+h)*w^2) : ℝ) := by
      push_cast
      linear_combination (4 * (g : ℂ) * h * (w : ℂ)^2) * Complex.I_sq
    _ = 0 := by rw [hr, hi]; simp

/-- A nonzero imaginary pair at the lower limit, under the same positivity
assumptions as the interval test. -/
theorem imaginary_pair (ha : 0 < a) (hd : 0 < d) (hg : 0 < g) (hh : 0 < h)
    (hb : b*c = lower a d g h) :
    ∃ w : ℝ, 0 < w ∧ w^2 = omegaSq a d g h ∧
      (dynamicMatrix a b c d g h (Complex.I * w)).det = 0 ∧
      (dynamicMatrix a b c d g h (Complex.I * (-w : ℝ))).det = 0 := by
  have hf : 0 < omegaSq a d g h := by unfold omegaSq; positivity
  have hw := Real.sq_sqrt hf.le
  exact ⟨_, Real.sqrt_pos.2 hf, hw, imaginary_root (add_pos hg hh) hb hw,
    imaginary_root (add_pos hg hh) hb ((neg_sq _).trans hw)⟩

/-- Unequal damping with nonreciprocal coupling. -/
example : Hurwitz (2*(1/2+1)) (1+4+4*(1/2)*1) (2*((1/2)*4+1*1)) (1*4-1*(-3)) := by
  rw [hurwitz_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [lower, omegaSq]

end

end PhyslibClassicalMechanics.Coupled
