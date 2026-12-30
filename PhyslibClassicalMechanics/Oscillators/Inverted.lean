/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catching an inverted oscillator

For a unit mass, write `x'' = a² x − F` with `a > 0` in inverse seconds and control
acceleration `−F` in metres per second squared. The growing coordinate `G = (x + v/a)/2`
obeys `G' = a G − u`, where `u = F/(2a)`. Both `G` and the threshold `B = Fmax/(2a²)`
are lengths. Reaching `G = 0` means reaching the stable line, with no constraint on
the other coordinate or on earlier excursions of the position.

The comparison uses the mean value theorem on an integrating factor, so continuity
through the endpoints and the pointwise differential equation in the interior suffice.
-/

namespace PhyslibClassicalMechanics.Inverted

open Set Real

noncomputable section

variable {a B g t : ℝ} {G u : ℝ → ℝ}

/-- Project the position and velocity equations onto the growing coordinate. -/
theorem growing_derivative {x v : ℝ → ℝ} {F : ℝ} (ha : 0 < a)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (a^2 * x t - F) t) :
    HasDerivAt (fun s => (x s + v s / a) / 2)
      (a * ((x t + v t / a) / 2) - F / (2*a)) t := by
  apply ((hx.add (hv.div_const a)).div_const 2).congr_deriv
  field_simp
  ring

/-- Convert an absolute acceleration limit to the bound on the reduced control. -/
theorem control_bound {F M : ℝ} (ha : 0 < a) (hF : |F| ≤ M) :
    |F / (2*a)| ≤ a * (M / (2*a^2)) := by
  rw [abs_div, abs_of_pos (show 0 < 2*a from mul_pos zero_lt_two ha)]
  calc
    _ ≤ M / (2*a) := div_le_div_of_nonneg_right hF (mul_pos zero_lt_two ha).le
    _ = _ := by field_simp

/-- A controlled arc through time `t`. The input may vary with time.
Only the growing coordinate of the motion is prescribed. -/
structure Arc (a B t : ℝ) (G u : ℝ → ℝ) : Prop where
  time : 0 ≤ t
  continuous : ContinuousOn G (Icc 0 t)
  equation : ∀ s ∈ Ioo 0 t, HasDerivAt G (a * G s - u s) s
  bound : ∀ s ∈ Ioo 0 t, |u s| ≤ a * B

/-- Reflection covers the opposite side of the stable line. -/
theorem Arc.reflect (h : Arc a B t G u) : Arc a B t (-G) (-u) where
  time := h.time
  continuous := h.continuous.neg
  equation s hs := (h.equation s hs).neg.congr_deriv (by simp only [Pi.neg_apply]; ring)
  bound s hs := by simpa only [Pi.neg_apply, abs_neg] using h.bound s hs

/-- Maximum opposition minimises the growing coordinate for a positive launch. -/
theorem Arc.comparison (h : Arc a B t G u) :
    G 0 - B ≤ exp (-(a*t)) * (G t - B) := by
  have mono : MonotoneOn (fun s => exp (-(a*s)) * (G s - B)) (Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (f' := fun s => exp (-(a*s)) * (a*B - u s))
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
        (h.continuous.sub continuousOn_const)
    · rw [interior_Icc]
      intro s hs
      have hd := ((hasDerivAt_id' s).const_mul a).neg.exp.mul ((h.equation s hs).sub_const B)
      exact (hd.congr_deriv (by simp only [Pi.neg_apply]; ring)).hasDerivWithinAt
    · rw [interior_Icc]
      intro s hs
      exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (le_trans (le_abs_self _) (h.bound s hs)))
  simpa only [mul_zero, neg_zero, exp_zero, one_mul] using
    mono (left_mem_Icc.mpr h.time) (right_mem_Icc.mpr h.time) h.time

/-- The excess distance outside the strip grows at least exponentially.
At the boundary the absolute coordinate can never drop below `B`. -/
theorem Arc.distance (h : Arc a B t G u) :
    |G 0| - B ≤ exp (-(a*t)) * (|G t| - B) := by
  rcases le_total 0 (G 0) with hg | hg
  · rw [abs_of_nonneg hg]
    exact h.comparison.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (le_abs_self (G t)) le_rfl) (exp_pos _).le)
  · rw [abs_of_nonpos hg]
    exact h.reflect.comparison.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (neg_le_abs (G t)) le_rfl) (exp_pos _).le)

/-- No admissible input takes a launch on or beyond the edge into the open strip. -/
theorem Arc.outside (h : Arc a B t G u) (hg : B ≤ |G 0|) : B ≤ |G t| := by
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sub_nonneg.mpr hg).trans h.distance)
    (exp_pos _))

/-- Full positive control. At the positive edge this is the constant path `B`. -/
def brake (a B g s : ℝ) : ℝ := B + (g-B) * exp (a*s)

theorem brake_arc (ha : 0 < a) (hB : 0 < B) (ht : 0 ≤ t) (g : ℝ) :
    Arc a B t (brake a B g) (fun _ => a*B) where
  time := ht
  continuous := continuousOn_const.add
    (continuousOn_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  equation s _ := by
    unfold brake
    apply ((((hasDerivAt_id' s).const_mul a).exp.const_mul (g-B)).const_add B).congr_deriv
    ring
  bound _ _ := le_of_eq (abs_of_pos (mul_pos ha hB))

theorem brake_boundary (a B s : ℝ) : brake a B B s = B := by simp [brake]

/-- All non-negative durations for which some admissible control reaches the stable line. -/
def captureTimes (a B g : ℝ) : Set ℝ :=
  {t | ∃ G u : ℝ → ℝ, Arc a B t G u ∧ G 0 = g ∧ G t = 0}

/-- An arrival at time `t` imposes a sharper limit than the infinite-time threshold. -/
theorem finite_bound (ht : t ∈ captureTimes a B g) :
    |g| ≤ B * (1 - exp (-(a*t))) := by
  obtain ⟨G, u, h, hg, hz⟩ := ht
  have hd := h.distance
  rw [hg, hz, abs_zero] at hd
  linarith

/-- The expression represents a physical time only in the open strip. -/
def captureTime (a B g : ℝ) : ℝ := -log (1 - |g|/B) / a

/-- Fastest possible arrival. Full opposition attains this time on either side. -/
theorem least_captureTime (ha : 0 < a) (hB : 0 < B) (hg : |g| < B) :
    IsLeast (captureTimes a B g) (captureTime a B g) := by
  have pos : 0 < 1 - |g|/B := sub_pos.mpr ((div_lt_one hB).mpr hg)
  constructor
  · have ht : 0 ≤ captureTime a B g :=
      div_nonneg (neg_nonneg.mpr (log_nonpos pos.le
        (sub_le_self _ (div_nonneg (abs_nonneg _) hB.le)))) ha.le
    have hit : brake a B |g| (captureTime a B g) = 0 := by
      unfold brake captureTime
      rw [mul_div_cancel₀ _ ha.ne', exp_neg, exp_log pos]
      field_simp
      ring
    have arc := brake_arc ha hB ht |g|
    rcases le_total 0 g with h | h
    · exact ⟨_, _, arc, by simp [brake, abs_of_nonneg h], hit⟩
    · exact ⟨_, _, arc.reflect, by simp [brake, abs_of_nonpos h],
        by simp only [Pi.neg_apply, hit, neg_zero]⟩
  · intro s hs
    have hdiv : |g|/B ≤ 1 - exp (-(a*s)) := by
      rw [div_le_iff₀ hB, mul_comm]
      exact finite_bound hs
    have hlog := (le_log_iff_exp_le pos).mpr
      (show exp (-(a*s)) ≤ 1 - |g|/B by linarith)
    exact (div_le_iff₀ ha).mpr (by linarith)

/-- A finite arrival exists exactly for launches strictly inside the strip. -/
theorem capture_iff (ha : 0 < a) (hB : 0 < B) :
    (captureTimes a B g).Nonempty ↔ |g| < B := by
  constructor
  · rintro ⟨s, hs⟩
    exact (finite_bound hs).trans_lt (by nlinarith [mul_pos hB (exp_pos (-(a*s)))])
  · intro hg
    exact ⟨_, (least_captureTime ha hB hg).1⟩

theorem captureTime_zero (a B : ℝ) : captureTime a B 0 = 0 := by simp [captureTime]

theorem captureTime_half (a : ℝ) (hB : 0 < B) :
    captureTime a B (B/2) = log 2 / a := by
  unfold captureTime
  have half : 1 - |B/2|/B = (2 : ℝ)⁻¹ := by
    rw [abs_of_pos (div_pos hB zero_lt_two)]
    field_simp
    ring
  rw [half, log_inv, neg_neg]

end
end PhyslibClassicalMechanics.Inverted
