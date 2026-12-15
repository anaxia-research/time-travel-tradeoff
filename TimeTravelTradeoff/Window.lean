import Mathlib

/-!
# The cos² sampling window

For `τ > 0` the window is `f t = cos (π t / τ) ^ 2` on `[-τ/2, τ/2]`.
We compute the three integrals that enter the quantum energy inequality.
-/

open Real intervalIntegral

namespace TimeTravelTradeoff

/-- `∫_{-π/2}^{π/2} cos^4 = 3π/8`. -/
lemma integral_cos_four_half : ∫ x in (-(π / 2))..(π / 2), cos x ^ 4 = 3 * π / 8 := by
  have h := integral_cos_pow (a := -(π / 2)) (b := π / 2) 2
  norm_num at h
  rw [h]
  ring

/-- `∫_{-π}^{π} cos^2 = π`. -/
lemma integral_cos_sq_pi : ∫ x in (-π)..π, cos x ^ 2 = π := by
  simp [integral_cos_sq]

/-- `∫_{-π}^{π} sin^2 = π`. -/
lemma integral_sin_sq_pi : ∫ x in (-π)..π, sin x ^ 2 = π := by
  simp [integral_sin_sq]

variable {τ : ℝ}

/-- `∫ f² = ∫ cos⁴(πt/τ) = 3τ/8`. -/
lemma window_I0 (hτ : 0 < τ) :
    ∫ t in (-(τ / 2))..(τ / 2), cos (π / τ * t) ^ 4 = 3 * τ / 8 := by
  have hc : (π / τ) ≠ 0 := div_ne_zero pi_ne_zero hτ.ne'
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 4) hc]
  have e1 : π / τ * -(τ / 2) = -(π / 2) := by field_simp
  have e2 : π / τ * (τ / 2) = π / 2 := by field_simp
  rw [e1, e2, integral_cos_four_half, smul_eq_mul]
  field_simp [pi_ne_zero]

/-- `∫ (f')² / (π/τ)² = ∫ sin²(2πt/τ) = τ/2`. -/
lemma window_sin_sq (hτ : 0 < τ) :
    ∫ t in (-(τ / 2))..(τ / 2), sin (2 * π / τ * t) ^ 2 = τ / 2 := by
  have hc : (2 * π / τ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) hτ.ne'
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) hc]
  have e1 : 2 * π / τ * -(τ / 2) = -π := by field_simp
  have e2 : 2 * π / τ * (τ / 2) = π := by field_simp
  rw [e1, e2, integral_sin_sq_pi, smul_eq_mul]
  field_simp [pi_ne_zero]

/-- `∫ (f'')² / (2π²/τ²)² = ∫ cos²(2πt/τ) = τ/2`. -/
lemma window_cos_sq (hτ : 0 < τ) :
    ∫ t in (-(τ / 2))..(τ / 2), cos (2 * π / τ * t) ^ 2 = τ / 2 := by
  have hc : (2 * π / τ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) hτ.ne'
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) hc]
  have e1 : 2 * π / τ * -(τ / 2) = -π := by field_simp
  have e2 : 2 * π / τ * (τ / 2) = π := by field_simp
  rw [e1, e2, integral_cos_sq_pi, smul_eq_mul]
  field_simp [pi_ne_zero]

/-- The window and its derivatives. -/
noncomputable def win (τ : ℝ) (t : ℝ) : ℝ := cos (π / τ * t) ^ 2
noncomputable def win1 (τ : ℝ) (t : ℝ) : ℝ := -(π / τ) * sin (2 * π / τ * t)
noncomputable def win2 (τ : ℝ) (t : ℝ) : ℝ := -(2 * π ^ 2 / τ ^ 2) * cos (2 * π / τ * t)

lemma win_eq (t : ℝ) : win τ t = (1 + cos (2 * π / τ * t)) / 2 := by
  unfold win
  have : 2 * π / τ * t = 2 * (π / τ * t) := by ring
  rw [this, cos_two_mul]
  ring

lemma hasDerivAt_lin (c t : ℝ) : HasDerivAt (fun s : ℝ => c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

lemma hasDerivAt_win (hτ : 0 < τ) (t : ℝ) : HasDerivAt (win τ) (win1 τ t) t := by
  have h := (((hasDerivAt_lin (2 * π / τ) t).cos).const_add 1).div_const 2
  have hfun : win τ = fun t => (1 + cos (2 * π / τ * t)) / 2 := by
    funext s; exact win_eq s
  rw [hfun]
  convert h using 1
  unfold win1
  field_simp

lemma hasDerivAt_win1 (hτ : 0 < τ) (t : ℝ) : HasDerivAt (win1 τ) (win2 τ t) t := by
  have h1 := ((hasDerivAt_lin (2 * π / τ) t).sin).const_mul (-(π / τ))
  have hfun : win1 τ = fun s => -(π / τ) * sin (2 * π / τ * s) := rfl
  rw [hfun]
  convert h1 using 1
  unfold win2
  field_simp

/-- The integral of `f²`. -/
lemma I0_eq (hτ : 0 < τ) : ∫ t in (-(τ / 2))..(τ / 2), win τ t ^ 2 = 3 * τ / 8 := by
  have : (fun t => win τ t ^ 2) = fun t => cos (π / τ * t) ^ 4 := by
    funext t; unfold win; ring
  rw [this, window_I0 hτ]

/-- The integral of `(f')²`. -/
lemma I1_eq (hτ : 0 < τ) :
    ∫ t in (-(τ / 2))..(τ / 2), win1 τ t ^ 2 = π ^ 2 / (2 * τ) := by
  have : (fun t => win1 τ t ^ 2) = fun t => (π / τ) ^ 2 * sin (2 * π / τ * t) ^ 2 := by
    funext t; unfold win1; ring
  rw [this, intervalIntegral.integral_const_mul, window_sin_sq hτ]
  field_simp

/-- The integral of `(f'')²`. -/
lemma I2_eq (hτ : 0 < τ) :
    ∫ t in (-(τ / 2))..(τ / 2), win2 τ t ^ 2 = 2 * π ^ 4 / τ ^ 3 := by
  have : (fun t => win2 τ t ^ 2) =
      fun t => (2 * π ^ 2 / τ ^ 2) ^ 2 * cos (2 * π / τ * t) ^ 2 := by
    funext t; unfold win2; ring
  rw [this, intervalIntegral.integral_const_mul, window_cos_sq hτ]
  field_simp

/-- The window vanishes with its first derivative at both ends (clamped ends). -/
lemma win_clamped (hτ : 0 < τ) :
    win τ (τ / 2) = 0 ∧ win τ (-(τ / 2)) = 0 ∧ win1 τ (τ / 2) = 0 ∧ win1 τ (-(τ / 2)) = 0 := by
  have a1 : π / τ * (τ / 2) = π / 2 := by field_simp
  have a2 : π / τ * -(τ / 2) = -(π / 2) := by field_simp
  have b1 : 2 * π / τ * (τ / 2) = π := by field_simp
  have b2 : 2 * π / τ * -(τ / 2) = -π := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold win; rw [a1]; simp
  · unfold win; rw [a2]; simp
  · unfold win1; rw [b1]; simp
  · unfold win1; rw [b2]; simp

end TimeTravelTradeoff
