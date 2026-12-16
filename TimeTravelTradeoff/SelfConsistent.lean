import Mathlib

/-!
# A time machine with zero back-reaction

Algebraic and summation steps behind the self-consistent vacuum of Misner space:
the image-sum identity for the cotangents, the sum of the stresses of the images
through `ζ(2)` and `ζ(4)`, the cancellation exactly at `b = 2π`
(equivalently `b⁴ = 1440 ζ(4)`), the nonnegativity of the Fejér double sum used for
positivity, the time function of the chronological wedge, and the frame components
of the stress tensor.

Stresses are in units of `1/(π² ξ⁴)` and field fluctuations in units of `1/(π² ξ²)`.
-/

namespace TimeTravelTradeoff

open Real Finset

/-! ## Image sums of the stress and of the fluctuation -/

/-- The images `n ≥ 1` of a boost by `b` carry `∑ 1/(n b)⁴ = ζ(4)/b⁴ = π⁴/(90 b⁴)`. -/
theorem images_quartic_sum (b : ℝ) :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) * b) ^ 4) (π ^ 4 / 90 / b ^ 4) := by
  have h := hasSum_zeta_four.div_const (b ^ 4)
  convert h using 1
  funext n
  rw [mul_pow, div_div]

/-- The images `n ≥ 1` carry `∑ 1/(n b)² = ζ(2)/b² = π²/(6 b²)`. -/
theorem images_square_sum (b : ℝ) :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) * b) ^ 2) (π ^ 2 / 6 / b ^ 2) := by
  have h := hasSum_zeta_two.div_const (b ^ 2)
  convert h using 1
  funext n
  rw [mul_pow, div_div]

/-- Stress coefficient (units `1/(π²ξ⁴)`): the vacuum carries `-1/1440`, the images
`n` and `-n` carry `1/(2(nb)⁴)` each, so the total is `-1/1440 + ζ(4)/b⁴`. -/
noncomputable def stressCoeff (b : ℝ) : ℝ := -1 / 1440 + π ^ 4 / 90 / b ^ 4

/-- The total stress coefficient is `((2π/b)⁴ - 1)/1440`. -/
theorem stressCoeff_eq (b : ℝ) (hb : b ≠ 0) :
    stressCoeff b = ((2 * π / b) ^ 4 - 1) / 1440 := by
  unfold stressCoeff
  field_simp
  ring

/-- The stress vanishes exactly at `b = 2π`. -/
theorem stressCoeff_eq_zero_iff (b : ℝ) (hb : 0 < b) :
    stressCoeff b = 0 ↔ b = 2 * π := by
  rw [stressCoeff_eq b hb.ne']
  have hpi : 0 < π := pi_pos
  have hx : 0 < 2 * π / b := div_pos (by linarith) hb
  constructor
  · intro h
    have h4 : (2 * π / b) ^ 4 = 1 := by linarith
    have h1 : 2 * π / b = 1 := by
      have := (pow_eq_one_iff_of_nonneg hx.le (by norm_num : (4 : ℕ) ≠ 0)).mp h4
      exact this
    field_simp at h1
    linarith
  · intro h
    subst h
    have : 2 * π / (2 * π) = 1 := div_self (by positivity)
    rw [this]
    norm_num

/-- Equivalently `b⁴ = 1440 ζ(4)`, with `ζ(4) = π⁴/90`. -/
theorem quartic_condition (b : ℝ) (hb : 0 < b) :
    b ^ 4 = 1440 * (π ^ 4 / 90) ↔ b = 2 * π := by
  rw [← stressCoeff_eq_zero_iff b hb]
  unfold stressCoeff
  have hb4 : b ^ 4 ≠ 0 := by positivity
  constructor
  · intro h
    rw [h]
    have : π ^ 4 ≠ 0 := by positivity
    field_simp
    ring
  · intro h
    field_simp at h
    linarith

/-- `1440 ζ(4) = (2π)⁴`. -/
theorem fourteen_forty_zeta_four : 1440 * (π ^ 4 / 90) = (2 * π) ^ 4 := by ring

/-- Fluctuation (units `1/(π²ξ²)`): `-1/48 - 2 ζ(2)/(4 b²) = -(1 + (2π/b)²)/48`. -/
theorem fluctuation_eq (b : ℝ) (hb : b ≠ 0) :
    -1 / 48 - 2 * (π ^ 2 / 6) / (4 * b ^ 2) = -(1 + (2 * π / b) ^ 2) / 48 := by
  field_simp
  ring

/-- At `b = 2π` the fluctuation is `-1/24`, twice that of the Fulling–Rindler vacuum. -/
theorem fluctuation_at_two_pi :
    -(1 + (2 * π / (2 * π)) ^ 2) / 48 = (-1 : ℝ) / 24 := by
  have : 2 * π / (2 * π) = 1 := div_self (by positivity)
  rw [this]
  norm_num

/-! ## The cotangent step of the image sum -/

/-- `cot A + cot B = sin(A + B)/(sin A sin B)`. -/
theorem cot_add_cot (A B : ℝ) (hA : sin A ≠ 0) (hB : sin B ≠ 0) :
    cos A / sin A + cos B / sin B = sin (A + B) / (sin A * sin B) := by
  rw [sin_add]
  field_simp
  ring

/-- `2 sin A sin B = cos(A - B) - cos(A + B)`. -/
theorem two_sin_mul_sin (A B : ℝ) :
    2 * sin A * sin B = cos (A - B) - cos (A + B) := by
  rw [cos_sub, cos_add]
  ring

/-- The image sum in closed form, from its two cotangent sums:
`(π/2b)(cot A + cot B) = (π/b) sin(A+B)/(cos(A-B) - cos(A+B))`, with
`A = π(α-u)/b`, `B = π(α+u)/b`, so `A + B = 2πα/b` and `A - B = -2πu/b`. -/
theorem image_sum_closed_form (b α u : ℝ) (hb : b ≠ 0)
    (hA : sin (π * (α - u) / b) ≠ 0) (hB : sin (π * (α + u) / b) ≠ 0) :
    π / (2 * b) * (cos (π * (α - u) / b) / sin (π * (α - u) / b) +
        cos (π * (α + u) / b) / sin (π * (α + u) / b)) =
      π / b * sin (2 * π * α / b) / (cos (2 * π * u / b) - cos (2 * π * α / b)) := by
  set A := π * (α - u) / b
  set B := π * (α + u) / b
  have hAB : A + B = 2 * π * α / b := by simp only [A, B]; field_simp; ring
  have hAmB : A - B = -(2 * π * u / b) := by simp only [A, B]; field_simp; ring
  have hden : cos (2 * π * u / b) - cos (2 * π * α / b) = 2 * sin A * sin B := by
    rw [two_sin_mul_sin, hAB, hAmB, cos_neg]
  rw [cot_add_cot A B hA hB, hAB, hden]
  field_simp

/-! ## Positivity: the Fejér double sum -/

/-- `∑_{j,k ≤ m} cos((j - k)θ) = (∑ cos jθ)² + (∑ sin jθ)² ≥ 0`; this double sum is
`(m+1)` times the Fejér kernel, the Cesàro weight of the image sum. -/
theorem fejer_double_sum (θ : ℝ) (m : ℕ) :
    (∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1), cos (((j : ℝ) - k) * θ)) =
      (∑ j ∈ range (m + 1), cos (j * θ)) ^ 2 + (∑ j ∈ range (m + 1), sin (j * θ)) ^ 2 := by
  have h : ∀ j k : ℕ, cos (((j : ℝ) - k) * θ) =
      cos (j * θ) * cos (k * θ) + sin (j * θ) * sin (k * θ) := by
    intro j k
    rw [sub_mul, cos_sub]
  simp_rw [h, sum_add_distrib, sq, sum_mul_sum]

theorem fejer_nonneg (θ : ℝ) (m : ℕ) :
    0 ≤ ∑ j ∈ range (m + 1), ∑ k ∈ range (m + 1), cos (((j : ℝ) - k) * θ) := by
  rw [fejer_double_sum]
  positivity

/-! ## Geometry of Misner space -/

/-- On the wedge `t < -|x|`, `τ² = t² - x²` and `g⁻¹(dτ, dτ) = (x² - t²)/τ² = -1`,
so `τ` (and `-τ`) has timelike gradient. -/
theorem wedge_time_function (t x : ℝ) (h : 0 < t ^ 2 - x ^ 2) :
    (-(t ^ 2) + x ^ 2) / (t ^ 2 - x ^ 2) = -1 := by
  have : t ^ 2 - x ^ 2 ≠ 0 := h.ne'
  field_simp
  ring

/-- The boost multiplies `t - x` by `e^{-b}` and `t + x` by `e^{b}`. -/
theorem boost_lightcone (b t x : ℝ) :
    (t * cosh b + x * sinh b) - (x * cosh b + t * sinh b) = (t - x) * exp (-b) ∧
      (t * cosh b + x * sinh b) + (x * cosh b + t * sinh b) = (t + x) * exp b := by
  rw [cosh_eq, sinh_eq]
  constructor <;> ring

/-- In the Rindler frame, `g + 4ξ² dη ⊗ dη` has components `(3, 1, 1, 1)`, that is
`diag(-3, 1, 1, 1)` with one index raised: `g₀₀ = -1` and `ξ² (1/ξ)² = 1`. -/
theorem rindler_frame_tensor (ξ : ℝ) (hξ : ξ ≠ 0) : -1 + 4 * ξ ^ 2 * (1 / ξ) ^ 2 = 3 := by
  field_simp
  ring

/-- The thermal family at `s² = -(2π/b)²` gives the same quartic law:
`(s²)² - 1 = (2π/b)⁴ - 1`. -/
theorem thermal_continuation (b : ℝ) :
    (-(2 * π / b) ^ 2) ^ 2 - 1 = (2 * π / b) ^ 4 - 1 := by ring

end TimeTravelTradeoff
