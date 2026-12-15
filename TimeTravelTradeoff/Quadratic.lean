import Mathlib

/-!
# Null energy at the throat in quadratic gravity `R + αR²`

At the throat of a static wormhole with `Φ'(0) = 0`, the radial null contraction
of the matter stress tensor equals `-2 r''(0)/r₀ - α B`, where
`B = 4 R₀ r''(0)/r₀ + 2 R''(0)`.
-/

namespace TimeTravelTradeoff

/-- The algebraic identity behind the throat formula:
`R_kk (1 + 2αR₀) - 2α R''` with `R_kk = -2 r''/r₀`. -/
theorem throat_identity (r0 r2 R0 R2 α : ℝ) (hr0 : r0 ≠ 0) :
    (-2 * r2 / r0) * (1 + 2 * α * R0) - 2 * α * R2
      = -2 * r2 / r0 - α * (4 * R0 * r2 / r0 + 2 * R2) := by
  field_simp
  ring

/-- **Threshold.** When `B < 0`, matter obeys the radial null energy condition at
the throat exactly when `α ≥ α* = 2 r''(0)/(r₀ |B|)`. -/
theorem throat_radial_nec (r0 r2 α B : ℝ) (hr0 : 0 < r0) (hB : B < 0) :
    0 ≤ -2 * r2 / r0 - α * B ↔ 2 * r2 / (r0 * |B|) ≤ α := by
  rw [abs_of_neg hB]
  have hpos : 0 < r0 * -B := mul_pos hr0 (by linarith)
  rw [div_le_iff₀ hpos]
  have e0 : -2 * r2 / r0 = -(2 * r2 / r0) := by ring
  constructor
  · intro h
    have : 2 * r2 / r0 ≤ -(α * B) := by linarith
    rw [div_le_iff₀ hr0] at this
    nlinarith
  · intro h
    have : 2 * r2 ≤ -(α * B) * r0 := by nlinarith
    have : 2 * r2 / r0 ≤ -(α * B) := by rw [div_le_iff₀ hr0]; linarith
    linarith

/-- If the radial and tangential null contractions are nonnegative, so is the
contraction along every null direction `e_t + cos ψ e_r + sin ψ e_⊥`
of a diagonal stress tensor. -/
theorem nec_all_directions (ρ pr pt ψ : ℝ) (hr : 0 ≤ ρ + pr) (ht : 0 ≤ ρ + pt) :
    0 ≤ ρ + pr * Real.cos ψ ^ 2 + pt * Real.sin ψ ^ 2 := by
  have h := Real.sin_sq_add_cos_sq ψ
  have e : ρ + pr * Real.cos ψ ^ 2 + pt * Real.sin ψ ^ 2
      = (ρ + pr) * Real.cos ψ ^ 2 + (ρ + pt) * Real.sin ψ ^ 2 := by
    have : ρ = ρ * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by rw [h, mul_one]
    nth_rewrite 1 [this]; ring
  rw [e]
  positivity

/-- The scalaron of `R + αR²` has squared mass `1/(6α)`, positive exactly when `α > 0`. -/
theorem scalaron_mass_pos (α : ℝ) : 0 < 1 / (6 * α) ↔ 0 < α := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have : 1 / (6 * α) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
    linarith
  · intro h; positivity

end TimeTravelTradeoff
