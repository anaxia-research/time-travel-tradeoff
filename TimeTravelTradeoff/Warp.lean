import Mathlib

/-!
# The Alcubierre bubble: angular factor, wall thickness and energy
-/

open Real intervalIntegral

namespace TimeTravelTradeoff

/-- `∫₀^π sin³ θ dθ = 4/3`, so the angular average of `sin²θ` over the sphere
is `2/3` and `∮ sin²θ dΩ = 8π/3`. -/
theorem integral_sin_cube : ∫ x in (0:ℝ)..π, sin x ^ 3 = 4 / 3 := by
  have h := integral_sin_pow (a := 0) (b := π) 1
  norm_num at h ⊢

/-- **Wall thickness from the tradeoff.** Suppose the wall energy density seen by
a geodesic observer has magnitude `c² v²/(32π G Δ²)` for a proper time
`τ = ϑ Δ / v`, and the tradeoff caps it by `K ħ / (c³ τ⁴)`. Then
`Δ² ≤ 32 π K G ħ v² / (c⁵ ϑ⁴)`. -/
theorem wall_bound (c v G ħ K ϑ Δ : ℝ) (hc : 0 < c) (hv : 0 < v) (hG : 0 < G)
    (_hħ : 0 < ħ) (_hK : 0 < K) (hϑ : 0 < ϑ) (hΔ : 0 < Δ)
    (hQ : c ^ 2 * v ^ 2 / (32 * π * G * Δ ^ 2) ≤ K * ħ / (c ^ 3 * (ϑ * Δ / v) ^ 4)) :
    Δ ^ 2 ≤ 32 * π * K * G * ħ * v ^ 2 / (c ^ 5 * ϑ ^ 4) := by
  have hpi := pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hQ
  rw [le_div_iff₀ (by positivity)]
  have e : (ϑ * Δ / v) ^ 4 = ϑ ^ 4 * Δ ^ 4 / v ^ 4 := by
    rw [div_pow, mul_pow]
  rw [e] at hQ
  have hv4 : 0 < v ^ 4 := by positivity
  have key := mul_le_mul_of_nonneg_right hQ hv4.le
  field_simp at key
  nlinarith [key]

/-- **Energy floor.** The thin-wall energy `c² v² R² / (12 G Δ)` is at least its
value at the largest allowed thickness. -/
theorem energy_floor (c v R G Δ Δmax : ℝ) (hc : 0 < c) (hv : 0 < v) (hR : 0 < R)
    (hG : 0 < G) (hΔ : 0 < Δ) (hle : Δ ≤ Δmax) :
    c ^ 2 * v ^ 2 * R ^ 2 / (12 * G * Δmax) ≤ c ^ 2 * v ^ 2 * R ^ 2 / (12 * G * Δ) := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

end TimeTravelTradeoff
