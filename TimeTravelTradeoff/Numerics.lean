import TimeTravelTradeoff.Tradeoff

/-!
# Numerical constants of the tradeoff
-/

open Real

namespace TimeTravelTradeoff

/-- The inertial constant `π²/3` lies between `3.28` and `3.31`. -/
theorem pi_sq_div_three_bounds : 3.28 < π ^ 2 / 3 ∧ π ^ 2 / 3 < 3.31 := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  constructor <;> nlinarith

/-- The acceleration floor constant `11/(480π²)` lies between `0.0023` and `0.00233`. -/
theorem floor_const_bounds : 0.0023 < 11 / (480 * π ^ 2) ∧ 11 / (480 * π ^ 2) < 0.00233 := by
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  have hp : 0 < 480 * π ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- The dyadic collapse ratio and the total budget factor. -/
theorem mesh_constants : (1 : ℝ) / 2 ^ 4 = 1 / 16 ∧ (1 - (1 : ℝ) / 8)⁻¹ = 8 / 7 := by
  norm_num

end TimeTravelTradeoff
