import Mathlib

/-!
# Closed timelike curves: timing and the timelike margin
-/

open Real Finset

namespace TimeTravelTradeoff

/-- **Timing of the closed itinerary.** If the time shift `ΔT` of the mouths exceeds
the throat duration plus the mouth separation (with `c = 1`), there is a return speed
`v < 1` for which the traveller arrives home before departure. -/
theorem ctc_timing (ΔT tth L TA : ℝ) (hL : 0 < L) (h : tth + L < ΔT) :
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ TA + tth + L / v - ΔT < TA := by
  set q := L / (ΔT - tth) with hq
  have hd : 0 < ΔT - tth := by linarith
  have hq0 : 0 < q := div_pos hL hd
  have hq1 : q < 1 := by rw [hq, div_lt_one hd]; linarith
  refine ⟨(1 + q) / 2, by linarith, by linarith, ?_⟩
  have hv : 0 < (1 + q) / 2 := by linarith
  have hlt : L / ((1 + q) / 2) < ΔT - tth := by
    rw [div_lt_iff₀ hv]
    have : L = q * (ΔT - tth) := by rw [hq]; field_simp
    nlinarith
  linarith

/-- **Timelike margin.** A symmetric perturbation with entries bounded by `χ`
changes the quadratic form by at most `4χ|u|²` in four dimensions. -/
theorem quad_bound (h : Fin 4 → Fin 4 → ℝ) (χ : ℝ) (hχ : ∀ i j, |h i j| ≤ χ)
    (u : Fin 4 → ℝ) :
    |∑ i, ∑ j, h i j * u i * u j| ≤ 4 * χ * ∑ i, u i ^ 2 := by
  have hχ0 : 0 ≤ χ := le_trans (abs_nonneg _) (hχ 0 0)
  have step1 : |∑ i, ∑ j, h i j * u i * u j| ≤ ∑ i, ∑ j, χ * (|u i| * |u j|) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine sum_le_sum fun i _ => ?_
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hχ i j) (by positivity)
  have step2 : ∑ i, ∑ j, χ * (|u i| * |u j|) = χ * (∑ i, |u i|) ^ 2 := by
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
  have cs : (∑ i, |u i|) ^ 2 ≤ 4 * ∑ i, u i ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 4 => (1 : ℝ))
      (fun i => |u i|)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, sq_abs] at hcs
    simpa [nsmul_eq_mul] using hcs
  calc |∑ i, ∑ j, h i j * u i * u j| ≤ χ * (∑ i, |u i|) ^ 2 := step2 ▸ step1
    _ ≤ χ * (4 * ∑ i, u i ^ 2) := mul_le_mul_of_nonneg_left cs hχ0
    _ = 4 * χ * ∑ i, u i ^ 2 := by ring

/-- **The closed timelike curve persists.** If the background form is timelike with
margin `δ` and the perturbation has entries below `χ` with `4χ < δ`, the corrected
form is still timelike on every nonzero tangent vector. -/
theorem ctc_persists (g h : Fin 4 → Fin 4 → ℝ) (δ χ : ℝ) (hχ : ∀ i j, |h i j| ≤ χ)
    (hm : 4 * χ < δ) (u : Fin 4 → ℝ) (hu : 0 < ∑ i, u i ^ 2)
    (hg : ∑ i, ∑ j, g i j * u i * u j ≤ -δ * ∑ i, u i ^ 2) :
    ∑ i, ∑ j, (g i j + h i j) * u i * u j < 0 := by
  have hb := quad_bound h χ hχ u
  have hsplit : ∑ i, ∑ j, (g i j + h i j) * u i * u j
      = ∑ i, ∑ j, g i j * u i * u j + ∑ i, ∑ j, h i j * u i * u j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit]
  have := (abs_le.mp hb).2
  nlinarith

end TimeTravelTradeoff
