import Mathlib

/-!
# Misner block, vacuum cores and the Planck band

Algebraic and real-analytic steps behind the chronology protection section:
the orthonormal frame of the Misner block `-w dv² - 2 dv du`, the timelike
margin `w / (1 + w²/4) ≥ 4w/5` on `0 < w ≤ 1`, the band inequalities for the
time-shifted wormhole (`16 c < |Γ|^(1+p)`) and for the vacuum cores
(`5 c < w^(1+p)`), and the chain bound behind the doubling and adaptive laws.
-/

namespace TimeTravelTradeoff

/-- The Misner block `-w dv² - 2 dv du` as a bilinear form on the basis `(∂v, ∂u)`. -/
def misnerForm (w : ℝ) (a b : ℝ × ℝ) : ℝ := -w * a.1 * b.1 - (a.1 * b.2 + a.2 * b.1)

/-- `√2 E₀` in the basis `(∂v, ∂u)`. -/
noncomputable def E0s (w : ℝ) : ℝ × ℝ := (1, 1 - w / 2)

/-- `√2 E₁` in the basis `(∂v, ∂u)`. -/
noncomputable def E1s (w : ℝ) : ℝ × ℝ := (1, -(1 + w / 2))

/-- `E₀, E₁` are orthonormal for the Misner block, for every `w`. -/
theorem misner_frame (w : ℝ) :
    misnerForm w (E0s w) (E0s w) = -2 ∧ misnerForm w (E1s w) (E1s w) = 2 ∧
      misnerForm w (E0s w) (E1s w) = 0 := by
  simp only [misnerForm, E0s, E1s]
  exact ⟨by ring, by ring, by ring⟩

/-- `∂v = ((1 + w/2) √2E₀ + (1 - w/2) √2E₁) / 2`. -/
theorem misner_decomp (w : ℝ) :
    ((1 + w / 2) * (E0s w).1 + (1 - w / 2) * (E1s w).1) / 2 = 1 ∧
      ((1 + w / 2) * (E0s w).2 + (1 - w / 2) * (E1s w).2) / 2 = 0 := by
  simp only [E0s, E1s]
  constructor <;> ring

/-- Euclidean norm and Lorentzian norm of `∂v` in the frame `E₀, E₁`. -/
theorem misner_norms (w : ℝ) :
    ((1 + w / 2) ^ 2 + (1 - w / 2) ^ 2) / 2 = 1 + w ^ 2 / 4 ∧
      (-(1 + w / 2) ^ 2 + (1 - w / 2) ^ 2) / 2 = -w := by
  constructor <;> ring

/-- The timelike margin of the closed orbit is at least `4w/5` for `0 < w ≤ 1`. -/
theorem misner_margin (w : ℝ) (h0 : 0 < w) (h1 : w ≤ 1) :
    4 / 5 * w ≤ w / (1 + w ^ 2 / 4) := by
  have hpos : 0 < 1 + w ^ 2 / 4 := by positivity
  rw [le_div_iff₀ hpos]
  nlinarith [mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ 1 + w)]

/-- Band inequality for the vacuum cores: `5c < w^(1+p)` gives `4 c w^(-p) < 4w/5`. -/
theorem core_band (c w p : ℝ) (hw : 0 < w) (hband : 5 * c < w ^ (1 + p)) :
    4 * (c * w ^ (-p)) < 4 / 5 * w := by
  have hwp : 0 < w ^ p := Real.rpow_pos_of_pos hw p
  rw [Real.rpow_add hw, Real.rpow_one] at hband
  rw [Real.rpow_neg hw.le]
  have key : c / w ^ p < w / 5 := by
    rw [div_lt_iff₀ hwp]
    nlinarith
  calc 4 * (c * (w ^ p)⁻¹) = 4 * (c / w ^ p) := by rw [div_eq_mul_inv]
    _ < 4 * (w / 5) := by linarith
    _ = 4 / 5 * w := by ring

/-- The closed orbits of a vacuum core survive a correction bounded by `c w^(-p)`
outside the band: `4χ` stays below the timelike margin. -/
theorem core_survives (c w p χ : ℝ) (hw : 0 < w) (hw1 : w ≤ 1)
    (hχ : χ ≤ c * w ^ (-p)) (hband : 5 * c < w ^ (1 + p)) :
    4 * χ < w / (1 + w ^ 2 / 4) := by
  have h1 := core_band c w p hw hband
  have h2 := misner_margin w hw hw1
  linarith

/-- Planck band of the time-shifted wormhole: `16c < Γ^(1+p)` gives `4 c Γ^(-p) < Γ/4`. -/
theorem planck_band (c Γ p : ℝ) (hΓ : 0 < Γ) (hband : 16 * c < Γ ^ (1 + p)) :
    4 * (c * Γ ^ (-p)) < Γ / 4 := by
  have hgp : 0 < Γ ^ p := Real.rpow_pos_of_pos hΓ p
  rw [Real.rpow_add hΓ, Real.rpow_one] at hband
  rw [Real.rpow_neg hΓ.le]
  have key : c / Γ ^ p < Γ / 16 := by
    rw [div_lt_iff₀ hgp]
    nlinarith
  calc 4 * (c * (Γ ^ p)⁻¹) = 4 * (c / Γ ^ p) := by rw [div_eq_mul_inv]
    _ < 4 * (Γ / 16) := by linarith
    _ = Γ / 4 := by ring

/-- Chain bound behind the doubling and adaptive laws:
if `x (i+1) ≤ k_i^p x i` then `x n ≤ x 0 ∏_{j<n} k_j^p`. -/
theorem adaptive_chain (x k : ℕ → ℝ) (p : ℝ) (hk : ∀ i, 0 < k i)
    (step : ∀ i, x (i + 1) ≤ k i ^ p * x i) (n : ℕ) :
    x n ≤ x 0 * ∏ j ∈ Finset.range n, k j ^ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hkp : 0 ≤ k n ^ p := (Real.rpow_pos_of_pos (hk n) p).le
    calc x (n + 1) ≤ k n ^ p * x n := step n
      _ ≤ k n ^ p * (x 0 * ∏ j ∈ Finset.range n, k j ^ p) :=
          mul_le_mul_of_nonneg_left ih hkp
      _ = x 0 * ((∏ j ∈ Finset.range n, k j ^ p) * k n ^ p) := by ring

end TimeTravelTradeoff
