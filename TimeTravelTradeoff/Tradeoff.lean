import TimeTravelTradeoff.Window

/-!
# The energy–time tradeoff along accelerated worldlines

The quantum energy inequality of Fewster and Thompson for a uniformly linearly
accelerated worldline with proper acceleration `acc` is taken as a hypothesis
for the clamped `cos²` window.  From it we derive the cap
`π²/(3τ⁴) + acc²/(6τ²) + 11 acc⁴/(480π²)` on a negative energy density
that lasts for proper time `τ`.
-/

open Real intervalIntegral MeasureTheory Filter Topology

namespace TimeTravelTradeoff

/-- The quantum energy inequality, evaluated on the clamped window of length `τ`. -/
def QEIWindow (ρ : ℝ → ℝ) (acc τ : ℝ) : Prop :=
  -(1 / (16 * π ^ 2)) * ((∫ t in (-(τ / 2))..(τ / 2), win2 τ t ^ 2)
      + 2 * acc ^ 2 * (∫ t in (-(τ / 2))..(τ / 2), win1 τ t ^ 2)
      + 11 / 30 * acc ^ 4 * (∫ t in (-(τ / 2))..(τ / 2), win τ t ^ 2))
    ≤ ∫ t in (-(τ / 2))..(τ / 2), ρ t * win τ t ^ 2

/-- The cap on a negative energy density lasting proper time `τ` along a worldline
of proper acceleration `acc` (natural units `ħ = c = 1`). -/
noncomputable def cap (acc τ : ℝ) : ℝ :=
  π ^ 2 / (3 * τ ^ 4) + acc ^ 2 / (6 * τ ^ 2) + 11 * acc ^ 4 / (480 * π ^ 2)

/-- The acceleration floor: the limit of the cap for infinitely long windows. -/
noncomputable def floorCap (acc : ℝ) : ℝ := 11 * acc ^ 4 / (480 * π ^ 2)

lemma continuous_win (τ : ℝ) : Continuous (win τ) := by
  unfold win; fun_prop

/-- **Energy–time tradeoff.** If the energy density is at most `-D` throughout a
window of proper length `τ`, then `D ≤ cap acc τ`. -/
theorem tradeoff (ρ : ℝ → ℝ) (acc τ D : ℝ) (hτ : 0 < τ)
    (hρ : IntervalIntegrable (fun t => ρ t * win τ t ^ 2) volume (-(τ / 2)) (τ / 2))
    (hneg : ∀ t ∈ Set.Icc (-(τ / 2)) (τ / 2), ρ t ≤ -D)
    (hQ : QEIWindow ρ acc τ) : D ≤ cap acc τ := by
  have hle : -(τ / 2) ≤ τ / 2 := by linarith
  have hcont : Continuous fun t => -D * win τ t ^ 2 :=
    continuous_const.mul ((continuous_win τ).pow 2)
  have hint : (∫ t in (-(τ / 2))..(τ / 2), ρ t * win τ t ^ 2)
      ≤ ∫ t in (-(τ / 2))..(τ / 2), -D * win τ t ^ 2 := by
    apply intervalIntegral.integral_mono_on hle hρ (hcont.intervalIntegrable _ _)
    intro t ht
    exact mul_le_mul_of_nonneg_right (hneg t ht) (sq_nonneg _)
  rw [intervalIntegral.integral_const_mul, I0_eq hτ] at hint
  unfold QEIWindow at hQ
  rw [I0_eq hτ, I1_eq hτ, I2_eq hτ] at hQ
  have key : D * (3 * τ / 8) ≤ (1 / (16 * π ^ 2)) *
      (2 * π ^ 4 / τ ^ 3 + 2 * acc ^ 2 * (π ^ 2 / (2 * τ)) + 11 / 30 * acc ^ 4 * (3 * τ / 8)) := by
    linarith
  have h8 : 0 < 3 * τ / 8 := by positivity
  have hcap : cap acc τ = (1 / (16 * π ^ 2)) *
      (2 * π ^ 4 / τ ^ 3 + 2 * acc ^ 2 * (π ^ 2 / (2 * τ)) + 11 / 30 * acc ^ 4 * (3 * τ / 8))
        / (3 * τ / 8) := by
    unfold cap
    field_simp
    ring
  rw [hcap, le_div_iff₀ h8]
  exact key

/-- The cap decreases to the acceleration floor as the window grows. -/
theorem cap_tendsto_floor (acc : ℝ) :
    Tendsto (fun τ => cap acc τ) atTop (𝓝 (floorCap acc)) := by
  unfold cap floorCap
  have h1 : Tendsto (fun τ : ℝ => π ^ 2 / (3 * τ ^ 4)) atTop (𝓝 0) := by
    have : Tendsto (fun τ : ℝ => 3 * τ ^ 4) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by norm_num))
    exact this.const_div_atTop _ |>.congr (fun _ => rfl)
  have h2 : Tendsto (fun τ : ℝ => acc ^ 2 / (6 * τ ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun τ : ℝ => 6 * τ ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by norm_num))
    exact this.const_div_atTop _
  have := (h1.add h2).add (tendsto_const_nhds (x := 11 * acc ^ 4 / (480 * π ^ 2)))
  simpa using this

/-- Without acceleration the cap vanishes in the limit. -/
theorem floor_zero : floorCap 0 = 0 := by
  unfold floorCap; simp

/-- **The cap vanishes.** A negative energy density `-D` that lasts arbitrarily
long along an inertial worldline has `D ≤ 0`. -/
theorem eternal_inertial (D : ℝ) (h : ∀ τ > 0, D ≤ cap 0 τ) : D ≤ 0 := by
  have ht := cap_tendsto_floor 0
  rw [floor_zero] at ht
  exact ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun τ hτ => h τ (by linarith)⟩)

/-- More generally, along a worldline of acceleration `acc`, a negative energy density
lasting arbitrarily long is at most the acceleration floor. -/
theorem eternal_accelerated (acc D : ℝ) (h : ∀ τ > 0, D ≤ cap acc τ) : D ≤ floorCap acc :=
  ge_of_tendsto (cap_tendsto_floor acc) (eventually_atTop.2 ⟨1, fun τ hτ => h τ (by linarith)⟩)

/-- The cap is decreasing in the window length. -/
theorem cap_antitone (acc : ℝ) {τ₁ τ₂ : ℝ} (h1 : 0 < τ₁) (h12 : τ₁ ≤ τ₂) :
    cap acc τ₂ ≤ cap acc τ₁ := by
  unfold cap
  have h2 : 0 < τ₂ := lt_of_lt_of_le h1 h12
  have a1 : π ^ 2 / (3 * τ₂ ^ 4) ≤ π ^ 2 / (3 * τ₁ ^ 4) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : τ₁ ^ 4 ≤ τ₂ ^ 4 := pow_le_pow_left₀ h1.le h12 4
    linarith
  have a2 : acc ^ 2 / (6 * τ₂ ^ 2) ≤ acc ^ 2 / (6 * τ₁ ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : τ₁ ^ 2 ≤ τ₂ ^ 2 := pow_le_pow_left₀ h1.le h12 2
    linarith
  linarith

end TimeTravelTradeoff
