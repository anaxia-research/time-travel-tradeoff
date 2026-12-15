import TimeTravelTradeoff.Tradeoff

/-!
# The spider-arm mesh: merging rims, collapse and the finite budget

Arms are clamped windows; the `n`-th arm of the dyadic mesh has length `2ⁿ τ₀`.
-/

open Real Filter Topology

namespace TimeTravelTradeoff

/-- **Merging rims.** If the gap between the gate `X` and the bound `Y` is
controlled by `G`, the gap collapses and `Y` converges to `ℓ`, then so does `X`. -/
theorem merging_rims (X Y G : ℕ → ℝ) (ℓ : ℝ)
    (hgap : ∀ n, |X n - ℓ| ≤ G n + |Y n - ℓ|)
    (hG : Tendsto G atTop (𝓝 0)) (hY : Tendsto Y atTop (𝓝 ℓ)) :
    Tendsto X atTop (𝓝 ℓ) := by
  have hY' : Tendsto (fun n => |Y n - ℓ|) atTop (𝓝 0) := by
    have := (hY.sub_const ℓ).abs
    simpa using this
  have hsum : Tendsto (fun n => G n + |Y n - ℓ|) atTop (𝓝 0) := by
    simpa using hG.add hY'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hsum
  simpa [Real.norm_eq_abs] using hgap n

/-- **Collapse estimate.** A gap obeying `G (n+1) ≤ θ G n + e n` is bounded by the
discounted sum of the defects. -/
theorem collapse (G e : ℕ → ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (h : ∀ n, G (n + 1) ≤ θ * G n + e n) :
    ∀ n, G n ≤ θ ^ n * G 0 + ∑ j ∈ Finset.range n, θ ^ (n - 1 - j) * e j := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc G (n + 1) ≤ θ * G n + e n := h n
      _ ≤ θ * (θ ^ n * G 0 + ∑ j ∈ Finset.range n, θ ^ (n - 1 - j) * e j) + e n := by
          have := mul_le_mul_of_nonneg_left ih hθ
          linarith
      _ = θ ^ (n + 1) * G 0 + ∑ j ∈ Finset.range (n + 1), θ ^ (n + 1 - 1 - j) * e j := by
          rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
          have hlast : θ ^ (n + 1 - 1 - n) * e n = e n := by simp
          rw [hlast]
          have hs : ∀ j ∈ Finset.range n, θ * (θ ^ (n - 1 - j) * e j)
              = θ ^ (n + 1 - 1 - j) * e j := by
            intro j hj
            have hj' : j < n := Finset.mem_range.mp hj
            have : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
            rw [this, pow_succ]; ring
          rw [Finset.sum_congr rfl hs]
          ring

/-- A collapse with no defects closes geometrically. -/
theorem collapse_pure (G : ℕ → ℝ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (h : ∀ n, G (n + 1) ≤ θ * G n) (hpos : ∀ n, 0 ≤ G n) :
    Tendsto G atTop (𝓝 0) := by
  have hb : ∀ n, G n ≤ θ ^ n * G 0 := by
    intro n
    have := collapse G (fun _ => 0) θ hθ0 (by simpa using h) n
    simpa using this
  have ht : Tendsto (fun n => θ ^ n * G 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (G 0)
  exact squeeze_zero hpos hb ht

/-- The inertial cap on the dyadic mesh falls by a factor `16` per arm. -/
theorem cap_dyadic (τ₀ : ℝ) (hτ : 0 < τ₀) (n : ℕ) :
    cap 0 (2 ^ n * τ₀) = cap 0 τ₀ / 16 ^ n := by
  unfold cap
  have h16 : (16 : ℝ) ^ n = (2 ^ n) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h16]
  field_simp
  ring

/-- The budget of the `n`-th arm (cap times length) falls by a factor `8` per arm. -/
theorem budget_dyadic (τ₀ : ℝ) (hτ : 0 < τ₀) (n : ℕ) :
    cap 0 (2 ^ n * τ₀) * (2 ^ n * τ₀) = cap 0 τ₀ * τ₀ * (1 / 8) ^ n := by
  rw [cap_dyadic τ₀ hτ n]
  have h16 : (16 : ℝ) ^ n = 2 ^ n * 8 ^ n := by
    rw [← mul_pow]; norm_num
  rw [h16, one_div_pow]
  field_simp

/-- **The finite tube.** The total budget of the whole dyadic mesh is finite:
it equals `8/7` of the budget of the first arm. -/
theorem total_budget (τ₀ : ℝ) (hτ : 0 < τ₀) :
    HasSum (fun n : ℕ => cap 0 (2 ^ n * τ₀) * (2 ^ n * τ₀)) (8 / 7 * (cap 0 τ₀ * τ₀)) := by
  have hg : HasSum (fun n : ℕ => (1 / 8 : ℝ) ^ n) (1 - 1 / 8)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have := hg.mul_left (cap 0 τ₀ * τ₀)
  convert this using 1
  · funext n; exact budget_dyadic τ₀ hτ n
  · norm_num; ring

/-- The gap of the dyadic mesh above the (zero) inertial floor collapses. -/
theorem dyadic_gap_collapses (τ₀ : ℝ) (hτ : 0 < τ₀) :
    Tendsto (fun n : ℕ => cap 0 (2 ^ n * τ₀)) atTop (𝓝 0) := by
  have h : (fun n : ℕ => cap 0 (2 ^ n * τ₀)) = fun n => cap 0 τ₀ * (1 / 16) ^ n := by
    funext n; rw [cap_dyadic τ₀ hτ n, one_div_pow]; field_simp
  rw [h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 16)
    (by norm_num)).const_mul (cap 0 τ₀)

end TimeTravelTradeoff
