import Mathlib

/-!
# The vacuum core of the time machine

The core of the vacuum and dust time machine is
`g = (1 - 2μ/r) dv² + 2 dv dr + r² (dθ² + sinh²θ dφ²)` with `v` periodic.
A tangent vector `a ∂v + b ∂r + (angular part)` has squared length
`(1 - 2μ/r) a² + 2ab + A`, where `A ≥ 0` is the squared length of the angular part.
The null vector `-∂r` fixes the time orientation, so a timelike vector is future directed
exactly when `a > 0`.

This module checks the algebra behind the causal structure of the core and the journey:
the closed orbits of `∂v` are timelike exactly when `r < 2μ`; the descent curve is timelike;
a future-directed timelike curve cannot move outward where `r ≥ 2μ`; the free-travel
bound `L > L₀`; the affine parameter and the blueshift `e^(ℓ/4μ)` per winding along the
horizon; the Kretschmann bound and its scaling; the geometric damping series; and the
SI numbers of the engineering table.
-/

namespace TimeTravelTradeoff

/-- Squared length of `a ∂v + b ∂r` plus an angular part of squared length `A`
in the core with parameter `μ`, at radius `r`. -/
noncomputable def coreNorm (μ r a b A : ℝ) : ℝ := (1 - 2 * μ / r) * a ^ 2 + 2 * a * b + A

/-- The closed orbits of `∂v` are timelike exactly in the region `r < 2μ`. -/
theorem core_ctc_iff {μ r : ℝ} (hr : 0 < r) : coreNorm μ r 1 0 0 < 0 ↔ r < 2 * μ := by
  have h : coreNorm μ r 1 0 0 = 1 - 2 * μ / r := by unfold coreNorm; ring
  rw [h, sub_neg, one_lt_div hr]

/-- The closed orbits of `∂v` are null on the horizon `r = 2μ`. -/
theorem core_horizon_null {μ : ℝ} (hμ : 0 < μ) : coreNorm μ (2 * μ) 1 0 0 = 0 := by
  unfold coreNorm
  rw [div_self (by positivity : (2 : ℝ) * μ ≠ 0)]
  ring

/-- A timelike vector has a non-zero `∂v` component: the time orientation is well defined. -/
theorem timelike_v_ne_zero {μ r a b A : ℝ} (hA : 0 ≤ A) (h : coreNorm μ r a b A < 0) :
    a ≠ 0 := by
  rintro rfl
  unfold coreNorm at h
  simp at h
  linarith

/-- The descent `ε ∂v - ∂r` with `0 < ε ≤ 1` is timelike at every radius `r > 0`, with
`g(w,w) = -ε (2 - ε (1 - 2μ/r))` and the bracket at least `1`. -/
theorem descent_timelike {μ r ε : ℝ} (hμ : 0 ≤ μ) (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    coreNorm μ r ε (-1) 0 = -ε * (2 - ε * (1 - 2 * μ / r)) ∧
      1 ≤ 2 - ε * (1 - 2 * μ / r) ∧ coreNorm μ r ε (-1) 0 < 0 := by
  have heq : coreNorm μ r ε (-1) 0 = -ε * (2 - ε * (1 - 2 * μ / r)) := by
    unfold coreNorm; ring
  have h1 : 0 ≤ 2 * μ / r := by positivity
  have h2 : ε * (1 - 2 * μ / r) ≤ ε := by nlinarith
  have h3 : 1 ≤ 2 - ε * (1 - 2 * μ / r) := by linarith
  refine ⟨heq, h3, ?_⟩
  rw [heq]
  have := mul_pos hε0 (by linarith : (0 : ℝ) < 2 - ε * (1 - 2 * μ / r))
  linarith

/-- One-way horizon: where `r ≥ 2μ`, a future-directed timelike vector (`a > 0`) has
`b < 0`, so `r` decreases. No future-directed timelike curve returns from the time-travel
region `r < 2μ` to `r ≥ 2μ`. -/
theorem one_way {μ r a b A : ℝ} (hr : 0 < r) (hrμ : 2 * μ ≤ r) (ha : 0 < a) (hA : 0 ≤ A)
    (h : coreNorm μ r a b A < 0) : b < 0 := by
  unfold coreNorm at h
  have hf : 0 ≤ 1 - 2 * μ / r := by
    rw [sub_nonneg, div_le_one hr]; exact hrμ
  have h1 : 0 ≤ (1 - 2 * μ / r) * a ^ 2 := mul_nonneg hf (sq_nonneg a)
  by_contra hb
  have hb := not_lt.mp hb
  have h2 : 0 ≤ a * b := mul_nonneg ha.le hb
  linarith

/-- The free-travel bound: if `k > 0` and `L > L₀ = (D + √(D² + kE))/k`, then
`-k L² + 2 D L + E < 0`. With `k = |h_*|`, `D = |Δ|` and `E = r̄² d²` this makes the
straight route of the free-travel lemma timelike. -/
theorem free_travel_bound {k D E L : ℝ} (hk : 0 < k) (hE : 0 ≤ E)
    (hL : (D + Real.sqrt (D ^ 2 + k * E)) / k < L) : -k * L ^ 2 + 2 * D * L + E < 0 := by
  have hs := Real.sqrt_nonneg (D ^ 2 + k * E)
  have hsq := Real.sq_sqrt (show 0 ≤ D ^ 2 + k * E by positivity)
  rw [div_lt_iff₀ hk] at hL
  have h1 : Real.sqrt (D ^ 2 + k * E) < L * k - D := by linarith
  have h2 : Real.sqrt (D ^ 2 + k * E) ^ 2 < (L * k - D) ^ 2 := by
    nlinarith [mul_pos (sub_pos.2 h1) (by linarith : (0 : ℝ) < L * k - D + Real.sqrt (D ^ 2 + k * E))]
  rw [hsq] at h2
  by_contra hc
  have hc := not_lt.mp hc
  nlinarith [mul_nonneg hk.le hc]

/-- On the straight route the bound `g(w,w) ≤ -k L² + 2 D L + E` follows termwise
from `1 - 2μ/r ≤ -k`, `|Δ| ≤ D` and `r² d² ≤ E`. -/
theorem free_travel_norm {f k L Δ D A E : ℝ} (hL : 0 ≤ L) (hf : f ≤ -k) (hΔ : |Δ| ≤ D)
    (hA : A ≤ E) : f * L ^ 2 + 2 * L * Δ + A ≤ -k * L ^ 2 + 2 * D * L + E := by
  have h1 : f * L ^ 2 ≤ -k * L ^ 2 := mul_le_mul_of_nonneg_right hf (sq_nonneg L)
  have h2 : L * Δ ≤ L * D := mul_le_mul_of_nonneg_left (le_trans (le_abs_self Δ) hΔ) hL
  linarith

/-- The affine parameter of a horizon generator: `v = v₀ - 4μ log(s₀ - s)` has
`dv/ds = 4μ/(s₀ - s)`, which blows up at the finite affine time `s₀`. -/
theorem horizon_affine {μ v0 s0 s : ℝ} (hs : s < s0) :
    HasDerivAt (fun t => v0 - 4 * μ * Real.log (s0 - t)) (4 * μ / (s0 - s)) s := by
  have h1 : HasDerivAt (fun t => s0 - t) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub s0
  have h2 := h1.log (by linarith)
  have h3 := (h2.const_mul (4 * μ)).const_sub v0
  convert h3 using 1
  have : s0 - s ≠ 0 := by linarith
  field_simp

/-- Inverting `v = v₀ - 4μ log(s₀ - s)`: `4μ/(s₀ - s) = (4μ/(s₀ - s₁)) e^((v - v₁)/(4μ))`. -/
theorem horizon_frequency {μ v0 s0 s s1 : ℝ} (hμ : 0 < μ) (hs : s < s0) (hs1 : s1 < s0) :
    4 * μ / (s0 - s) =
      4 * μ / (s0 - s1) *
        Real.exp (((v0 - 4 * μ * Real.log (s0 - s)) - (v0 - 4 * μ * Real.log (s0 - s1))) /
          (4 * μ)) := by
  have hμ4 : (4 : ℝ) * μ ≠ 0 := by positivity
  have hx : ((v0 - 4 * μ * Real.log (s0 - s)) - (v0 - 4 * μ * Real.log (s0 - s1))) / (4 * μ) =
      Real.log (s0 - s1) - Real.log (s0 - s) := by
    field_simp; ring
  rw [hx, Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith)]
  have h0 : s0 - s ≠ 0 := by linarith
  have h1 : s0 - s1 ≠ 0 := by linarith
  field_simp

/-- Blueshift per winding: advancing `v` by the period `ℓ` multiplies the frequency
`e^((v - v₁)/(4μ))` by exactly `e^(ℓ/(4μ))`; after `n` windings the factor is
`e^(ℓ/(4μ))^n`. -/
theorem blueshift_winding (μ ℓ v v1 : ℝ) (n : ℕ) :
    Real.exp ((v + ℓ - v1) / (4 * μ)) = Real.exp (ℓ / (4 * μ)) * Real.exp ((v - v1) / (4 * μ)) ∧
      Real.exp ((v + n * ℓ - v1) / (4 * μ)) =
        Real.exp (ℓ / (4 * μ)) ^ n * Real.exp ((v - v1) / (4 * μ)) := by
  constructor
  · rw [← Real.exp_add]; congr 1; ring
  · rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

/-- The blueshift per winding tends to `1` when `ℓ/μ → 0`: `e^x ≤ 1 + 2x` for
`0 ≤ x = ℓ/(4μ) ≤ 1/2`. -/
theorem blueshift_small {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := by
  rcases hx0.lt_or_eq with hx | hx
  · have h := Real.exp_bound_div_one_sub_of_interval' hx (by linarith)
    have hpos : 0 < 1 - x := by linarith
    have : 1 / (1 - x) ≤ 1 + 2 * x := by
      rw [div_le_iff₀ hpos]; nlinarith
    linarith
  · subst hx; simp

/-- Kretschmann scalar `48 μ²/r⁶`: on a route with `r ≥ r_min > 0` it is at most
`48 μ²/r_min⁶`. -/
theorem kretschmann_route {μ r rmin : ℝ} (hrmin : 0 < rmin) (h : rmin ≤ r) :
    48 * μ ^ 2 / r ^ 6 ≤ 48 * μ ^ 2 / rmin ^ 6 := by
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ hrmin.le h 6

/-- Scaling: at `r = x μ` the Kretschmann scalar is `48/(x⁶ μ⁴)` and the largest tidal
eigenvalue `2μ/r³` is `2/(x³ μ²)`, so both fall as the machine is made larger. -/
theorem core_scaling {μ x : ℝ} (hμ : 0 < μ) (hx : 0 < x) :
    48 * μ ^ 2 / (x * μ) ^ 6 = 48 / (x ^ 6 * μ ^ 4) ∧ 2 * μ / (x * μ) ^ 3 = 2 / (x ^ 3 * μ ^ 2) := by
  constructor <;> field_simp

/-- Tidal eigenvalues of the principal observers: `2Ψ₂, -Ψ₂, -Ψ₂` with `Ψ₂ = μ/r³`;
the tidal tensor is trace free, as it must be in vacuum. -/
theorem tidal_tracefree (μ r : ℝ) : 2 * (μ / r ^ 3) + -(μ / r ^ 3) + -(μ / r ^ 3) = 0 := by ring

/-- The geometric damping series: `Σ A (δ/2D)ⁿ = A · 2D/(2D - δ)` for `0 ≤ δ < 2D`. -/
theorem damping_sum {A δ D : ℝ} (hD : 0 < D) (hδ0 : 0 ≤ δ) (hδ : δ < 2 * D) :
    ∑' n : ℕ, A * (δ / (2 * D)) ^ n = A * (2 * D / (2 * D - δ)) := by
  have h0 : 0 ≤ δ / (2 * D) := by positivity
  have h1 : δ / (2 * D) < 1 := by rw [div_lt_one (by positivity)]; exact hδ
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
  congr 1
  have : 2 * D - δ ≠ 0 := by linarith
  field_simp

/-- Engineering scale in SI units: with `μ = 1.9 × 10⁸ m` the largest tidal acceleration
across a body of `2 m` near `r = μ`, `2c²/μ² · 2 m`, is below `10 m/s²`. -/
theorem human_tides :
    (2 : ℝ) * 299792458 ^ 2 / (190000000 : ℝ) ^ 2 * 2 < 10 := by norm_num

/-- The mass scale `μ c²/G` of that machine lies between `1.2 × 10⁵` and `1.3 × 10⁵`
solar masses (`G = 6.6743 × 10⁻¹¹`, `M_☉ = 1.989 × 10³⁰ kg`). -/
theorem human_mass :
    (120000 : ℝ) * (1989 * 10 ^ 27) < 190000000 * 299792458 ^ 2 / (66743 / 10 ^ 15) ∧
      190000000 * 299792458 ^ 2 / (66743 / 10 ^ 15) < (130000 : ℝ) * (1989 * 10 ^ 27) := by
  constructor <;> norm_num

/-- `ℓ_P² / (1 m)² ≈ 2.6 × 10⁻⁷⁰` with `ℓ_P = 1.616255 × 10⁻³⁵ m`. -/
theorem planck_area :
    (26 : ℝ) / 10 ^ 71 < (1616255 / 10 ^ 41 : ℝ) ^ 2 ∧ (1616255 / 10 ^ 41 : ℝ) ^ 2 < 262 / 10 ^ 72 := by
  constructor <;> norm_num

end TimeTravelTradeoff
