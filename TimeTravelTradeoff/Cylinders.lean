import Mathlib

/-!
# Rotating matter, flat slices and the classical exotic routes

Algebra behind the matter sources of closed timelike curves and the comparison routes:

* van Stockum's rotating dust cylinder
  `-dt² + 2ar² dt dφ + (r² - a²r⁴) dφ² + e^(-a²r²)(dr² + dz²)`: the determinant of the
  `t–φ` block, `g^tt = a²r² - 1`, closed timelike circles exactly when `ar > 1`, the line
  density `∫₀^R a² r dr = a²R²/2`, and the threshold `λ > c²/(2G)`;
* Gödel's universe: the coframe identity, `g(∂φ,∂φ) = 4a² sinh²r (1 - sinh²r)`, closed
  timelike circles exactly when `sinh r > 1`, the critical radius `log(1 + √2)` and the
  Einstein equations with dust and `Λ = -4πρ`;
* flat slices with constant lapse: `(tr S)² - tr S² = 2σ₂(S)`, de Sitter and
  Painlevé–Gullstrand, and the Alcubierre strain with its negative energy;
* the Morris–Thorne flare-out, the time shift of a moving wormhole mouth, and the energy
  conditions for dust.
-/

namespace TimeTravelTradeoff

open Real

/-! ## van Stockum's cylinder -/

/-- The `t–φ` block `[[-1, ar²], [ar², r² - a²r⁴]]` has determinant `-r²`. -/
theorem vs_block_det (a r : ℝ) : (-1) * (r ^ 2 - a ^ 2 * r ^ 4) - (a * r ^ 2) ^ 2 = -r ^ 2 := by
  ring

/-- `g^tt = g_φφ / det = a²r² - 1`, so `∂t` stays timelike while `∇t` turns spacelike
where `ar > 1`. -/
theorem vs_gtt (a r : ℝ) (hr : r ≠ 0) : (r ^ 2 - a ^ 2 * r ^ 4) / -(r ^ 2) = a ^ 2 * r ^ 2 - 1 := by
  field_simp
  ring

/-- The circles of constant `t, r, z` are closed timelike curves exactly when `ar > 1`. -/
theorem vs_ctc_iff {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : r ^ 2 - a ^ 2 * r ^ 4 < 0 ↔ 1 < a * r := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hp : 0 < a * r := mul_pos ha hr
  have heq : r ^ 2 - a ^ 2 * r ^ 4 = r ^ 2 * (1 - (a * r) ^ 2) := by ring
  rw [heq]
  constructor
  · intro h
    by_contra hc
    have hc := not_lt.mp hc
    have h1 : (a * r) ^ 2 ≤ 1 := by nlinarith
    have h2 : 0 ≤ r ^ 2 * (1 - (a * r) ^ 2) := mul_nonneg hr2.le (by linarith)
    linarith
  · intro h
    have h1 : 1 < (a * r) ^ 2 := by nlinarith
    exact mul_neg_of_pos_of_neg hr2 (by linarith)

/-- The density `ρ = a² e^(a²r²)/(2π)` times the area element `e^(-a²r²) r dr dφ`,
integrated over the disc of radius `R`, gives the line density `λ = a²R²/2`. -/
theorem vs_line_density (a R : ℝ) :
    ∫ r in (0 : ℝ)..R, a ^ 2 * exp (a ^ 2 * r ^ 2) / (2 * π) * (exp (-(a ^ 2 * r ^ 2)) * r * (2 * π)) =
      a ^ 2 * R ^ 2 / 2 := by
  have hpi : (2 * π) ≠ 0 := by positivity
  have h : ∀ r : ℝ, a ^ 2 * exp (a ^ 2 * r ^ 2) / (2 * π) * (exp (-(a ^ 2 * r ^ 2)) * r * (2 * π)) =
      a ^ 2 * r := by
    intro r
    have h1 : exp (a ^ 2 * r ^ 2) * exp (-(a ^ 2 * r ^ 2)) = 1 := by
      rw [← exp_add]; simp
    calc a ^ 2 * exp (a ^ 2 * r ^ 2) / (2 * π) * (exp (-(a ^ 2 * r ^ 2)) * r * (2 * π))
        = a ^ 2 * r * (exp (a ^ 2 * r ^ 2) * exp (-(a ^ 2 * r ^ 2))) * ((2 * π) / (2 * π)) := by
          ring
      _ = a ^ 2 * r := by rw [h1, div_self hpi]; ring
  simp only [h]
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- The cylinder of radius `R_b` contains closed timelike curves exactly when its line
density `a²R_b²/2` exceeds `1/2`, that is `c²/(2G)` in SI units. -/
theorem vs_threshold {a R : ℝ} (ha : 0 < a) (hR : 0 < R) : 1 / 2 < a ^ 2 * R ^ 2 / 2 ↔ 1 < a * R := by
  have hp : 0 < a * R := mul_pos ha hR
  have heq : a ^ 2 * R ^ 2 / 2 = (a * R) ^ 2 / 2 := by ring
  rw [heq]
  constructor
  · intro h
    by_contra hc
    have hc := not_lt.mp hc
    nlinarith
  · intro h
    nlinarith

/-- `c²/(2G) ≈ 6.73 × 10²⁶ kg/m` with `c = 299792458 m/s`, `G = 6.6743 × 10⁻¹¹`. -/
theorem critical_line_density :
    (673 : ℝ) * 10 ^ 24 < 299792458 ^ 2 / (2 * (66743 / 10 ^ 15)) ∧
      299792458 ^ 2 / (2 * (66743 / 10 ^ 15)) < (674 : ℝ) * 10 ^ 24 := by
  constructor <;> norm_num

/-! ## Gödel's universe -/

/-- The coframe identity `sinh²r cosh²r - 2 sinh⁴r = sinh²r - sinh⁴r`. -/
theorem godel_coframe (r : ℝ) :
    sinh r ^ 2 * cosh r ^ 2 - 2 * sinh r ^ 4 = sinh r ^ 2 - sinh r ^ 4 := by
  rw [cosh_sq]; ring

/-- In the coframe `2a(dt + √2 sinh²r dφ)`, `a sinh 2r dφ`:
`g(∂φ,∂φ) = -(2a)²(√2 sinh²r)² + (a sinh 2r)² = 4a² sinh²r (1 - sinh²r)`. -/
theorem godel_gphiphi (a r : ℝ) :
    -(2 * a) ^ 2 * (sqrt 2 * sinh r ^ 2) ^ 2 + (a * sinh (2 * r)) ^ 2 =
      4 * a ^ 2 * sinh r ^ 2 * (1 - sinh r ^ 2) := by
  have h2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h := cosh_sq r
  rw [sinh_two_mul]
  have e1 : (sqrt 2 * sinh r ^ 2) ^ 2 = sqrt 2 ^ 2 * sinh r ^ 4 := by ring
  rw [e1, h2]
  have e2 : (a * (2 * sinh r * cosh r)) ^ 2 = 4 * a ^ 2 * sinh r ^ 2 * cosh r ^ 2 := by ring
  rw [e2, h]
  ring

/-- The circles `r = const` are closed timelike curves exactly when `sinh r > 1`. -/
theorem godel_ctc_iff {a r : ℝ} (ha : a ≠ 0) (hr : 0 < r) :
    4 * a ^ 2 * sinh r ^ 2 * (1 - sinh r ^ 2) < 0 ↔ 1 < sinh r := by
  have hs : 0 < sinh r := sinh_pos_iff.2 hr
  have ha2 : 0 < 4 * a ^ 2 * sinh r ^ 2 := by positivity
  constructor
  · intro h
    by_contra hc
    have hc := not_lt.mp hc
    have h1 : sinh r ^ 2 ≤ 1 := by nlinarith
    have h2 : 0 ≤ 4 * a ^ 2 * sinh r ^ 2 * (1 - sinh r ^ 2) := mul_nonneg ha2.le (by linarith)
    linarith
  · intro h
    have h1 : 1 < sinh r ^ 2 := by nlinarith
    exact mul_neg_of_pos_of_neg ha2 (by linarith)

/-- The critical radius: `sinh (log (1 + √2)) = 1`. -/
theorem godel_critical : sinh (log (1 + sqrt 2)) = 1 := by
  have hpos : 0 < 1 + sqrt 2 := by positivity
  have h2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  rw [sinh_eq, exp_neg, exp_log hpos]
  field_simp
  nlinarith [h2]

/-- Einstein equations of Gödel's universe in the orthonormal coframe, with
`R₀₀ = a⁻²`, `Rᵢᵢ = 0`, `R = -a⁻²`, `8πρ = a⁻²` and `Λ = -1/(2a²) = -4πρ`:
the `00` and spatial diagonal components of `Ric - ½ R g + Λ g = 8πρ u⊗u`. -/
theorem godel_einstein (a : ℝ) :
    1 / a ^ 2 - 1 / 2 * (-(1 / a ^ 2)) * (-1) + (-(1 / (2 * a ^ 2))) * (-1) = 1 / a ^ 2 ∧
      0 - 1 / 2 * (-(1 / a ^ 2)) * 1 + (-(1 / (2 * a ^ 2))) * 1 = 0 := by
  constructor <;> ring

/-! ## Flat slices with constant lapse -/

/-- `σ₂` of a symmetric `3 × 3` matrix: the sum of its principal `2 × 2` minors. -/
def sigma2 (sxx syy szz sxy sxz syz : ℝ) : ℝ :=
  (sxx * syy - sxy ^ 2) + (sxx * szz - sxz ^ 2) + (syy * szz - syz ^ 2)

/-- `(tr S)² - tr(S²) = 2σ₂(S)`; with `K = -S/N` the Hamiltonian constraint on a flat slice
reads `16πρ = 2σ₂(S)/N²`. -/
theorem sigma2_trace (sxx syy szz sxy sxz syz : ℝ) :
    (sxx + syy + szz) ^ 2 - (sxx ^ 2 + syy ^ 2 + szz ^ 2 + 2 * sxy ^ 2 + 2 * sxz ^ 2 + 2 * syz ^ 2) =
      2 * sigma2 sxx syy szz sxy sxz syz := by
  unfold sigma2; ring

/-- De Sitter in flat slicing: `S = H·id`, `σ₂ = 3H²`, so `ρ = 3H²/(8π)`. -/
theorem sigma2_desitter (H : ℝ) : sigma2 H H H 0 0 0 = 3 * H ^ 2 := by
  unfold sigma2; ring

/-- Painlevé–Gullstrand: the strain has eigenvalues `k, k, -k/2` and `σ₂ = 0`, so the
slices carry no energy, as they must for Schwarzschild. -/
theorem sigma2_pg (k : ℝ) : sigma2 k k (-k / 2) 0 0 0 = 0 := by
  unfold sigma2; ring

/-- Alcubierre: `S_xx = -v ∂ₓf`, `S_xy = -v ∂ᵧf/2`, `S_xz = -v ∂_z f/2` give
`σ₂ = -(v²/4)((∂ᵧf)² + (∂_z f)²)`. -/
theorem alcubierre_sigma2 (v fx fy fz : ℝ) :
    sigma2 (-v * fx) 0 0 (-v * fy / 2) (-v * fz / 2) 0 = -(v ^ 2 / 4) * (fy ^ 2 + fz ^ 2) := by
  unfold sigma2; ring

/-- With `∂ᵧf = f' y/r_s`, `∂_z f = f' z/r_s` the Eulerian density `σ₂/(8π)` is
`-(v²/(32π)) ((y² + z²)/r_s²) f'²`, never positive. -/
theorem alcubierre_density (v fp y z rs : ℝ) (hrs : rs ≠ 0) :
    -(v ^ 2 / 4) * ((fp * y / rs) ^ 2 + (fp * z / rs) ^ 2) / (8 * π) =
        -(v ^ 2 / (32 * π)) * ((y ^ 2 + z ^ 2) / rs ^ 2) * fp ^ 2 ∧
      -(v ^ 2 / (32 * π)) * ((y ^ 2 + z ^ 2) / rs ^ 2) * fp ^ 2 ≤ 0 := by
  have hpi : 0 < π := pi_pos
  constructor
  · field_simp; ring
  · have : 0 ≤ v ^ 2 / (32 * π) * ((y ^ 2 + z ^ 2) / rs ^ 2) * fp ^ 2 := by positivity
    linarith [show -(v ^ 2 / (32 * π)) * ((y ^ 2 + z ^ 2) / rs ^ 2) * fp ^ 2 =
      -(v ^ 2 / (32 * π) * ((y ^ 2 + z ^ 2) / rs ^ 2) * fp ^ 2) by ring]

/-- The angular integral: `(v²/(32π)) · 2π ∫₀^π sin³θ dθ = (v²/(32π)) · (8π/3) = v²/12`,
so the total energy is `-(v²/12) ∫ r² f'² dr`. -/
theorem alcubierre_total (v : ℝ) : v ^ 2 / (32 * π) * (2 * π * (4 / 3)) = v ^ 2 / 12 := by
  have hpi : π ≠ 0 := pi_ne_zero
  field_simp; ring

/-! ## Wormholes and dust -/

/-- Flare-out: `b'(r₀) < 1` forces `8π(ρ + p_r) = (b'(r₀) - 1)/r₀² < 0` at the throat. -/
theorem flare_out_nec {b' r0 : ℝ} (hr : 0 < r0) (h : b' < 1) : (b' - 1) / r0 ^ 2 < 0 :=
  div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Ellis drainhole `Φ = 0`, `b = r₀²/r`: with `8πρ = b'/r²` and `8πp_r = -b/r³`,
`8π(ρ + p_r) = -2r₀²/r⁴ < 0` at every radius. -/
theorem ellis_violation {r0 r : ℝ} (hr : r ≠ 0) :
    (-(r0 ^ 2 / r ^ 2)) / r ^ 2 - (r0 ^ 2 / r) / r ^ 3 = -2 * r0 ^ 2 / r ^ 4 := by
  field_simp; ring

/-- The moving mouth: a round trip at speed `0 < v < 1` lasting `T` gives the time shift
`τ = T(1 - √(1 - v²))`, with `0 < τ < T`. -/
theorem mouth_shift {T v : ℝ} (hT : 0 < T) (hv0 : 0 < v) (hv1 : v < 1) :
    0 < T * (1 - sqrt (1 - v ^ 2)) ∧ T * (1 - sqrt (1 - v ^ 2)) < T := by
  have h1 : 0 < 1 - v ^ 2 := by nlinarith
  have h2 : 1 - v ^ 2 < 1 := by nlinarith
  have hs0 : 0 < sqrt (1 - v ^ 2) := sqrt_pos.2 h1
  have hs1 : sqrt (1 - v ^ 2) < 1 := by
    have := sqrt_lt_sqrt h1.le h2
    rwa [sqrt_one] at this
  constructor
  · exact mul_pos hT (by linarith)
  · nlinarith

/-- Short-throat machine: the loop `A → B` at speed `D/τ` followed by the throat back to `A`
is timelike exactly when `τ > D`. -/
theorem short_throat {D τ : ℝ} (hτ : 0 < τ) : D / τ < 1 ↔ D < τ := by
  rw [div_lt_one hτ]

/-- Dust `T = ρ u⊗u`, `ρ ≥ 0`: with `β = -g(u,w)` and `g(w,w) ≥ -β²` for causal `w`,
`T(w,w) = ρβ² ≥ 0` (weak, null) and `(T - ½ tr T g)(w,w) = ρβ² + ½ρ g(w,w) ≥ 0` (strong). -/
theorem dust_energy {ρ β gww : ℝ} (hρ : 0 ≤ ρ) (hg : -β ^ 2 ≤ gww) :
    0 ≤ ρ * β ^ 2 ∧ 0 ≤ ρ * β ^ 2 + ρ * gww / 2 := by
  have h1 : 0 ≤ ρ * β ^ 2 := mul_nonneg hρ (sq_nonneg β)
  have h2 : ρ * (-β ^ 2) ≤ ρ * gww := mul_le_mul_of_nonneg_left hg hρ
  constructor
  · exact h1
  · nlinarith

end TimeTravelTradeoff
