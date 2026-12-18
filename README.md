# Time travel tradeoff: Lean formalization

This repository contains a Lean 4 formalization of the analytic core of two papers:

* *The Chronology Protection Conjecture Is False*
  (D. Bhattacharjee, S. Singha Roy and P. Samal), the successor of
  *The Chronology Protection Conjecture Fails under Bounded Back-Reaction* and of
  *Time Travel without Exotic Matter via Spider-Arm Clutching in Quadratic Gravity*
  (modules `Window` to `SelfConsistent`);
* *Paradox-Free Time Machines without Exotic Matter in 3+1 Dimensions*
  (D. Bhattacharjee), the third version of Preprints 202104.0277
  (modules `OriCore`, `Cylinders` and `Consistency`).

All 115 theorems depend only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no `admit` and no new axiom.
Run `lake env lean Axioms.lean` to print the axioms of every theorem.

## What is proved

| Module | Statements |
|---|---|
| `Window` | The clamped window `cos²(πt/τ)` on `[-τ/2, τ/2]`: its three moments `∫w² = 3τ/8`, `∫w'² = π²/(2τ)`, `∫w''² = 2π⁴/τ³`, its derivatives, and the vanishing of the window and its slope at the rims. |
| `Tradeoff` | The Ford–Roman tradeoff along accelerated worldlines: from the Fewster–Thompson quantum energy inequality on the window (taken as a hypothesis), a negative energy density `-D` lasting proper time `τ` obeys `D ≤ π²/(3τ⁴) + a²/(6τ²) + 11a⁴/(480π²)`. The cap decreases in `τ` and tends to the acceleration floor; an eternal negative energy density along an inertial worldline is zero. |
| `Mesh` | The spider-arm mesh: merging rims, the collapse estimate `G(n) ≤ θⁿG(0) + Σ θ^(n-1-j) e(j)`, the dyadic laws (cap falls by 16, budget by 8 per arm), the total budget `8/7` of the first arm's, and the collapse of the dyadic gap. |
| `Chronology` | Timing of the closed timelike curve through a time-shifted wormhole, the quadratic bound `|h(u,u)| ≤ 4χ|u|²` for a perturbation with components bounded by `χ`, and survival of the curve when `4χ` is below its timelike margin. |
| `Quadratic` | The throat identity for `R + αR²` gravity, the threshold for the radial null energy condition at the throat, the condition in every null direction, and positivity of the scalaron mass. |
| `Warp` | `∫₀^π sin³ = 4/3`, the wall-thickness bound for the Alcubierre bubble, and the resulting lower bound on its negative energy. |
| `Cores` | The Misner block `-w dv² - 2 dv du`: its orthonormal frame `E₀, E₁` (smooth across `w = 0`), the decomposition of `∂v` with Euclidean norm `1 + w²/4` and Lorentzian norm `-w`, the timelike margin `w/(1 + w²/4) ≥ 4w/5` on `0 < w ≤ 1`, the band inequalities `16c < Γ^(1+p) ⇒ 4cΓ^(-p) < Γ/4` (time-shifted wormhole) and `5c < w^(1+p) ⇒ 4cw^(-p) < 4w/5` (vacuum cores), survival of the closed orbits of the cores outside their band, and the chain bound `x(n) ≤ x(0) ∏ k_j^p` behind the doubling and adaptive laws. |
| `SelfConsistent` | The self-consistent vacuum of Misner space: the image sums `Σ 1/(nb)⁴ = π⁴/(90b⁴)` and `Σ 1/(nb)² = π²/(6b²)`, the stress coefficient `-1/1440 + π⁴/(90b⁴) = ((2π/b)⁴ - 1)/1440`, which vanishes exactly at `b = 2π`, equivalently `b⁴ = 1440 ζ(4)`; the fluctuation `-(1 + (2π/b)²)/48`; the closed form of the image sum from two cotangent sums; the Fejér identity `Σ_{j,k} cos((j-k)θ) = (Σ cos jθ)² + (Σ sin jθ)² ≥ 0` behind positivity; the time function of the past wedge, boost invariance of the light cone, the Rindler frame tensor and the thermal continuation `s = 2πi/b`; and, for every rapidity, the first-order back-reaction `c = -2πGk`, `a + β = 8πGk`, the identity `16πk_b = ((2π/b)⁴ - 1)/(90π)`, timelike Killing orbits for `b ≤ 2π` and outside the band `ξ² > ℓ²(1 - (2π/b)⁴)/(90π)`, and the bound `(1 - (2π/b)⁴)/(90π) < 0.0036` (a band below 0.06 Planck lengths). |
| `OriCore` | The vacuum core `(1 - 2μ/r) dv² + 2 dv dr + r² dΩ²` of the time machine: the closed orbits of `∂v` are timelike exactly when `r < 2μ` and null on the horizon; timelike vectors have `dv ≠ 0`; the descent `ε∂v - ∂r` (`0 < ε ≤ 1`) is timelike with `g = -ε(2 - ε(1 - 2μ/r))`; one-way horizon (`r ≥ 2μ` and future timelike force `dr < 0`); the free-travel bound `L > L₀ ⇒ -kL² + 2DL + E < 0` and the termwise estimate behind it; the affine parameter `v = v₀ - 4μ log(s₀ - s)` with `dv/ds = 4μ/(s₀ - s)`; the blueshift `e^(ℓ/4μ)` per winding and `e^x ≤ 1 + 2x` on `[0, 1/2]`; the Kretschmann bound `48μ²/r⁶ ≤ 48μ²/r_min⁶` and the scaling `48/(x⁶μ⁴)`, `2/(x³μ²)`; the trace-free tidal tensor; the damping series `Σ A(δ/2D)ⁿ = A·2D/(2D - δ)`; and the SI numbers of the engineering table (tides below `10 m/s²` across `2 m` for `μ = 1.9 × 10⁸ m`, mass `1.2–1.3 × 10⁵` solar masses, `ℓ_P² ≈ 2.6 × 10⁻⁷⁰ m²`). |
| `Cylinders` | van Stockum's dust cylinder (determinant `-r²`, `g^tt = a²r² - 1`, closed timelike circles iff `ar > 1`, line density `∫₀^R a²r dr = a²R²/2`, threshold `λ > c²/2G ≈ 6.73 × 10²⁶ kg/m`); Gödel's universe (coframe identity, `g_φφ = 4a² sinh²r(1 - sinh²r)`, closed timelike circles iff `sinh r > 1`, `sinh log(1 + √2) = 1`, Einstein equations with `Λ = -4πρ`); flat slices (`(tr S)² - tr S² = 2σ₂`, de Sitter `3H²`, Painlevé–Gullstrand `0`, Alcubierre `σ₂ = -(v²/4)(f_y² + f_z²)`, density `-(v²/32π)((y² + z²)/r_s²)f'² ≤ 0`, total `-(v²/12)∫r²f'²`); Morris–Thorne flare-out, Ellis `-2r₀²/r⁴`, the moving-mouth shift `0 < T(1 - √(1 - v²)) < T`, the short-throat criterion `τ > D`; and the weak, null and strong energy conditions for dust. |
| `Consistency` | For any transitive chronological relation: mutual reachability classes, the prehistory lemma (the machine never reaches an event of its own prehistory) and the time-function obstruction. The grandfather circuit `q(1 - p) + (1 - q)x = p ⇔ p = (q + (1 - q)x)/(1 + q)`, its value in `[0,1]` and Deutsch's `1/2`. Imperfect loops `qG + (1 - q)h` with `G` non-expansive are contractions: unique self-consistent history in every Banach space, convergence of the iterates at rate `qⁿ`, and Lipschitz dependence `Λ/(1 - q)` on the initial data. Stochastic matrices do not increase the `ℓ¹` norm. |
| `Numerics` | `3.28 < π²/3 < 3.31`, `0.0023 < 11/(480π²) < 0.00233`, and the constants of the mesh. |

The quantum energy inequality of Fewster and Thompson and the field equations of quadratic
gravity enter as hypotheses; everything that follows from them is checked. The curvature
tensors of the metrics (Christoffel symbols, Ricci and Weyl tensors) are computed
symbolically in the Supplementary Files of the papers; the modules above check every
algebraic and analytic step that uses them.

## Building

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

The toolchain is pinned in `lean-toolchain`, and Mathlib is pinned in `lakefile.toml`.
