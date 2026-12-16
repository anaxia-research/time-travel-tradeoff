# Time travel tradeoff: Lean formalization

This repository contains a Lean 4 formalization of the analytic core of the paper
*The Chronology Protection Conjecture Is False*
(D. Bhattacharjee, S. Singha Roy and P. Samal), the successor of
*The Chronology Protection Conjecture Fails under Bounded Back-Reaction* and of
*Time Travel without Exotic Matter via Spider-Arm Clutching in Quadratic Gravity*.

All 60 theorems depend only on the standard axioms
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
| `Numerics` | `3.28 < π²/3 < 3.31`, `0.0023 < 11/(480π²) < 0.00233`, and the constants of the mesh. |

The quantum energy inequality of Fewster and Thompson and the field equations of quadratic
gravity enter as hypotheses; everything that follows from them is checked.

## Building

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

The toolchain is pinned in `lean-toolchain`, and Mathlib is pinned in `lakefile.toml`.
