import Mathlib

/-!
# Causal classes, the prehistory of a machine and self-consistent histories

* For any transitive relation `≪` (the chronological relation), mutual reachability is an
  equivalence relation on the chronology-violating set, and an event outside a class that
  can reach the class is never reached from it: a traveller cannot go back to before the
  machine existed. A strict time function excludes closed curves.
* The grandfather circuit `F(p) = q(1 - p) + (1 - q)x` has exactly one fixed point,
  `p* = (q + (1 - q)x)/(1 + q)`, which lies in `[0,1]`; for `q = 1` it is Deutsch's `1/2`.
* A loop that transmits the state with probability `q < 1` and otherwise substitutes a
  fixed state is a contraction with constant `q`, so in a Banach space the self-consistent
  history exists, is unique, is the limit of the iterates, and depends on the initial data
  with Lipschitz constant `Λ/(1 - q)`.
* Stochastic matrices do not increase the `ℓ¹` norm.
-/

namespace TimeTravelTradeoff

section Causal

variable {M : Type*} (ll : M → M → Prop)

/-- Mutual reachability is transitive. -/
theorem mutual_trans (htrans : ∀ a b c, ll a b → ll b c → ll a c) {p q s : M}
    (h1 : ll p q ∧ ll q p) (h2 : ll q s ∧ ll s q) : ll p s ∧ ll s p :=
  ⟨htrans _ _ _ h1.1 h2.1, htrans _ _ _ h2.2 h1.2⟩

/-- Every event of `I⁺(p) ∩ I⁻(p)` lies on a closed chronological curve. -/
theorem mutual_self (htrans : ∀ a b c, ll a b → ll b c → ll a c) {p q : M}
    (h : ll p q ∧ ll q p) : ll q q :=
  htrans _ _ _ h.2 h.1

/-- The past before the machine: let `p ∼ p'` lie in one class and let `y ≪ p`. If `p' ≪ y`
then `y` belongs to the class of `p`. Equivalently, an event of the prehistory of the
machine is never reached from the machine. -/
theorem prehistory (htrans : ∀ a b c, ll a b → ll b c → ll a c) {p p' y : M}
    (hpp' : ll p p' ∧ ll p' p) (hy : ll y p) (hreach : ll p' y) : ll y p ∧ ll p y :=
  ⟨hy, htrans _ _ _ hpp'.1 hreach⟩

/-- Contrapositive form of `prehistory`. -/
theorem prehistory_unreachable (htrans : ∀ a b c, ll a b → ll b c → ll a c) {p p' y : M}
    (hpp' : ll p p' ∧ ll p' p) (hy : ll y p) (hnot : ¬ ll p y) : ¬ ll p' y :=
  fun hreach => hnot (prehistory ll htrans hpp' hy hreach).2

/-- A function that increases strictly along `≪` rules out closed chronological curves. -/
theorem no_ctc_of_time_function (τ : M → ℝ) (hτ : ∀ a b, ll a b → τ a < τ b) (p : M) :
    ¬ ll p p :=
  fun h => lt_irrefl _ (hτ p p h)

end Causal

/-! ## The grandfather circuit -/

/-- `q(1 - p) + (1 - q)x = p` exactly when `p = (q + (1 - q)x)/(1 + q)`. -/
theorem grandfather_fixed {q x p : ℝ} (hq : 0 ≤ q) :
    q * (1 - p) + (1 - q) * x = p ↔ p = (q + (1 - q) * x) / (1 + q) := by
  rw [eq_div_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- The self-consistent probability is a probability. -/
theorem grandfather_unit {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (q + (1 - q) * x) / (1 + q) ∧ (q + (1 - q) * x) / (1 + q) ≤ 1 := by
  have hpos : 0 < 1 + q := by linarith
  have h1 : 0 ≤ (1 - q) * x := mul_nonneg (by linarith) hx0
  have h2 : (1 - q) * x ≤ 1 - q := by nlinarith
  constructor
  · positivity
  · rw [div_le_one hpos]; linarith

/-- Deutsch's value: for perfect transmission `q = 1` the fixed point is `1/2`. -/
theorem grandfather_deutsch (x : ℝ) : (1 + (1 - 1) * x) / (1 + 1) = (1 / 2 : ℝ) := by
  ring

/-! ## Imperfect loops are contractions -/

/-- `F σ = q G σ + (1 - q) h` with `G` non-expansive is `q`-Lipschitz. -/
theorem mix_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ}
    (hq : 0 ≤ q) (G : E → E) (hG : ∀ a b, ‖G a - G b‖ ≤ ‖a - b‖) (h a b : E) :
    ‖(q • G a + (1 - q) • h) - (q • G b + (1 - q) • h)‖ ≤ q * ‖a - b‖ := by
  rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hq]
  exact mul_le_mul_of_nonneg_left (hG a b) hq

/-- The loop map as a contraction in Mathlib's sense. -/
theorem loop_contracting {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (G : E → E) (hG : ∀ a b, ‖G a - G b‖ ≤ ‖a - b‖) (h : E) :
    ContractingWith (Real.toNNReal q) (fun σ => q • G σ + (1 - q) • h) := by
  refine ⟨?_, ?_⟩
  · exact Real.toNNReal_lt_one.mpr hq1
  · apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hq0]
    exact mix_lipschitz hq0 G hG h a b

/-- Existence and uniqueness of the self-consistent history of an imperfect loop. -/
theorem loop_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (G : E → E) (hG : ∀ a b, ‖G a - G b‖ ≤ ‖a - b‖)
    (h : E) : ∃! σ : E, q • G σ + (1 - q) • h = σ := by
  have hc := loop_contracting hq0 hq1 G hG h
  refine ⟨ContractingWith.fixedPoint _ hc, ContractingWith.fixedPoint_isFixedPt hc, ?_⟩
  intro y hy
  exact hc.fixedPoint_unique hy

/-- The iterates of the loop map converge to the self-consistent history at rate `qⁿ`:
`dist(Fⁿ σ₀, σ*) ≤ dist(σ₀, F σ₀) qⁿ/(1 - q)`. -/
theorem loop_iterates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (G : E → E) (hG : ∀ a b, ‖G a - G b‖ ≤ ‖a - b‖)
    (h σ0 : E) (n : ℕ) :
    dist ((fun σ => q • G σ + (1 - q) • h)^[n] σ0)
        (ContractingWith.fixedPoint _ (loop_contracting hq0 hq1 G hG h)) ≤
      dist σ0 (q • G σ0 + (1 - q) • h) * q ^ n / (1 - q) := by
  have := ContractingWith.apriori_dist_iterate_fixedPoint_le
    (loop_contracting hq0 hq1 G hG h) σ0 n
  rwa [Real.coe_toNNReal _ hq0] at this

/-- Stability: if `D ≤ qD + Λd` with `q < 1` then `D ≤ Λd/(1 - q)`; with
`D = ‖σ*(x) - σ*(x')‖` and `d = ‖x - x'‖` this is the Lipschitz dependence of the
self-consistent history on the initial data. -/
theorem stable_dependence {D q c : ℝ} (hq : q < 1) (h : D ≤ q * D + c) : D ≤ c / (1 - q) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- The triangle step behind the stability estimate. -/
theorem stability_step {E X : Type*} [NormedAddCommGroup E] [NormedAddCommGroup X]
    (F : X → E → E) {q Λ : ℝ} (hq : q < 1)
    (hF : ∀ x a b, ‖F x a - F x b‖ ≤ q * ‖a - b‖)
    (hΛ : ∀ x x' a, ‖F x a - F x' a‖ ≤ Λ * ‖x - x'‖)
    (s : X → E) (hs : ∀ x, F x (s x) = s x) (x x' : X) :
    ‖s x - s x'‖ ≤ Λ * ‖x - x'‖ / (1 - q) := by
  apply stable_dependence hq
  calc ‖s x - s x'‖ = ‖(F x (s x) - F x (s x')) + (F x (s x') - F x' (s x'))‖ := by
        rw [hs x, hs x']; congr 1; abel
    _ ≤ ‖F x (s x) - F x (s x')‖ + ‖F x (s x') - F x' (s x')‖ := norm_add_le _ _
    _ ≤ q * ‖s x - s x'‖ + Λ * ‖x - x'‖ := add_le_add (hF x _ _) (hΛ x x' _)

/-! ## Stochastic loops -/

/-- A column-stochastic matrix does not increase the `ℓ¹` norm of a signed vector. -/
theorem stochastic_l1 {n : ℕ} (P : Fin n → Fin n → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hcol : ∀ j, ∑ i, P i j = 1) (w : Fin n → ℝ) :
    ∑ i, |∑ j, P i j * w j| ≤ ∑ j, |w j| := by
  calc ∑ i, |∑ j, P i j * w j| ≤ ∑ i, ∑ j, P i j * |w j| := by
        apply Finset.sum_le_sum
        intro i _
        calc |∑ j, P i j * w j| ≤ ∑ j, |P i j * w j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, P i j * |w j| := by
            apply Finset.sum_congr rfl
            intro j _
            rw [abs_mul, abs_of_nonneg (hP i j)]
    _ = ∑ j, (∑ i, P i j) * |w j| := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
    _ = ∑ j, |w j| := by simp [hcol]

end TimeTravelTradeoff
