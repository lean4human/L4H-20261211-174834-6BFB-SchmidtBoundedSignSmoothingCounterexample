import Mathlib

open ArithmeticFunction
open scoped BigOperators

namespace SchmidtAbel

/-- The Lambert series indexed by both factors of a positive integer. -/
theorem dilation_series (g w : ArithmeticFunction ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hg : ∀ n, |g n| ≤ (n : ℝ) ^ 7)
    (hw : ∀ n, |w n| ≤ 1) :
    (∑' d : ℕ+, ∑' c : ℕ+, w d * g c * r ^ (d * c : ℕ)) =
      ∑' n : ℕ+, (w * g) n * r ^ (n : ℕ) := by
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr1
  let term : ℕ+ × ℕ+ → ℝ := fun p => w p.1 * g p.2 * r ^ (p.1 * p.2 : ℕ)
  have hsum : Summable term := by
    apply (summable_prod_mul_pow (𝕜 := ℝ) 7 hn).of_norm_bounded
    intro p
    have hgc := hg (p.2 : ℕ)
    have hwc := hw (p.1 : ℕ)
    simp only [term, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr]
    calc
      _ ≤ 1 * ((p.2 : ℕ) : ℝ) ^ 7 * r ^ (p.1 * p.2 : ℕ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hwc hgc (abs_nonneg _) zero_le_one)
          (pow_nonneg hr _)
      _ = _ := by simp
  rw [← hsum.tsum_prod, ← sigmaAntidiagonalEquivProd.tsum_eq]
  have hs : Summable (term ∘ sigmaAntidiagonalEquivProd) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr hsum
  change (∑' p, (term ∘ sigmaAntidiagonalEquivProd) p) = _
  rw [hs.tsum_sigma]
  refine tsum_congr fun n => ?_
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
  rw [tsum_fintype, Finset.univ_eq_attach]
  rw [← ((n : ℕ).divisorsAntidiagonal).sum_attach (fun p => w p.1 * g p.2 * r ^ (n : ℕ))]
  apply Finset.sum_congr rfl
  intro p _
  have he := (Nat.mem_divisorsAntidiagonal.mp p.property).1
  simp [term, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, ← he]

end SchmidtAbel
