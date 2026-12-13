import Target
import SchmidtInverse
import SchmidtPartitions


open SchmidtInverse SchmidtPartitions
open SchmidtBoundedSmoothing

theorem convolve_series {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => convolve inverse q n * r ^ n)
      ((∑' n : ℕ, inverse n * r ^ n) * ∑' n : ℕ, (q n : ℝ) * r ^ n) := by
  have hg : Summable fun n : ℕ => ‖inverse n * r ^ n‖ := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr] using inverse_summable hr hr1
  have hq : Summable fun n : ℕ => ‖(q n : ℝ) * r ^ n‖ := by
    have hnonneg (n : ℕ) : 0 ≤ (q n : ℝ) := by
      exact_mod_cast coeff_nonneg (Finset.Icc 1 n) n
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr, abs_of_nonneg (hnonneg _)]
      using q_summable hr hr1
  convert hasSum_sum_range_mul_of_summable_norm hg hq using 1
  funext n
  unfold convolve
  rw [Finset.sum_mul]
  have incl : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_Icc.mp hk).2)
  rw [Finset.sum_subset incl ?_]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show r ^ n = r ^ k * r ^ (n - k) by rw [← pow_add, Nat.add_sub_of_le hkn]]
    ring
  · intro k hk hki
    have hk0 : k = 0 := by
      have hi := Finset.mem_range.mp hk
      rw [Finset.mem_Icc] at hki
      omega
    subst k
    simp

theorem q_eval_ge_one {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    1 ≤ ∑' n : ℕ, (q n : ℝ) * r ^ n := by
  have h := (q_summable hr hr1).sum_le_tsum {0} (fun n _ =>
    mul_nonneg (by exact_mod_cast coeff_nonneg (Finset.Icc 1 n) n) (pow_nonneg hr n))
  simpa [q] using h
