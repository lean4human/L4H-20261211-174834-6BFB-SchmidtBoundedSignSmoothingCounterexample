import Target
import SchmidtConvolution
import SchmidtOscillation

open scoped BigOperators
open SchmidtInverse SchmidtPartitions SchmidtOscillation SchmidtBoundedSmoothing

private theorem series_eq_nat {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    series r = ∑' n : ℕ, SchmidtInverse.inverse n * r ^ n := by
  have hs : Summable fun n : ℕ => ‖SchmidtInverse.inverse n * r ^ n‖ := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr] using
      inverse_summable hr.le hr1
  rw [series, tsum_pnat_eq_tsum_succ (f := fun n : ℕ => SchmidtInverse.inverse n * r ^ n),
    ← hs.of_norm.sum_add_tsum_nat_add 1]
  simp [Nat.succ_eq_add_one]

private theorem no_eventual_one_side (ε : ℝ) (he : ε = 1 ∨ ε = -1) (N : ℕ)
    (h : ∀ n ≥ N, ε * convolve SchmidtInverse.inverse q n ≤ 0) : False := by
  let a := convolve SchmidtInverse.inverse q
  let M := ∑ n ∈ Finset.range N, |a n|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply no_side_bound ε he M hM
  intro r hr hr1
  have hc := convolve_series hr.le hr1
  let Q := ∑' n : ℕ, (q n : ℝ) * r ^ n
  have hQ : 1 ≤ Q := q_eval_ge_one hr.le hr1
  have hval : ∑' n : ℕ, a n * r ^ n = series r * Q := by
    rw [series_eq_nat hr hr1]
    exact hc.tsum_eq
  have hbound : ε * (series r * Q) ≤ M := by
    rw [← hval, ← tsum_mul_left, ← (hc.summable.mul_left ε).sum_add_tsum_nat_add N]
    apply add_le_of_le_of_nonpos
    · apply Finset.sum_le_sum
      intro n _
      have hpow : r ^ n ≤ 1 := pow_le_one₀ hr.le hr1.le
      have hε : ε * (a n * r ^ n) ≤ |a n| * r ^ n := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le n)
        rcases he with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
      exact hε.trans (by simpa using mul_le_mul_of_nonneg_left hpow (abs_nonneg (a n)))
    · apply tsum_nonpos
      intro n
      rw [← mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (h _ (by omega)) (pow_nonneg hr.le _)
  by_contra! hbad
  rw [← mul_assoc] at hbound
  have hpos : 0 ≤ ε * series r := hM.trans hbad.le
  have hmono := mul_le_mul_of_nonneg_left hQ hpos
  linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  have h_input (n : ℕ) (hn : 1 ≤ n) : 1 ≤ SchmidtInverse.input n := by
    rw [input_eval (by omega)]
    split <;> norm_num
  have h_growth : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → |SchmidtInverse.input n| ≤ C * |(qStar n : ℝ)| := by
    refine ⟨130, by norm_num, 3, by decide, ?_⟩
    intro n hn
    have hq : (1 : ℝ) ≤ |(qStar n : ℝ)| := by exact_mod_cast qStar_abs_ge_one n hn
    have hu : |SchmidtInverse.input n| ≤ 130 := by
      rw [input_eval (by omega)]
      split <;> norm_num
    exact hu.trans (by linarith)
  obtain ⟨N, _, s, hs⟩ := (claim SchmidtInverse.input SchmidtInverse.inverse
    h_input h_growth input_inverse (by rw [mul_comm]; exact input_inverse)).2
  by_cases h : s = 1
  · apply no_eventual_one_side (-1) (Or.inr rfl) N
    intro n hn
    specialize hs n hn
    unfold SchmidtBoundedSmoothing.sign at hs
    rw [h] at hs
    split at hs <;> linarith
  · apply no_eventual_one_side 1 (Or.inl rfl) N
    intro n hn
    specialize hs n hn
    unfold SchmidtBoundedSmoothing.sign at hs
    split at hs
    · linarith
    · exact (h hs.symm).elim
