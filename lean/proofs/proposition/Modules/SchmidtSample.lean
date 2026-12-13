import Mathlib

namespace SchmidtSample

noncomputable def sampleTime (L : ℕ) : ℝ :=
  (2 * Real.log 16) / (2 : ℝ) ^ L

noncomputable def magnitude (t : ℝ) (k : ℕ) : ℝ :=
  (64 : ℝ) ^ k * Real.exp (-(2 : ℝ) ^ k * t)

theorem sampleTime_pos (L : ℕ) : 0 < sampleTime L := by
  unfold sampleTime
  exact div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) (by positivity)

theorem magnitude_pos (t : ℝ) (k : ℕ) : 0 < magnitude t k := by
  unfold magnitude
  positivity

theorem magnitude_succ (t : ℝ) (k : ℕ) :
    magnitude t (k + 1) = 64 * Real.exp (-(2 : ℝ) ^ k * t) * magnitude t k := by
  unfold magnitude
  rw [pow_succ (64 : ℝ), pow_succ (2 : ℝ)]
  rw [show -(2 ^ k * 2 : ℝ) * t = -(2 : ℝ) ^ k * t + (-(2 : ℝ) ^ k * t) by ring,
    Real.exp_add]
  ring

theorem magnitude_at (L : ℕ) :
    magnitude (sampleTime L) L = (64 : ℝ) ^ L / 256 := by
  unfold magnitude sampleTime
  have hp : (2 : ℝ) ^ L ≠ 0 := by positivity
  rw [show -(2 : ℝ) ^ L * (2 * Real.log 16 / 2 ^ L) =
    -(Real.log 16 + Real.log 16) by field_simp; ring]
  rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
  ring

theorem right_ratio (L k : ℕ) (hk : L ≤ k) :
    magnitude (sampleTime L) (k + 1) ≤ magnitude (sampleTime L) k / 4 := by
  have hpow : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hL : (2 : ℝ) ^ L * sampleTime L = 2 * Real.log 16 := by
    unfold sampleTime
    field_simp
  have he : Real.exp (-(2 : ℝ) ^ k * sampleTime L) ≤ 1 / 256 := by
    have hh := mul_le_mul_of_nonneg_right hpow (sampleTime_pos L).le
    rw [hL] at hh
    calc
      _ ≤ Real.exp (-(2 * Real.log 16)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by
        rw [show (2 : ℝ) * Real.log 16 = Real.log 16 + Real.log 16 by ring,
          Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
        norm_num
  rw [magnitude_succ]
  nlinarith [mul_le_mul_of_nonneg_right he (magnitude_pos (sampleTime L) k).le]

theorem left_ratio (L k : ℕ) (hk : k < L) :
    magnitude (sampleTime L) k ≤ magnitude (sampleTime L) (k + 1) / 4 := by
  have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hk
  have hL : (2 : ℝ) ^ L * sampleTime L = 2 * Real.log 16 := by
    unfold sampleTime
    field_simp
  have hx : (2 : ℝ) ^ k * sampleTime L ≤ Real.log 16 := by
    have hh := mul_le_mul_of_nonneg_right hpow (sampleTime_pos L).le
    rw [pow_succ, hL] at hh
    nlinarith
  have he : 1 / 16 ≤ Real.exp (-(2 : ℝ) ^ k * sampleTime L) := by
    calc
      _ = Real.exp (-Real.log 16) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
        norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  rw [magnitude_succ]
  nlinarith [mul_le_mul_of_nonneg_right he (magnitude_pos (sampleTime L) k).le]


theorem forward_bound (L d : ℕ) :
    magnitude (sampleTime L) (L + d) ≤ magnitude (sampleTime L) L * (1 / 4 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show L + (d + 1) = (L + d) + 1 by omega, pow_succ]
      calc
        _ ≤ magnitude (sampleTime L) (L + d) / 4 := right_ratio L (L + d) (by omega)
        _ ≤ _ := by linarith

theorem backward_bound (L d : ℕ) (hd : d ≤ L) :
    magnitude (sampleTime L) (L - d) ≤ magnitude (sampleTime L) L * (1 / 4 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [pow_succ]
      have hL : L - (d + 1) + 1 = L - d := by omega
      calc
        _ ≤ magnitude (sampleTime L) (L - (d + 1) + 1) / 4 :=
          left_ratio L (L - (d + 1)) (by omega)
        _ ≤ _ := by rw [hL]; linarith [ih (by omega)]

theorem magnitude_left_sum (L : ℕ) :
    ∑ k ∈ Finset.range L, magnitude (sampleTime L) k ≤ magnitude (sampleTime L) L / 3 := by
  rw [← Finset.sum_range_reflect]
  have hgeom : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hs : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = 1 / 3 := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)]
    norm_num
  calc
    _ ≤ ∑ k ∈ Finset.range L, magnitude (sampleTime L) L * (1 / 4 : ℝ) ^ (k + 1) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simpa [show L - 1 - k = L - (k + 1) by omega] using backward_bound L (k + 1) (by omega)
    _ ≤ _ := by
      rw [← Finset.mul_sum, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (magnitude_pos _ _).le
      rw [show (3 : ℝ)⁻¹ = 1 / 3 by norm_num, ← hs]
      have hshift : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) := by
        simp_rw [pow_succ]
        exact hgeom.mul_right _
      exact hshift.sum_le_tsum _ (by intro k _; positivity)


noncomputable def signedTerm (t : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * magnitude t k

theorem abs_signedTerm (t : ℝ) (k : ℕ) : |signedTerm t k| = magnitude t k := by
  simp [signedTerm, abs_mul, abs_pow, abs_of_pos (magnitude_pos t k)]

theorem signedTerm_summable_abs (L : ℕ) :
    Summable (fun k : ℕ => |signedTerm (sampleTime L) k|) := by
  rw [← summable_nat_add_iff L]
  refine Summable.of_nonneg_of_le
    (f := fun d : ℕ => magnitude (sampleTime L) L * (1 / 4 : ℝ) ^ d) ?_ ?_ ?_
  · intro k; exact abs_nonneg _
  · intro k
    rw [abs_signedTerm, add_comm]
    exact forward_bound L k
  · exact (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).mul_left _

theorem magnitude_right_sum (L : ℕ) :
    ∑' d : ℕ, magnitude (sampleTime L) (d + (L + 1)) ≤ magnitude (sampleTime L) L / 3 := by
  have hgeom : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hs : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = 1 / 3 := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)]
    norm_num
  have ht := (hgeom.mul_right (1 / 4)).mul_left (magnitude (sampleTime L) L)
  simp_rw [← pow_succ] at ht
  have hshift : Summable (fun d : ℕ => magnitude (sampleTime L) (d + (L + 1))) := by
    refine Summable.of_nonneg_of_le (fun k => (magnitude_pos _ _).le) (fun k => ?_) ht
    simpa [show k + (L + 1) = L + (k + 1) by omega] using forward_bound L (k + 1)
  calc
    _ ≤ ∑' d : ℕ, magnitude (sampleTime L) L * (1 / 4 : ℝ) ^ (d + 1) := by
      refine hshift.tsum_le_tsum (fun k => ?_) ht
      simpa [show k + (L + 1) = L + (k + 1) by omega] using forward_bound L (k + 1)
    _ = _ := by rw [tsum_mul_left, hs]; ring


private theorem signed_right_bound (L : ℕ) :
    |∑' k : ℕ, signedTerm (sampleTime L) (k + (L + 1))| ≤
      magnitude (sampleTime L) L / 3 := by
  let f := signedTerm (sampleTime L)
  have ha : Summable fun k => |f k| := signedTerm_summable_abs L
  have hs : Summable fun k : ℕ => ‖f (k + (L + 1))‖ := by
    simp only [Real.norm_eq_abs]
    exact (summable_nat_add_iff (f := fun k : ℕ => |f k|) (L + 1)).mpr ha
  refine (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs :
    |∑' k : ℕ, f (k + (L + 1))| ≤ ∑' k : ℕ, |f (k + (L + 1))|).trans ?_
  simpa only [f, abs_signedTerm] using magnitude_right_sum L

theorem signed_sum_lower (L : ℕ) :
    magnitude (sampleTime L) L / 3 ≤
      (-1 : ℝ) ^ L * (∑' k : ℕ, signedTerm (sampleTime L) k) := by
  let f := signedTerm (sampleTime L)
  have ha : Summable fun k => |f k| := signedTerm_summable_abs L
  have hf : Summable f := (by
    simpa only [Real.norm_eq_abs] using ha : Summable fun k => ‖f k‖).of_norm
  have hsplit : (∑' k : ℕ, f k) =
       (∑ k ∈ Finset.range L, f k) + f L + ∑' k : ℕ, f (k + (L + 1)) := by
    rw [← hf.sum_add_tsum_nat_add (L + 1), Finset.sum_range_succ]
  have hleft : |∑ k ∈ Finset.range L, f k| ≤ magnitude (sampleTime L) L / 3 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa only [f, abs_signedTerm] using magnitude_left_sum L)
  have hright := signed_right_bound L
  change |∑' k : ℕ, f (k + (L + 1))| ≤ magnitude (sampleTime L) L / 3 at hright
  change magnitude (sampleTime L) L / 3 ≤ (-1 : ℝ) ^ L * (∑' k : ℕ, f k)
  rw [hsplit]
  have hcentral : (-1 : ℝ) ^ L * f L = magnitude (sampleTime L) L := by
    simp [f, signedTerm, ← mul_assoc, ← pow_add, show L + L = 2 * L by omega, pow_mul]
  rcases neg_one_pow_eq_or ℝ L with hs | hs
  · rw [hs, one_mul] at hcentral ⊢
    linarith [(abs_le.mp hleft).1, (abs_le.mp hright).1]
  · rw [hs, neg_one_mul] at hcentral ⊢
    linarith [(abs_le.mp hleft).2, (abs_le.mp hright).2]

end SchmidtSample
