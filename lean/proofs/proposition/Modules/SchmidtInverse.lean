import Mathlib

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction

namespace SchmidtInverse

def deltaTwo : ArithmeticFunction ℝ := ⟨fun n => if n = 2 then 1 else 0, by simp⟩

theorem deltaTwo_apply (n : ℕ) : deltaTwo n = if n = 2 then 1 else 0 := rfl

theorem deltaTwo_mul_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    (deltaTwo * f) n = if 2 ∣ n then f (n / 2) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  rw [ArithmeticFunction.mul_apply]
  by_cases hd : 2 ∣ n
  · rw [ite_eq_left hd]
    have hp : (2, n / 2) ∈ n.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd, hn⟩
    rw [Finset.sum_eq_single_of_mem _ hp]
    · simp [deltaTwo_apply]
    · intro p hmem hne
      have hfirst : p.1 ≠ 2 := by
        intro he
        obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hmem
        rw [he] at hprod
        have hs : p.2 = n / 2 := by omega
        exact hne (Prod.ext he hs)
      simp [deltaTwo_apply, hfirst]
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    intro p hp
    have hfirst : p.1 ≠ 2 := by
      intro he
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      rw [he] at hprod
      exact hd ⟨p.2, hprod.symm⟩
    simp [deltaTwo_apply, hfirst]

noncomputable def geometricAt (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if n = 1 then 1
  else if 2 ∣ n then -64 * geometricAt (n / 2)
  else 0
termination_by n
decreasing_by omega

noncomputable def geometric : ArithmeticFunction ℝ :=
  ⟨geometricAt, by rw [geometricAt]; simp⟩

theorem geometric_apply (n : ℕ) : geometric n = geometricAt n := rfl

theorem geometric_inverse :
    (1 + (64 : ℝ) • deltaTwo) * geometric = (1 : ArithmeticFunction ℝ) := by
  ext n
  simp only [add_mul, one_mul, smul_mul_assoc, ArithmeticFunction.add_apply, ArithmeticFunction.smul_map, smul_eq_mul,
    deltaTwo_mul_apply, geometric_apply]
  by_cases hn : n = 0
  · subst n
    simp [geometricAt]
  by_cases h1 : n = 1
  · subst n
    norm_num [geometricAt]
  by_cases h2 : 2 ∣ n
  · conv_lhs => lhs; rw [geometricAt]
    simp [hn, h1, h2]
  · rw [ite_eq_right h2, mul_zero, add_zero, geometricAt]
    simp [hn, h1, h2]


noncomputable def evenFactor : ArithmeticFunction ℝ := 1 + (64 : ℝ) • deltaTwo

noncomputable def input : ArithmeticFunction ℝ :=
  (2 : ℝ) • ((ζ : ArithmeticFunction ℝ) * evenFactor)

noncomputable def inverse : ArithmeticFunction ℝ :=
  (1 / 2 : ℝ) • ((μ : ArithmeticFunction ℝ) * geometric)

theorem input_eval {n : ℕ} (hn : 0 < n) :
    input n = if 2 ∣ n then 130 else 2 := by
  unfold input evenFactor
  rw [mul_add, mul_one, mul_smul_comm]
  simp only [ArithmeticFunction.smul_map, ArithmeticFunction.add_apply, smul_eq_mul]
  rw [mul_comm (ζ : ArithmeticFunction ℝ) deltaTwo, deltaTwo_mul_apply]
  by_cases hd : 2 ∣ n
  · have hn2 : n / 2 ≠ 0 := by omega
    norm_num [hd, natCoe_apply, zeta_apply_ne hn.ne', zeta_apply_ne hn2]
  · simp [hd, natCoe_apply, zeta_apply_ne hn.ne']

theorem input_inverse : input * inverse = 1 := by
  unfold input inverse
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  norm_num only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  calc
    (ζ : ArithmeticFunction ℝ) * evenFactor * ((μ : ArithmeticFunction ℝ) * geometric) =
      ((ζ : ArithmeticFunction ℝ) * μ) * (evenFactor * geometric) := by ac_rfl
    _ = 1 := by rw [coe_zeta_mul_coe_moebius, one_mul]; exact geometric_inverse


theorem geometricAt_double {m : ℕ} (hm : 0 < m) :
    geometricAt (2 * m) = -64 * geometricAt m := by
  rw [geometricAt]
  have h₀ : 2 * m ≠ 0 := by omega
  have h₁ : 2 * m ≠ 1 := by omega
  simp [h₀, h₁]

theorem geometricAt_two_pow (k : ℕ) : geometricAt (2 ^ k) = (-64 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [geometricAt]
  | succ k ih =>
      rw [pow_succ', geometricAt_double (pow_pos (by decide) _), ih, pow_succ']

theorem geometricAt_pow_bound (n : ℕ) : |geometricAt n| ≤ (n : ℝ) ^ 6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · norm_num [geometricAt]
      rcases eq_or_ne n 1 with rfl | h₁
      · norm_num [geometricAt]
      by_cases hd : 2 ∣ n
      · obtain ⟨m, hm⟩ := hd
        have hm0 : 0 < m := by omega
        have hmn : m < n := by omega
        rw [hm, geometricAt_double hm0, abs_mul]
        norm_num [Nat.cast_mul]
        calc
          _ ≤ 64 * (m : ℝ) ^ 6 := mul_le_mul_of_nonneg_left (ih m hmn) (by norm_num)
          _ = _ := by ring
      · rw [geometricAt]
        simp [hn, h₁, hd]

noncomputable def oddDilation : ArithmeticFunction ℝ :=
  (ζ : ArithmeticFunction ℝ) * (1 - deltaTwo)

theorem oddDilation_eval (n : ℕ) : oddDilation n = if Odd n then 1 else 0 := by
  unfold oddDilation
  rw [mul_sub, mul_one, sub_eq_add_neg, ArithmeticFunction.add_apply,
    ArithmeticFunction.neg_apply, mul_comm (ζ : ArithmeticFunction ℝ) deltaTwo, deltaTwo_mul_apply]
  by_cases h₂ : 2 ∣ n
  · rcases eq_or_ne n 0 with rfl | h₀
    · simp
    have hn2 : n / 2 ≠ 0 := by omega
    have hodd : ¬ Odd n := fun h => (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr h₂)
    simp [h₂, hodd, natCoe_apply, zeta_apply_ne h₀, zeta_apply_ne hn2]
  · have h₀ : n ≠ 0 := by omega
    have hodd : Odd n := Nat.not_even_iff_odd.mp (fun h => h₂ h.two_dvd)
    simp [h₂, hodd, natCoe_apply, zeta_apply_ne h₀]

theorem oddDilation_inverse :
    oddDilation * inverse = (1 / 2 : ℝ) • ((1 - deltaTwo) * geometric) := by
  unfold oddDilation inverse
  rw [mul_smul_comm]
  congr 1
  calc
    (ζ : ArithmeticFunction ℝ) * (1 - deltaTwo) * ((μ : ArithmeticFunction ℝ) * geometric) =
      ((ζ : ArithmeticFunction ℝ) * μ) * ((1 - deltaTwo) * geometric) := by ac_rfl
    _ = _ := by rw [coe_zeta_mul_coe_moebius, one_mul]


theorem geometric_on_odd_mul_two_pow {m : ℕ} (hm : Odd m) (k : ℕ) :
    geometricAt (2 ^ k * m) = if m = 1 then (-64 : ℝ) ^ k else 0 := by
  have hm0 : 0 < m := hm.pos
  induction k with
  | zero =>
      rw [pow_zero, one_mul, geometricAt]
      have hd : ¬ 2 ∣ m := fun h => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h)
      simp [hm0.ne', hd]
  | succ k ih =>
      rw [pow_succ', mul_assoc, geometricAt_double (Nat.mul_pos (pow_pos (by decide) _) hm0), ih]
      split <;> simp [pow_succ']

theorem dilation_at_two_pow (k : ℕ) :
    (oddDilation * inverse) (2 ^ (k + 1)) = (65 / 128 : ℝ) * (-64) ^ (k + 1) := by
  rw [oddDilation_inverse, ArithmeticFunction.smul_map, smul_eq_mul, sub_mul, one_mul,
    sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    deltaTwo_mul_apply, pow_succ']
  have hd : 2 ∣ 2 * 2 ^ k := dvd_mul_right 2 _
  simp only [ite_eq_left hd, Nat.mul_div_cancel_left _ (by decide : 0 < 2), geometric_apply]
  rw [geometricAt_double (pow_pos (by decide) _), geometricAt_two_pow]
  ring


theorem inverse_pow_bound (n : ℕ) : |inverse n| ≤ (n : ℝ) ^ 7 := by
  unfold inverse
  rw [ArithmeticFunction.smul_map, smul_eq_mul, abs_mul, ArithmeticFunction.mul_apply]
  norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [← Nat.map_div_left_divisors, Finset.sum_map]
  have hsum : |∑ j ∈ n.divisors, (μ : ArithmeticFunction ℝ) (n / j) * geometricAt j| ≤ (n : ℝ) ^ 7 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j ∈ n.divisors, (n : ℝ) ^ 6 := by
        apply Finset.sum_le_sum
        intro j hj
        have hμ : |(μ : ArithmeticFunction ℝ) (n / j)| ≤ 1 := by
          rcases moebius_eq_or (n / j) with h | h | h <;> norm_num [intCoe_apply, h]
        have hjn : j ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hj))
          (Nat.dvd_of_mem_divisors hj)
        rw [abs_mul]
        calc
          _ ≤ 1 * (j : ℝ) ^ 6 := mul_le_mul hμ (geometricAt_pow_bound j) (abs_nonneg _) zero_le_one
          _ ≤ _ := by
            rw [one_mul]
            gcongr
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        calc
          _ ≤ (n : ℝ) * (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.card_divisors_le_self n) (by positivity)
          _ = _ := by ring
  change 1 / 2 * |∑ j ∈ n.divisors, (μ : ArithmeticFunction ℝ) (n / j) * geometricAt j| ≤ _
  nlinarith [abs_nonneg (∑ j ∈ n.divisors, (μ : ArithmeticFunction ℝ) (n / j) * geometricAt j)]

theorem inverse_summable {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => |inverse n| * r ^ n) := by
  refine Summable.of_nonneg_of_le (g := fun n : ℕ => |inverse n| * r ^ n)
    (f := fun n : ℕ => (n : ℝ) ^ 7 * r ^ n) ?_ ?_ ?_
  · intro n
    exact mul_nonneg (abs_nonneg _) (pow_nonneg hr _)
  · intro n
    exact mul_le_mul_of_nonneg_right (inverse_pow_bound n) (pow_nonneg hr _)
  · exact summable_pow_mul_geometric_of_norm_lt_one 7 (by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr1)


theorem dilation_off_powers {n : ℕ} (hn : ¬ ∃ k : ℕ, n = 2 ^ k) :
    (oddDilation * inverse) n = 0 := by
  by_cases hzero : n = 0
  · subst n
    simp
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hzero
  have hm1 : m ≠ 1 := by
    intro he
    apply hn
    exact ⟨k, by simp [he]⟩
  rw [oddDilation_inverse, ArithmeticFunction.smul_map, smul_eq_mul, sub_mul, one_mul,
    sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    deltaTwo_mul_apply, geometric_apply, geometric_on_odd_mul_two_pow hm k, ite_eq_right hm1]
  cases k with
  | zero =>
      have hd : ¬ 2 ∣ m := fun h => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h)
      simp [hd]
  | succ k =>
      rw [pow_succ', mul_assoc]
      simp only [ite_eq_left (dvd_mul_right (2 : ℕ) _), Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        geometric_apply, geometric_on_odd_mul_two_pow hm k, ite_eq_right hm1, neg_zero, add_zero, mul_zero]

theorem dilation_one : (oddDilation * inverse) 1 = 1 / 2 := by
  rw [oddDilation_inverse, ArithmeticFunction.smul_map, smul_eq_mul, sub_mul, one_mul,
    sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    deltaTwo_mul_apply, geometric_apply]
  norm_num [geometricAt]

end SchmidtInverse
