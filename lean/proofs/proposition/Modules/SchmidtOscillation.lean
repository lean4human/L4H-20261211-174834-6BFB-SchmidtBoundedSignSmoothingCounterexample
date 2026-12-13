import SchmidtAbel
import SchmidtInverse
import SchmidtSample

namespace SchmidtOscillation
open SchmidtInverse SchmidtSample SchmidtAbel

noncomputable def series (r : ℝ) : ℝ :=
  ∑' c : ℕ+, inverse c * r ^ (c : ℕ)

noncomputable def dilated (r : ℝ) : ℝ :=
  ∑' n : ℕ+, (oddDilation * inverse) n * r ^ (n : ℕ)

private def powerIndex (k : ℕ) : ℕ+ :=
  ⟨2 ^ k, pow_pos (by decide) _⟩

theorem dilated_reindex (r : ℝ) :
    dilated r = ∑' k : ℕ, (oddDilation * inverse) (2 ^ k) * r ^ (2 ^ k) := by
  let g : ℕ+ → ℝ := fun n => (oddDilation * inverse) n * r ^ (n : ℕ)
  have hinj : Function.Injective powerIndex := by
    intro a b h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (congrArg PNat.val h)
  have hsupport : Function.support g ⊆ Set.range powerIndex := by
    intro n hn
    by_contra! he
    apply hn
    have hz : (oddDilation * inverse) n = 0 := by
      refine dilation_off_powers ?_
      rintro ⟨k, hk⟩
      apply he
      exact ⟨k, Subtype.ext hk.symm⟩
    change (oddDilation * inverse) n * r ^ (n : ℕ) = 0
    rw [hz, zero_mul]
  change (∑' n, g n) = _
  rw [← tsum_subtype_eq_of_support_subset hsupport]
  exact (Equiv.ofInjective powerIndex hinj).tsum_eq (fun x => g x.val) |>.symm

theorem dilated_at_sample (L : ℕ) :
    dilated (Real.exp (-sampleTime L)) =
      (65 / 128 : ℝ) * (∑' k : ℕ, signedTerm (sampleTime L) k) -
        (1 / 128 : ℝ) * Real.exp (-sampleTime L) := by
  rw [dilated_reindex]
  let r := Real.exp (-sampleTime L)
  have hsg := signedTerm_summable_abs L
  have hs : Summable (signedTerm (sampleTime L)) :=
    (by simpa only [Real.norm_eq_abs] using hsg :
      Summable fun k : ℕ => ‖signedTerm (sampleTime L) k‖).of_norm
  change (∑' k : ℕ, (oddDilation * inverse) (2 ^ k) * r ^ (2 ^ k)) = _
  have hterm (k : ℕ) : (oddDilation * inverse) (2 ^ k) * r ^ (2 ^ k) =
      (65 / 128 : ℝ) * signedTerm (sampleTime L) k -
        (if k = 0 then (1 / 128 : ℝ) * r else 0) := by
    cases k with
    | zero =>
        rw [pow_zero (2 : ℕ), dilation_one]
        simp [signedTerm, magnitude, r]
        ring
    | succ k =>
        rw [dilation_at_two_pow]
        simp only [Nat.succ_ne_zero, ite_false, sub_zero, signedTerm, magnitude, r, ← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [show (-64 : ℝ) = (-1) * 64 by norm_num, mul_pow]
        ring_nf
  simp_rw [hterm]
  have hz : Summable fun k : ℕ => if k = 0 then (1 / 128 : ℝ) * r else 0 :=
    summable_of_ne_finset_zero (s := {0}) (by intro k hk; simp_all)
  rw [(hs.mul_left _).tsum_sub hz, tsum_mul_left, tsum_ite_eq]


open SchmidtInverse SchmidtSample SchmidtAbel

private theorem series_abs_small {r : ℝ} (hr : 0 < r) (hr₂ : r ≤ 1 / 2) :
    |series r| ≤ r * (2 * (∑' n : ℕ, (n : ℝ) ^ 7 * (1 / 2 : ℝ) ^ n)) := by
  let b : ℕ+ → ℝ := fun n => ((n : ℕ) : ℝ) ^ 7 * (1 / 2 : ℝ) ^ (n : ℕ)
  have hb : Summable (fun n : ℕ => (n : ℝ) ^ 7 * (1 / 2 : ℝ) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 7 (by norm_num)
  have hb' : Summable b := hb.subtype _
  have hs : Summable (fun n : ℕ+ => ‖inverse n * r ^ (n : ℕ)‖) := by
    have h := (inverse_summable hr.le (by linarith)).comp_injective
      (show Function.Injective (fun n : ℕ+ => (n : ℕ)) from Subtype.coe_injective)
    change Summable (fun n : ℕ+ => |inverse n| * r ^ (n : ℕ)) at h
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr] using h
  have hcompare (n : ℕ+) : ‖inverse n * r ^ (n : ℕ)‖ ≤ (2 * r) * b n := by
    have hn : 0 < (n : ℕ) := n.property
    have hpred : (n : ℕ) - 1 + 1 = (n : ℕ) := by omega
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr]
    have hpow : r ^ (n : ℕ) ≤ r * (1 / 2 : ℝ) ^ ((n : ℕ) - 1) := by
      calc
        _ = r ^ ((n : ℕ) - 1) * r := by rw [← pow_succ, hpred]
        _ ≤ _ := by
          rw [mul_comm r]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hr₂ _) hr.le
    calc
      _ ≤ ((n : ℕ) : ℝ) ^ 7 * (r * (1 / 2 : ℝ) ^ ((n : ℕ) - 1)) :=
        mul_le_mul (inverse_pow_bound n) hpow (by positivity) (by positivity)
      _ = _ := by
        have hp : (1 / 2 : ℝ) ^ (n : ℕ) = (1 / 2 : ℝ) ^ ((n : ℕ) - 1) * (1 / 2) := by
          rw [← pow_succ, hpred]
        dsimp [b]
        rw [hp]
        ring
  have hsmall := hs.tsum_le_tsum hcompare (hb'.mul_left (2 * r))
  rw [tsum_mul_left] at hsmall
  have hb_total : (∑' n : ℕ+, b n) ≤ ∑' n : ℕ, (n : ℝ) ^ 7 * (1 / 2 : ℝ) ^ n :=
    hb'.tsum_le_tsum_of_inj PNat.val Subtype.coe_injective (fun _ _ => by positivity) (fun _ => le_rfl) hb
  calc
    |series r| ≤ ∑' n : ℕ+, ‖inverse n * r ^ (n : ℕ)‖ := by
      simpa only [series, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
    _ ≤ (2 * r) * (∑' n : ℕ+, b n) := hsmall
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm r 2]
      exact mul_le_mul_of_nonneg_left hb_total (by positivity)


theorem dilated_side_bound (ε M : ℝ) (he : ε = 1 ∨ ε = -1)
    (hM : 0 ≤ M) (h : ∀ r : ℝ, 0 < r → r < 1 → ε * series r ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r < 1 → ε * dilated r ≤ C / (1 - r) := by
  let B : ℝ := ∑' n : ℕ, (n : ℝ) ^ 7 * (1 / 2 : ℝ) ^ n
  have hb : 0 ≤ B := tsum_nonneg (fun _ => by positivity)
  let C := 2 * B + 2 * M
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hbnd (s : ℝ) (hs : 0 < s) (hs1 : s < 1) : ε * series s ≤ C * s := by
    by_cases hs₂ : s ≤ 1 / 2
    · have hh := series_abs_small hs hs₂
      have hε : ε * series s ≤ |series s| := by
        rcases he with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
      exact hε.trans (hh.trans (by dsimp [C, B]; nlinarith))
    · have hh := h s hs hs1
      dsimp [C]
      nlinarith
  refine ⟨C, hc, ?_⟩
  intro r hr hr1
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr] using hr1
  let term : ℕ+ × ℕ+ → ℝ :=
    fun p => oddDilation p.1 * inverse p.2 * r ^ (p.1 * p.2 : ℕ)
  have hsum : Summable term := by
    apply (summable_prod_mul_pow (𝕜 := ℝ) 7 hn).of_norm_bounded
    intro p
    have hi := inverse_pow_bound (p.2 : ℕ)
    rw [show term p = oddDilation p.1 * inverse p.2 * r ^ (p.1 * p.2 : ℕ) by rfl,
      oddDilation_eval]
    split
    · simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr] using
        mul_le_mul_of_nonneg_right hi (pow_nonneg hr.le (p.1 * p.2 : ℕ))
    · simp [Real.norm_eq_abs, abs_of_pos hr]
      positivity
  have hident (d : ℕ+) :
      (∑' c : ℕ+, term (d, c)) = oddDilation d * series (r ^ (d : ℕ)) := by
    rw [series, ← tsum_mul_left]
    refine tsum_congr fun c => ?_
    change oddDilation d * inverse c * r ^ ((d : ℕ) * (c : ℕ)) = _
    rw [pow_mul, mul_assoc]
  have hs : Summable fun d : ℕ+ => oddDilation d * series (r ^ (d : ℕ)) :=
    hsum.prod.congr hident
  have heval := dilation_series inverse oddDilation hr.le hr1 inverse_pow_bound
    (fun n => by rw [oddDilation_eval]; split <;> norm_num)
  change (∑' d : ℕ+, ∑' c : ℕ+, term (d, c)) = dilated r at heval
  simp_rw [hident] at heval
  rw [← heval, ← tsum_mul_left]
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_norm_lt_one hn
  have hg : Summable fun d : ℕ+ => C * r ^ (d : ℕ) := (hgeom.subtype _).mul_left C
  calc
    _ ≤ ∑' d : ℕ+, C * r ^ (d : ℕ) := by
      apply (hs.mul_left ε).tsum_le_tsum _ hg
      intro d
      rw [oddDilation_eval]
      split
      · simpa using hbnd (r ^ (d : ℕ)) (pow_pos hr _)
          (pow_lt_one₀ hr.le hr1 (Nat.ne_of_gt d.property))
      · simp
        positivity
    _ ≤ C * (∑' n : ℕ, r ^ n) := by
      rw [tsum_mul_left]
      gcongr
      exact (hgeom.subtype (Set.Ioi (0 : ℕ))).tsum_le_tsum_of_inj Subtype.val
        Subtype.val_injective (fun _ _ => by positivity) (fun _ => le_rfl) hgeom
    _ = _ := by rw [tsum_geometric_of_norm_lt_one hn, div_eq_mul_inv]


theorem no_side_bound (ε : ℝ) (he : ε = 1 ∨ ε = -1) (M : ℝ) (hM : 0 ≤ M) :
    ¬ ∀ r : ℝ, 0 < r → r < 1 → ε * series r ≤ M := by
  intro h
  obtain ⟨C, hC, hbound⟩ := dilated_side_bound ε M he hM h
  let D := 2 * Real.log 16
  have hD : 0 < D := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    (1 + (128 * 768 : ℝ) / 65 * (C * (1 + 1 / D) + 1)) (by norm_num : (1 : ℝ) < 32)
  have hex : ∃ L ≥ k, (-1 : ℝ) ^ L = ε := by
    rcases he with rfl | rfl
    · exact ⟨2 * k, by omega, by simp⟩
    · exact ⟨2 * k + 1, by omega, by simp [pow_succ]⟩
  obtain ⟨L, hL, hε⟩ := hex
  let t := sampleTime L
  let r := Real.exp (-t)
  have ht : 0 < t := sampleTime_pos _
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlower := signed_sum_lower L
  rw [magnitude_at, hε] at hlower
  have hlower' : (65 / (128 * 768) : ℝ) * 64 ^ L - 1 / 128 ≤ ε * dilated r := by
    change _ ≤ ε * dilated (Real.exp (-sampleTime L))
    rw [dilated_at_sample]
    change _ ≤ ε * ((65 / 128 : ℝ) * (∑' k, signedTerm t k) - (1 / 128 : ℝ) * r)
    rcases he with he | he <;> rw [he] at hlower ⊢ <;> nlinarith
  have hratio : 1 / (1 - r) ≤ 1 + 1 / t := by
    have he' : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hr' : r ≤ 1 / (1 + t) := by
      change Real.exp (-t) ≤ _
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) he'
    apply (div_le_iff₀ (sub_pos.mpr hr1)).mpr
    have hmul : r * (1 + t) ≤ 1 := (le_div_iff₀ (by positivity)).mp hr'
    rw [show (1 + 1 / t) * (1 - r) =
      ((1 + t) * (1 - r)) / t by field_simp; ring]
    exact (le_div_iff₀ ht).mpr (by nlinarith)
  have hupper := hbound r hr hr1
  have hscale : 0 < (2 : ℝ) ^ L := by positivity
  have hscale1 : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
  have hts : 1 / t = (2 : ℝ) ^ L / D := by
    dsimp [t, sampleTime, D]
    field_simp
  have hupper' : ε * dilated r ≤ (C * (1 + 1 / D)) * (2 : ℝ) ^ L := by
    calc
      _ ≤ C / (1 - r) := hupper
      _ ≤ C * (1 + 1 / t) := by rw [div_eq_mul_one_div]; gcongr
      _ ≤ _ := by
        rw [hts]
        have heq : (1 + 1 / D) * (2 : ℝ) ^ L = 2 ^ L + 2 ^ L / D := by ring
        rw [mul_assoc, heq]
        gcongr
  have hp : (32 : ℝ) ^ k ≤ 32 ^ L := pow_le_pow_right₀ (by norm_num) hL
  have hpow : (64 : ℝ) ^ L = 32 ^ L * 2 ^ L := by
    rw [← mul_pow]
    norm_num
  rw [hpow] at hlower'
  nlinarith [mul_le_mul_of_nonneg_right (hk.le.trans hp) hscale.le]

end SchmidtOscillation
