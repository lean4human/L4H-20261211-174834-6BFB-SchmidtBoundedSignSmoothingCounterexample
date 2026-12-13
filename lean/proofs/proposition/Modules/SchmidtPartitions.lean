import Target

open scoped BigOperators

namespace SchmidtPartitions

private theorem power_zero_beyond {R : Type*} [CommRing R] (u : R) {n k : ℕ}
    (hu : u ^ (n + 1) = 0) (hk : n < k) : u ^ k = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, hu, zero_mul]

private theorem even_image (n : ℕ) :
    ((Finset.Icc 1 (n / 2)).image fun m => 2 * m) =
      (Finset.Icc 1 n).filter (fun m => ¬ Odd m) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro ⟨m, ⟨hm, hm'⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩,
      Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr ⟨m, rfl⟩)⟩
  · rintro ⟨⟨hk, hk'⟩, hodd⟩
    obtain ⟨m, rfl⟩ := (Nat.not_odd_iff_even.mp hodd).two_dvd
    exact ⟨m, ⟨by omega, by omega⟩, rfl⟩

private theorem product_pair {R : Type*} [CommRing R] (u : R) (s : Finset ℕ) :
    (∏ m ∈ s, (1 - u ^ m)) * (∏ m ∈ s, (1 + u ^ m)) =
      ∏ m ∈ s, (1 - u ^ (2 * m)) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro m _
  rw [mul_comm 2 m, pow_mul]
  ring

/-- When the degree is truncated above n, the signed partition product has
the distinct-odd partition product as an inverse. -/
theorem product_signed_mul_odd {R : Type*} [CommRing R] (u : R) (n : ℕ)
    (hu : u ^ (n + 1) = 0)
    (hc : IsUnit (∏ m ∈ (Finset.Icc 1 n).filter (fun m => ¬ Odd m), (1 - u ^ m))) :
    (∏ m ∈ Finset.Icc 1 n, (1 + (-u) ^ m)) *
      (∏ m ∈ (Finset.Icc 1 n).filter Odd, (1 + u ^ m)) = 1 := by
  let all := Finset.Icc 1 n
  let odd := all.filter Odd
  let even := all.filter (fun m => ¬ Odd m)
  have hsign :
      (∏ m ∈ all, (1 + (-u) ^ m)) =
        (∏ m ∈ odd, (1 - u ^ m)) * (∏ m ∈ even, (1 + u ^ m)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not all Odd (fun m => 1 + (-u) ^ m)]
    congr 1
    · apply Finset.prod_congr rfl
      intro m hm
      have ho : Odd m := (Finset.mem_filter.mp hm).2
      rw [ho.neg_pow, sub_eq_add_neg]
    · apply Finset.prod_congr rfl
      intro m hm
      have he : Even m := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hm).2
      rw [he.neg_pow]
  have htruncate :
      (∏ m ∈ all, (1 - u ^ (2 * m))) = ∏ m ∈ even, (1 - u ^ m) := by
    rw [show even = ((Finset.Icc 1 (n / 2)).image fun m => 2 * m) from (even_image n).symm,
      Finset.prod_image (by intro a ha b hb hab; change 2 * a = 2 * b at hab; omega)]
    symm
    refine Finset.prod_subset ?_ ?_
    · intro k hk
      simp only [all, Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk hk'
      simp only [all, Finset.mem_Icc] at hk hk'
      rw [power_zero_beyond u hu (by omega), sub_zero]
  have h :
      ((∏ m ∈ all, (1 + (-u) ^ m)) * (∏ m ∈ odd, (1 + u ^ m))) *
        (∏ m ∈ even, (1 - u ^ m)) = (1 : R) * (∏ m ∈ even, (1 - u ^ m)) := by
    rw [hsign, one_mul]
    calc
      _ = ((∏ m ∈ odd, (1 - u ^ m)) * (∏ m ∈ odd, (1 + u ^ m))) *
          ((∏ m ∈ even, (1 - u ^ m)) * (∏ m ∈ even, (1 + u ^ m))) := by ac_rfl
      _ = _ := by
        rw [product_pair, product_pair]
        change (∏ m ∈ all.filter Odd, (1 - u ^ (2 * m))) *
          (∏ m ∈ all.filter (fun m => ¬ Odd m), (1 - u ^ (2 * m))) =
            ∏ m ∈ even, (1 - u ^ m)
        rw [Finset.prod_filter_mul_prod_filter_not, htruncate]
  exact hc.mul_right_cancel h


theorem product_geom_inverse {R : Type*} [CommRing R] (u : R) (n : ℕ)
    (hu : u ^ (n + 1) = 0) :
    (∏ m ∈ Finset.Icc 1 n, (1 + (-u) ^ m)) *
      (∏ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range (n + 1), (-((-u) ^ m)) ^ k) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one ?_
  intro m hm
  have hpos := (Finset.mem_Icc.mp hm).1
  have hnil : (-((-u) ^ m)) ^ (n + 1) = 0 := by
    have hpow : ((-u) ^ m) ^ (n + 1) = 0 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_pow, hu, mul_zero, zero_pow (by omega)]
    rw [neg_pow, hpow, mul_zero]
  rw [mul_comm]
  simpa only [sub_neg_eq_add, hnil, sub_zero] using
    geom_sum_mul_neg (-((-u) ^ m)) (n + 1)

theorem rescaled_geom_coeff (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale (-1 : ℤ)
      (∏ m ∈ Finset.Icc 1 n,
        ∑ k ∈ Finset.range (n + 1), (-((PowerSeries.X : PowerSeries ℤ) ^ m)) ^ k)) =
      PowerSeries.coeff n (∏ m ∈ (Finset.Icc 1 n).filter Odd, (1 + PowerSeries.X ^ m)) := by
  let I : Ideal (PowerSeries ℤ) := Ideal.span {(PowerSeries.X : PowerSeries ℤ) ^ (n + 1)}
  let π := Ideal.Quotient.mk I
  let u := π (PowerSeries.X : PowerSeries ℤ)
  have hu : u ^ (n + 1) = 0 := by
    rw [show u = π PowerSeries.X by rfl, ← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by simp)
  have hunit : IsUnit (∏ m ∈ (Finset.Icc 1 n).filter (fun m => ¬ Odd m), (1 - u ^ m)) := by
    have unit_factor : ∀ m ∈ (Finset.Icc 1 n).filter (fun m => ¬ Odd m),
        IsUnit (1 - u ^ m) := by
      intro m hm
      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      apply IsNilpotent.isUnit_one_sub
      refine ⟨n + 1, ?_⟩
      rw [← pow_mul]
      apply power_zero_beyond u hu
      have hh : 1 * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right _ hm1
      omega
    generalize ht : (Finset.Icc 1 n).filter (fun m => ¬ Odd m) = t at unit_factor ⊢
    clear ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert m t hm ih =>
        rw [Finset.prod_insert hm]
        exact (unit_factor m (Finset.mem_insert_self _ _)).mul
          (ih fun k hk => unit_factor k (Finset.mem_insert_of_mem hk))
  have hA := product_signed_mul_odd u n hu hunit
  have hB := product_geom_inverse u n hu
  have he := (IsUnit.of_mul_eq_one _ hA).mul_left_cancel (hB.trans hA.symm)
  apply sub_eq_zero.mp
  rw [← map_sub]
  refine (PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq.mp ?_))) n (Nat.lt_succ_self n)
  simpa only [map_prod, map_sum, map_pow, map_neg, map_add, map_one,
    PowerSeries.rescale_neg_one_X] using he



noncomputable def productFor (parts : Finset ℕ) : PowerSeries ℤ :=
  ∏ m ∈ parts, (1 + PowerSeries.X ^ m)

theorem coeff_productFor (parts : Finset ℕ) (n : ℕ) :
    PowerSeries.coeff n (productFor parts) =
      ∑ subset ∈ parts.powerset, if n = (∑ m ∈ subset, m) then 1 else 0 := by
  unfold productFor
  rw [Finset.prod_one_add, map_sum]
  apply Finset.sum_congr rfl
  intro subset _
  have h := Finset.prod_pow_eq_pow_sum subset id (PowerSeries.X : PowerSeries ℤ)
  simp only [id_eq] at h
  rw [h, PowerSeries.coeff_X_pow]

theorem one_le_coeff_of_subset {parts chosen : Finset ℕ} {n : ℕ}
    (hs : chosen ⊆ parts) (hn : ∑ m ∈ chosen, m = n) :
    1 ≤ PowerSeries.coeff n (productFor parts) := by
  rw [coeff_productFor]
  have hmem : chosen ∈ parts.powerset := Finset.mem_powerset.mpr hs
  have hnonneg : ∀ s ∈ parts.powerset, (0 : ℤ) ≤ if n = (∑ m ∈ s, m) then 1 else 0 := by
    intro s _
    split <;> norm_num
  have h := Finset.single_le_sum hnonneg hmem
  simpa only [hn, ite_true] using h

theorem one_le_odd_coeff (n : ℕ) (hn : 3 ≤ n) :
    1 ≤ PowerSeries.coeff n (productFor ((Finset.Icc 1 n).filter Odd)) := by
  by_cases hodd : Odd n
  · apply one_le_coeff_of_subset (chosen := {n})
    · simp [hodd, show 1 ≤ n by omega]
    · simp
  · apply one_le_coeff_of_subset (chosen := {1, n - 1})
    · have hlast : Odd (n - 1) := (Nat.odd_sub' (show 1 ≤ n by omega)).mpr (by simpa using Nat.not_odd_iff_even.mp hodd)
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      obtain rfl | rfl := hk
      · simp [show 1 ≤ n by omega]
      · simp [hlast, show 1 ≤ n - 1 by omega]
    · have hne : 1 ≠ n - 1 := by omega
      rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
      omega


theorem qStar_abs_ge_one (n : ℕ) (hn : 3 ≤ n) :
    (1 : ℤ) ≤ |SchmidtBoundedSmoothing.qStar n| := by
  have hh := rescaled_geom_coeff n
  rw [PowerSeries.coeff_rescale] at hh
  change (-1 : ℤ) ^ n * SchmidtBoundedSmoothing.qStar n =
    PowerSeries.coeff n (productFor ((Finset.Icc 1 n).filter Odd)) at hh
  have hpos := one_le_odd_coeff n hn
  rw [← hh] at hpos
  calc
    1 ≤ (-1 : ℤ) ^ n * SchmidtBoundedSmoothing.qStar n := hpos
    _ ≤ |(-1 : ℤ) ^ n * SchmidtBoundedSmoothing.qStar n| := le_abs_self _
    _ = |SchmidtBoundedSmoothing.qStar n| := by simp [abs_mul, abs_pow]


theorem coeff_nonneg (parts : Finset ℕ) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (productFor parts) := by
  rw [coeff_productFor]
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem coeff_product_stable {k n : ℕ} (h : k ≤ n) :
    PowerSeries.coeff k (productFor (Finset.Icc 1 n)) = SchmidtBoundedSmoothing.q k := by
  unfold SchmidtBoundedSmoothing.q
  change PowerSeries.coeff k (productFor (Finset.Icc 1 n)) =
    PowerSeries.coeff k (productFor (Finset.Icc 1 k))
  rw [coeff_productFor, coeff_productFor]
  symm
  refine Finset.sum_subset (Finset.powerset_mono.mpr ?_) ?_
  · intro j hj
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨hl, hu.trans h⟩
  · intro t hn hk
    apply ite_eq_right
    intro hsum
    apply hk
    apply Finset.mem_powerset.mpr
    intro j hj
    have hlarge := Finset.mem_Icc.mp ((Finset.mem_powerset.mp hn) hj)
    have hsmall : j ≤ ∑ m ∈ t, m :=
      Finset.single_le_sum (f := fun m : ℕ => m) (fun _ _ => Nat.zero_le _) hj
    exact Finset.mem_Icc.mpr ⟨hlarge.1, hsmall.trans hsum.ge⟩


/-- A finite product bounds every partial sum of the weighted partition counts. -/
theorem q_partial_bound {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    ∑ j ∈ Finset.range N, (SchmidtBoundedSmoothing.q j : ℝ) * r ^ j ≤
      ∏ m ∈ Finset.Icc 1 N, (1 + r ^ m) := by
  let f : Polynomial ℤ := ∏ m ∈ Finset.Icc 1 N, (1 + Polynomial.X ^ m)
  have hf : (f : PowerSeries ℤ) = productFor (Finset.Icc 1 N) := by
    unfold f productFor
    change Polynomial.coeToPowerSeries.ringHom (∏ m ∈ Finset.Icc 1 N, (1 + Polynomial.X ^ m)) = _
    simp only [map_prod, map_add, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X]
  have hcoeff (j : ℕ) : f.coeff j =
      PowerSeries.coeff j (productFor (Finset.Icc 1 N)) := by
    rw [← hf, Polynomial.coeff_coe]
  have heval : Polynomial.aeval r f = ∏ m ∈ Finset.Icc 1 N, (1 + r ^ m) := by
    simp [f]
  rw [← heval, Polynomial.aeval_eq_sum_range' (n := max N (f.natDegree + 1)) (by omega)]
  simp only [zsmul_eq_mul]
  calc
    _ = ∑ j ∈ Finset.range N, (f.coeff j : ℝ) * r ^ j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j ≤ N := (Finset.mem_range.mp hj).le
      rw [hcoeff, coeff_product_stable hjN]
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => (f.coeff j : ℝ) * r ^ j)
        (Finset.range_mono (le_max_left _ _)) ?_
      intro j hj hj'
      have h := coeff_nonneg (Finset.Icc 1 N) j
      rw [← hcoeff] at h
      simpa using mul_nonneg (by exact_mod_cast h : 0 ≤ (f.coeff j : ℝ)) (pow_nonneg hr j)


theorem q_summable {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (SchmidtBoundedSmoothing.q n : ℝ) * r ^ n) := by
  refine summable_of_sum_range_le (c := Real.exp (∑' n : ℕ, r ^ n)) ?_ ?_
  · intro n
    exact mul_nonneg (by exact_mod_cast coeff_nonneg (Finset.Icc 1 n) n) (pow_nonneg hr n)
  · intro n
    calc
      _ ≤ ∏ m ∈ Finset.Icc 1 n, (1 + r ^ m) := q_partial_bound hr n
      _ ≤ Real.exp (∑ m ∈ Finset.Icc 1 n, r ^ m) :=
        Real.prod_one_add_le_exp_sum _ (pow_nonneg hr)
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hgeom := summable_geometric_of_norm_lt_one (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr1)
        exact hgeom.sum_le_tsum _ (fun m _ => pow_nonneg hr m)

end SchmidtPartitions
