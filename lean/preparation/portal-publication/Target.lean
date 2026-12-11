import Mathlib

open scoped BigOperators

noncomputable def SchmidtBoundedSmoothing.q (n : ℕ) : ℤ :=
  PowerSeries.coeff n
    (∏ m ∈ Finset.Icc 1 n, (1 + (PowerSeries.X : PowerSeries ℤ) ^ m))

noncomputable def SchmidtBoundedSmoothing.qStar (n : ℕ) : ℤ :=
  PowerSeries.coeff n
    (∏ m ∈ Finset.Icc 1 n,
      ∑ k ∈ Finset.range (n + 1), (-((PowerSeries.X : PowerSeries ℤ) ^ m)) ^ k)

def SchmidtBoundedSmoothing.input : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else if 2 ∣ n then 10 else 2, by simp⟩

noncomputable def SchmidtBoundedSmoothing.convolve
    (g : ArithmeticFunction ℝ) (kernel : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, g j * (kernel (n - j) : ℝ)

noncomputable def SchmidtBoundedSmoothing.sign (x : ℝ) : ℤ :=
  if x < 0 then -1 else 1

def SchmidtBoundedSmoothing.bothSigns (s : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N →
    (∃ n : ℕ, N ≤ n ∧ 0 < s n) ∧
    (∃ n : ℕ, N ≤ n ∧ s n < 0)

def wishpool_target_prop : Prop :=
  let f := SchmidtBoundedSmoothing.input
  (∀ n : ℕ, 1 ≤ n → f n = 2 ∨ f n = 10) ∧
  f 1 = 2 ∧ f 2 = 10 ∧
  (∀ n : ℕ, 3 ≤ n → f n ≤ 10 * |(SchmidtBoundedSmoothing.qStar n : ℝ)|) ∧
  ∃ g : ArithmeticFunction ℝ,
    f * g = 1 ∧ g * f = 1 ∧
    let c1 := SchmidtBoundedSmoothing.convolve g SchmidtBoundedSmoothing.q
    let c2 := SchmidtBoundedSmoothing.convolve g SchmidtBoundedSmoothing.qStar
    SchmidtBoundedSmoothing.bothSigns c1 ∧
    SchmidtBoundedSmoothing.bothSigns (fun n => (-1 : ℝ) ^ n * c2 n) ∧
    (∀ N : ℕ, 1 ≤ N → ∃ n : ℕ, N ≤ n ∧
      SchmidtBoundedSmoothing.sign (c2 (n + 1)) ≠ -(SchmidtBoundedSmoothing.sign (c2 n))) ∧
    (∀ N : ℕ, 1 ≤ N → ∃ m n : ℕ, N ≤ m ∧ N ≤ n ∧
      SchmidtBoundedSmoothing.sign (c1 m) ≠ SchmidtBoundedSmoothing.sign (c1 n))
