import Mathlib

open scoped BigOperators

noncomputable def SchmidtBoundedSmoothing.q (n : ℕ) : ℤ :=
  PowerSeries.coeff n
    (∏ m ∈ Finset.Icc 1 n, (1 + (PowerSeries.X : PowerSeries ℤ) ^ m))

noncomputable def SchmidtBoundedSmoothing.qStar (n : ℕ) : ℤ :=
  PowerSeries.coeff n
    (∏ m ∈ Finset.Icc 1 n,
      ∑ k ∈ Finset.range (n + 1), (-((PowerSeries.X : PowerSeries ℤ) ^ m)) ^ k)

noncomputable def SchmidtBoundedSmoothing.convolve
    (g : ArithmeticFunction ℝ) (kernel : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, g j * (kernel (n - j) : ℝ)

noncomputable def SchmidtBoundedSmoothing.sign (x : ℝ) : ℤ :=
  if x < 0 then -1 else 1

def wishpool_target_prop : Prop :=
  ∀ f g : ArithmeticFunction ℝ,
    (∀ n : ℕ, 1 ≤ n → 1 ≤ f n) →
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n → |f n| ≤ C * |(SchmidtBoundedSmoothing.qStar n : ℝ)|) →
    f * g = 1 → g * f = 1 →
    let c1 := SchmidtBoundedSmoothing.convolve g SchmidtBoundedSmoothing.q
    let c2 := SchmidtBoundedSmoothing.convolve g SchmidtBoundedSmoothing.qStar
    (∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      SchmidtBoundedSmoothing.sign (c2 (n + 1)) =
        -(SchmidtBoundedSmoothing.sign (c2 n))) ∧
    (∃ N : ℕ, 1 ≤ N ∧ ∃ s : ℤ, ∀ n : ℕ, N ≤ n →
      SchmidtBoundedSmoothing.sign (c1 n) = s)
