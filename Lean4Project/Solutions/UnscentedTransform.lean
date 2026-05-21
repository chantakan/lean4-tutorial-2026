-- UKF(スカラー):解答。
import Mathlib

namespace UKF

structure SigmaPoints (n : ℕ) where
  pt   : Fin n → ℝ
  w    : Fin n → ℝ
  mean : ℝ
  cov  : ℝ
  weights_sum_one : ∑ i, w i = 1
  mean_match      : ∑ i, w i * pt i = mean
  cov_match       : ∑ i, w i * (pt i - mean) ^ 2 = cov

def predMean {n : ℕ} (a b : ℝ) (s : SigmaPoints n) : ℝ :=
  ∑ i, s.w i * (a * s.pt i + b)

def predCov {n : ℕ} (a b : ℝ) (s : SigmaPoints n) : ℝ :=
  ∑ i, s.w i * ((a * s.pt i + b) - predMean a b s) ^ 2

theorem predMean_affine {n : ℕ} (a b : ℝ) (s : SigmaPoints n) :
    predMean a b s = a * s.mean + b := by
  unfold predMean
  calc ∑ i, s.w i * (a * s.pt i + b)
      = ∑ i, (a * (s.w i * s.pt i) + b * s.w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = a * (∑ i, s.w i * s.pt i) + b * (∑ i, s.w i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = a * s.mean + b * 1 := by rw [s.mean_match, s.weights_sum_one]
    _ = a * s.mean + b := by ring

theorem predCov_affine {n : ℕ} (a b : ℝ) (s : SigmaPoints n) :
    predCov a b s = a ^ 2 * s.cov := by
  unfold predCov
  simp only [predMean_affine]
  calc ∑ i, s.w i * ((a * s.pt i + b) - (a * s.mean + b)) ^ 2
      = ∑ i, a ^ 2 * (s.w i * (s.pt i - s.mean) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = a ^ 2 * ∑ i, s.w i * (s.pt i - s.mean) ^ 2 := by rw [← Finset.mul_sum]
    _ = a ^ 2 * s.cov := by rw [s.cov_match]

theorem sum_const_weights (c : ℝ) (n : ℕ) :
    ∑ _i ∈ Finset.range n, c = (n : ℝ) * c := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem predCov_nonneg {n : ℕ} (a b : ℝ) (s : SigmaPoints n)
    (hw : ∀ i, 0 ≤ s.w i) : 0 ≤ predCov a b s := by
  unfold predCov
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hw i) (sq_nonneg _)

theorem sum_w_sq {n : ℕ} (s : SigmaPoints n) :
    ∑ i, s.w i * (s.pt i) ^ 2 = s.mean ^ 2 + s.cov := by
  have key : ∑ i, s.w i * (s.pt i) ^ 2
      = (∑ i, s.w i * (s.pt i - s.mean) ^ 2)
        + 2 * s.mean * (∑ i, s.w i * s.pt i)
        - s.mean ^ 2 * (∑ i, s.w i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [key, s.cov_match, s.mean_match, s.weights_sum_one]
  ring

def utMean {n : ℕ} (g : ℝ → ℝ) (s : SigmaPoints n) : ℝ :=
  ∑ i, s.w i * g (s.pt i)

theorem utMean_exact_of_affine {n : ℕ} (a b : ℝ) (s : SigmaPoints n) :
    utMean (fun x => a * x + b) s = a * s.mean + b :=
  predMean_affine a b s

theorem utMean_exact_of_quadratic {n : ℕ} (c₂ c₁ c₀ : ℝ) (s : SigmaPoints n) :
    utMean (fun x => c₂ * x ^ 2 + c₁ * x + c₀) s
      = c₂ * (s.mean ^ 2 + s.cov) + c₁ * s.mean + c₀ := by
  have split : ∑ i, s.w i * (c₂ * (s.pt i) ^ 2 + c₁ * s.pt i + c₀)
      = c₂ * (∑ i, s.w i * (s.pt i) ^ 2)
        + c₁ * (∑ i, s.w i * s.pt i)
        + c₀ * (∑ i, s.w i) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  show ∑ i, s.w i * (c₂ * (s.pt i) ^ 2 + c₁ * s.pt i + c₀)
      = c₂ * (s.mean ^ 2 + s.cov) + c₁ * s.mean + c₀
  rw [split, sum_w_sq s, s.mean_match, s.weights_sum_one]
  ring

theorem utMean_third_order_error
    {n : ℕ} (g : ℝ → ℝ) (s : SigmaPoints n) (trueMean : ℝ)
    (hg : ContDiff ℝ 2 g) :
    ∃ C : ℝ, |utMean g s - trueMean| ≤ C * |s.cov| := by
  sorry

#print axioms utMean_exact_of_quadratic
#print axioms utMean_third_order_error

end UKF
