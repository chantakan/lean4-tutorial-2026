-- UKF(スカラー):演習。sorry を埋める。解答は Solutions/。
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

-- 模範:この calc 型を下の演習でも使う。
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

-- 演習:predMean_affine と同型。simp only [predMean_affine] から calc。
theorem predCov_affine {n : ℕ} (a b : ℝ) (s : SigmaPoints n) :
    predCov a b s = a ^ 2 * s.cov := by
  sorry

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

-- 演習:χ²=(χ-μ)²+2μχ-μ² を使う。key を立てて cov_match/mean_match/weights_sum_one。
theorem sum_w_sq {n : ℕ} (s : SigmaPoints n) :
    ∑ i, s.w i * (s.pt i) ^ 2 = s.mean ^ 2 + s.cov := by
  sorry

def utMean {n : ℕ} (g : ℝ → ℝ) (s : SigmaPoints n) : ℝ :=
  ∑ i, s.w i * g (s.pt i)

theorem utMean_exact_of_affine {n : ℕ} (a b : ℝ) (s : SigmaPoints n) :
    utMean (fun x => a * x + b) s = a * s.mean + b :=
  predMean_affine a b s

-- 演習:和を c₂,c₁,c₀ で分配し、sum_w_sq・mean_match・weights_sum_one。
theorem utMean_exact_of_quadratic {n : ℕ} (c₂ c₁ c₀ : ℝ) (s : SigmaPoints n) :
    utMean (fun x => c₂ * x ^ 2 + c₁ * x + c₀) s
      = c₂ * (s.mean ^ 2 + s.cov) + c₁ * s.mean + c₀ := by
  sorry

-- 未解決(解析・測度論)。挑戦したい人向け。
theorem utMean_third_order_error
    {n : ℕ} (g : ℝ → ℝ) (s : SigmaPoints n) (trueMean : ℝ)
    (hg : ContDiff ℝ 2 g) :
    ∃ C : ℝ, |utMean g s - trueMean| ≤ C * |s.cov| := by
  sorry

end UKF
