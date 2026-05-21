-- UKF(ベクトル/行列):解答。
import Mathlib

namespace UKF

open scoped Matrix

structure SigmaPointsVec (n d : ℕ) where
  pt   : Fin n → (Fin d → ℝ)
  w    : Fin n → ℝ
  mean : Fin d → ℝ
  weights_sum_one : ∑ i, w i = 1
  mean_match      : ∑ i, w i • pt i = mean

def predMeanVec {n d m : ℕ}
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (b : Fin m → ℝ)
    (s : SigmaPointsVec n d) : Fin m → ℝ :=
  ∑ i, s.w i • (L (s.pt i) + b)

theorem predMeanVec_affine {n d m : ℕ}
    (L : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (b : Fin m → ℝ) (s : SigmaPointsVec n d) :
    predMeanVec L b s = L s.mean + b := by
  unfold predMeanVec
  have hsplit : ∑ i, s.w i • (L (s.pt i) + b)
      = (∑ i, s.w i • L (s.pt i)) + (∑ i, s.w i • b) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_add]
  have h1 : ∑ i, s.w i • L (s.pt i) = L s.mean := by
    calc ∑ i, s.w i • L (s.pt i)
        = ∑ i, L (s.w i • s.pt i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [L.map_smul]
      _ = L (∑ i, s.w i • s.pt i) := by rw [map_sum]
      _ = L s.mean := by rw [s.mean_match]
  have h2 : ∑ i, s.w i • b = b := by
    rw [← Finset.sum_smul, s.weights_sum_one, one_smul]
  rw [hsplit, h1, h2]

theorem predMeanVec_matrix {n d m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (s : SigmaPointsVec n d) :
    predMeanVec (Matrix.mulVecLin A) b s = A.mulVec s.mean + b := by
  rw [predMeanVec_affine]
  simp

noncomputable def predCovVecMat {n d m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (s : SigmaPointsVec n d) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∑ i, s.w i • Matrix.vecMulVec
      (A.mulVec (s.pt i) + b - (A.mulVec s.mean + b))
      (A.mulVec (s.pt i) + b - (A.mulVec s.mean + b))

lemma centered {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (x μ : Fin d → ℝ) :
    A.mulVec x + b - (A.mulVec μ + b) = A.mulVec (x - μ) := by
  rw [Matrix.mulVec_sub]
  abel

lemma mul_vecMulVec {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (u v : Fin d → ℝ) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A.mulVec u) v := by
  ext j r
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hmv : (A.mulVec u) j = ∑ x, A j x * u x := rfl
  rw [hmv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma vecMulVec_mul_transpose {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (p : Fin m → ℝ) (v : Fin d → ℝ) :
    Matrix.vecMulVec p v * Aᵀ = Matrix.vecMulVec p (A.mulVec v) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply]
  have hmv : (A.mulVec v) k = ∑ x, A k x * v x := rfl
  rw [hmv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma vecMulVec_conj {d m : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (u v : Fin d → ℝ) :
    Matrix.vecMulVec (A.mulVec u) (A.mulVec v) = A * Matrix.vecMulVec u v * Aᵀ := by
  rw [mul_vecMulVec, vecMulVec_mul_transpose]

theorem predCovVecMat_affine {n d m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (s : SigmaPointsVec n d)
    (P : Matrix (Fin d) (Fin d) ℝ)
    (cov_match :
      ∑ i, s.w i • Matrix.vecMulVec (s.pt i - s.mean) (s.pt i - s.mean) = P) :
    predCovVecMat A b s = A * P * Aᵀ := by
  unfold predCovVecMat
  simp only [centered, vecMulVec_conj]
  rw [← cov_match, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul, Matrix.smul_mul]

#print axioms predMeanVec_affine
#print axioms predCovVecMat_affine

end UKF
