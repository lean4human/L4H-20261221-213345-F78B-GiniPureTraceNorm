import Target
import GramSpectrum

open Matrix
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

namespace GiniPure

variable {A B : Type*}

private def conjugate (C : Matrix A B ℂ) : Matrix A B ℂ := fun a b => star (C a b)

private theorem conjugate_left_gram [Fintype B] (C : Matrix A B ℂ) :
    conjugate C * (conjugate C)ᴴ = (C * Cᴴ)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    conjugate, star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem conjugate_right_gram [Fintype A] (C : Matrix A B ℂ) :
    (conjugate C)ᴴ * conjugate C = (Cᴴ * C)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    conjugate, star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem realignment_eq (C : Matrix A B ℂ) :
    realignment (branchDensity C) = C ⊗ₖ conjugate C := by
  ext i j
  rcases i with ⟨a, a'⟩
  rcases j with ⟨b, b'⟩
  rfl

private theorem partialTranspose_gram [Fintype A] [Fintype B] (C : Matrix A B ℂ) :
    let P := partialTransposeA (branchDensity C)
    P * Pᴴ = (conjugate C * (conjugate C)ᴴ) ⊗ₖ ((conjugate C)ᴴ * conjugate C) := by
  dsimp only
  ext i j
  rcases i with ⟨a, b⟩
  rcases j with ⟨a', b'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    partialTransposeA, branchDensity, conjugate, star_mul, star_star]
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private theorem realignment_gram [Fintype B] (C : Matrix A B ℂ) :
    let R := realignment (branchDensity C)
    R * Rᴴ = (C * Cᴴ) ⊗ₖ (conjugate C * (conjugate C)ᴴ) := by
  dsimp only
  rw [realignment_eq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

private theorem traceNorm_eq_rootSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (M : Matrix ι κ ℂ) : rectangularTraceNorm M = rootSum (M * Mᴴ) :=
  sum_sqrt_eigenvalues (Matrix.isHermitian_mul_conjTranspose_self M)

private theorem schmidtAmplitudeSum_eq_rootSum [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (C : Matrix A B ℂ) :
    schmidtAmplitudeSum C = rootSum (C * Cᴴ) := by
  unfold schmidtAmplitudeSum
  split
  · exact sum_sqrt_eigenvalues (Matrix.isHermitian_mul_conjTranspose_self C)
  · rw [sum_sqrt_eigenvalues (Matrix.isHermitian_mul_conjTranspose_self Cᴴ),
      Matrix.conjTranspose_conjTranspose, rootSum_mul_comm Cᴴ C]

theorem trace_norm_identities [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (C : Matrix A B ℂ) :
    rectangularTraceNorm (partialTransposeA (branchDensity C)) = (schmidtAmplitudeSum C)^2 ∧
      rectangularTraceNorm (realignment (branchDensity C)) = (schmidtAmplitudeSum C)^2 := by
  simp only [schmidtAmplitudeSum_eq_rootSum, pow_two]
  have hLeft := Matrix.posSemidef_self_mul_conjTranspose (conjugate C)
  have hRight := Matrix.posSemidef_conjTranspose_mul_self (conjugate C)
  have hOriginal := Matrix.posSemidef_self_mul_conjTranspose C
  constructor
  · rw [traceNorm_eq_rootSum, partialTranspose_gram, rootSum_kronecker hLeft hRight,
      conjugate_left_gram, conjugate_right_gram, rootSum_transpose, rootSum_transpose,
      rootSum_mul_comm Cᴴ C]
  · rw [traceNorm_eq_rootSum, realignment_gram, rootSum_kronecker hOriginal hLeft,
      conjugate_left_gram, rootSum_transpose]

end GiniPure
