import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

open Matrix
open scoped BigOperators Kronecker Polynomial ComplexOrder

namespace GiniPure

noncomputable def rootSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : ℝ :=
  (M.charpoly.roots.map fun z : ℂ => Real.sqrt z.re).sum

theorem sum_sqrt_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (∑ i, Real.sqrt (hM.eigenvalues i)) = rootSum M := by
  rw [rootSum, hM.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp [Function.comp_def]

theorem rootSum_of_charpoly_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : Matrix ι ι ℂ} {N : Matrix κ κ ℂ}
    (h : M.charpoly = N.charpoly) : rootSum M = rootSum N := by
  unfold rootSum
  rw [h]

theorem rootSum_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : rootSum Mᵀ = rootSum M :=
  rootSum_of_charpoly_eq (Matrix.charpoly_transpose M)

private theorem sum_zero_roots (k : ℕ) :
    ((k • ({0} : Multiset ℂ)).map fun x => Real.sqrt x.re).sum = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [succ_nsmul, ih]

private theorem rootSum_mul_comm_of_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (C : Matrix ι κ ℂ) (D : Matrix κ ι ℂ)
    (h : Fintype.card κ ≤ Fintype.card ι) : rootSum (C * D) = rootSum (D * C) := by
  have hc := Matrix.charpoly_mul_comm_of_le C D h
  have hp : (Polynomial.X : ℂ[X]) ^ (Fintype.card ι - Fintype.card κ) *
      (D * C).charpoly ≠ 0 := by
    rw [← hc]
    exact (Matrix.charpoly_monic _).ne_zero
  unfold rootSum
  rw [hc, Polynomial.roots_mul hp, Polynomial.roots_X_pow, Multiset.map_add,
    Multiset.sum_add, sum_zero_roots, zero_add]

theorem rootSum_mul_comm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (C : Matrix ι κ ℂ) (D : Matrix κ ι ℂ) :
    rootSum (C * D) = rootSum (D * C) := by
  rcases le_total (Fintype.card κ) (Fintype.card ι) with h | h
  · exact rootSum_mul_comm_of_le C D h
  · exact (rootSum_mul_comm_of_le D C h).symm

private theorem rootSum_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) :
    rootSum (Matrix.diagonal fun i => (f i : ℂ)) = ∑ i, Real.sqrt (f i) := by
  unfold rootSum
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp_rw [Polynomial.roots_X_sub_C]
    simp [Multiset.bind_singleton, Multiset.map_map]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (f i : ℂ)

private theorem charpoly_kronecker_spectral {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : Matrix ι ι ℂ} {N : Matrix κ κ ℂ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) :
    (M ⊗ₖ N).charpoly =
      (Matrix.diagonal fun i : ι × κ =>
        (hM.eigenvalues i.1 : ℂ) * (hN.eigenvalues i.2 : ℂ)).charpoly := by
  let U : Matrix ι ι ℂ := hM.eigenvectorUnitary
  let V : Matrix κ κ ℂ := hN.eigenvectorUnitary
  let A := Matrix.diagonal fun i => (hM.eigenvalues i : ℂ)
  let B := Matrix.diagonal fun i => (hN.eigenvalues i : ℂ)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hN.eigenvectorUnitary
  have hMA : M = U * A * Uᴴ := by
    simpa [U, A, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hM.spectral_theorem
  have hNB : N = V * B * Vᴴ := by
    simpa [V, B, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hN.spectral_theorem
  calc
    (M ⊗ₖ N).charpoly = ((U ⊗ₖ V) * (A ⊗ₖ B) * (Uᴴ ⊗ₖ Vᴴ)).charpoly := by
      rw [hMA, hNB, Matrix.mul_kronecker_mul (U * A) Uᴴ (V * B) Vᴴ,
        Matrix.mul_kronecker_mul U A V B]
    _ = ((Uᴴ ⊗ₖ Vᴴ) * ((U ⊗ₖ V) * (A ⊗ₖ B))).charpoly :=
      Matrix.charpoly_mul_comm _ _
    _ = (A ⊗ₖ B).charpoly := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hU, hV,
        Matrix.one_kronecker_one, one_mul]
    _ = _ := by
      change (Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) ⊗ₖ
        Matrix.diagonal (fun i => (hN.eigenvalues i : ℂ))).charpoly = _
      rw [Matrix.diagonal_kronecker_diagonal]

theorem rootSum_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {M : Matrix ι ι ℂ} {N : Matrix κ κ ℂ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) :
    rootSum (M ⊗ₖ N) = rootSum M * rootSum N := by
  rw [rootSum_of_charpoly_eq (charpoly_kronecker_spectral hM.isHermitian hN.isHermitian)]
  rw [← sum_sqrt_eigenvalues hM.isHermitian, ← sum_sqrt_eigenvalues hN.isHermitian]
  have hcast : (fun i : ι × κ =>
      (hM.isHermitian.eigenvalues i.1 : ℂ) * (hN.isHermitian.eigenvalues i.2 : ℂ)) =
      (fun i : ι × κ =>
        ((hM.isHermitian.eigenvalues i.1 * hN.isHermitian.eigenvalues i.2 : ℝ) : ℂ)) := by
    funext i
    exact (Complex.ofReal_mul _ _).symm
  rw [hcast, rootSum_diagonal, Fintype.sum_prod_type, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact Real.sqrt_mul (hM.eigenvalues_nonneg i) _

end GiniPure
