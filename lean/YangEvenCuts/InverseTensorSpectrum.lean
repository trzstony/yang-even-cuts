import YangEvenCuts.InverseLocalSpectrum
import YangEvenCuts.InversePairedProduct
namespace YangEvenCuts
open scoped BigOperators Matrix
set_option maxHeartbeats 400000
variable {n:ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]

noncomputable def inverseTensorMatrix (M:Fin n→Matrix ι ι ℂ):Matrix (Fin n→ι) (Fin n→ι) ℂ:=
  fun s t=>∏ i:Fin n,M i (s i) (t i)

theorem inverseTensorMatrix_mul (M N:Fin n→Matrix ι ι ℂ):
    inverseTensorMatrix M*inverseTensorMatrix N=inverseTensorMatrix (fun i=>M i*N i):=by
  ext s t
  simp only [Matrix.mul_apply,inverseTensorMatrix,←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j=>M i (s i) j*N i j (t i))).symm

theorem inverseTensorMatrix_star (M:Fin n→Matrix ι ι ℂ):
    (inverseTensorMatrix M).conjTranspose=inverseTensorMatrix (fun i=>(M i).conjTranspose):=by
  ext s t
  change star (∏ i:Fin n,M i (t i) (s i))=∏ i:Fin n,star (M i (t i) (s i))
  exact map_prod (starRingEnd ℂ) (fun i:Fin n=>M i (t i) (s i)) Finset.univ

theorem inverseTensorMatrix_one:
    inverseTensorMatrix (fun _ :Fin n=>(1:Matrix ι ι ℂ))=1:=by
  ext s t
  by_cases h:s=t
  · subst t; simp [inverseTensorMatrix]
  · have ha:∃ i,s i≠t i:=by by_contra! H; exact h (funext H)
    obtain ⟨i,hi⟩:=ha
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem inverseTensorMatrix_unitary (M:Fin n→Matrix ι ι ℂ) (hm:∀ i,(M i).conjTranspose*M i=1):
    (inverseTensorMatrix M).conjTranspose*inverseTensorMatrix M=1:=by
  rw [inverseTensorMatrix_star,inverseTensorMatrix_mul]
  simp only [hm,inverseTensorMatrix_one]

theorem inverseTensorMatrix_diagonal (v:Fin n→ι→ℂ):
    inverseTensorMatrix (fun i=>Matrix.diagonal (v i))=Matrix.diagonal (fun t=>∏ i:Fin n,v i (t i)):=by
  ext s t
  by_cases h:s=t
  · subst t; simp [inverseTensorMatrix]
  · have ha:∃ i,s i≠t i:=by by_contra! H; exact h (funext H)
    obtain ⟨i,hi⟩:=ha
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

theorem inverseTensorMatrix_diagonalize (M U:Fin n→Matrix ι ι ℂ) (v:Fin n→ι→ℂ)
    (hm:∀ i,(U i).conjTranspose*M i*U i=Matrix.diagonal (v i)):
    (inverseTensorMatrix U).conjTranspose*inverseTensorMatrix M*inverseTensorMatrix U=
      Matrix.diagonal (fun t=>∏ i:Fin n,v i (t i)):=by
  rw [inverseTensorMatrix_star,inverseTensorMatrix_mul,inverseTensorMatrix_mul]
  simp only [hm,inverseTensorMatrix_diagonal]

end YangEvenCuts
