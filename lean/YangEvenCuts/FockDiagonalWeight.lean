import YangEvenCuts.TwoCopyTensor

/-! Diagonal weighting on the actual determinant-coordinate Fock
space and its exact commutation relations with the fermionic letters. -/
namespace YangEvenCuts
open scoped BigOperators Matrix InnerProductSpace
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
local notation "F" => Reused.Fk ι
local notation "EOp" => F→ₗ[ℂ] F

noncomputable def fockWeight (b:ι→ℝ) (S:Finset ι) : ℂ :=
  ∏ i∈S,(b i:ℂ)

noncomputable def fockD (b:ι→ℝ) : EOp :=
  Matrix.toEuclideanLin (Matrix.diagonal (fockWeight b))

theorem fockD_apply (b:ι→ℝ) (x:F) (S:Finset ι) :
    fockD b x S=fockWeight b S*x S := by
  change (Matrix.diagonal (fockWeight b)*ᵥ WithLp.ofLp x) S=_
  rw [Matrix.mulVec_diagonal]

theorem fockWeight_insert (b:ι→ℝ) (i:ι) (S:Finset ι) (hi:i∉S) :
    fockWeight b (insert i S)=(b i:ℂ)*fockWeight b S := by
  unfold fockWeight
  exact Finset.prod_insert hi

theorem fockWeight_erase (b:ι→ℝ) (i:ι) (S:Finset ι) (hi:i∈S) :
    fockWeight b S=(b i:ℂ)*fockWeight b (S.erase i) := by
  rw [← fockWeight_insert b i (S.erase i) (Finset.notMem_erase _ _),Finset.insert_erase hi]

theorem fockWeight_mul (a b:ι→ℝ) (S:Finset ι) :
    fockWeight (fun i=>a i*b i) S=fockWeight a S*fockWeight b S := by
  simp only [fockWeight,Complex.ofReal_mul,Finset.prod_mul_distrib]

theorem fockD_mul (a b:ι→ℝ) : fockD a*fockD b=fockD (fun i=>a i*b i) := by
  ext x S
  simp only [mul_apply_eq_comp,fockD_apply,fockWeight_mul]
  ring

theorem fockD_one : fockD (fun _ :ι =>1)=1 := by
  ext x S
  simp [fockD_apply,fockWeight,one_apply_eq_self]

theorem fockD_star (b:ι→ℝ) : star (fockD b)=fockD b := by
  unfold fockD
  rw [LinearMap.star_eq_adjoint,← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,Matrix.diagonal_conjTranspose]
  have he : star (fockWeight b)=fockWeight b := by
    funext i
    change star (fockWeight b i)=fockWeight b i
    simp [fockWeight,star_prod,Complex.star_def]
  rw [he]

theorem fockD_ann (b:ι→ℝ) (i:ι) :
    Reused.ann i*fockD b=(b i:ℂ) • (fockD b*Reused.ann i) := by
  ext x S
  simp only [mul_apply_eq_comp,Reused.ann_apply,fockD_apply,LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases hi:i∈S
  · simp [hi]
  · rw [if_neg hi,if_neg hi,fockWeight_insert b i S hi]
    ring

theorem fockD_cre (b:ι→ℝ) (i:ι) :
    fockD b*Reused.cre i=(b i:ℂ) • (Reused.cre i*fockD b) := by
  ext x S
  simp only [mul_apply_eq_comp,Reused.cre_apply,fockD_apply,LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases hi:i∈S
  · rw [if_pos hi,if_pos hi,fockWeight_erase b i S hi]
    ring
  · simp [hi]

end
end YangEvenCuts
