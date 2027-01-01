import YangEvenCuts.ComplexRotationReturn
import YangEvenCuts.WedgeOverlapExpansion

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def inverseOverlapLeft (t:ι→ℝ) (x:Reused.Fk ι) : CopyFock ι :=
  IsNilpotent.exp (copyContraction (fun i=>(t i)⁻¹))
    (tensorVec (fockD (fun i=>Real.sqrt (t i)) (conjFock x)) (fockD (fun i=>Real.sqrt (t i)) x))

noncomputable def inverseOverlapRight (t:ι→ℝ) (y:Reused.Fk ι) : CopyFock ι :=
  IsNilpotent.exp (copyContraction (fun i=> -t i))
    (tensorVec (fockD (fun i=>(Real.sqrt (t i))⁻¹) (conjFock y)) (fockD (fun i=>(Real.sqrt (t i))⁻¹) y))

noncomputable def inverseOverlapTerm (negative:Bool) (f:Reused.Fk ι) (K I J:Finset ι) : ℂ :=
  if Disjoint K I ∧ Disjoint K J then
    (if negative then (-1:ℂ)^K.card else 1)*removalPairSign K I J*
      star (f (K∪I))*f (K∪J) else 0

theorem inverseOverlapLeft_coeff (t:ι→ℝ) (ht:∀ i,0<t i) (x:Reused.Fk ι) (I J:Finset ι) :
    inverseOverlapLeft t x (I,J)=fockWeight (fun i=>Real.sqrt (t i)) I*
      fockWeight (fun i=>Real.sqrt (t i)) J* ∑ K:Finset ι,inverseOverlapTerm false x K I J := by
  unfold inverseOverlapLeft
  rw [copyContraction_weighted_exp_apply]
  have he : (fun i=>(t i)⁻¹*Real.sqrt (t i)^2)=(fun _ :ι=>1) := by
    funext i
    rw [Real.sq_sqrt (ht i).le,inv_mul_cancel₀ (ht i).ne']
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro K hK
  simp [inverseOverlapTerm,fockWeight,conjFock]

theorem inverseOverlapRight_coeff (t:ι→ℝ) (ht:∀ i,0<t i) (y:Reused.Fk ι) (I J:Finset ι) :
    inverseOverlapRight t y (I,J)=fockWeight (fun i=>(Real.sqrt (t i))⁻¹) I*
      fockWeight (fun i=>(Real.sqrt (t i))⁻¹) J* ∑ L:Finset ι,inverseOverlapTerm true y L I J := by
  unfold inverseOverlapRight
  rw [copyContraction_weighted_exp_apply]
  have he : (fun i=> -t i*((Real.sqrt (t i))⁻¹)^2)=(fun _ :ι=> -1) := by
    funext i
    rw [inv_pow,Real.sq_sqrt (ht i).le,neg_mul,mul_inv_cancel₀ (ht i).ne']
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro L hL
  simp [inverseOverlapTerm,fockWeight,conjFock]


noncomputable def inverseOverlapFourTerm (x y:Reused.Fk ι) (q:FourSets ι) : ℂ :=
  (-1:ℂ)^q.2.1.card*(removalPairSign q.1 q.2.2.1 q.2.2.2*removalPairSign q.2.1 q.2.2.1 q.2.2.2)*
    x (q.1∪q.2.2.1)*star (x (q.1∪q.2.2.2))*star (y (q.2.1∪q.2.2.1))*y (q.2.1∪q.2.2.2)

theorem inverse_overlap_inner_four (t:ι→ℝ) (ht:∀ i,0<t i) (x y:Reused.Fk ι) :
    ⟪inverseOverlapLeft t x,inverseOverlapRight t y⟫_ℂ=
      ∑ q:FourSets ι,if removalLabelsOK q then inverseOverlapFourTerm x y q else 0 := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  symm
  rw [show (∑ q:FourSets ι,if removalLabelsOK q then inverseOverlapFourTerm x y q else 0)=
      ∑ K:Finset ι,∑ L:Finset ι,∑ I:Finset ι,∑ J:Finset ι,
        if removalLabelsOK (K,L,I,J) then inverseOverlapFourTerm x y (K,L,I,J) else 0 by simp [Fintype.sum_prod_type],
    ← fourSet_sum_rotate]
  symm
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  change inverseOverlapRight t y (I,J)*star (inverseOverlapLeft t x (I,J))=_
  rw [inverseOverlapRight_coeff t ht,inverseOverlapLeft_coeff t ht]
  simp only [star_mul,star_sum,fockWeight_real]
  have he :
      fockWeight (fun i=>(Real.sqrt (t i))⁻¹) I*fockWeight (fun i=>(Real.sqrt (t i))⁻¹) J*
        (∑ L:Finset ι,inverseOverlapTerm true y L I J)*
        ((∑ K:Finset ι,star (inverseOverlapTerm false x K I J))*
        (fockWeight (fun i=>Real.sqrt (t i)) J*fockWeight (fun i=>Real.sqrt (t i)) I)) =
        (fockWeight (fun i=>Real.sqrt (t i)) I*fockWeight (fun i=>(Real.sqrt (t i))⁻¹) I)*
        (fockWeight (fun i=>Real.sqrt (t i)) J*fockWeight (fun i=>(Real.sqrt (t i))⁻¹) J)*
        ((∑ K:Finset ι,star (inverseOverlapTerm false x K I J))*(∑ L:Finset ι,inverseOverlapTerm true y L I J)) := by ring
  rw [he,overlapWeight_cancel t ht,overlapWeight_cancel t ht,one_mul,one_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro K hK
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L hL
  unfold inverseOverlapTerm inverseOverlapFourTerm removalLabelsOK
  by_cases h₁:Disjoint K I ∧ Disjoint K J <;> by_cases h₂:Disjoint L I ∧ Disjoint L J
  · simp [h₁,h₂,h₁.1,h₁.2,h₂.1,h₂.2,star_mul,removalPairSign_real]; ring
  · simp [h₁,h₂]
  · simp [h₁,h₂]
  · simp [h₁,h₂]

end
end YangEvenCuts
