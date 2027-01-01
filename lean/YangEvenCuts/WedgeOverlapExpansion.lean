import YangEvenCuts.ExchangeReindex
import YangEvenCuts.WedgeOverlapSign

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def overlapLeft (t:ι→ℝ) (x:Reused.Fk ι) : CopyFock ι :=
  IsNilpotent.exp (copyContraction (fun i=>(t i)⁻¹))
    (tensorVec (fockD (fun i=>Real.sqrt (t i)) x) (fockD (fun i=>Real.sqrt (t i)) x))

noncomputable def overlapRight (t:ι→ℝ) (y:Reused.Fk ι) : CopyFock ι :=
  IsNilpotent.exp (copyContraction (fun i=> -t i))
    (tensorVec (fockD (fun i=>(Real.sqrt (t i))⁻¹) y) (fockD (fun i=>(Real.sqrt (t i))⁻¹) y))

noncomputable def overlapTerm (negative:Bool) (f:Reused.Fk ι) (K I J:Finset ι) : ℂ :=
  if Disjoint K I ∧ Disjoint K J then
    (if negative then (-1:ℂ)^K.card else 1)*removalPairSign K I J*
      f (K∪I)*f (K∪J) else 0

theorem overlapLeft_coeff (t:ι→ℝ) (ht:∀ i,0<t i) (x:Reused.Fk ι) (I J:Finset ι) :
    overlapLeft t x (I,J)=fockWeight (fun i=>Real.sqrt (t i)) I*
      fockWeight (fun i=>Real.sqrt (t i)) J* ∑ K:Finset ι,overlapTerm false x K I J := by
  unfold overlapLeft
  rw [copyContraction_weighted_exp_apply]
  have he : (fun i=>(t i)⁻¹*Real.sqrt (t i)^2)=(fun _ :ι=>1) := by
    funext i
    rw [Real.sq_sqrt (ht i).le,inv_mul_cancel₀ (ht i).ne']
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro K hK
  simp [overlapTerm,fockWeight]

theorem overlapRight_coeff (t:ι→ℝ) (ht:∀ i,0<t i) (y:Reused.Fk ι) (I J:Finset ι) :
    overlapRight t y (I,J)=fockWeight (fun i=>(Real.sqrt (t i))⁻¹) I*
      fockWeight (fun i=>(Real.sqrt (t i))⁻¹) J* ∑ L:Finset ι,overlapTerm true y L I J := by
  unfold overlapRight
  rw [copyContraction_weighted_exp_apply]
  have he : (fun i=> -t i*((Real.sqrt (t i))⁻¹)^2)=(fun _ :ι=> -1) := by
    funext i
    rw [inv_pow,Real.sq_sqrt (ht i).le,neg_mul,mul_inv_cancel₀ (ht i).ne']
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro L hL
  simp [overlapTerm,fockWeight]

theorem overlapTerm_real (negative:Bool) (f:Reused.Fk ι) (hf:∀ S,star (f S)=f S) (K I J:Finset ι) :
    star (overlapTerm negative f K I J)=overlapTerm negative f K I J := by
  unfold overlapTerm
  split_ifs <;> simp [star_mul,star_pow,removalPairSign_real,hf,mul_comm]

theorem overlapWeight_cancel (t:ι→ℝ) (ht:∀ i,0<t i) (I:Finset ι) :
    fockWeight (fun i=>Real.sqrt (t i)) I*fockWeight (fun i=>(Real.sqrt (t i))⁻¹) I=1 := by
  rw [← fockWeight_mul]
  have he : (fun i=>Real.sqrt (t i)*(Real.sqrt (t i))⁻¹)=(fun _ :ι=>1) := by
    funext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (ht i)).ne'
  rw [he]
  simp [fockWeight]

noncomputable def overlapFourTerm (x y:Reused.Fk ι) (q:FourSets ι) : ℂ :=
  (-1:ℂ)^q.2.1.card*(removalPairSign q.1 q.2.2.1 q.2.2.2*removalPairSign q.2.1 q.2.2.1 q.2.2.2)*
    x (q.1∪q.2.2.1)*x (q.1∪q.2.2.2)*y (q.2.1∪q.2.2.1)*y (q.2.1∪q.2.2.2)

theorem overlap_inner_four (t:ι→ℝ) (ht:∀ i,0<t i) (x y:Reused.Fk ι) (hx:∀ S,star (x S)=x S) :
    ⟪overlapLeft t x,overlapRight t y⟫_ℂ=
      ∑ q:FourSets ι,if removalLabelsOK q then overlapFourTerm x y q else 0 := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  symm
  rw [show (∑ q:FourSets ι,if removalLabelsOK q then overlapFourTerm x y q else 0)=
      ∑ K:Finset ι,∑ L:Finset ι,∑ I:Finset ι,∑ J:Finset ι,
        if removalLabelsOK (K,L,I,J) then overlapFourTerm x y (K,L,I,J) else 0 by simp [Fintype.sum_prod_type],
    ← fourSet_sum_rotate]
  symm
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro J hJ
  change overlapRight t y (I,J)*star (overlapLeft t x (I,J))=_
  rw [overlapRight_coeff t ht,overlapLeft_coeff t ht]
  simp only [star_mul,star_sum,fockWeight_real,overlapTerm_real false x hx]
  have he :
      fockWeight (fun i=>(Real.sqrt (t i))⁻¹) I*fockWeight (fun i=>(Real.sqrt (t i))⁻¹) J*
        (∑ L:Finset ι,overlapTerm true y L I J)*
        ((∑ K:Finset ι,overlapTerm false x K I J)*
        (fockWeight (fun i=>Real.sqrt (t i)) J*fockWeight (fun i=>Real.sqrt (t i)) I)) =
        (fockWeight (fun i=>Real.sqrt (t i)) I*fockWeight (fun i=>(Real.sqrt (t i))⁻¹) I)*
        (fockWeight (fun i=>Real.sqrt (t i)) J*fockWeight (fun i=>(Real.sqrt (t i))⁻¹) J)*
        ((∑ K:Finset ι,overlapTerm false x K I J)*(∑ L:Finset ι,overlapTerm true y L I J)) := by ring
  rw [he,overlapWeight_cancel t ht,overlapWeight_cancel t ht,one_mul,one_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro K hK
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L hL
  unfold overlapTerm overlapFourTerm removalLabelsOK
  by_cases h₁:Disjoint K I ∧ Disjoint K J <;> by_cases h₂:Disjoint L I ∧ Disjoint L J
  · simp [h₁,h₂,h₁.1,h₁.2,h₂.1,h₂.2]; ring
  · simp [h₁,h₂]
  · simp [h₁,h₂]
  · simp [h₁,h₂]

end
end YangEvenCuts
