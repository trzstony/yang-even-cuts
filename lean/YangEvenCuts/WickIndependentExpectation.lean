import YangEvenCuts.WickFamilySymmetricPhysical

namespace YangEvenCuts
open scoped BigOperators
section
universe u v
variable {κ:Type u} [Fintype κ] [DecidableEq κ]
variable {ι:Type v} [Fintype ι] [DecidableEq ι]

noncomputable def wickIndependentWeight (g:ι→ℝ) (f:κ→ι) : ℝ :=
  ∏ i:κ,g (f i)

noncomputable def wickIndependentExpect (g:ι→ℝ) (F:(κ→ι)→ℂ) : ℂ :=
  ∑ f:κ→ι,(wickIndependentWeight g f:ℂ)*F f

theorem wickIndependentWeight_nonneg (g:ι→ℝ) (hg:∀ i,0≤g i) (f:κ→ι) :
    0≤wickIndependentWeight g f:=Finset.prod_nonneg (fun i _=>hg _)

theorem wickIndependentWeight_sum (g:ι→ℝ) (hg:∑ i,g i=1) :
    (∑ f:κ→ι,wickIndependentWeight g f)=1 := by
  classical
  unfold wickIndependentWeight
  rw [←Fintype.prod_sum]
  simp [hg]

theorem wickIndependentExpect_const (g:ι→ℝ) (hg:∑ i,g i=1) (c:ℂ) :
    wickIndependentExpect (κ:=κ) g (fun _=>c)=c := by
  unfold wickIndependentExpect
  rw [←Finset.sum_mul,←Complex.ofReal_sum,wickIndependentWeight_sum g hg,Complex.ofReal_one,one_mul]

theorem wickIndependentExpect_norm_bound (g:ι→ℝ) (hg:∀ i,0≤g i) (hs:∑ i,g i=1)
    (F:(κ→ι)→ℂ) (C:ℝ) (hF:∀ f,‖F f‖≤C) :
    ‖wickIndependentExpect g F‖≤C := by
  classical
  unfold wickIndependentExpect
  calc
    _ ≤ ∑ f:κ→ι,‖(wickIndependentWeight g f:ℂ)*F f‖:=norm_sum_le _ _
    _ ≤ ∑ f:κ→ι,wickIndependentWeight g f*C:=by
      apply Finset.sum_le_sum
      intro f _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wickIndependentWeight_nonneg g hg f)]
      exact mul_le_mul_of_nonneg_left (hF f) (wickIndependentWeight_nonneg g hg f)
    _ = _:=by rw [←Finset.sum_mul,wickIndependentWeight_sum g hs,one_mul]

theorem wickIndependentExpect_add (g:ι→ℝ) (F G:(κ→ι)→ℂ) :
    wickIndependentExpect g (fun f=>F f+G f)=wickIndependentExpect g F+wickIndependentExpect g G := by
  unfold wickIndependentExpect
  simp_rw [mul_add,Finset.sum_add_distrib]

theorem wickIndependentExpect_sub (g:ι→ℝ) (F G:(κ→ι)→ℂ) :
    wickIndependentExpect g (fun f=>F f-G f)=wickIndependentExpect g F-wickIndependentExpect g G := by
  unfold wickIndependentExpect
  simp_rw [mul_sub,Finset.sum_sub_distrib]

theorem wickIndependentExpect_mul_const (g:ι→ℝ) (F:(κ→ι)→ℂ) (c:ℂ) :
    wickIndependentExpect g (fun f=>c*F f)=c*wickIndependentExpect g F := by
  unfold wickIndependentExpect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  ring

theorem wickIndependentExpect_sum {η:Type*} (g:ι→ℝ) (S:Finset η) (F:η→(κ→ι)→ℂ) :
    wickIndependentExpect g (fun f=>∑ i∈S,F i f)=∑ i∈S,wickIndependentExpect g (F i) := by
  classical
  unfold wickIndependentExpect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

section
variable (p:κ→Prop) [DecidablePred p]

noncomputable def wickConditionalJoin (x:{i:κ // p i}→ι) (y:{i:κ // ¬p i}→ι) : κ→ι :=
  (Equiv.piEquivPiSubtypeProd p (fun _=>ι)).symm (x,y)

theorem wickConditionalJoin_pos (x:{i:κ // p i}→ι) (y:{i:κ // ¬p i}→ι) (i:{i:κ // p i}) :
    wickConditionalJoin p x y i.val=x i := by
  simp [wickConditionalJoin,i.property]

theorem wickConditionalJoin_neg (x:{i:κ // p i}→ι) (y:{i:κ // ¬p i}→ι) (i:{i:κ // ¬p i}) :
    wickConditionalJoin p x y i.val=y i := by
  simp [wickConditionalJoin,i.property]

theorem wickConditional_weight (g:ι→ℝ) (x:{i:κ // p i}→ι) (y:{i:κ // ¬p i}→ι) :
    wickIndependentWeight g (wickConditionalJoin p x y)=wickIndependentWeight g x*wickIndependentWeight g y := by
  classical
  unfold wickIndependentWeight
  rw [←Fintype.prod_subtype_mul_prod_subtype p (fun i=>g (wickConditionalJoin p x y i))]
  simp_rw [wickConditionalJoin_pos,wickConditionalJoin_neg]

theorem wickConditional_expect (g:ι→ℝ) (F:(κ→ι)→ℂ) :
    wickIndependentExpect g F=
      wickIndependentExpect g (fun x:{i:κ // p i}→ι=>
        wickIndependentExpect g (fun y:{i:κ // ¬p i}→ι=>F (wickConditionalJoin p x y))) := by
  classical
  unfold wickIndependentExpect
  rw [show (∑ f:κ→ι,(wickIndependentWeight g f:ℂ)*F f)=
      ∑ z:({i:κ // p i}→ι)×({i:κ // ¬p i}→ι),(wickIndependentWeight g (wickConditionalJoin p z.1 z.2):ℂ)*F (wickConditionalJoin p z.1 z.2) from
    Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd p (fun _=>ι)) _ _ (fun f=>by
      have he:wickConditionalJoin p ((Equiv.piEquivPiSubtypeProd p (fun _=>ι)) f).1 ((Equiv.piEquivPiSubtypeProd p (fun _=>ι)) f).2=f:=by
        unfold wickConditionalJoin
        rw [Prod.eta,Equiv.symm_apply_apply]
      rw [he]),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [wickConditional_weight,Complex.ofReal_mul,mul_assoc]

theorem wickConditional_bound (g:ι→ℝ) (hg:∀ i,0≤g i) (hs:∑ i,g i=1)
    (F:(κ→ι)→ℂ) (C:ℝ)
    (h:∀ x:{i:κ // p i}→ι,‖wickIndependentExpect g (fun y:{i:κ // ¬p i}→ι=>F (wickConditionalJoin p x y))‖≤C) :
    ‖wickIndependentExpect g F‖≤C := by
  rw [wickConditional_expect p g F]
  exact wickIndependentExpect_norm_bound g hg hs _ C h

end
end
end YangEvenCuts
