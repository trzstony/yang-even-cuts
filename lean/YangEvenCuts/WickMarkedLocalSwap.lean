import YangEvenCuts.WickMarkedResidualValid
import YangEvenCuts.WickPrecedingDataSwap
import YangEvenCuts.WickMarkedConditionalError

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {F κ ι X:Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

theorem wickTokenEval_frozen (p:κ→Prop) [DecidablePred p]
    (fixed:F→X) (marked:ι→Bool→X)
    (x:{i:κ // p i}→ι) (y y':{i:κ // ¬p i}→ι)
    (t:WickMarkedToken F κ) (h:∀ i∈wickTokenLabels t,p i) :
    wickTokenEval fixed marked (wickConditionalJoin p x y) t=
    wickTokenEval fixed marked (wickConditionalJoin p x y') t := by
  cases t with
  | inl i=>rfl
  | inr t=>
    rcases t with ⟨i,b⟩
    have hi:p i:=h i (by simp [wickTokenLabels])
    have he:=wickConditionalJoin_pos p x y ⟨i,hi⟩
    have he':=wickConditionalJoin_pos p x y' ⟨i,hi⟩
    simp [wickTokenEval,he,he']

end
section
variable {F κ ι:Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
variable {d J L:ℕ}

noncomputable def wickDataWordEval (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ξ:Reused.Fk (Fin d)) (fixed:F→WickPrecedingData d J L)
    (marked:ι→Bool→WickPrecedingData d J L) (W:List (WickMarkedToken F κ)) (f:κ→ι) : ℂ :=
  Inner.inner ℂ ξ (((W.map ((wickPrecedingData_op b B hB hJ)∘wickTokenEval fixed marked f)).prod) ξ)

theorem wickDataWordEval_append (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ξ:Reused.Fk (Fin d)) (fixed:F→WickPrecedingData d J L)
    (marked:ι→Bool→WickPrecedingData d J L) (P Q:List (WickMarkedToken F κ))
    (a c:WickMarkedToken F κ) (f:κ→ι) :
    wickDataWordEval b B hB hJ ξ fixed marked (P++a::c::Q) f =
      Inner.inner ℂ ξ
        ((((P.map ((wickPrecedingData_op b B hB hJ)∘wickTokenEval fixed marked f)).prod)*
           (wickPrecedingData_op b B hB hJ (wickTokenEval fixed marked f a)*
            wickPrecedingData_op b B hB hJ (wickTokenEval fixed marked f c))*
          ((Q.map ((wickPrecedingData_op b B hB hJ)∘wickTokenEval fixed marked f)).prod)) ξ) := by
  unfold wickDataWordEval
  simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons,Function.comp_apply,mul_assoc]

theorem wickDataWordEval_residual (b B:ℝ) (hB:(J:ℝ)≤B) (hJ:1≤J)
    (ξ:Reused.Fk (Fin d)) (fixed:F→WickPrecedingData d J L)
    (marked:ι→Bool→WickPrecedingData d J L) (p:κ→Prop) [DecidablePred p]
    (P Q:List (WickMarkedToken F κ)) (x:{i:κ // p i}→ι) (y:{i:κ // ¬p i}→ι)
    (a c:WickPrecedingData d J L) :
    wickDataWordEval b B hB hJ ξ (wickResidualFixedEval p fixed marked x a c) marked (wickResidualTokenWord p P Q) y=
      Inner.inner ℂ ξ
        ((((P.map ((wickPrecedingData_op b B hB hJ)∘wickTokenEval fixed marked (wickConditionalJoin p x y))).prod)*
           (wickPrecedingData_op b B hB hJ a*wickPrecedingData_op b B hB hJ c)*
          ((Q.map ((wickPrecedingData_op b B hB hJ)∘wickTokenEval fixed marked (wickConditionalJoin p x y))).prod)) ξ) := by
  unfold wickDataWordEval
  rw [←List.map_map,wickResidualTokenWord_eval]
  simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,List.map_map,mul_one]

theorem wickDataWordEval_local {q:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (b B:ℝ) (hB:(wickJ q:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hb:0≤b) (hb':b≤1)
    (ξ:Reused.Fk (Fin d)) (fixed:F→WickPrecedingData d (wickJ q) L)
    (marked:ι→Bool→WickPrecedingData d (wickJ q) L) (heven:∀ i dir,Even (marked i dir).degree)
    (g:ι→ℝ) (hg:∀ i,0≤g i) (hs:∑ i,g i=1)
    (P Q:List (WickMarkedToken F κ)) (a c:WickMarkedToken F κ)
    (hmark:wickTokenFixed a=false∨wickTokenFixed c=false)
    (C:ℝ) (hC:0≤C)
    (hprev:∀ x:{i:κ // i∈wickTokenTouched a c}→ι,∀ u v:WickPrecedingData d (wickJ q) L,
      ‖wickIndependentExpect g (wickDataWordEval b B hB (wickStableNumeric hq hlarge).1 ξ
        (wickResidualFixedEval (fun i=>i∈wickTokenTouched a c) fixed marked x u v) marked
        (wickResidualTokenWord (fun i=>i∈wickTokenTouched a c) P Q))‖≤C) :
    ‖wickIndependentExpect g (wickDataWordEval b B hB (wickStableNumeric hq hlarge).1 ξ fixed marked (P++a::c::Q))-
      wickIndependentExpect g (wickDataWordEval b B hB (wickStableNumeric hq hlarge).1 ξ fixed marked (P++c::a::Q))‖≤
        (q:ℝ)^(-(2/5:ℝ))*C := by
  classical
  let p:=fun i:κ=>i∈wickTokenTouched a c
  let hJ:1≤wickJ q:=(wickStableNumeric hq hlarge).1
  let op:=wickPrecedingData_op b B hB hJ (d:=d) (L:=L)
  rw [←wickIndependentExpect_sub]
  apply wickConditional_bound p g hg hs
  intro x
  have hi:Nonempty ι:=by
    by_contra h
    haveI : IsEmpty ι:=not_nonempty_iff.mp h
    simp at hs
  let y0: {i:κ // ¬p i}→ι:=fun _=>Classical.choice hi
  let va:=wickTokenEval fixed marked (wickConditionalJoin p x y0) a
  let vc:=wickTokenEval fixed marked (wickConditionalJoin p x y0) c
  have ha (y:{i:κ // ¬p i}→ι):wickTokenEval fixed marked (wickConditionalJoin p x y) a=va:=
    wickTokenEval_frozen p fixed marked x y y0 a (fun i hi=>wickTokenTouched_left a c hi)
  have hc (y:{i:κ // ¬p i}→ι):wickTokenEval fixed marked (wickConditionalJoin p x y) c=vc:=
    wickTokenEval_frozen p fixed marked x y y0 c (fun i hi=>wickTokenTouched_right a c hi)
  have hEV:Even va.degree∨Even vc.degree:=by
    rcases hmark with hm|hm
    · left; cases a with
      | inl i=>simp [wickTokenFixed] at hm
      | inr z=>exact heven _ _
    · right; cases c with
      | inl i=>simp [wickTokenFixed] at hm
      | inr z=>exact heven _ _
  obtain ⟨η,hη,coeff,words,hex,hcost⟩:=wickPrecedingData_commutator_both hq hlarge b B hB hBq hb hb' va vc hEV
  letI:=hη
  let H:=fun i:η=>wickDataWordEval b B hB hJ ξ
      (wickResidualFixedEval p fixed marked x (words i).1 (words i).2) marked (wickResidualTokenWord p P Q)
  have he:(fun y:{i:κ // ¬p i}→ι=>wickDataWordEval b B hB hJ ξ fixed marked (P++a::c::Q) (wickConditionalJoin p x y)-
      wickDataWordEval b B hB hJ ξ fixed marked (P++c::a::Q) (wickConditionalJoin p x y))=
      fun y=>∑ i:η,coeff i*H i y:=by
    funext y
    rw [wickDataWordEval_append,wickDataWordEval_append,ha,hc,←inner_sub_right,←LinearMap.sub_apply,
      ←sub_mul,←mul_sub,hex,Finset.mul_sum,Finset.sum_mul,LinearMap.sum_apply,inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold H
    rw [wickDataWordEval_residual,mul_smul_comm,smul_mul_assoc,LinearMap.smul_apply,inner_smul_right]
  rw [he,wickIndependentExpect_sum]
  simp_rw [wickIndependentExpect_mul_const]
  calc
    _ ≤ ∑ i:η,‖coeff i*wickIndependentExpect g (H i)‖:=norm_sum_le _ _
    _ ≤ ∑ i:η,‖coeff i‖*C:=by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hprev x (words i).1 (words i).2) (norm_nonneg _)
    _ ≤ _:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hcost hC

end
end YangEvenCuts
