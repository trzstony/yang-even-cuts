import YangEvenCuts.WickQuadraticBlocks
import YangEvenCuts.TwoFormCreation

namespace YangEvenCuts
attribute [local irreducible] normalCoeff
open scoped BigOperators
section
variable {n:ℕ}
local notation "d" => 2*n

theorem pair_sort_lt {k:ℕ} (i j:Fin k) (h:i<j) :
    ({i,j}:Finset (Fin k)).sort=[i,j] := by
  rw [Finset.sort_insert (r:=fun a b=>a≤b)]
  · simp
  · intro k hk
    simp only [Finset.mem_singleton] at hk
    subst k; exact h.le
  · simp [h.ne]

theorem wickQuad_cre_basis (b:ℝ) (I:DetIndex d 2) :
    wickWord b (I.val.sort.map (Fin.castAdd d))=star (twoFormLower (detBasis I)) := by
  obtain ⟨i,j,hij,he⟩:=Finset.card_eq_two.mp I.property
  have aux (i j:Fin d) (h:i<j) (hI:I.val={i,j}):wickWord b (I.val.sort.map (Fin.castAdd d))=star (twoFormLower (detBasis I)) := by
    have heI:I=twoIndex i j h.ne:=Subtype.ext hI
    rw [heI,show (twoIndex i j h.ne).val={i,j} from rfl,pair_sort_lt i j h,List.map_cons,List.map_cons,List.map_nil,
      wickWord_pair,wickLetter_left,wickLetter_left,wickD_LL,zero_smul,sub_zero,
      twoFormLower_basis i j h,star_mul,Reused.star_ann,Reused.star_ann]
  rcases lt_or_gt_of_ne hij with h|h
  · exact aux i j h he
  · exact aux j i h (he.trans (Finset.pair_comm _ _))

theorem wickQuad_ann_basis (b:ℝ) (I:DetIndex d 2) :
    wickWord b (I.val.sort.map (Fin.natAdd d))= -twoFormLower (detBasis I) := by
  obtain ⟨i,j,hij,he⟩:=Finset.card_eq_two.mp I.property
  have aux (i j:Fin d) (h:i<j) (hI:I.val={i,j}):wickWord b (I.val.sort.map (Fin.natAdd d))= -twoFormLower (detBasis I) := by
    have heI:I=twoIndex i j h.ne:=Subtype.ext hI
    rw [heI,show (twoIndex i j h.ne).val={i,j} from rfl,pair_sort_lt i j h,List.map_cons,List.map_cons,List.map_nil,
      wickWord_pair,wickLetter_right,wickLetter_right,wickD_RR,zero_smul,sub_zero,twoFormLower_basis i j h]
    exact physicalAnn_anti i j
  rcases lt_or_gt_of_ne hij with h|h
  · exact aux i j h he
  · exact aux j i h (he.trans (Finset.pair_comm _ _))

theorem wickQuad_cre_component (b:ℝ) (v:Form (d+d) 2) :
    wickComponent b v (2:Fin 3)=star (twoFormLower (wickQuadCreCoeff v)) := by
  classical
  have hh:wickComponent b v (2:Fin 3)=∑ I:DetIndex d 2,normalCoeff v (2:Fin 3) (I,emptyDet d) • wickWord b (blockUnion I.val ∅).sort:=by
    unfold wickComponent
    apply Fintype.sum_equiv (Equiv.prodUnique (DetIndex d 2) (DetIndex d 0))
    intro P
    have hP:P.2=emptyDet d:=Subsingleton.elim _ _
    rcases P with ⟨I,K⟩
    change K=emptyDet d at hP
    subst K
    rfl
  rw [hh]
  conv_rhs=>rw [detBasis_expansion (wickQuadCreCoeff v),twoFormLower_sum,star_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [blockUnion_sort]
  rw [Finset.sort_empty,List.map_nil,List.append_nil,wickQuad_cre_basis,
    twoFormLower_smul,star_smul,star_star]
  rfl

theorem wickQuad_ann_component (b:ℝ) (v:Form (d+d) 2) :
    wickComponent b v (0:Fin 3)=twoFormLower (wickQuadAnnCoeff v) := by
  classical
  have hh:wickComponent b v (0:Fin 3)=∑ I:DetIndex d 2,normalCoeff v (0:Fin 3) (emptyDet d,I) • wickWord b (blockUnion ∅ I.val).sort:=by
    unfold wickComponent
    apply Fintype.sum_equiv (Equiv.uniqueProd (DetIndex d 2) (DetIndex d 0))
    intro P
    have hP:P.1=emptyDet d:=Subsingleton.elim _ _
    rcases P with ⟨K,I⟩
    change K=emptyDet d at hP
    subst K
    rfl
  rw [hh]
  conv_rhs=>rw [detBasis_expansion (wickQuadAnnCoeff v),twoFormLower_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [blockUnion_sort]
  rw [Finset.sort_empty,List.map_nil,List.nil_append,wickQuad_ann_basis,twoFormLower_smul]
  unfold wickQuadAnnCoeff
  rw [star_neg,star_star,neg_smul,smul_neg]

theorem wickQuad_mix_component (b:ℝ) (v:Form (d+d) 2) :
    wickComponent b v (1:Fin 3)=physicalOneBody (wickQuadMixCoeff v)-
      ((b:ℂ)*Matrix.trace (wickQuadMixCoeff v)) • 1 := by
  classical
  have hh:wickComponent b v (1:Fin 3)=
      ∑ i:Fin d,∑ j:Fin d,wickQuadMixCoeff v i j •
       (Reused.cre i*Reused.ann j-(if i=j then (b:ℂ) else 0) • 1) := by
    unfold wickComponent
    calc
      _ = ∑ P:Fin d×Fin d,wickQuadMixCoeff v P.1 P.2 •
        (Reused.cre P.1*Reused.ann P.2-(if P.1=P.2 then (b:ℂ) else 0) • 1) := by
        symm
        apply Fintype.sum_equiv ((singletonEquiv d).prodCongr (singletonEquiv d))
        intro P
        obtain ⟨i,j⟩:=P
        change _ = _ • wickWord b (blockUnion {i} {j}).sort
        rw [blockUnion_sort]
        simp only [Finset.sort_singleton,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
        rw [wickWord_pair_normal]
        rfl
      _ = _ := Fintype.sum_prod_type _
  rw [hh,physicalOneBody]
  simp only [smul_sub,Finset.sum_sub_distrib]
  congr 1
  simp only [smul_smul,←Finset.sum_smul,Matrix.trace]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [mul_comm,Matrix.diag]
  · intro j _ h; simp [Ne.symm h]
  · simp

theorem wickQuadratic_decomp (b:ℝ) (v:Form (d+d) 2) :
    wickFock b (gradeEmbed v)=
      star (twoFormLower (wickQuadCreCoeff v))+twoFormLower (wickQuadAnnCoeff v)+
      (physicalOneBody (wickQuadMixCoeff v)-((b:ℂ)*Matrix.trace (wickQuadMixCoeff v)) • 1) := by
  rw [wickFock_component_decomp,Fin.sum_univ_three,wickQuad_cre_component,wickQuad_ann_component,wickQuad_mix_component]
  abel

end
end YangEvenCuts
