import YangEvenCuts.TwoCopyDilationProduct
import YangEvenCuts.TwoCopyCreationExp

namespace YangEvenCuts
open scoped BigOperators
open Function
section
variable {ι:Type*} [Fintype ι] [LinearOrder ι]

noncomputable def lowerFactor (w:ι→ℝ) (i:ι) : CopyOp ι := 1+(w i:ℂ) • copyAnn i
noncomputable def upperFactor (w:ι→ℝ) (i:ι) : CopyOp ι := 1+(w i:ℂ) • copyCre i

theorem commute_one_add_smul {A:Type*} [Ring A] [Algebra ℂ A]
    {x y:A} (h:Commute x y) (a b:ℂ) : Commute (1+a • x) (1+b • y) :=
  (Commute.one_right _).add_right ((Commute.one_left _).add_left ((h.smul_left a).smul_right b))

theorem lowerFactor_comm (w:ι→ℝ) (i j:ι) : Commute (lowerFactor w i) (lowerFactor w j) :=
  commute_one_add_smul (copyAnn_comm i j) _ _

theorem upperFactor_comm (w:ι→ℝ) (i j:ι) : Commute (upperFactor w i) (upperFactor w j) :=
  commute_one_add_smul (copyCre_comm i j) _ _

theorem lower_upper_factor_comm (w v:ι→ℝ) (i j:ι) (hne:i≠j) :
    Commute (lowerFactor w i) (upperFactor v j) := commute_one_add_smul (copyAnn_cre_comm i j hne) _ _

theorem lower_rotation_comm (w u:ι→ℝ) (i j:ι) (hne:i≠j) :
    Commute (lowerFactor w i) (localRotation (copyAnn j) (u j)) := by
  apply commute_localRotation
  · exact (Commute.one_left _).add_left ((copyAnn_comm i j).smul_left _)
  · exact (Commute.one_left _).add_left ((copyAnn_cre_comm i j hne).smul_left _)

theorem dilation_lower_comm (g w:ι→ℝ) (i j:ι) (hne:i≠j) :
    Commute (localDilation (copyAnn i) (g i)) (lowerFactor w j) := by
  apply Commute.symm
  apply commute_localDilation
  · exact (Commute.one_left _).add_left ((copyAnn_comm j i).smul_left _)
  · exact (Commute.one_left _).add_left ((copyAnn_cre_comm j i hne.symm).smul_left _)

theorem dilation_rotation_comm (g u:ι→ℝ) (i j:ι) (hne:i≠j) :
    Commute (localDilation (copyAnn i) (g i)) (localRotation (copyAnn j) (u j)) :=
  (localRotation_dilation_commute _ _ (copyAnn_comm j i) (copyAnn_cre_comm j i hne.symm)
    (copyCre_ann_comm j i hne.symm) (copyCre_comm j i) _ _).symm

noncomputable def copyLowerFactors (w:ι→ℝ) (s:Finset ι) : CopyOp ι :=
  s.noncommProd (lowerFactor w) (by intro i hi j hj h; exact lowerFactor_comm w i j)
noncomputable def copyUpperFactors (w:ι→ℝ) (s:Finset ι) : CopyOp ι :=
  s.noncommProd (upperFactor w) (by intro i hi j hj h; exact upperFactor_comm w i j)

-- Generic regrouping keeps the large concrete operator type out of
-- unification of pairwise-commutation proofs.
theorem regroup_two_three {α M : Type*} [Monoid M] (s : Finset α)
    (a b c d e : α → M)
    (ha : (s : Set α).Pairwise (Commute on a))
    (hb : (s : Set α).Pairwise (Commute on b))
    (hc : (s : Set α).Pairwise (Commute on c))
    (hd : (s : Set α).Pairwise (Commute on d))
    (he : (s : Set α).Pairwise (Commute on e))
    (hba : (s : Set α).Pairwise fun i j => Commute (b i) (a j))
    (hdc : (s : Set α).Pairwise fun i j => Commute (d i) (c j))
    (hec : (s : Set α).Pairwise fun i j => Commute (e i) (c j))
    (hed : (s : Set α).Pairwise fun i j => Commute (e i) (d j))
    (hlocal : ∀ i ∈ s, a i * b i = c i * d i * e i) :
    s.noncommProd a ha * s.noncommProd b hb =
      s.noncommProd c hc * s.noncommProd d hd * s.noncommProd e he := by
  let hcd := Finset.noncommProd_mul_distrib_aux hc hd hdc
  have hecd : (s : Set α).Pairwise fun i j => Commute (e i) ((c*d) j) := by
    intro i hi j hj hij
    exact (hec hi hj hij).mul_right (hed hi hj hij)
  calc
    _ = s.noncommProd (a*b) (Finset.noncommProd_mul_distrib_aux ha hb hba) :=
      (Finset.noncommProd_mul_distrib a b ha hb hba).symm
    _ = s.noncommProd ((c*d)*e) (Finset.noncommProd_mul_distrib_aux hcd he hecd) := by
      apply Finset.noncommProd_congr rfl
      intro i hi
      exact hlocal i hi
    _ = _ := by
      rw [Finset.noncommProd_mul_distrib (c*d) e hcd he hecd,
        Finset.noncommProd_mul_distrib c d hc hd hdc]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem globalDilationFactors (u v:ι→ℝ) (hu:∀ i,0<u i) (hv:∀ i,0<v i) (s:Finset ι) :
    copyUpperFactors (fun i=> -u i) s * copyLowerFactors (fun i=>(u i+v i)⁻¹) s =
      copyRot u s * copyLowerFactors (fun i=>dilationXi (u i) (v i)) s *
        copyDilation (fun i=>dilationG (u i)) s := by
  classical
  unfold copyUpperFactors copyLowerFactors copyRot copyDilation
  refine regroup_two_three s
    (upperFactor (fun i=> -u i)) (lowerFactor (fun i=>(u i+v i)⁻¹))
    (fun i=>localRotation (copyAnn i) (u i))
    (lowerFactor (fun i=>dilationXi (u i) (v i)))
    (fun i=>localDilation (copyAnn i) (dilationG (u i)))
    (fun i _ j _ _=>upperFactor_comm (fun i=> -u i) i j)
    (fun i _ j _ _=>lowerFactor_comm (fun i=>(u i+v i)⁻¹) i j)
    (fun i _ j _ hij=>localRotation_commute _ _ (copyAnn_comm i j) (copyAnn_cre_comm i j hij)
      (copyCre_ann_comm i j hij) (copyCre_comm i j) _ _)
    (fun i _ j _ _=>lowerFactor_comm (fun i=>dilationXi (u i) (v i)) i j)
    (fun i _ j _ hij=>localDilation_commute _ _ (copyAnn_comm i j) (copyAnn_cre_comm i j hij)
      (copyCre_ann_comm i j hij) (copyCre_comm i j) _ _)
    ?_ ?_ ?_ ?_ ?_
  · intro i hi j hj hij
    exact lower_upper_factor_comm (fun i=>(u i+v i)⁻¹) (fun i=> -u i) i j hij
  · intro i hi j hj hij
    exact lower_rotation_comm (fun i=>dilationXi (u i) (v i)) u i j hij
  · intro i hi j hj hij
    exact dilation_rotation_comm (fun i=>dilationG (u i)) u i j hij
  · intro i hi j hj hij
    exact dilation_lower_comm (fun i=>dilationG (u i)) (fun i=>dilationXi (u i) (v i)) i j hij
  · intro i hi
    simp only [lowerFactor,upperFactor,Complex.ofReal_neg,neg_smul,← sub_eq_add_neg,copyCre]
    exact localDilation_factorization _ (copyAnn_sq i) (copyAnn_triple i) _ _ (hu i) (hv i)

theorem copyLowerFactors_exp (w:ι→ℝ) :
    copyLowerFactors w Finset.univ = IsNilpotent.exp (copyContraction w) :=
  (copyContraction_exp w).symm

theorem copyUpperFactors_exp (w:ι→ℝ) :
    copyUpperFactors w Finset.univ = IsNilpotent.exp (copyCreation w) :=
  (copyCreation_exp w).symm

theorem globalDilationExp (u v:ι→ℝ) (hu:∀ i,0<u i) (hv:∀ i,0<v i) :
    IsNilpotent.exp (copyCreation (fun i=> -u i)) *
      IsNilpotent.exp (copyContraction (fun i=>(u i+v i)⁻¹)) =
      copyRot u Finset.univ * IsNilpotent.exp (copyContraction (fun i=>dilationXi (u i) (v i))) *
        ((∏ i:ι,(dilationG (u i):ℂ)) • tensorOp
          (fockD (fun i=>(dilationG (u i))⁻¹)) (fockD (fun i=>(dilationG (u i))⁻¹))) := by
  rw [← copyUpperFactors_exp,← copyLowerFactors_exp,globalDilationFactors u v hu hv,
    copyLowerFactors_exp,copyDilation_global]
  intro i
  exact ne_of_gt (dilationG_pos (u i))

end
end YangEvenCuts
