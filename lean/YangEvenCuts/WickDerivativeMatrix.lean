import YangEvenCuts.WickPhysicalDerivative

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

def oneBodyLabelMatrix (H:Matrix (Fin d) (Fin d) ℂ) : Matrix (WickLabel d) (WickLabel d) ℂ :=
  fun i j=>Fin.addCases
    (fun i=>Fin.addCases (fun j=>H i j) (fun _=>0) j)
    (fun i=>Fin.addCases (fun _=>0) (fun j=> - H j i) j) i

theorem oneBodyLabelMatrix_action (H:Matrix (Fin d) (Fin d) ℂ) (t:WickLabel d) :
    wickComm (physicalOneBody H) (wickLetter d t)=wickLetterLinear (fun s=>oneBodyLabelMatrix H s t) := by
  refine Fin.addCases ?_ ?_ t <;> intro t
  · rw [wickLetter_left,physicalOneBody_comm_cre,wickLetterLinear,Fin.sum_univ_add]
    simp only [oneBodyLabelMatrix,Fin.addCases_left,Fin.addCases_right,wickLetter_left,wickLetter_right,zero_smul,Finset.sum_const_zero,add_zero]
  · rw [wickLetter_right,physicalOneBody_comm_ann,wickLetterLinear,Fin.sum_univ_add]
    simp only [oneBodyLabelMatrix,Fin.addCases_left,Fin.addCases_right,wickLetter_left,wickLetter_right,neg_smul,Finset.sum_neg_distrib,zero_smul,Finset.sum_const_zero,zero_add]

noncomputable def wickHSsq {ι κ:Type*} [Fintype ι] [Fintype κ] (M:Matrix ι κ ℂ):ℝ :=
  ∑ i,∑ j,‖M i j‖^2

theorem oneBodyLabelMatrix_HS (H:Matrix (Fin d) (Fin d) ℂ) :
    wickHSsq (oneBodyLabelMatrix H)=2*wickHSsq H := by
  unfold wickHSsq
  rw [Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add]
  simp only [oneBodyLabelMatrix,Fin.addCases_left,Fin.addCases_right,norm_zero,zero_pow (by norm_num : 2≠0),Finset.sum_const_zero,add_zero,zero_add,norm_neg]
  rw [Finset.sum_comm (f:=fun i j:Fin d=>‖H j i‖^2)]
  ring

noncomputable def physicalSkewLower (M:Matrix (Fin d) (Fin d) ℂ):WickOp d :=
  (1/2:ℂ) • ∑ i:Fin d,∑ j:Fin d,M i j • (Reused.ann j*Reused.ann i)

theorem physicalSkewLower_comm_ann (M:Matrix (Fin d) (Fin d) ℂ) (t:Fin d) :
    wickComm (physicalSkewLower M) (Reused.ann t)=0 := by
  rw [physicalSkewLower,wickComm_smul_left,wickComm_sum_left]
  simp only [wickComm_sum_left,wickComm_smul_left]
  have hh (i j:Fin d):wickComm (Reused.ann j*Reused.ann i) (Reused.ann t)=0:=by
    rw [←wickLetter_right i,←wickLetter_right j,←wickLetter_right t,wickPairComm_letter,
      wickPartner_right,wickPartner_right,if_neg (castAdd_ne_natAdd i t).symm,if_neg (castAdd_ne_natAdd j t).symm,sub_zero]
  simp [hh]

theorem physicalSkewLower_comm_cre (M:Matrix (Fin d) (Fin d) ℂ)
    (hM:∀ i j,M j i= -M i j) (t:Fin d) :
    wickComm (physicalSkewLower M) (Reused.cre t)=∑ j:Fin d,M t j • Reused.ann j := by
  classical
  rw [physicalSkewLower,wickComm_smul_left,wickComm_sum_left]
  simp only [wickComm_sum_left,wickComm_smul_left]
  have hh (i j:Fin d):wickComm (Reused.ann j*Reused.ann i) (Reused.cre t)=
      (if t=i then Reused.ann j else 0)-(if t=j then Reused.ann i else 0):=by
    rw [←wickLetter_right i,←wickLetter_right j,←wickLetter_left t,wickPairComm_letter,
      wickPartner_right,wickPartner_right]
    have hi:Fin.castAdd d t=Fin.castAdd d i↔t=i:=⟨fun e=>Fin.ext (congrArg (fun x:Fin (d+d)=>x.val) e),congrArg _⟩
    have hj:Fin.castAdd d t=Fin.castAdd d j↔t=j:=⟨fun e=>Fin.ext (congrArg (fun x:Fin (d+d)=>x.val) e),congrArg _⟩
    simp only [hi,hj,wickLetter_right]
  simp only [hh,smul_sub,Finset.sum_sub_distrib,smul_ite,smul_zero]
  have h₁:(∑ i:Fin d,∑ j:Fin d,if t=i then M i j • Reused.ann j else 0)=∑ j,M t j • Reused.ann j:=by
    rw [Finset.sum_comm]
    simp
  have h₂:(∑ i:Fin d,∑ j:Fin d,if t=j then M i j • Reused.ann i else 0)= -(∑ i,M t i • Reused.ann i):=by
    simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hM t i,neg_smul]
  rw [h₁,h₂,smul_neg,sub_neg_eq_add,←two_smul ℂ,smul_smul]
  norm_num

def lowerLabelMatrix (M:Matrix (Fin d) (Fin d) ℂ) : Matrix (WickLabel d) (WickLabel d) ℂ :=
  fun i j=>Fin.addCases (fun _=>0) (fun i=>Fin.addCases (fun j=>M j i) (fun _=>0) j) i

theorem lowerLabelMatrix_action (M:Matrix (Fin d) (Fin d) ℂ) (hM:∀ i j,M j i= -M i j) (t:WickLabel d) :
    wickComm (physicalSkewLower M) (wickLetter d t)=wickLetterLinear (fun s=>lowerLabelMatrix M s t) := by
  refine Fin.addCases ?_ ?_ t <;> intro t
  · rw [wickLetter_left,physicalSkewLower_comm_cre M hM,wickLetterLinear,Fin.sum_univ_add]
    simp only [lowerLabelMatrix,Fin.addCases_left,Fin.addCases_right,wickLetter_left,wickLetter_right,zero_smul,Finset.sum_const_zero,zero_add]
  · rw [wickLetter_right,physicalSkewLower_comm_ann,wickLetterLinear,Fin.sum_univ_add]
    simp only [lowerLabelMatrix,Fin.addCases_left,Fin.addCases_right,zero_smul,Finset.sum_const_zero,add_zero]

theorem lowerLabelMatrix_HS (M:Matrix (Fin d) (Fin d) ℂ) :
    wickHSsq (lowerLabelMatrix M)=wickHSsq M := by
  unfold wickHSsq
  rw [Fin.sum_univ_add]
  simp_rw [Fin.sum_univ_add]
  simp only [lowerLabelMatrix,Fin.addCases_left,Fin.addCases_right,norm_zero,zero_pow (by norm_num : 2≠0),Finset.sum_const_zero,add_zero,zero_add]
  exact Finset.sum_comm

end
end YangEvenCuts
