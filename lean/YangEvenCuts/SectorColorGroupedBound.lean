import YangEvenCuts.SectorColorArrayReindex
import YangEvenCuts.SectorColorFullAverage
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem sectorGroupedVolume_bound (r s t j k l:ℕ) (hn:n=r+s+t)
    (hrs:r≤s) (hst:s≤t) (hs:0<s) (hj:0<j) (hjr:j≤r) (hkl:l≤j+k)
    (u v w:PlaneFock n) (hu:sectorGradeSupport r u)
    (h1:sectorSinglesDegree j u) (h2:sectorSinglesDegree k v) (h3:sectorSinglesDegree l w)
    (D:Finset (Fin n)):
    ‖sectorGroupedVolume D s j u v w‖≤
      Real.sqrt ((2*Real.exp 3*((k:ℝ)+j)/(j:ℝ))^j)*
      Real.sqrt ((6*(r:ℝ)/(s:ℝ))^j*yang r s t)*‖u‖*‖v‖*‖w‖:=by
  classical
  let a:=r-j
  let Q:=Finset.range (s+j+1)
  let C:=Real.sqrt ((2*Real.exp 3*((k:ℝ)+j)/(j:ℝ))^j)
  let L:= (6*(r:ℝ)/(s:ℝ))^j*yang r s t
  let U:=fun P=>‖sectorStripX P u‖
  let V:=fun A=>‖sectorStripY D A v‖
  let W:=fun B=>‖sectorStripZ D B w‖
  have hC:0≤C:=Real.sqrt_nonneg _
  have hL:0≤L:=by unfold L; positivity [(yang_pos r s t)]
  have H:‖sectorGroupedVolume D s j u v w‖≤
    ∑ P:SectorLabels n,if Disjoint P.1 P.2.1∧P.1∪P.2.1=P.2.2∧P.1.card=a∧P.2.1.card∈Q
      then C*(U P.1*V P.2.1*W P.2.2) else 0:=by
    unfold sectorGroupedVolume
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro P hP
    by_cases hh:Disjoint P.1 P.2.1∧P.1∪P.2.1=P.2.2∧P.2.1.card≤s+j
    · rw [if_pos hh]
      by_cases ha:P.1.card=a
      · have hQ:P.2.1.card∈Q:=Finset.mem_range.mpr (by have H:=hh.2.2; omega)
        rw [if_pos ⟨hh.1,hh.2.1,ha,hQ⟩]
        have H:=sectorRestrictedPureVolume_bound D (sectorStripX P.1 u) (sectorStripY D P.2.1 v)
          (sectorStripZ D P.2.2 w) j k l hj hkl (sectorStripX_pure _ _ h1 _) (sectorStripY_pure _ _ h2 _ _) (sectorStripZ_pure _ _ h3 _ _)
        convert H using 1
        unfold C U V W
        ring
      · have H0:sectorStripX P.1 u=0:=by
          by_contra H
          exact ha (sectorStripX_size r j u hu h1 P.1 H)
        have hnot:¬(Disjoint P.1 P.2.1∧P.1∪P.2.1=P.2.2∧P.1.card=a∧P.2.1.card∈Q):=fun H=>ha H.2.2.1
        rw [if_neg hnot,H0]
        simp [sectorRestrictedPureVolume,sectorTripleTerm]
    · rw [if_neg hh,norm_zero]
      have H:¬(Disjoint P.1 P.2.1∧P.1∪P.2.1=P.2.2∧P.1.card=a∧P.2.1.card∈Q):=by
        intro H
        exact hh ⟨H.1,H.2.1,by have h:=Finset.mem_range.mp H.2.2.2; omega⟩
      rw [if_neg H]
  have hsum:(∑ P:SectorLabels n,if Disjoint P.1 P.2.1∧P.1∪P.2.1=P.2.2∧P.1.card=a∧P.2.1.card∈Q
      then C*(U P.1*V P.2.1*W P.2.2) else 0)=C*(∑ q∈Q,sectorArrayTriple a q U V W):=by
    rw [←sectorArray_label_grouped a Q U V W,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P hP
    split_ifs <;> simp
  rw [hsum] at H
  have HT:=sectorArray_grouped_bound a Q L hL
    (by intro q hq; have hh:=Finset.mem_range.mp hq; simp only [Fintype.card_fin]; unfold a at *; change q<s+j+1 at hh; omega)
    (by intro q hq; have hh:=Finset.mem_range.mp hq; change q<s+j+1 at hh; simp only [Fintype.card_fin]; unfold a L
        rw [show n-(r-j)-q=s+t+j-q by omega]
        exact sector_three_cost _ _ _ _ _ hrs hs hst hjr (by omega))
    U V W
  unfold U V W at HT
  rw [sectorStripX_norm,sectorStripY_norm,sectorStripZ_norm,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at HT
  refine H.trans ?_
  have HH:=mul_le_mul_of_nonneg_left HT hC
  convert HH using 1
  unfold C L
  ring

end YangEvenCuts
