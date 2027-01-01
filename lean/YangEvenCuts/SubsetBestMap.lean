import YangEvenCuts.SubsetBestCompact
import YangEvenCuts.SubsetFrameOperators
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
open Set
set_option maxHeartbeats 600000
variable {n:ℕ}

noncomputable def subsetBestRaw (r:ℕ) (a:InverseRawFrame n × (Fin n→ℝ)):PlaneFock n:=
  ∑ I∈(Finset.univ:Finset (Fin n)).powersetCard r,
    (∏ i∈I,(Real.sqrt (a.2 i):ℂ)) • inverseRawFrameWord a.1 (pairCoords I).sort

theorem subsetBestRaw_continuous (r:ℕ):Continuous (subsetBestRaw (n:=n) r):=by
  unfold subsetBestRaw
  apply continuous_finsetSum _
  intro I hi
  have h:Continuous (fun a:InverseRawFrame n × (Fin n→ℝ)=>∏ i∈I,(Real.sqrt (a.2 i):ℂ)):=by
    apply continuous_finsetProd _
    intro i hi
    exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((continuous_apply i).comp continuous_snd))
  exact h.smul ((inverseRawFrameWord_continuous (pairCoords I).sort).comp continuous_fst)

noncomputable def subsetBestMap (r:ℕ) (a:InverseRawFrame n × (Fin n→ℝ)):PlaneFock n:=
  ((Real.sqrt (subsetElem Finset.univ a.2 r):ℂ)⁻¹) • subsetBestRaw r a

theorem subsetBestMap_continuousOn (r:ℕ) (hr:1≤r):
    ContinuousOn (subsetBestMap (n:=n) r) ((inverseFrameSet n).prod (subsetBestWeights n r)):=by
  unfold subsetBestMap
  have h:ContinuousOn (fun a:InverseRawFrame n × (Fin n→ℝ)=>((Real.sqrt (subsetElem Finset.univ a.2 r):ℂ)⁻¹)) ((inverseFrameSet n).prod (subsetBestWeights n r)):=by
    apply ContinuousOn.inv₀
    · exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((subsetElem_continuous (Finset.univ:Finset (Fin n)) r).comp continuous_snd))).continuousOn
    · intro a ha
      exact_mod_cast (Real.sqrt_pos.2 (subsetBestWeights_elem_pos r hr a.2 ha.2)).ne'
  exact h.smul (subsetBestRaw_continuous r).continuousOn

theorem subsetBestMap_eq (e:Frame (2*n)) (t:Fin n→ℝ) (r:ℕ)
    (ht:∀ i,0≤t i) (he:0<subsetElem Finset.univ t r):
    subsetBestMap r (e.vec,t)=frameExteriorMap e (subsetQ t r):=by
  have hx:subsetQ t r=((Real.sqrt (subsetElem Finset.univ t r):ℂ)⁻¹) •
      ∑ I∈(Finset.univ:Finset (Fin n)).powersetCard r,(∏ i∈I,(Real.sqrt (t i):ℂ)) • fockDelta (pairCoords I):=by
    ext S
    simp only [PiLp.smul_apply,WithLp.ofLp_sum,Finset.sum_apply,fockDelta_apply,smul_eq_mul]
    by_cases h:∃ I∈(Finset.univ:Finset (Fin n)).powersetCard r,pairCoords I=S
    · obtain ⟨I,hI,rfl⟩:=h
      rw [subsetQ_coeff t ht r he I (Finset.mem_powersetCard.mp hI).2]
      rw [Finset.sum_eq_single I]
      · simp
      · intro J hJ hJI
        rw [if_neg (fun H=>hJI ((pairCoords_injective n H).symm)),mul_zero]
      · exact fun hn=>False.elim (hn hI)
    · have hz:subsetQ t r S=0:=by
        by_cases hg:S.card=2*r
        · apply subsetQ_nonpaired
          intro I hI
          apply h
          refine ⟨I,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,hI⟩
          have H:=congrArg Finset.card hI
          rw [pairCoords_card,hg] at H
          omega
        · exact subsetQ_grade t r S hg
      rw [hz]
      have hsum:(∑ I∈(Finset.univ:Finset (Fin n)).powersetCard r,(∏ i∈I,(Real.sqrt (t i):ℂ))*(if S=pairCoords I then 1 else 0))=0:=by
        apply Finset.sum_eq_zero; intro I hi
        rw [if_neg (fun H=>h ⟨I,hi,H.symm⟩),mul_zero]
      rw [hsum,mul_zero]
  rw [hx,map_smul,map_sum]
  unfold subsetBestMap subsetBestRaw
  simp only [map_smul,frameExteriorMap_delta,inverseRawFrameWord_eq]

def subsetBestSet (n r:ℕ):Set (PlaneFock n):=
  {x|∃ (e:Frame (2*n)) (t:Fin n→ℝ),t∈subsetBestWeights n r ∧ x=frameExteriorMap e (subsetQ t r)}

theorem subsetBestSet_image (r:ℕ) (hr:1≤r):
    subsetBestMap r '' ((inverseFrameSet n).prod (subsetBestWeights n r))=subsetBestSet n r:=by
  ext x
  constructor
  · rintro ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    let e:Frame (2*n):=⟨v,hv⟩
    exact ⟨e,t,ht,subsetBestMap_eq e t r (fun i=>(ht.1 i).1) (subsetBestWeights_elem_pos r hr t ht)⟩
  · rintro ⟨e,t,ht,rfl⟩
    exact ⟨(e.vec,t),⟨e.orthonormal,ht⟩,subsetBestMap_eq e t r (fun i=>(ht.1 i).1) (subsetBestWeights_elem_pos r hr t ht)⟩

theorem subsetBestSet_compact (r:ℕ) (hr:1≤r):IsCompact (subsetBestSet n r):=by
  rw [←subsetBestSet_image r hr]
  exact ((inverseFrameSet_compact n).prod (subsetBestWeights_compact n r)).image_of_continuousOn (subsetBestMap_continuousOn r hr)

theorem subsetBestSet_max (r:ℕ) (hr:1≤r) (x:PlaneFock n) (h:(subsetBestSet n r).Nonempty):
    ∃ q∈subsetBestSet n r,∀ q'∈subsetBestSet n r,‖Inner.inner ℂ q' x‖≤‖Inner.inner ℂ q x‖:=by
  have hc:Continuous (fun q:PlaneFock n=>‖Inner.inner ℂ q x‖):=
    (continuous_id.inner continuous_const).norm
  obtain ⟨q,hq,hmax⟩:=(subsetBestSet_compact r hr).exists_isMaxOn h hc.continuousOn
  exact ⟨q,hq,fun q' hq'=>hmax hq'⟩

end YangEvenCuts
