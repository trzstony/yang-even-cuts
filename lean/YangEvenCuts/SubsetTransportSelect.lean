import YangEvenCuts.TransportSlot
import YangEvenCuts.SubsetBinomialWindow
import YangEvenCuts.SubsetExponentialGrade
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem subsetShift_component_dist (w v:Form (2*n) 2) (r j:ℕ) (K u T:ℝ)
    (X:PlaneFock n) (hX:gradeProject (2*n) (2*r) X=X) (hj:j∈transportYSupport n r K)
    (hP:0<normSq (twoPower v j)) (ζ:ℂ):
    let G:=((‖inverseExteriorExponential ((T:ℂ) • v)‖:ℂ)⁻¹) • inverseExteriorExponential ((T:ℂ) • v)
    gradeProject (2*n) (2*j) (transportY w r K u X-ζ • G)=
      transportYComponent w r j u X-(ζ*(subsetExpAmplitude v T j:ℂ)) • gradeEmbed (Q v j):=by
  dsimp only
  have hjn:j≤n:=by have H:=Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
  rw [map_sub,map_smul,subsetTransport_component w r K u X hX j hj,subsetExp_normalized_grade v T j hjn hP,smul_smul]

theorem subsetShift_selection (w v:Form (2*n) 2) (r:ℕ) (hr:r≤n) (K u T:ℝ) (hT:0≤T)
    (X:PlaneFock n) (hX:gradeProject (2*n) (2*r) X=X) (hNX:‖X‖≤1)
    (s:Finset ℕ) (hs:s⊆transportYSupport n r K) (hP:∀ j∈s,0<normSq (twoPower v j))
    (ζ:ℂ) (hζ:‖ζ‖=1) (ε δ:ℝ) (hε:0≤ε) (hδ:0≤δ)
    (hMass:3/4≤∑ j∈s,(transportBinomWeight n j ((r:ℝ)/(n:ℝ)))^2)
    (hNorm:1-‖transportY w r K u X‖^2≤ε)
    (hClose:‖transportY w r K u X-ζ • (((‖inverseExteriorExponential ((T:ℂ) • v)‖:ℂ)⁻¹) • inverseExteriorExponential ((T:ℂ) • v))‖^2≤δ):
    ∃ j∈s,0<transportBinomWeight n j ((r:ℝ)/(n:ℝ)) ∧
      ‖transportSlot w (particleR n r) ((j:ℤ)-r) (transportPhase (twoFormLower w) (particleR n r) u X)-ζ • gradeEmbed (Q v j)‖≤
        2*Real.sqrt ((4/3)*(ε+δ))+(4/3)*(ε+δ):=by
  let g:=fun j=>transportBinomWeight n j ((r:ℝ)/(n:ℝ))
  let h:=fun j=>subsetExpAmplitude v T j
  let q:=fun j=>gradeEmbed (Q v j)
  let x:=fun j:ℕ=>transportSlot w (particleR n r) ((j:ℤ)-r) (transportPhase (twoFormLower w) (particleR n r) u X)
  let G:=((‖inverseExteriorExponential ((T:ℂ) • v)‖:ℂ)⁻¹) • inverseExteriorExponential ((T:ℂ) • v)
  let Y:=transportY w r K u X
  let e:=fun j=>1-‖x j‖^2+‖x j-(ζ*((h j/g j:ℝ):ℂ)) • q j‖^2
  have hg (j:ℕ):0≤g j:=Real.sqrt_nonneg _
  have hx (j:ℕ):‖x j‖≤1:=by
    unfold x
    exact (transportSlot_contract _ _ _ _).trans (by rw [transportPhase_norm]; exact hNX)
  have hd1:=subsetTransport_defect w r hr K u X hX hNX s hs
  have hd2:=subsetGradeProject_mass s (Y-ζ • G)
  change (∑ j∈s,((g j)^2-‖transportYComponent w r j u X‖^2))≤1-‖Y‖^2 at hd1
  have hdist:∑ j∈s,‖transportYComponent w r j u X-(ζ*(h j:ℂ)) • q j‖^2≤δ:=by
    apply (Finset.sum_congr rfl (fun j hj=>congrArg (fun z:PlaneFock n=>‖z‖^2) (subsetShift_component_dist w v r j K u T X hX (hs hj) (hP j hj) ζ).symm)).le.trans
    exact hd2.trans hClose
  have hc (j:ℕ):transportYComponent w r j u X=(g j:ℂ) • x j:=rfl
  have hterm (j:ℕ) (hj:j∈s):
      (g j)^2*e j≤(g j)^2-‖transportYComponent w r j u X‖^2+
        ‖transportYComponent w r j u X-(ζ*(h j:ℂ)) • q j‖^2:=by
    rw [hc]
    by_cases hz:g j=0
    · simp [hz]
    · have hz':(g j:ℂ)≠0:=by exact_mod_cast hz
      have he:(g j:ℂ) • (x j-(ζ*((h j/g j:ℝ):ℂ)) • q j)=(g j:ℂ) • x j-(ζ*(h j:ℂ)) • q j:=by
        rw [smul_sub,smul_smul]
        congr 1
        push_cast
        field_simp
      unfold e
      rw [←he,norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hg j)]
      ring_nf
      exact le_rfl
  have hsum:∑ j∈s,(g j)^2*e j≤ε+δ:=by
    apply (Finset.sum_le_sum hterm).trans
    rw [Finset.sum_add_distrib]
    exact add_le_add (hd1.trans hNorm) hdist
  obtain ⟨j,hjs,hgj,he⟩:=subsetPolar_select s (fun j=>(g j)^2) e (fun _ _=>sq_nonneg _) hMass (ε+δ) (by positivity) hsum
  have hgj':0<g j:=lt_of_le_of_ne (hg j) (by intro hh; rw [←hh] at hgj; norm_num at hgj)
  have hq:‖q j‖=1:=subsetQ_norm_general v j (hP j hjs)
  have H:=subsetPolar_selected_distance (x j) (q j) ζ hζ hq (hx j) (h j/g j) ((4/3)*(ε+δ))
    (div_nonneg (subsetExpAmplitude_nonneg v T hT j) (hg j)) (by positivity) he
  exact ⟨j,hjs,hgj',H.2⟩

end YangEvenCuts
