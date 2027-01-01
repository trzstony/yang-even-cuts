import YangEvenCuts.RigidityCoordinateData
import YangEvenCuts.RigidityReferencePerturb
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_stringC_diffuse (j:ℕ) (hn:4≤n) (hj:j≤n)
    (w:Fin n→ℝ) (hw:∀ i,0≤w i) (hws:∑ i,w i=1) (ε:ℝ) (hε:0≤ε) (hε1:ε≤1/2)
    (H:2*Real.exp 2*(j:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) w≤ε):
    let v:=inversePairForm (fun i=>Real.sqrt (w i))
    0<normSq (twoPower v j)∧subsetFlat n j/2≤subsetElem Finset.univ w j∧
    1-ε≤stringC v j∧stringC v j≤1∧|1/stringC v j-1|≤2*ε:=by
  dsimp only
  let v:=inversePairForm (fun i=>Real.sqrt (w i))
  have Hrel:=subsetElem_relative (Finset.univ:Finset (Fin n)) (by simpa using hn) w (fun i _=>hw i) hws j (by simpa using hj)
  simp only [Finset.card_univ,Fintype.card_fin] at Hrel
  change 0≤1-subsetElem Finset.univ w j/subsetFlat n j∧1-subsetElem Finset.univ w j/subsetFlat n j≤_ at Hrel
  have hF:=stringFlat_pos n j (by omega) hj
  have Hs:1-ε≤subsetElem Finset.univ w j/subsetFlat n j:=by linarith only [Hrel.2,H]
  have Hhalf:subsetFlat n j/2≤subsetElem Finset.univ w j:=by
    have HH:1/2≤subsetElem Finset.univ w j/subsetFlat n j:=by linarith
    have H1:=(le_div_iff₀ hF).mp HH
    linarith
  have Hp:0<normSq (twoPower v j):=by
    unfold v
    rw [subset_power_normSq w hw j]
    positivity [lt_of_lt_of_le (show 0<subsetFlat n j/2 by positivity) Hhalf,Nat.factorial_ne_zero j]
  have Hcs:stringC v j^2=subsetElem Finset.univ w j/subsetFlat n j:=by
    rw [stringC_sq v j (by omega) hj]
    unfold v
    rw [subset_power_normSq w hw j]
    field_simp [Nat.factorial_ne_zero j,hF.ne']
  have hc0:0≤stringC v j:=by unfold stringC; positivity
  have hc1:stringC v j≤1:=by nlinarith only [Hcs,Hrel.1,hc0]
  have hc2:1-ε≤stringC v j:=by nlinarith only [Hcs,Hs,mul_nonneg hc0 (sub_nonneg.mpr hc1)]
  have hcpos:0<stringC v j:=by linarith
  have Hinv:|1/stringC v j-1|≤2*ε:=by
    rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hcpos).mpr (by simpa using hc1)))]
    have HH:1/stringC v j-1=(1-stringC v j)/stringC v j:=by field_simp
    rw [HH]
    apply (div_le_iff₀ hcpos).mpr
    nlinarith only [hc2,mul_nonneg hε (show 0≤stringC v j-1/2 by linarith)]
  exact ⟨Hp,Hhalf,hc2,hc1,Hinv⟩

theorem rigidity_string_near (r s t:ℕ) (hn:n=r+s+t) (hr:0<r)
    (w:Fin n→ℝ) (hv:IsUnit (inversePairForm (fun i=>Real.sqrt (w i))))
    (X Y Z:PlaneFock n) (hx:sectorGradeSupport r X) (hy:sectorGradeSupport s Y) (hz:sectorGradeSupport t Z)
    (hy1:‖Y‖=1) (hz1:‖Z‖=1)
    (ρ η ε:ℝ) (hρ:1≤ρ) (hη:0≤η) (hη1:η≤1) (hε:0≤ε) (hε1:ε≤1)
    (ξ:ℂ) (hξ:‖ξ‖=1) (hclose:‖X-ξ • subsetQ w r‖≤η)
    (hvol:‖fullVolume X Y Z‖=ρ*Real.sqrt (yang r s t))
    (hmax:maxVolume (2*n) (2*r) (2*s) (2*t)=ρ*Real.sqrt (yang r s t))
    (hp:0<normSq (twoPower (inversePairForm (fun i=>Real.sqrt (w i))) r))
    (hc:1-ε≤stringC (inversePairForm (fun i=>Real.sqrt (w i))) r)
    (hc1:stringC (inversePairForm (fun i=>Real.sqrt (w i))) r≤1):
    let T:=stringMap (inversePairForm (fun i=>Real.sqrt (w i))) s r
    1-2*(η+ε)≤‖T Y‖^2∧1-2*(η+ε)≤‖Inner.inner ℂ (rigidityDual Z) (T Y)‖:=by
  dsimp only
  let v:=inversePairForm (fun i=>Real.sqrt (w i))
  let D:=Real.sqrt (yang r s t)
  let T:=stringMap v s r
  let R:=subsetQ w r
  have hD:0<D:=Real.sqrt_pos.2 (yang_pos _ _ _)
  have hR:=sectorPairedSupport_grade r R (rigiditySubsetQ_paired w r)
  have Hdiff:=rigidityActual_bound r s t hn (X-ξ • R) Y Z (rigidityGrade_sub r _ _ hx (rigidityGrade_smul r ξ R hR)) hy hz
  rw [hy1,hz1,mul_one,mul_one,hmax] at Hdiff
  have Hdiff':‖fullVolume (X-ξ • R) Y Z‖≤ρ*D*η:=Hdiff.trans (mul_le_mul_of_nonneg_left hclose (by positivity))
  have Hmain:ρ*D*(1-η)≤‖fullVolume R Y Z‖:=by
    have H:‖fullVolume X Y Z‖≤‖fullVolume (X-ξ • R) Y Z‖+‖fullVolume R Y Z‖:=by
      conv_lhs=>rw [show X=(X-ξ • R)+ξ • R by abel,rigidityVolume_add₁,rigidityVolume_smul₁]
      exact (norm_add_le _ _).trans_eq (by rw [norm_mul,hξ,one_mul])
    rw [hvol] at H
    nlinarith only [H,Hdiff']
  have Hmain':D*(1-η)≤‖fullVolume R Y Z‖:=(by
    have H:=mul_le_mul_of_nonneg_right hρ (show 0≤D*(1-η) by positivity [sub_nonneg.mpr hη1])
    nlinarith only [H,Hmain])
  have Hinner:1-(η+ε)≤‖Inner.inner ℂ (rigidityDual Z) (T Y)‖:=by
    have H:=stringMap_normalized_operator v s r (by omega) (by omega) hp Y
    rw [show n-s-r=t by omega] at H
    change T Y=((stringC v r/D:ℝ):ℂ) • wedgeFock R Y at H
    rw [H,inner_smul_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (by unfold stringC; positivity) hD.le),rigidityDual_volume]
    have H1:1-η≤‖fullVolume R Y Z‖/D:=(le_div_iff₀ hD).mpr (by simpa only [mul_comm] using Hmain')
    have H2:=mul_le_mul hc H1 (sub_nonneg.mpr hη1) (by unfold stringC; positivity :0≤stringC v r)
    have H3:(1-ε)*(1-η)≥1-(η+ε):=by nlinarith only [mul_nonneg hε hη]
    exact H3.trans (H2.trans_eq (by ring))
  have Hcap:=stringMap_contraction v hv s r (by omega) Y ((rigidity_stringGrade_iff s Y).mpr hy)
  rw [hy1] at Hcap
  have Hinnercap:=norm_inner_le_norm (𝕜:=ℂ) (rigidityDual Z) (T Y)
  rw [rigidityDual_norm,hz1,one_mul] at Hinnercap
  have Hnorm:=Hinner.trans Hinnercap
  exact ⟨by nlinarith only [Hnorm,sq_nonneg (1-‖T Y‖)],by linarith only [Hinner,hη,hε]⟩

end YangEvenCuts
