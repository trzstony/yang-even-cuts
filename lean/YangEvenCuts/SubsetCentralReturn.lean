import YangEvenCuts.SubsetReturnErrorDefs
import YangEvenCuts.SubsetCentralPolarStep
import YangEvenCuts.SubsetReturnGrade
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
variable {n:ℕ}
attribute [local irreducible] twoFormLower transportP transportB gradeProject gradeEmbed transportY transportSlot transportShift transportPolar

theorem subsetCentral_return (e:Frame (2*n)) (t:Fin n→ℝ) (ht:∀ i,0≤t i) (hsum:∑ i,t i=1)
    (r:ℕ) (hr:100≤r) (hn:3*r≤n) (κ:ℝ) (hκ:0≤κ) (hκ1:κ≤1) (hκ2:8*Real.exp 2*κ≤1/2)
    (hd:(r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤κ) (hRate:subsetCentralRate r κ≤1/2)
    (w:Form (2*n) 2) (hw:IsUnit w) (X:PlaneFock n) (hX:gradeProject (2*n) (2*r) X=X) (hNX:‖X‖≤1)
    (K u T eps:ℝ) (hK:1≤K) (hu:|u|≤4*Real.sqrt (r:ℝ)) (hT:0≤T) (heps:0≤eps) (heps1:eps≤1/2)
    (hcentral:pairCentralProj (twoFormLower w) (particleR n r) eps X=X)
    (ζ:ℂ) (hζ:‖ζ‖=1) (ε δ:ℝ) (hε:0≤ε) (hδ:0≤δ)
    (hNorm:1-‖transportY w r K u X‖^2≤ε)
    (hClose:‖transportY w r K u X-ζ • (((‖inverseExteriorExponential ((T:ℂ) • frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i))))‖:ℂ)⁻¹) • inverseExteriorExponential ((T:ℂ) • frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))))‖^2≤δ)
    (μ:ℝ) (hμ:0≤μ) (hμ1:μ≤3/4) (hμA:subsetAlignError n r κ eps (subsetSelectError ε δ)≤μ):
    let v:=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))
    ∃ ξ:ℂ,‖ξ‖=1 ∧ ‖X-ξ • gradeEmbed (Q v r)‖≤subsetReturnError n r κ μ (subsetSelectError ε δ):=by
  dsimp only
  let v:=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))
  let q:=fun j=>gradeEmbed (Q v j)
  let R:=particleR n r
  let D:=subsetSelectError ε δ
  let E:=subsetShiftError n r κ μ
  let a:=inner v w
  let p:=a/(‖a‖:ℂ)
  let P:=transportP w R
  have hR:0<R:=(transport_particleR_min (by omega:0<r) (by omega:r<n)).1
  have hD:0≤D:=by unfold D subsetSelectError; positivity
  have hE:0≤E:=by unfold E subsetShiftError subsetPerpConstant; positivity
  obtain ⟨j,hj,hgj,hclose⟩:=subsetCentral_select e t ht hsum r hr hn κ hd hκ2 w K u T hK hT X hX hNX ζ hζ ε δ hε hδ hNorm hClose
  have hwin:|(j:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ):=(Finset.mem_filter.mp hj).2
  have hAlign:normSq (w-a • v)≤μ:=
    (subsetCentral_alignment e t ht hsum r j hr hn hj κ hκ hκ1 hκ2 hd w hw X hX hNX u eps heps hcentral ζ hζ D hD hclose).trans hμA
  have hv:IsUnit v:=by
    unfold IsUnit v
    rw [frameExteriorForm_normSq,inversePairForm_normSq]
    simp_rw [Real.sq_sqrt (ht _)]
    exact hsum
  obtain ⟨_,_,hNz⟩:=subset_unit_split w v hw hv
  change normSq (w-a • v)=1-‖a‖^2 at hNz
  have ha:0<‖a‖:=by
    by_contra! h
    have hz:‖a‖=0:=le_antisymm h (norm_nonneg _)
    rw [hz,zero_pow (by decide)] at hNz
    linarith
  have hp:‖p‖=1:=by unfold p; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_self ha.ne']
  have hq (k:ℕ) (hk:|(k:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+3):‖q k‖=1:=by
    obtain ⟨_,H,HH,_⟩:=subsetCentral_indices n r k hr hn hk
    have hpos:0<subsetElem Finset.univ t k:=(subsetCentral_e_half r k (by omega) (by omega) H.le (by omega) t ht hsum κ hd hκ2).2
    unfold q
    exact subsetQ_norm_general v k (subsetFrame_power_positive e t ht k hpos)
  have hqr:‖q r‖=1:=hq r (by rw [sub_self,abs_zero]; positivity)
  have hqj:‖q j‖=1:=hq j (hwin.trans (by linarith))
  have hblock (k:ℕ) (hk:min r j≤k) (hk':k<max r j):|(k:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+2:=by
    rw [abs_le] at hwin ⊢
    rcases le_total r j with hrj|hjr
    · rw [min_eq_left hrj] at hk
      rw [max_eq_right hrj] at hk'
      have hklo:(r:ℝ)≤k:=by exact_mod_cast hk
      have hkhi:(k:ℝ)≤j:=by exact_mod_cast hk'.le
      constructor <;> linarith [hwin.2]
    · rw [min_eq_right hjr] at hk
      rw [max_eq_left hjr] at hk'
      have hklo:(j:ℝ)≤k:=by exact_mod_cast hk
      have hkhi:(k:ℝ)≤r:=by exact_mod_cast hk'.le
      constructor <;> linarith [hwin.1]
  have hup (k:ℕ) (hk:min r j≤k) (hk':k<max r j):‖transportPolar P (q k)-p • q (k+1)‖≤68*E:=
    (subsetCentral_polar_step e t ht hsum r k hr hn (hblock k hk hk') κ hκ hκ1 hκ2 hd hRate w hw μ hμ hμ1 hAlign).1
  have hdown (k:ℕ) (hk:min r j≤k) (hk':k<max r j):‖star (transportPolar P) (q (k+1))-star p • q k‖≤68*E:=by
    have H:=(subsetCentral_polar_step e t ht hsum r k hr hn (hblock k hk hk') κ hκ hκ1 hκ2 hd hRate w hw μ hμ hμ1 hAlign).2.1
    unfold p
    rw [Complex.star_def,map_div₀,Complex.conj_ofReal]
    exact H
  let k:=r-1
  have hk:k+1=r:=by unfold k; omega
  have hk_win:|(k:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+2:=by
    unfold k
    rw [Nat.cast_sub (by omega:1≤r),Nat.cast_one,show (r:ℝ)-1-(r:ℝ)= -1 by ring,abs_neg,abs_one]
    linarith [Real.sqrt_nonneg (r:ℝ)]
  let b:=a*((((k+1:ℕ):ℝ)*Real.sqrt (subsetElem Finset.univ t (k+1)/subsetElem Finset.univ t k)/Real.sqrt R:ℝ):ℂ)
  have hB:‖transportB w R (q r)-((‖b‖^2:ℝ):ℂ) • q r‖≤4*E:=by
    have H:=(subsetCentral_polar_step e t ht hsum r k hr hn hk_win κ hκ hκ1 hκ2 hd hRate w hw μ hμ hμ1 hAlign).2.2
    change ‖transportB w R (q (k+1))-((‖b‖^2:ℝ):ℂ) • q (k+1)‖≤4*E at H
    rwa [hk] at H
  have hclose':‖transportShift P ((j:ℤ)-r) (transportPhase (twoFormLower w) R u X)-ζ • q j‖≤D:=by
    unfold transportSlot at hclose
    exact hclose
  obtain ⟨ξ,hξ,H⟩:=subsetReturn_grade w r j q X hNX u eps heps1 R hR hcentral p ζ hp hζ hqr hqj (68*E) D (4*E) (‖b‖^2) (by positivity) hD hclose' hup hdown hB
  refine ⟨ξ,hξ,H.trans ?_⟩
  have habs:(((j:ℤ)-r).natAbs:ℝ)≤2*Real.sqrt (r:ℝ):=by
    rw [transport_abs_int]; push_cast; exact hwin
  unfold subsetReturnError
  change _≤Real.sqrt (2*(D+136*Real.sqrt (r:ℝ)*E))+16*Real.sqrt (r:ℝ)*E
  apply add_le_add
  · apply Real.sqrt_le_sqrt
    nlinarith only [mul_le_mul_of_nonneg_right habs (show 0≤68*E by positivity)]
  · nlinarith only [mul_le_mul_of_nonneg_right hu (show 0≤4*E by positivity)]

end YangEvenCuts
