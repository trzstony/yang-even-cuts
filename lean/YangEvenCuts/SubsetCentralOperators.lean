import YangEvenCuts.SubsetCentralDiffuse
import YangEvenCuts.SubsetPolarTelescope
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
variable {n:ℕ}

noncomputable def subsetPerpConstant:ℝ:=Real.sqrt (96*(2+16*(Real.exp 3)^2)+2)

theorem subsetCentral_pair_bounds (e:Frame (2*n)) (t:Fin n→ℝ) (ht:∀ i,0≤t i) (hsum:∑ i,t i=1)
    (r j:ℕ) (hr:100≤r) (hn:3*r≤n) (hj:|(j:ℝ)-(r:ℝ)|≤2*Real.sqrt (r:ℝ)+3) (κ:ℝ)
    (hκ:0≤κ) (hκ1:κ≤1) (hκ2:8*Real.exp 2*κ≤1/2)
    (hd:(r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) t≤κ):
    let v:=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))
    let q:=fun k=>gradeEmbed (Q v k)
    let d:=((j+1:ℕ):ℝ)*Real.sqrt (subsetElem Finset.univ t (j+1)/subsetElem Finset.univ t j)
    let R:=particleR n r
    let W:=|(j:ℝ)-(r:ℝ)|+1
    IsUnit v ∧ ‖q j‖=1 ∧ ‖q (j+1)‖=1 ∧
      star (twoFormLower v) (q j)=(d:ℂ) • q (j+1) ∧
      ‖twoFormLower v (q (j+1))-(d:ℂ) • q j‖^2≤24*κ/(r:ℝ) ∧
      |d/Real.sqrt R-1|≤16*Real.exp 2*κ*(1+W/R)+W/R ∧
      ∀ z:Form (2*n) 2,IsUnit z→inner z v=0→‖twoFormLower z (q (j+1))‖≤subsetPerpConstant:=by
  dsimp only
  let v:=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (t i)))
  let q:=fun k=>gradeEmbed (Q v k)
  let d:=((j+1:ℕ):ℝ)*Real.sqrt (subsetElem Finset.univ t (j+1)/subsetElem Finset.univ t j)
  let R:=particleR n r
  let W:=|(j:ℝ)-(r:ℝ)|+1
  obtain ⟨h1,h2,h3,h4⟩:=subsetCentral_indices n r j hr hn hj
  have hr0:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hR:0<R:=(transport_particleR_min (by omega:0<r) (by omega:r<n)).1
  have hjr:(j:ℝ)+1≤2*(r:ℝ):=by exact_mod_cast h3
  obtain ⟨he,he0⟩:=subsetCentral_e_half r j (by omega) (by omega) h2.le (by omega) t ht hsum κ hd hκ2
  obtain ⟨hf,hf0⟩:=subsetCentral_e_half r (j+1) (by omega) (by omega) (by omega) h3 t ht hsum κ hd hκ2
  have hunit:IsUnit v:=by
    unfold IsUnit v
    rw [frameExteriorForm_normSq,inversePairForm_normSq]
    simp_rw [Real.sq_sqrt (ht _)]
    exact hsum
  have hq:‖q j‖=1:=by unfold q v; rw [subset_frame_Q,frameExteriorMap_norm,subsetQ_norm t ht j he0]
  have hq':‖q (j+1)‖=1:=by unfold q v; rw [subset_frame_Q,frameExteriorMap_norm,subsetQ_norm t ht (j+1) hf0]
  have hcreate:=subset_frame_pair_creation e t ht j he0 hf0
  have hlower:=subset_frame_pair_lower e t ht hsum (by omega:n>0) j h2 h4 he0 hf0 hf
  dsimp only at hcreate hlower
  have hD:0≤subsetDeviation Finset.univ (1/(n:ℝ)) t:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hlower':‖twoFormLower v (q (j+1))-(d:ℂ) • q j‖^2≤24*κ/(r:ℝ):=by
    apply hlower.trans
    apply (le_div_iff₀ hr0).mpr
    have H:=mul_le_mul_of_nonneg_right hjr hD
    have H2:=mul_le_mul_of_nonneg_right H hr0.le
    nlinarith only [H2,hd]
  have Hprev:=subsetCentral_e_relative r j (by omega) h2.le (by omega) t ht hsum κ hd
  have Hnext:=subsetCentral_e_relative r (j+1) (by omega) (by omega) h3 t ht hsum κ hd
  have hrel:=subsetPowerScale_relative t j h2 he0 hf0.le (8*Real.exp 2*κ) (by positivity) hκ2 Hprev.1 Hprev.2 Hnext.1 Hnext.2
  have hscale:=subsetCentral_scale n r j (by omega) (by omega) h2 d (8*Real.exp 2*κ) (by positivity) (by positivity) hrel
  refine ⟨hunit,hq,hq',hcreate,hlower',?_,?_⟩
  · exact hscale.trans_eq (by ring)
  · intro z hz hp
    let M:ℝ:=(1+Real.sqrt κ)/(r:ℝ)
    have hM:=subsetCentral_max_weight r (by omega) hn t κ hκ hd
    have hz1:normSq z≤1:=le_of_eq hz
    have heq:=subset_perp_frame e t z M ht hM (by positivity) hsum (by omega) j h1 h2 h4 he0 hf0 he hf hz1 hp
    have H:=heq.trans (subsetCentral_perp_const r j (by omega) h3 t κ hκ hκ1 hd)
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact H

end YangEvenCuts
