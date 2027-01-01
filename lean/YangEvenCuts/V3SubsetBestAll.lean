import YangEvenCuts.SubsetGradeReturnAll
import YangEvenCuts.SubsetBestQuantitative
import YangEvenCuts.SubsetGradeReturnEventual
import YangEvenCuts.SubsetBestAll
import YangEvenCuts.V3SubsetGradeReturnAll
namespace YangEvenCuts
open MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
attribute [local irreducible] gradeProject gradeEmbed fullVolume maxVolume frameExteriorMap
theorem v3Subset_best_eventual_all (η:ℝ) (hη:0<η):
    ∃ N:ℕ,1≤N ∧ ∀ r s t:ℕ,N≤r → r≤s → s≤t →
      let n:=r+s+t
      ∀ (xIn:HilbertForm (2*n) (2*r)) (yIn:HilbertForm (2*n) (2*s)) (zIn:HilbertForm (2*n) (2*t)),
      ‖xIn‖=1 → ‖yIn‖=1 → ‖zIn‖=1 →
      volume3 (WithLp.ofLp xIn) (WithLp.ofLp yIn) (WithLp.ofLp zIn)=(maxVolume (2*n) (2*r) (2*s) (2*t):ℂ) →
      ∃ (x y z:PlaneFock n) (e:Frame (2*n)) (u:Fin n→ℝ) (v:Form (2*n) 2) (ξ:ℂ),
        ‖x‖=1 ∧ ‖y‖=1 ∧ ‖z‖=1 ∧
        gradeProject (2*n) (2*r) x=x ∧ gradeProject (2*n) (2*s) y=y ∧ gradeProject (2*n) (2*t) z=z ∧
        fullVolume x y z=(maxVolume (2*n) (2*r) (2*s) (2*t):ℂ) ∧
        u∈subsetBestWeights n r ∧ IsUnit v ∧
        v=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (u i))) ∧
        (r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) u≤η ∧
        ‖ξ‖=1 ∧ ‖x-ξ • gradeEmbed (Q v r)‖≤η ∧
        0<‖Inner.inner ℂ (gradeEmbed (Q v r)) x‖ ∧
        (∀ (g:Frame (2*n)) (w:Fin n→ℝ), (∀ i,0≤w i) → (∑ i,w i=1) →
          0<subsetElem Finset.univ w r →
          ‖Inner.inner ℂ (frameExteriorMap g (subsetQ w r)) x‖≤‖Inner.inner ℂ (gradeEmbed (Q v r)) x‖) ∧
        x=gradeEmbed (WithLp.ofLp xIn) ∧ y=gradeEmbed (WithLp.ofLp yIn) ∧ z=gradeEmbed (WithLp.ofLp zIn):=by
  let L:=min (1/1000:ℝ) (η/1040)
  have hL:0<L:=lt_min (by norm_num) (by positivity)
  have hL1:L≤1/1000:=min_le_left _ _
  have hLη:L≤η/1040:=min_le_right _ _
  let κ:=min (1/10^8:ℝ) (min (L^2/8) (min (L^2/(8*(Real.exp 3)^2)) (1/(16*Real.exp 2))))
  have hκ:0<κ:=lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hκ1:κ≤1/10^8:=min_le_left _ _
  have hκ2:κ≤L^2/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hκ3:κ≤L^2/(8*(Real.exp 3)^2):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ4:κ≤1/(16*Real.exp 2):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N,hN,H⟩:=v3Subset_grade_return_eventual_all κ hκ
  refine ⟨max N 2,by omega,?_⟩
  intro r s t hr hrs hst
  dsimp only
  intro xIn yIn zIn hxIn hyIn hzIn hvolIn
  have hr1:1≤r:=by omega
  let n:=r+s+t
  have hn:3*r≤n:=by unfold n; omega
  have hn4:4≤n:=by unfold n; omega
  obtain ⟨x,y,z,f,w,v,ξ,hx,hy,hz,hgx,hgy,hgz,hmax,hw,hsw,hv,hvf,hd,hξ,hclose,hxeq,hyeq,hzeq⟩:=H r s t (by omega) hrs hst xIn yIn zIn hxIn hyIn hzIn hvolIn
  change PlaneFock n at x y z
  have hd0:0≤subsetDeviation Finset.univ (1/(n:ℝ)) w:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hd':(r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) w≤κ:=by
    have H':(r:ℝ)≤s:=by exact_mod_cast hrs
    have HH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H' (Nat.cast_nonneg r)) hd0
    rw [←pow_two] at HH
    exact HH.trans hd
  have hκhalf:8*Real.exp 2*κ≤1/2:=by
    have H':κ*(16*Real.exp 2)≤1:=(le_div_iff₀ (by positivity)).mp hκ4
    linarith only [H']
  obtain ⟨hflat,hf⟩:=subsetCentral_e_half r r (by omega) hn4 (by omega) (by omega) w hw hsw κ hd' hκhalf
  have hinc:=subsetInclusion_deviation_bound (Finset.univ:Finset (Fin n)) w r (by simpa using hn4)
    hr1 (by simpa using (show r≤n by omega)) (fun i _=>hw i) hsw (by
      simpa only [Finset.card_univ,Fintype.card_fin,subsetFlat] using hflat)
  simp only [Finset.card_univ,Fintype.card_fin] at hinc
  have hHS:wickHSsq (inverseOneBodyGram (frameExteriorMap f (subsetQ w r))-((↑((r:ℝ)/(n:ℝ))):ℂ) • 1)≤L^2:=by
    rw [subsetGram_deviation f w hw r hf]
    have H':κ*(8*(Real.exp 3)^2)≤L^2:=(le_div_iff₀ (by positivity)).mp hκ3
    have HH:=mul_le_mul_of_nonneg_left hd' (show 0≤8*(Real.exp 3)^2 by positivity)
    nlinarith only [hinc,H',HH]
  rw [hvf,subset_frame_Q] at hclose
  have hLsq:L^2≤(1/1000:ℝ)^2:=by gcongr
  obtain ⟨e,u,hu,hopt⟩:=subsetBest_global r hr1 hn x hx f w hw hsw hf ξ hξ (hclose.trans hκ1) (hHS.trans (hLsq.trans (by norm_num)))
  have he:=subsetBestWeights_elem_pos r hr1 u hu
  have hqual:=hopt f w hw hsw hf
  have hu0:∀ i,0≤u i:=fun i=>(hu.1 i).1
  obtain ⟨⟨ζ,hζ,hz'⟩,hdev⟩:=subsetBest_qualitative_rate r hr1 hn x hx e f u w hu0 hw hu.2 he hf ξ hξ L hL.le hL1 (hclose.trans hκ2) hHS hqual
  let V:=frameExteriorForm e (inversePairForm (fun i=>Real.sqrt (u i)))
  have hV:IsUnit V:=by
    unfold IsUnit V
    rw [frameExteriorForm_normSq,inversePairForm_normSq]
    simp_rw [Real.sq_sqrt (hu0 _)]
    exact hu.2
  let q:=frameExteriorMap f (subsetQ w r)
  let P:=frameExteriorMap e (subsetQ u r)
  have hq:‖q‖=1:=by unfold q; rw [frameExteriorMap_norm,subsetQ_norm w hw r hf]
  have hP:‖P‖=1:=by unfold P; rw [frameExteriorMap_norm,subsetQ_norm u hu0 r he]
  have hi:1-κ≤‖Inner.inner ℂ q x‖:=by
    have H':Inner.inner ℂ q (x-ξ • q)=Inner.inner ℂ q x-ξ:=by
      rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hq]; simp
    have hb:=norm_inner_le_norm (𝕜:=ℂ) q (x-ξ • q)
    rw [H',hq,one_mul] at hb
    have ht:=norm_sub_norm_le ξ (Inner.inner ℂ q x)
    rw [hξ,norm_sub_rev] at ht
    change ‖x-ξ • q‖≤κ at hclose
    linarith
  have Hqual:1-κ≤‖Inner.inner ℂ P x‖:=hi.trans hqual
  obtain ⟨γ,hγ,hγclose⟩:=subset_overlap_phase x P hx.le hP κ hκ.le Hqual
  have hroot:Real.sqrt (2*κ)≤L/2:=by apply Real.sqrt_le_iff.mpr; constructor <;> nlinarith only [hκ2,hL]
  have hLsq':L^2≤L:=by nlinarith only [mul_nonneg hL.le (show 0≤1-L by linarith)]
  refine ⟨x,y,z,e,u,V,γ,hx,hy,hz,hgx,hgy,hgz,hmax,hu,hV,rfl,?_,hγ,?_,?_,?_,hxeq,hyeq,hzeq⟩
  · linarith only [hdev,hLsq',hLη]
  · rw [show gradeEmbed (Q V r)=P from subset_frame_Q e u r]
    exact hγclose.trans (hroot.trans (by linarith only [hLη,hη]))
  · rw [show gradeEmbed (Q V r)=P from subset_frame_Q e u r]
    linarith only [Hqual,hκ1]
  · rw [show gradeEmbed (Q V r)=P from subset_frame_Q e u r]
    exact hopt

end YangEvenCuts
