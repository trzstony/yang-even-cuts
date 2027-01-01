import YangEvenCuts.SubsetBestQualify
import YangEvenCuts.SubsetBestPhase
import YangEvenCuts.SubsetGramTriangle
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace Matrix
set_option maxHeartbeats 650000
variable {n:ℕ}

theorem subsetBest_global (r:ℕ) (hr:1≤r) (hn:3*r≤n)
    (x:PlaneFock n) (hx:‖x‖=1)
    (f:Frame (2*n)) (w:Fin n→ℝ) (hw:∀ i,0≤w i) (hsw:∑ i,w i=1)
    (hf:0<subsetElem Finset.univ w r) (ξ:ℂ) (hξ:‖ξ‖=1)
    (hclose:‖x-ξ • frameExteriorMap f (subsetQ w r)‖≤1/10^8)
    (hsmall:wickHSsq (inverseOneBodyGram (frameExteriorMap f (subsetQ w r))-((↑((r:ℝ)/(n:ℝ))):ℂ) • 1)≤(1/100:ℝ)^2):
    ∃ (e:Frame (2*n)) (t:Fin n→ℝ), t∈subsetBestWeights n r ∧
      ∀ (g:Frame (2*n)) (u:Fin n→ℝ), (∀ i,0≤u i) → (∑ i,u i=1) →
        0<subsetElem Finset.univ u r →
        ‖Inner.inner ℂ (frameExteriorMap g (subsetQ u r)) x‖≤‖Inner.inner ℂ (frameExteriorMap e (subsetQ t r)) x‖:=by
  let q:=frameExteriorMap f (subsetQ w r)
  have hq:‖q‖=1:=by unfold q; rw [frameExteriorMap_norm,subsetQ_norm w hw r hf]
  have hwm:w∈subsetBestWeights n r:=subsetBest_qualifying_weight f w hw r hr hn hsw hf (hsmall.trans (by norm_num))
  have hqm:q∈subsetBestSet n r:=⟨f,w,hwm,rfl⟩
  obtain ⟨v,hv,hmax⟩:=subsetBestSet_max r hr x ⟨q,hqm⟩
  obtain ⟨e,t,ht,rfl⟩:=hv
  refine ⟨e,t,ht,?_⟩
  intro g u hu hsu hg
  let Q:=frameExteriorMap g (subsetQ u r)
  by_cases hc:‖Inner.inner ℂ q x‖≤‖Inner.inner ℂ Q x‖
  · have hQ:‖Q‖=1:=by unfold Q; rw [frameExteriorMap_norm,subsetQ_norm u hu r hg]
    obtain ⟨ζ,hζ,hz⟩:=subsetBest_phase_close x q Q hx hq hQ (1/10^8) (by norm_num) ξ hξ hclose hc
    have hroot:Real.sqrt (2*(1/10^8:ℝ))≤1/5000:=by
      apply Real.sqrt_le_iff.mpr; norm_num
    have hz':‖Q-ζ • q‖≤1/1000:=by linarith
    have hi:1-1/1000≤‖Inner.inner ℂ q Q‖:=by
      have H:Inner.inner ℂ q (Q-ζ • q)=Inner.inner ℂ q Q-ζ:=by
        rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hq]; simp
      have hb:=norm_inner_le_norm (𝕜:=ℂ) q (Q-ζ • q)
      rw [H,hq,one_mul] at hb
      have htr:=norm_sub_norm_le ζ (Inner.inner ℂ q Q)
      rw [hζ,norm_sub_rev] at htr
      linarith
    let H:=inverseOneBodyGram Q-inverseOneBodyGram q
    let d:=Real.sqrt (wickHSsq H)
    have hd:0≤d:=Real.sqrt_nonneg _
    have hdd:d^2=wickHSsq H:=Real.sq_sqrt (wickHSsq_nonneg H)
    have hh:d*‖Inner.inner ℂ q Q‖≤4*‖Q-ζ • q‖:=subsetGram_closeness g f u w hu hw r r hg hf ζ hζ
    have hs:d*(1/2)≤4*(1/1000):=le_trans (mul_le_mul_of_nonneg_left (by linarith only [hi]) hd) (hh.trans (mul_le_mul_of_nonneg_left hz' (by norm_num)))
    have hd':d≤8/1000:=by linarith
    have hH:wickHSsq H≤(8/1000:ℝ)^2:=by rw [←hdd]; gcongr
    have Htri:=subsetHSsq_triangle (inverseOneBodyGram Q) (inverseOneBodyGram q) (((↑((r:ℝ)/(n:ℝ))):ℂ) • 1)
    change _≤2*(wickHSsq H+_) at Htri
    have hsm:wickHSsq (inverseOneBodyGram Q-((↑((r:ℝ)/(n:ℝ))):ℂ) • 1)≤(1/24:ℝ)^2:=by linarith only [Htri,hH,hsmall]
    have hum:=subsetBest_qualifying_weight g u hu r hr hn hsu hg hsm
    exact hmax Q (show Q∈subsetBestSet n r from ⟨g,u,hum,rfl⟩)
  · exact (le_of_not_ge hc).trans (hmax q hqm)

end YangEvenCuts
