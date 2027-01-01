import YangEvenCuts.SubsetBestGlobal
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace Matrix
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem subsetBest_reverse_HS (e:Frame (2*n)) (u:Fin n→ℝ) (hu:∀ i,0≤u i) (r:ℕ)
    (hr:1≤r) (hn:3*r≤n) (hsu:∑ i,u i=1) (he:0<subsetElem Finset.univ u r)
    (hsmall:wickHSsq (inverseOneBodyGram (frameExteriorMap e (subsetQ u r))-((↑((r:ℝ)/(n:ℝ))):ℂ) • 1)≤(1/24:ℝ)^2):
    (r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) u≤
      8*wickHSsq (inverseOneBodyGram (frameExteriorMap e (subsetQ u r))-((↑((r:ℝ)/(n:ℝ))):ℂ) • 1):=by
  have hn0:0<(n:ℝ):=by exact_mod_cast (by omega :0<n)
  let m:ℝ:=(r:ℝ)/(n:ℝ)
  let π:=fun i:Fin n=>subsetInclusion Finset.univ u r {i}
  have hm:m≤1/3:=by
    apply (div_le_iff₀ hn0).mpr
    have H:(3:ℝ)*r≤n:=by exact_mod_cast hn
    linarith
  rw [subsetGram_deviation e u hu r he m] at hsmall ⊢
  have hpi:∀ i:Fin n,π i≤3/8:=by
    intro i
    have H:(π i-m)^2≤subsetDeviation Finset.univ m π:=Finset.single_le_sum (fun k _=>sq_nonneg (π k-m)) (Finset.mem_univ i)
    have H2:π i-m≤1/24:=by nlinarith only [hsmall,H,sq_nonneg (π i-m-1/24)]
    linarith
  have hrev:=subsetReverse_deviation (Finset.univ:Finset (Fin n)) u r hr
    (by obtain ⟨i⟩:=Fin.pos_iff_nonempty.mp (show 0<n by omega); exact ⟨i,Finset.mem_univ _⟩)
    (fun i _=>hu i) hsu he (fun i _=>hpi i)
  simp only [Finset.card_univ,Fintype.card_fin] at hrev
  linarith only [hrev]

theorem subsetBest_qualitative_rate (r:ℕ) (hr:1≤r) (hn:3*r≤n)
    (x:PlaneFock n) (hx:‖x‖=1)
    (e f:Frame (2*n)) (u w:Fin n→ℝ) (hu:∀ i,0≤u i) (hw:∀ i,0≤w i)
    (hsu:∑ i,u i=1) (he:0<subsetElem Finset.univ u r) (hf:0<subsetElem Finset.univ w r)
    (ξ:ℂ) (hξ:‖ξ‖=1) (L:ℝ) (hL:0≤L) (hL':L≤1/1000)
    (hclose:‖x-ξ • frameExteriorMap f (subsetQ w r)‖≤L^2/8)
    (hsmall:wickHSsq (inverseOneBodyGram (frameExteriorMap f (subsetQ w r))-((↑((r:ℝ)/(n:ℝ))):ℂ) • 1)≤L^2)
    (hqual:‖Inner.inner ℂ (frameExteriorMap f (subsetQ w r)) x‖≤‖Inner.inner ℂ (frameExteriorMap e (subsetQ u r)) x‖):
    (∃ ζ:ℂ,‖ζ‖=1 ∧ ‖frameExteriorMap e (subsetQ u r)-ζ • frameExteriorMap f (subsetQ w r)‖≤L) ∧
      (r:ℝ)^2*subsetDeviation Finset.univ (1/(n:ℝ)) u≤1040*L^2:=by
  let q:=frameExteriorMap f (subsetQ w r)
  let Q:=frameExteriorMap e (subsetQ u r)
  have hq:‖q‖=1:=by unfold q; rw [frameExteriorMap_norm,subsetQ_norm w hw r hf]
  have hQ:‖Q‖=1:=by unfold Q; rw [frameExteriorMap_norm,subsetQ_norm u hu r he]
  obtain ⟨ζ,hζ,hz⟩:=subsetBest_phase_close x q Q hx hq hQ (L^2/8) (by positivity) ξ hξ hclose hqual
  have hroot:Real.sqrt (2*(L^2/8))≤L/2:=by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  have hsq:L^2/8≤L/2:=by
    nlinarith [mul_nonneg hL (show 0≤4-L by linarith)]
  have hz':‖Q-ζ • q‖≤L:=by linarith
  refine ⟨⟨ζ,hζ,hz'⟩,?_⟩
  have hi:1-L≤‖Inner.inner ℂ q Q‖:=by
    have H:Inner.inner ℂ q (Q-ζ • q)=Inner.inner ℂ q Q-ζ:=by
      rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hq]; simp
    have hb:=norm_inner_le_norm (𝕜:=ℂ) q (Q-ζ • q)
    rw [H,hq,one_mul] at hb
    have ht:=norm_sub_norm_le ζ (Inner.inner ℂ q Q)
    rw [hζ,norm_sub_rev] at ht
    linarith
  let H:=inverseOneBodyGram Q-inverseOneBodyGram q
  let d:=Real.sqrt (wickHSsq H)
  have hd:0≤d:=Real.sqrt_nonneg _
  have hdd:d^2=wickHSsq H:=Real.sq_sqrt (wickHSsq_nonneg H)
  have hh:d*‖Inner.inner ℂ q Q‖≤4*‖Q-ζ • q‖:=subsetGram_closeness e f u w hu hw r r he hf ζ hζ
  have hs:d*(1/2)≤4*L:=le_trans (mul_le_mul_of_nonneg_left (by linarith only [hi,hL']) hd) (hh.trans (mul_le_mul_of_nonneg_left hz' (by norm_num)))
  have hd':d≤8*L:=by linarith
  have hH:wickHSsq H≤64*L^2:=by
    rw [←hdd,←show (8*L)^2=64*L^2 by ring]
    gcongr
  have Htri:=subsetHSsq_triangle (inverseOneBodyGram Q) (inverseOneBodyGram q) (((↑((r:ℝ)/(n:ℝ))):ℂ) • 1)
  change _≤2*(wickHSsq H+_) at Htri
  have hsm:wickHSsq (inverseOneBodyGram Q-((↑((r:ℝ)/(n:ℝ))):ℂ) • 1)≤130*L^2:=by linarith only [Htri,hH,hsmall]
  have hLsq:L^2≤(1/1000:ℝ)^2:=by gcongr
  have hsm':wickHSsq (inverseOneBodyGram Q-((↑((r:ℝ)/(n:ℝ))):ℂ) • 1)≤(1/24:ℝ)^2:=by linarith only [hsm,hLsq]
  have hrev:=subsetBest_reverse_HS e u hu r hr hn hsu he hsm'
  linarith only [hrev,hsm]

end YangEvenCuts
