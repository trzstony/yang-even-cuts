import YangEvenCuts.StringComparable
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
section
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem string_partners_finite (T:E→ₗ[ℂ] F) (S:Submodule ℂ E)
    (hT:∀ x∈S,‖T x‖≤‖x‖)
    (e y:E) (z q:F) (he:e∈S) (hy:y∈S)
    (he1:‖e‖=1) (hy1:‖y‖=1) (hz1:‖z‖=1) (hq1:‖q‖=1)
    (β ε:ℝ) (hβ:0<β) (hε:0≤ε) (hε1:ε≤1)
    (hTe:1-ε≤‖T e‖^2) (hTy:1-ε≤‖T y‖^2)
    (hclose:1-ε≤‖Inner.inner ℂ z (T y)‖)
    (harea:stringArea (T y) (T e)≤(1-β)*stringArea y e)
    (c:ℝ) (hc:0≤c) (hq:T e=(c:ℂ) • q):
    (∃ ζ:ℂ,‖ζ‖=1∧‖y-ζ • e‖≤Real.sqrt (10*ε/β)) ∧
    (∃ ζ:ℂ,‖ζ‖=1∧‖z-ζ • q‖≤Real.sqrt (10*ε/β)+Real.sqrt (2*ε)+ε):=by
  obtain ⟨ζ,hζ,hyclose⟩:=string_comparable_phase T S hT e y he hy he1 hy1 β ε hβ hε hε1 hTe hTy harea
  have hTyU:=hT y hy
  rw [hy1] at hTyU
  obtain ⟨ξ,hξ,hzclose⟩:=subset_overlap_phase (T y) z hTyU hz1 ε hε hclose
  refine ⟨⟨ζ,hζ,hyclose⟩,?_,?_⟩
  · exact star ξ*ζ
  · constructor
    · rw [norm_mul,norm_star,hξ,hζ,one_mul]
    · have hdiff:‖T y-ζ • T e‖≤Real.sqrt (10*ε/β):=by
        rw [←map_smul,←map_sub]
        exact (hT _ (S.sub_mem hy (S.smul_mem ζ he))).trans hyclose
      have hTeN:‖T e‖=c:=by rw [hq,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,hq1,mul_one]
      have hc1:c≤1:=by rw [←hTeN,←he1]; exact hT e he
      have hc':1-c≤ε:=by rw [hTeN] at hTe; nlinarith [mul_nonneg hc (sub_nonneg.mpr hc1)]
      have H:‖ζ • T e-ζ • q‖≤ε:=by
        rw [←smul_sub,norm_smul,hζ,one_mul,hq]
        have hQ:((c:ℂ) • q-q)=((c:ℂ)-1) • q:=by rw [sub_smul,one_smul]
        rw [hQ,norm_smul,hq1,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hc1)]
        linarith
      have Hξ:star ξ*ξ=1:=by rw [Complex.star_def,Complex.conj_mul',hξ]; norm_num
      have heq:z-(star ξ*ζ) • q=star ξ • (ξ • z-ζ • q):=by rw [smul_sub,smul_smul,smul_smul,Hξ,one_smul]
      rw [heq,norm_smul,norm_star,hξ,one_mul]
      have heq':ξ • z-ζ • q=(ξ • z-T y)+((T y-ζ • T e)+(ζ • T e-ζ • q)):=by abel
      rw [heq']
      calc
        _≤‖ξ • z-T y‖+‖(T y-ζ • T e)+(ζ • T e-ζ • q)‖:=norm_add_le _ _
        _≤Real.sqrt (2*ε)+(Real.sqrt (10*ε/β)+ε):=by
          rw [norm_sub_rev (ξ • z)]
          exact add_le_add hzclose ((norm_add_le _ _).trans (add_le_add hdiff H))
        _=_:=by ring

end
variable {n:ℕ}

theorem stringB_gap (n r s:ℕ) (hn:2≤n) (hs:0<s) (hr:r≤s) (hns:r+2*s≤n)
    (δ:ℝ) (hδ:0<δ) (hrel:δ≤(r:ℝ)/(s:ℝ)) (hlarge:1/((n:ℝ)-1)≤δ/12):
    stringB n s r≤Real.exp (-δ/12):=by
  have H:=stringB_log_bound n r s hn hs hr hns δ hδ hrel
  have HB:stringB n s r=Real.exp (Real.log (stringB n s r)):=(Real.exp_log (stringB_pos n s r hn hs)).symm
  rw [HB]
  exact Real.exp_le_exp.mpr (by linarith only [H,hlarge])

theorem stringMap_comparable_partners (v:Form (2*n) 2) (hv:IsUnit v) (hn:2≤n)
    (r s:ℕ) (hs:0<s) (hr:r≤s) (hns:r+2*s≤n)
    (δ:ℝ) (hδ:0<δ) (hrel:δ≤(r:ℝ)/(s:ℝ)) (hlarge:1/((n:ℝ)-1)≤δ/12)
    (hp:0<normSq (twoPower v s)) (hm:0<normSq (twoPower v (s+r)))
    (y z:PlaneFock n) (hy:y∈stringGrade n s) (hy1:‖y‖=1) (hz1:‖z‖=1)
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1)
    (he:1-ε≤(stringC v (s+r)/stringC v s)^2)
    (hTy:1-ε≤‖stringMap v s r y‖^2) (hclose:1-ε≤‖Inner.inner ℂ z (stringMap v s r y)‖):
    let β:=1-Real.exp (-δ/12)
    (∃ ζ:ℂ,‖ζ‖=1∧‖y-ζ • gradeEmbed (Q v s)‖≤Real.sqrt (10*ε/β))∧
    (∃ ζ:ℂ,‖ζ‖=1∧‖z-ζ • gradeEmbed (Q v (s+r))‖≤Real.sqrt (10*ε/β)+Real.sqrt (2*ε)+ε):=by
  let T:=stringMap v s r
  let e:=gradeEmbed (Q v s)
  let q:=gradeEmbed (Q v (s+r))
  let β:=1-Real.exp (-δ/12)
  let c:=stringC v (s+r)/stringC v s
  have hβ:0<β:=by unfold β; have H:Real.exp (-δ/12)<Real.exp 0:=Real.exp_lt_exp.mpr (by linarith); rw [Real.exp_zero] at H; linarith
  have he1:‖e‖=1:=subsetQ_norm_general v s hp
  have hq1:‖q‖=1:=subsetQ_norm_general v (s+r) hm
  have hTeq:T e=(c:ℂ) • q:=stringMap_normalized_power v s r (by omega) (by omega) hp hm
  have hc:0≤c:=by unfold c stringC; positivity
  have hTe:1-ε≤‖T e‖^2:=by rw [hTeq,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,hq1,mul_one]; exact he
  have H:=stringMap_area v hv hn s r (by omega) (by omega) y e hy (stringGrade_embed _ _)
  have H':stringArea (T y) (T e)≤(1-β)*stringArea y e:=H.trans (mul_le_mul_of_nonneg_right
    (by unfold β; simpa using stringB_gap n r s hn hs hr hns δ hδ hrel hlarge) (stringArea_nonneg _ _))
  exact string_partners_finite T (stringGrade n s) (stringMap_contraction v hv s r (by omega)) e y z q
    (stringGrade_embed _ _) hy he1 hy1 hz1 hq1 β ε hβ hε hε1 hTe hTy hclose H' c hc hTeq

end YangEvenCuts
