import YangEvenCuts.V3ContractFamily
import YangEvenCuts.V3EvenScalar
import YangEvenCuts.WickEvenFamilyBound

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {n p q j k:ℕ}
attribute [local irreducible] wickFock gradeEmbed
set_option maxHeartbeats 1000000
theorem v3Physical_even_family_bound (b B α S μ:ℝ) (w₀:Form (2*n) 2)
    (hp:2≤p) (hpq:p≤q) (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hj:2≤j) (hjJ:j≤wickJ p)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n:ℕ):ℝ)≤q)
    (hα:0<α) (hα':α≤1) (hr:2*α≤orderedRadius)
    (hB:(wickJ p:ℝ)≤B) (hBq:(q:ℝ)/4≤B) (hkJ:k≤2*wickJ p) (he:Even k)
    (hk:2+k=2*j) (hS1:(q:ℝ)/4≤S) (hS2:S≤q/2) (hμ:0≤μ) (hμ2:μ≤2)
    (hD:4*(p:ℝ)^(1/14:ℝ)/α≤v3BaseError p q/100) (hw:IsUnit w₀)
    (ξ:PlaneFock n) (hξ:V3TestClass p q (wickJ p) (wickM p) j (wickPhysicalTests b α S μ w₀) ξ)
    (hprev:∀ y:PlaneFock n,V3TestClass p q (wickJ p) (wickM p) (j-1) (wickPhysicalTests b α S μ w₀) y→
      ∀ a≤k,∀ w:Form (2*n+2*n) a,‖wickFock b (gradeEmbed w) y‖≤wickT B (wickJ p) a*‖gradeEmbed w‖)
    (hcur:∀ w:Form (2*n+2*n) k,‖wickFock b (gradeEmbed w) ξ‖≤wickT B (wickJ p) k*‖gradeEmbed w‖)
    (v:Form (2*n+2*n) (2+k)) (hv:‖gradeEmbed v‖=1)
    (F:ℝ) (hF:0<F) (hFT:B*(wickT B (wickJ p) k)^2<(j:ℝ)*F^2)
    (hopt:∀ z:Form (2*n+2*n) 2,‖gradeEmbed z‖=1→F*‖gradeEmbed (contraction (cutCoeff v) z)‖≤
      wickT B (wickJ p) k*(‖wickFock b (gradeEmbed z) ξ‖+(Real.sqrt (q:ℝ)*(p:ℝ)^(-(1/4:ℝ))))) :
    (∑ I:DetIndex (2*n+2*n) 2,‖wickFock b (gradeEmbed (partialContract v I)) ξ‖^2)≤
      (wickT B (wickJ p) k)^2*
        (2*S*(μ+21*(p:ℝ)^(-(1/6:ℝ)))*(wickT B (wickJ p) k)^2/F^2+(p:ℝ)^(-(1/25:ℝ))) := by
  let T:=wickT B (wickJ p) k
  have hB0:0<B:=by
    have hq0:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    linarith
  have hT:0≤T:=(wickT_pos hB0 (wickStableNumeric hp hlarge).1 k).le
  let z₁:HilbertForm (2*n+2*n) 2:=WithLp.toLp 2 (wickQuadCreEmbed w₀)
  let z₂:HilbertForm (2*n+2*n) 2:=WithLp.toLp 2 (wickQuadAnnEmbed w₀)
  have hnorms:=wickQuad_embed_norms w₀ hw
  have hz1:‖z₁‖=1:=by rw [←wickGrade_hilbert_norm]; exact hnorms.1
  have hz2:‖z₂‖=1:=by rw [←wickGrade_hilbert_norm]; exact hnorms.2
  have hz12:Inner.inner ℂ z₁ z₂=0:=by rw [←gradeEmbed_hilbert_inner]; exact wickQuad_embed_orthogonal w₀
  let D:=wickContractMap v
  let R:ℝ:=(Real.sqrt (q:ℝ)*(p:ℝ)^(-(1/4:ℝ)))
  let K:ℝ:=v3BaseError p q
  let M:ℝ:=T*(K+R)/F
  have hK:0≤K:=v3BaseError_nonneg p q (by positivity)
  have hM:0≤M:=by unfold M R; positivity
  have hperp (u:HilbertForm (2*n+2*n) 2) (hu:‖u‖=1) (hu1:Inner.inner ℂ z₁ u=0) (hu2:Inner.inner ℂ z₂ u=0) :
      ‖wickFock b (gradeEmbed (WithLp.ofLp u)) ξ‖≤K:=by
    rw [←gradeEmbed_hilbert_inner,gradeEmbed_inner] at hu1 hu2
    have hh:=v3Base_perp_blocks_bound p q (wickJ p) (wickM p) j (by omega) b α S μ hα w₀ ξ hξ (WithLp.ofLp u) hu1 hu2
    rw [wickGrade_hilbert_norm,hu,mul_one] at hh
    exact hh.trans (by unfold K; nlinarith only [hD,v3BaseError_nonneg p q (by positivity)])
  have hD0:=wickContractMap_perp_bound v z₁ z₂ b ξ F T R K hF hT (by unfold R; positivity) hK hopt hperp
  have hfamily:=v3Physical_contract_family b B α S μ w₀ hp hpq hlarge hj hjJ hb hb' hd hα.le hα' hr hB hBq hkJ he ξ hξ hprev hcur v hv (wickConj z₁) (wickConj z₂)
    (by rw [wickConj_norm,hz1]) (by rw [wickConj_norm,hz2]) (by rw [wickConj_inner,hz12,star_zero]) M hM hD0
  have hlead1:=wickContractMap_unit_bound v z₁ b ξ F T R hopt hz1
  have hlead2:=wickContractMap_unit_bound v z₂ b ξ F T R hopt hz2
  let X:=‖wickFock b (gradeEmbed (WithLp.ofLp z₁)) ξ‖
  let Y:=‖wickFock b (gradeEmbed (WithLp.ofLp z₂)) ξ‖
  have hxy:X^2+Y^2≤2*S*(μ+(p:ℝ)^(-(1/6:ℝ))):=by
    unfold X Y z₁ z₂
    rw [WithLp.ofLp_toLp,WithLp.ofLp_toLp,wickBase_creation_apply,wickBase_removal_apply,add_comm]
    exact v3Base_pair_leading p q (wickJ p) (wickM p) j (by omega) (by omega) b α S μ hα hS1 hS2 hμ hμ2 hD w₀ hw ξ hξ
  have hlead:=v3Even_leading_numeric (show 1≤(p:ℝ) by exact_mod_cast (show 1≤p by omega)) (show 1≤(q:ℝ) by exact_mod_cast (show 1≤q by omega)) hS1 hS2 hμ hμ2 (norm_nonneg _) (norm_nonneg _) hxy
  have hlead':‖D (wickConj z₁)‖^2+‖D (wickConj z₂)‖^2≤2*S*(μ+21*(p:ℝ)^(-(1/6:ℝ)))*T^2/F^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos hF)).mpr
    have h1:=pow_le_pow_left₀ (mul_nonneg hF.le (norm_nonneg _)) hlead1 2
    have h2:=pow_le_pow_left₀ (mul_nonneg hF.le (norm_nonneg _)) hlead2 2
    rw [mul_pow,mul_pow] at h1 h2
    change F^2*‖D (wickConj z₁)‖^2≤T^2*(X+R)^2 at h1
    change F^2*‖D (wickConj z₂)‖^2≤T^2*(Y+R)^2 at h2
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_left hlead (sq_nonneg T)]
  have hM2:M^2≤16*(j:ℝ)*(p:ℝ)^(-(1/3:ℝ)):=by
    have hR:R≤K:=by
      unfold R K v3BaseError
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤p by omega)) (by norm_num)) (Real.sqrt_nonneg _)
    have hMb:M≤2*T*K/F:=by
      unfold M
      apply div_le_div_of_nonneg_right _ hF.le
      nlinarith only [mul_le_mul_of_nonneg_left hR hT]
    exact (pow_le_pow_left₀ hM hMb 2).trans
      (v3Even_perp_norm_numeric (by exact_mod_cast (show 1≤p by omega)) (by exact_mod_cast (show 1≤q by omega)) (by exact_mod_cast (show 0<j by omega)) hBq hF hT hFT)
  have hchoose:((2+k).choose 2:ℝ)≤4*(j:ℝ)^2:=by
    have hh: (2+k).choose 2≤(2+k)^2:=Nat.choose_le_pow _ _
    rw [hk] at hh
    rw [hk]
    exact_mod_cast (show (2*j).choose 2≤4*j^2 by nlinarith)
  have htail:8*Real.exp 1*(M^2+((2+k).choose 2:ℝ)/(wickM p:ℝ))≤(p:ℝ)^(-(1/25:ℝ)):=by
    apply le_trans _ (wickEven_perp_family_numeric hp hlarge hjJ)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add hM2 (div_le_div_of_nonneg_right hchoose (by positivity))
  exact hfamily.trans (mul_le_mul_of_nonneg_left (add_le_add hlead' htail) (sq_nonneg _))


end
end YangEvenCuts
