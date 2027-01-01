import YangEvenCuts.TransportPhysicalQuad
namespace YangEvenCuts
open scoped InnerProductSpace

theorem transport_deficit_dom_scalar (R a b D Q g t:ℝ)
    (hR:0<R) (ha:R/2≤a) (hb:R/2≤b)
    (hD:0≤D) (hQ:0≤Q) (hQR:Q≤R*D)
    (hg₁:-(2*Q/a)≤g) (hg₂:g≤2*Q/b) (ht:|t|≤D) :
    |g+t|≤5*D := by
  have ha0:0<a:=by linarith
  have hb0:0<b:=by linarith
  have hQa:2*Q/a≤4*D:=by
    apply (div_le_iff₀ ha0).mpr
    nlinarith only [hQR,mul_le_mul_of_nonneg_right ha hD]
  have hQb:2*Q/b≤4*D:=by
    apply (div_le_iff₀ hb0).mpr
    nlinarith only [hQR,mul_le_mul_of_nonneg_right hb hD]
  have hh:|g|≤4*D:=abs_le.mpr ⟨by linarith,by linarith⟩
  exact (abs_add_le _ _).trans (by linarith)

section
variable {n b m:ℕ}
local notation "R" => particleR n b
local notation "σ" => (1-2*(b:ℝ)/n)

noncomputable def transportE (w:Form (2*n) 2) (R0 δ:ℝ):FockOp n:=
  ((1+2*δ:ℝ):ℂ) • 1-transportB w R0
noncomputable def transportH (w:Form (2*n) 2) (s0:ℝ):FockOp n:=transportC w-(s0:ℂ) • 1

theorem transport_layer_domination_quad (hb:0<b) (hbn:b<n) (hm:1<m) (hmn:m≤n)
    (w:Form (2*n) 2) (hw:IsUnit w) (δ:ℝ) (hδ:0≤δ) (hδ':δ≤1/2)
    (hκ:pairKappa n m≤(1+δ)*R)
    (ha:R/2≤(n:ℝ)-m+1) (ha':R/2≤(m:ℝ)-1)
    (hoff:|2*(b:ℝ)/n-2*(m:ℝ)/n|≤δ)
    (v:Form (2*n) (2*m)) :
    0≤transportQuad (transportE w R δ) (gradeEmbed v) ∧
    transportQuad (transportE w R δ) (gradeEmbed v)≤2*‖gradeEmbed v‖^2 ∧
    |transportQuad (transportH w σ) (gradeEmbed v)|≤5*transportQuad (transportE w R δ) (gradeEmbed v) := by
  let x:=gradeEmbed v
  let q:=‖x‖^2
  let L:=‖twoFormLower w x‖^2
  let g:=twoFormOccupation w x
  let D:ℝ:=(1+2*δ)*q-L/R
  let Q:ℝ:=pairKappa n m*q-L
  have hn:0<n:=by omega
  have hR:0<R:=(transport_particleR_min hb hbn).1
  have hq:0≤q:=sq_nonneg _
  have hL:0≤L:=sq_nonneg _
  have hκcap:= (pairAffine_homogeneous hn (by omega) hmn w hw v).2.2
  change L≤pairKappa n m*q at hκcap
  have hQ:0≤Q:=sub_nonneg.mpr hκcap
  have hD:δ*q≤D:=by
    have hh:=div_le_div_of_nonneg_right (hκcap.trans (mul_le_mul_of_nonneg_right hκ hq)) hR.le
    have he:(1+δ)*R*q/R=(1+δ)*q:=by field_simp
    rw [he] at hh
    unfold D
    linarith
  have hD0:0≤D:=(mul_nonneg hδ hq).trans hD
  have hDcap:D≤2*q:=by
    unfold D
    nlinarith only [div_nonneg hL hR.le,mul_le_mul_of_nonneg_right hδ' hq]
  have hQR:Q≤R*D:=by
    have hh:=mul_le_mul_of_nonneg_right hκ hq
    have h:=mul_nonneg hδ (mul_nonneg hR.le hq)
    unfold Q D
    rw [mul_sub,show R*(L/R)=L by field_simp]
    nlinarith only [hh,h]
  have hg:=transport_deficit_physical hm hmn w hw v
  change -(2*Q/((n:ℝ)-m+1))≤g-2*(m:ℝ)/n*q ∧
    g-2*(m:ℝ)/n*q≤2*Q/((m:ℝ)-1) at hg
  have ht:|(2*(m:ℝ)/n-2*(b:ℝ)/n)*q|≤D:=by
    rw [abs_mul,abs_of_nonneg hq,abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right hoff hq).trans hD
  have hd:=transport_deficit_dom_scalar R ((n:ℝ)-m+1) ((m:ℝ)-1) D Q
    (g-2*(m:ℝ)/n*q) ((2*(m:ℝ)/n-2*(b:ℝ)/n)*q) hR ha ha' hD0 hQ hQR hg.1 hg.2 ht
  have hE:transportQuad (transportE w R δ) x=D:=by
    unfold transportE D q L
    rw [transportQuad_sub,transportQuad_real_smul,transportQuad_one,transportQuad_B w R hR]
  have hH:transportQuad (transportH w σ) x=q-g-σ*q:=by
    unfold transportH q g
    rw [transportQuad_sub,transportQuad_real_smul,transportQuad_one,transportQuad_C]
  change _≤transportQuad (transportE w R δ) x ∧ _ ∧ _
  rw [hE,hH]
  refine ⟨hD0,hDcap,?_⟩
  have he:q-g-σ*q= -(g-2*(m:ℝ)/n*q+(2*(m:ℝ)/n-2*(b:ℝ)/n)*q):=by ring
  rw [he,abs_neg]
  exact hd

end
end YangEvenCuts
