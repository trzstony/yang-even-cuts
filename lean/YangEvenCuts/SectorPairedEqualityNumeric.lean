import YangEvenCuts.SectorPairedInduction
namespace YangEvenCuts
set_option maxHeartbeats 750000
theorem sector_paired_numeric_eq (R S T A B C D:ℝ)
    (hR:0<R) (hS:0<S) (hT:0≤T) (hA:0≤A) (hB:0≤B) (hC:0≤C) (hD:0≤D) (hTpos:0<T) (hX:0<A+B) (hY:0<C+D):
    let N:=R+S+T
    let α:=N*T/((N-R)*(N-S))
    let β:=N*S/((R+S)*(N-R))
    let γ:=N*R/((R+S)*(N-S))
    α*A*C+(Real.sqrt (β*A*D)+Real.sqrt (γ*B*C))^2=(A+B)*(C+D) →
      B=R/N*(A+B) ∧ D=S/N*(C+D) ∧ 0<A ∧ 0<B ∧ 0<C ∧ 0<D:=by
  dsimp only
  intro he
  let N:=R+S+T
  have hN:0<N:=by unfold N; positivity
  have hNR:0<N-R:=by unfold N; linarith
  have hNS:0<N-S:=by unfold N; linarith
  let a:=Real.sqrt (A/(N-R))
  let b:=Real.sqrt (B/R)
  let c:=Real.sqrt (C/(N-S))
  let d:=Real.sqrt (D/S)
  have ha:0≤a:=Real.sqrt_nonneg _
  have hb:0≤b:=Real.sqrt_nonneg _
  have hc:0≤c:=Real.sqrt_nonneg _
  have hd:0≤d:=Real.sqrt_nonneg _
  have ha2:(N-R)*a^2=A:=by
    unfold a
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hb2:R*b^2=B:=by
    unfold b
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hc2:(N-S)*c^2=C:=by
    unfold c
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hd2:S*d^2=D:=by
    unfold d
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  change N*T/((N-R)*(N-S))*A*C+(Real.sqrt (N*S/((R+S)*(N-R))*A*D)+Real.sqrt (N*R/((R+S)*(N-S))*B*C))^2=_ at he
  have h0:N*T/((N-R)*(N-S))*A*C=N*(N-R-S)*a^2*c^2:=by
    rw [←ha2,←hc2,show N-R-S=T by unfold N; ring]
    field_simp
    <;> ring
  let z:=Real.sqrt (N/(R+S))
  have hz:0≤z:=Real.sqrt_nonneg _
  have hz2:z^2=N/(R+S):=Real.sq_sqrt (by positivity)
  have h1:Real.sqrt (N*S/((R+S)*(N-R))*A*D)=z*(S*a*d):=by
    apply sector_sqrt_square _ _ (by positivity) (by positivity)
    rw [mul_pow,hz2,←ha2,←hd2]
    field_simp
    <;> ring
  have h2:Real.sqrt (N*R/((R+S)*(N-S))*B*C)=z*(R*b*c):=by
    apply sector_sqrt_square _ _ (by positivity) (by positivity)
    rw [mul_pow,hz2,←hb2,←hc2]
    field_simp
    <;> ring
  rw [h0,h1,h2,←mul_add,mul_pow,hz2,←ha2,←hb2,←hc2,←hd2] at he
  have hX':0<a+b:=by
    by_contra! hn
    have ha0:a=0:=by linarith
    have hb0:b=0:=by linarith
    rw [ha0,zero_pow (by decide),mul_zero] at ha2
    rw [hb0,zero_pow (by decide),mul_zero] at hb2
    linarith
  have hY':0<c+d:=by
    by_contra! hn
    have hc0:c=0:=by linarith
    have hd0:d=0:=by linarith
    rw [hc0,zero_pow (by decide),mul_zero] at hc2
    rw [hd0,zero_pow (by decide),mul_zero] at hd2
    linarith
  obtain ⟨hab,hcd,ha',hc'⟩:=sector_paired_gap_eq R S N a b c d hR hS (by unfold N; linarith) ha hb hc hd hX' hY' he
  have hA':0<A:=by rw [←ha2]; positivity
  have hB':0<B:=by rw [←hb2,←hab]; positivity
  have hC':0<C:=by rw [←hc2]; positivity
  have hD':0<D:=by rw [←hd2,←hcd]; positivity
  refine ⟨?_,?_,hA',hB',hC',hD'⟩
  · change B=R/N*(A+B)
    rw [←ha2,←hb2,←hab]
    field_simp
    <;> ring
  · change D=S/N*(C+D)
    rw [←hc2,←hd2,←hcd]
    field_simp
    <;> ring


theorem sector_paired_numeric_scaled_eq (R S T A B C D L p q v:ℝ)
    (hR:0<R) (hS:0<S) (hT:0<T) (hA:0≤A) (hB:0≤B) (hC:0≤C) (hD:0≤D)
    (hL:0<L) (hp:0≤p) (hq:0≤q) (hv:0≤v) (hX:0<A+B) (hY:0<C+D)
    (hp0:p≤L*((R+S+T)*T/((S+T)*(R+T))*A*C))
    (hq0:q≤L*((R+S+T)*S/((R+S)*(S+T))*A*D))
    (hv0:v≤L*((R+S+T)*R/((R+S)*(R+T))*B*C))
    (he:p+(Real.sqrt q+Real.sqrt v)^2=L*(A+B)*(C+D)):
    B=R/(R+S+T)*(A+B) ∧ D=S/(R+S+T)*(C+D) ∧ 0<A ∧ 0<B ∧ 0<C ∧ 0<D ∧
      p=L*((R+S+T)*T/((S+T)*(R+T))*A*C) ∧
      q=L*((R+S+T)*S/((R+S)*(S+T))*A*D) ∧
      v=L*((R+S+T)*R/((R+S)*(R+T))*B*C):=by
  let α:ℝ:=(R+S+T)*T/((S+T)*(R+T))*A*C
  let β:ℝ:=(R+S+T)*S/((R+S)*(S+T))*A*D
  let γ:ℝ:=(R+S+T)*R/((R+S)*(R+T))*B*C
  have hα:0≤α:=by unfold α; positivity
  have hβ:0≤β:=by unfold β; positivity
  have hγ:0≤γ:=by unfold γ; positivity
  change p≤L*α at hp0
  change q≤L*β at hq0
  change v≤L*γ at hv0
  have hq':Real.sqrt q≤Real.sqrt (L*β):=Real.sqrt_le_sqrt hq0
  have hv':Real.sqrt v≤Real.sqrt (L*γ):=Real.sqrt_le_sqrt hv0
  have hs: (Real.sqrt q+Real.sqrt v)^2≤(Real.sqrt (L*β)+Real.sqrt (L*γ))^2:=by gcongr
  have hin:=sector_paired_numeric R S T A B C D hR hS hT.le hA hB hC hD
  dsimp only at hin
  rw [show R+S+T-R=S+T by ring,show R+S+T-S=R+T by ring] at hin
  change α+(Real.sqrt β+Real.sqrt γ)^2≤_ at hin
  have hl:L*α+(Real.sqrt (L*β)+Real.sqrt (L*γ))^2=L*(α+(Real.sqrt β+Real.sqrt γ)^2):=by
    rw [Real.sqrt_mul hL.le,Real.sqrt_mul hL.le,←mul_add,mul_pow,Real.sq_sqrt hL.le]
    ring
  have H:=mul_le_mul_of_nonneg_left hin hL.le
  have hpeq:p=L*α:=by nlinarith only [hp0,hs,he,hl,H]
  have hseq:(Real.sqrt q+Real.sqrt v)^2=(Real.sqrt (L*β)+Real.sqrt (L*γ))^2:=by nlinarith only [hs,he,hl,H,hpeq]
  have hsum:Real.sqrt q+Real.sqrt v=Real.sqrt (L*β)+Real.sqrt (L*γ):=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp hseq
  have hqeq:Real.sqrt q=Real.sqrt (L*β):=by linarith
  have hveq:Real.sqrt v=Real.sqrt (L*γ):=by linarith
  have hqeq':q=L*β:=by rw [←Real.sq_sqrt hq,hqeq,Real.sq_sqrt (by positivity)]
  have hveq':v=L*γ:=by rw [←Real.sq_sqrt hv,hveq,Real.sq_sqrt (by positivity)]
  have heq:α+(Real.sqrt β+Real.sqrt γ)^2=(A+B)*(C+D):=by
    apply mul_left_cancel₀ hL.ne'
    nlinarith only [he,hpeq,hseq,hl]
  have hr:=sector_paired_numeric_eq R S T A B C D hR hS hT.le hA hB hC hD hT hX hY
  dsimp only at hr
  rw [show R+S+T-R=S+T by ring,show R+S+T-S=R+T by ring] at hr
  obtain ⟨hB',hD',hApos,hBpos,hCpos,hDpos⟩:=hr heq
  exact ⟨hB',hD',hApos,hBpos,hCpos,hDpos,hpeq,hqeq',hveq'⟩

end YangEvenCuts
