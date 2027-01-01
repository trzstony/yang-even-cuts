import YangEvenCuts.SectorPairedFinite
namespace YangEvenCuts
set_option maxHeartbeats 650000

theorem sector_sqrt_square (x y:ℝ) (hx:0≤x) (hy:0≤y) (h:x=y^2):Real.sqrt x=y:=by rw [h,Real.sqrt_sq hy]

theorem sector_paired_numeric (R S T A B C D:ℝ)
    (hR:0<R) (hS:0<S) (hT:0≤T) (hA:0≤A) (hB:0≤B) (hC:0≤C) (hD:0≤D):
    let N:=R+S+T
    let α:=N*T/((N-R)*(N-S))
    let β:=N*S/((R+S)*(N-R))
    let γ:=N*R/((R+S)*(N-S))
    α*A*C+(Real.sqrt (β*A*D)+Real.sqrt (γ*B*C))^2≤(A+B)*(C+D):=by
  dsimp only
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
  have hgap:=sector_paired_gap_nonneg R S N a b c d hR.le hS.le (by positivity) (by unfold N; linarith)
  rw [ha2,hb2,hc2,hd2] at hgap
  change N*T/((N-R)*(N-S))*A*C+(Real.sqrt (N*S/((R+S)*(N-R))*A*D)+Real.sqrt (N*R/((R+S)*(N-S))*B*C))^2≤_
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
  rw [h0,h1,h2,←mul_add,mul_pow,hz2]
  exact hgap

theorem sector_paired_numeric_scaled (R S T A B C D L p q v:ℝ)
    (hR:0<R) (hS:0<S) (hT:0≤T) (hA:0≤A) (hB:0≤B) (hC:0≤C) (hD:0≤D)
    (hL:0<L) (hp:0≤p) (hq:0≤q) (hv:0≤v)
    (hp0:p≤L*((R+S+T)*T/((S+T)*(R+T))*A*C))
    (hq0:q≤L*((R+S+T)*S/((R+S)*(S+T))*A*D))
    (hv0:v≤L*((R+S+T)*R/((R+S)*(R+T))*B*C)):
    p+(Real.sqrt q+Real.sqrt v)^2≤L*(A+B)*(C+D):=by
  have h:=sector_paired_numeric R S T A B C D hR hS hT hA hB hC hD
  dsimp only at h
  rw [show R+S+T-R=S+T by ring,show R+S+T-S=R+T by ring] at h
  let α:ℝ:=(R+S+T)*T/((S+T)*(R+T))*A*C
  let β:ℝ:=(R+S+T)*S/((R+S)*(S+T))*A*D
  let γ:ℝ:=(R+S+T)*R/((R+S)*(R+T))*B*C
  change α+(Real.sqrt β+Real.sqrt γ)^2≤_ at h
  have h1:0≤β:=by unfold β; positivity
  have h2:0≤γ:=by unfold γ; positivity
  calc
    _≤L*α+(Real.sqrt (L*β)+Real.sqrt (L*γ))^2:=by
      apply add_le_add hp0
      gcongr
    _=L*(α+(Real.sqrt β+Real.sqrt γ)^2):=by
      rw [Real.sqrt_mul hL.le,Real.sqrt_mul hL.le,←mul_add,mul_pow,Real.sq_sqrt hL.le]
      ring
    _≤_:=by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hL.le

end YangEvenCuts
