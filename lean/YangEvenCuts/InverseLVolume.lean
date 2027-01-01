import YangEvenCuts.InverseReturnBound
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem inverseL_volume_bound (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t)
    (x y z:PlaneFock (r+s+t)):
    let n:=r+s+t
    let a:ℝ:=(r:ℝ)/n
    let b:ℝ:=(s:ℝ)/n
    let c:ℝ:=(t:ℝ)/n
    ‖transportWeightedVolume r s t x y z‖ ≤ inverseL (fractionU a b c) (fractionU₂ a b c) x y*‖z‖:=by
  dsimp only
  let n:=r+s+t
  let a:ℝ:=(r:ℝ)/n
  let b:ℝ:=(s:ℝ)/n
  let c:ℝ:=(t:ℝ)/n
  let u:=fractionU a b c
  let v:=fractionU₂ a b c
  have hn:0<(n:ℝ):=by unfold n; positivity
  have ha:0<a:=by unfold a; positivity
  have hb:0<b:=by unfold b; positivity
  have hc:0<c:=by unfold c; positivity
  have hs':a+b+c=1:=by unfold a b c n; push_cast; field_simp
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have hc1:c<1:=by linarith
  have hab:a+b<1:=by linarith
  have hw:=fractionWeights_exact a b c ha hb hc hs'
  dsimp only at hw
  let W:=wedgeFock (fockD (fun _=>weightedA u v) x) (fockD (fun _=>weightedB u v) y)
  have hvo:fractionV c=fractionV (a+b):=by rw [show c=1-(a+b) by linarith,fractionV_complement]
  have hmerge:W=fractionMerge a b x y:=by
    unfold W u v
    rw [hw.2.2.2.2.1,hw.2.2.2.2.2,hvo]
    unfold fractionMerge
    rw [fockD_wedge,←mul_apply_eq_comp,←mul_apply_eq_comp,fockD_mul,fockD_mul]
    congr 1 <;> apply congrArg (fun a:ℝ=>fockD (fun _=>a) _) <;> ring
  have hweighted:fockD (fun _=>fractionV c) W=wedgeFock (fockD (fun _=>fractionV a) x) (fockD (fun _=>fractionV b) y):=by
    rw [hmerge,hvo]
    exact fractionMerge_weighted a b ha hb hab x y
  have hv:fullVolume (fockD (fun _=>fractionV a) x) (fockD (fun _=>fractionV b) y) (fockD (fun _=>fractionV c) z)=
      (fractionV c:ℂ)^(2*n)*wedgeFock W z Finset.univ:=by
    rw [transport_fullVolume_wedge,←hweighted,←fockD_wedge,fockD_apply,fockWeight_const,Finset.card_univ,Fintype.card_fin]
  have hscalar:((Real.sqrt (1-a))^n)⁻¹*((Real.sqrt (1-b))^n)⁻¹*((Real.sqrt (1-c))^n)⁻¹*
      (fractionV c)^(2*n)=((dilationG u)^n)⁻¹:=by
    have hcSq:=fractionV_squared_scale c hc hc1
    unfold fracNormScale at hcSq
    rw [show 2*n=2*n by rfl,pow_mul,hcSq,mul_pow]
    have hg:=fractionG_scale a b c ha hb hc hs'
    unfold fracNormScale at hg
    rw [show 1-(a+b)=c by linarith] at hg
    unfold u
    rw [hg,div_pow]
    field_simp
    <;> ring
  unfold transportWeightedVolume transportWeightedSlot
  rw [transport_fullVolume_smul,norm_mul,norm_mul,norm_mul,norm_inv,norm_inv,norm_inv,norm_pow,norm_pow,norm_pow,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
  change ((Real.sqrt (1-a))^n)⁻¹*((Real.sqrt (1-b))^n)⁻¹*((Real.sqrt (1-c))^n)⁻¹*
    ‖fullVolume (fockD (fun _=>fractionV a) x) (fockD (fun _=>fractionV b) y) (fockD (fun _=>fractionV c) z)‖≤_
  rw [hv,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (fractionV_pos c hc hc1),←mul_assoc,hscalar]
  unfold inverseL
  change _≤‖W‖/(dilationG u)^n*‖z‖
  rw [div_eq_mul_inv,mul_comm ‖W‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left (wedgeFock_top_bound W z) (by positivity [dilationG_pos u])
end YangEvenCuts
