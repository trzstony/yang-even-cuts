import YangEvenCuts.InverseFrameExponential
import YangEvenCuts.PairModeIndex
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

theorem inverse_exp_error_eventual (η C K δ:ℝ) (hη:0<η) (hK:0≤K) (hδ:0<δ):
    ∃ N:ℕ,1≤N ∧ ∀ r:ℕ,N≤r → 
      K*(r:ℝ)^(-η)+Real.sqrt (24*(max 1 (2^32*K*(1+Real.log (2+3*C)+12/η)^3))*(r:ℝ)^(-η/2))≤δ:=by
  let D:=max 1 (2^32*K*(1+Real.log (2+3*C)+12/η)^3)
  have hD:0≤D:=(by norm_num:0≤(1:ℝ)).trans (le_max_left _ _)
  let B:=K+Real.sqrt (24*D)
  have hB:0≤B:=add_nonneg hK (Real.sqrt_nonneg _)
  obtain ⟨N,hN⟩:=pairMode_pow_cutoff (η/4) (B/δ) (by positivity) (div_nonneg hB hδ.le)
  refine ⟨N+1,by omega,?_⟩
  intro r hr
  have hr1:1≤(r:ℝ):=by exact_mod_cast (show 1≤r by omega)
  have hr0:0<(r:ℝ):=by linarith
  change K*(r:ℝ)^(-η)+Real.sqrt (24*D*(r:ℝ)^(-η/2))≤δ
  have hs:Real.sqrt ((r:ℝ)^(-η/2))=(r:ℝ)^(-η/4):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hr0.le]
    congr 1
    ring
  rw [Real.sqrt_mul (by positivity : 0≤24*D),hs]
  have hb:K*(r:ℝ)^(-η)≤K*(r:ℝ)^(-η/4):=mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) hK
  have hrate:B*(r:ℝ)^(-η/4)≤δ:=by
    have H:=hN r (by omega)
    rw [show -η/4= -(η/4) by ring,Real.rpow_neg hr0.le,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    exact (div_le_iff₀ hδ).mp H |>.trans_eq (mul_comm _ _)
  unfold B at hrate
  linarith only [hb,hrate]

theorem inverseWeighted_exp_eventual (η C K δ:ℝ) (hη:0<η) (hη1:η≤1) (hC:0≤C) (hK:0≤K) (hδ:0<δ):
    ∃ N:ℕ,1≤N ∧ ∀ r s t:ℕ,N≤r → r≤s → s≤t → 
      ∀ (x y w:PlaneFock (r+s+t)),InverseFixedParity 0 x → InverseFixedParity 0 y → 
      ‖x‖=1 → ‖y‖=1 → ‖w‖=1 → 
      inverseDegreeMean y≤C*s → 
      1-‖transportWeightedVolume r s t x y w‖^4≤K*(r:ℝ)^(-η) → 
      (∀ S:Finset (Fin (2*(r+s+t))),¬((r:ℝ)≤(S.card:ℝ)∧(S.card:ℝ)≤3*(r:ℝ)) → x S=0) → 
      ∃ (e:Frame (2*(r+s+t))) (twt:Fin (r+s+t) → ℝ) (v:Form (2*(r+s+t)) 2) (T:ℝ) (ζ:ℂ),
        (∀ i,0≤twt i) ∧ (∑ i,twt i)=1 ∧ normSq v=1 ∧
        v=(∑ i,(Real.sqrt (twt i):ℂ) • wedge (e.vec (evenCoord i)) (e.vec (oddCoord i))) ∧ 0<T ∧
        (r:ℝ)/4≤T^2 ∧ T^2≤13832*(r:ℝ) ∧ ‖ζ‖=1 ∧
        (r:ℝ)*(s:ℝ)*(∑ i:Fin (r+s+t),(twt i-1/((r+s+t:ℕ):ℝ))^2)≤δ ∧
        ‖x-ζ • ((‖inverseExteriorExponential ((T:ℂ) • v)‖:ℂ)⁻¹ • inverseExteriorExponential ((T:ℂ) • v))‖^2≤δ:=by
  let δ' := min (1/10000) (min (δ/26) (δ/(128*500000000^2)))
  have hδ':0<δ':=lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨N,hN,hsmall⟩:=inverse_exp_error_eventual η C K δ' hη hK hδ'
  refine ⟨N,hN,?_⟩
  intro r s t hr hrs hst x y w hx hy hnx hny hnw hmean hnear hsupp
  let D:=max 1 (2^32*K*(1+Real.log (2+3*C)+12/η)^3)
  let ε:=K*(r:ℝ)^(-η)+Real.sqrt (24*D*(r:ℝ)^(-η/2))
  have he:=hsmall r hr
  change ε≤δ' at he
  have he1:ε≤1/10000:=he.trans (min_le_left _ _)
  have he2:ε≤δ/26:=he.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he3:ε≤δ/(128*500000000^2):=he.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε:0≤ε:=by unfold ε; positivity
  have hratio:ε/(1-ε)≤2*ε:=by
    apply (div_le_iff₀ (by linarith : 0<1-ε)).2
    nlinarith only [mul_nonneg hε (show 0≤1-2*ε by linarith)]
  obtain ⟨e,twt,v,T,ζ,hp,hps,hv,hframe,hT,hlo,hhi,hζ,hdiff,hclose⟩:=
    inverseWeighted_exp_endpoint r s t (by omega) hrs hst x y w hx hy hnx hny hnw η C K hη hη1 hC hK hmean hnear hsupp he1
  change _≤64*500000000^2*(ε/(1-ε)) at hdiff
  change _≤26*ε at hclose
  refine ⟨e,twt,v,T,ζ,hp,hps,hv,hframe,hT,hlo,hhi,hζ,?_,?_⟩
  · exact hdiff.trans (by have H:=mul_le_mul_of_nonneg_left hratio (show 0≤64*500000000^2 by norm_num); linarith only [H,he3])
  · linarith only [hclose,he2]

end YangEvenCuts
