import YangEvenCuts.InverseTopDiffuse
import YangEvenCuts.InverseWeightedRecovery
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem inverseFrame_support (e:Frame (2*n)) (x:PlaneFock n) (P:ℕ→Prop)
    (hx:∀ S:Finset (Fin (2*n)),¬P S.card→x S=0):
    ∀ S:Finset (Fin (2*n)),¬P S.card→frameExteriorMap e x S=0:=by
  intro S hS
  rw [frameExteriorMap_apply,WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro T hT
  rw [PiLp.smul_apply]
  by_cases he:S.card=T.card
  · rw [hx T (by rwa [←he]),zero_smul]
  · rw [frameWord_grade e _ S (by rwa [Finset.length_sort]),smul_zero]

theorem inverseFrame_injective (e:Frame (2*n)):Function.Injective (frameExteriorMap e):=by
  intro x y he
  have h:=frameExteriorMap_norm e (x-y)
  rw [map_sub,he,sub_self,norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)

theorem inverseFrame_reduce_support (A B r:ℝ) (p:Fin n→ℝ) (e:Frame (2*n)) (ζ:ℂ) (hζ:‖ζ‖=1)
    (x:PlaneFock n) (hx:∀ S:Finset (Fin (2*n)),¬(r≤(S.card:ℝ)∧(S.card:ℝ)≤3*r)→x S=0):
    ∃ x':PlaneFock n,frameExteriorMap e x'=x ∧ ‖x'‖=‖x‖ ∧
      (∀ S:Finset (Fin (2*n)),¬(r≤(S.card:ℝ)∧(S.card:ℝ)≤3*r)→x' S=0) ∧
      ‖wedgeFock (fockD (fun _=>A) (inversePairedInFrame e p ζ)) (fockD (fun _=>B) x)‖=
        ‖wedgeFock (fockD (fun _=>A) (inversePairedProduct p)) (fockD (fun _=>B) x')‖:=by
  obtain ⟨x',he,hn,hw⟩:=inverseLocal_frame_reduce A B p e ζ hζ x
  have hx':x'=frameExteriorMap (inverseModeFrame e) x:=inverseFrame_injective e (by rw [he,inverseModeFrame_inverse])
  refine ⟨x',he,hn,?_,hw⟩
  rw [hx']
  exact inverseFrame_support _ _ (fun d=>r≤(d:ℝ)∧(d:ℝ)≤3*r) hx

theorem inverseWeighted_diffuse (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x y w:PlaneFock (r+s+t)) (hx:InverseFixedParity 0 x) (hy:InverseFixedParity 0 y)
    (hnx:‖x‖=1) (hny:‖y‖=1) (hnw:‖w‖=1)
    (η C K:ℝ) (hη:0<η) (hη1:η≤1) (hC:0≤C) (hK:0≤K)
    (hmean:inverseDegreeMean y≤C*s)
    (hnear:1-‖transportWeightedVolume r s t x y w‖^4≤K*(r:ℝ)^(-η))
    (hsupp:∀ S:Finset (Fin (2*(r+s+t))),¬((r:ℝ)≤(S.card:ℝ)∧(S.card:ℝ)≤3*(r:ℝ))→x S=0)
    (hsmall:K*(r:ℝ)^(-η)+Real.sqrt (24*(max 1 (2^32*K*(1+Real.log (2+3*C)+12/η)^3))*(r:ℝ)^(-η/2))≤1/10000):
    let n:=r+s+t
    let D:=max 1 (2^32*K*(1+Real.log (2+3*C)+12/η)^3)
    let ε:=K*(r:ℝ)^(-η)+Real.sqrt (24*D*(r:ℝ)^(-η/2))
    ∃ (e:Frame (2*n)) (z:Fin n→ℝ) (ζ:ℂ),‖ζ‖=1 ∧ (∀ i,0≤z i) ∧
      ( let T:=∑ i:Fin n,(z i)^2
        (r:ℝ)/4≤T ∧ T≤13832*(r:ℝ) ∧
          (r:ℝ)*(s:ℝ)*(∑ i:Fin n,((z i)^2/T-1/(n:ℝ))^2)≤64*500000000^2*(ε/(1-ε))) ∧
      ‖x-inversePairedInFrame e (fun i=>inverseTopProbability (z i)) ζ‖^2≤26*ε:=by
  let n:=r+s+t
  let a:ℝ:=(r:ℝ)/n
  let b:ℝ:=(s:ℝ)/n
  let c:ℝ:=(t:ℝ)/n
  let D:=max 1 (2^32*K*(1+Real.log (2+3*C)+12/η)^3)
  let ε:=K*(r:ℝ)^(-η)+Real.sqrt (24*D*(r:ℝ)^(-η/2))
  have hn:0<n:=by unfold n; omega
  have hs:0<s:=hr.trans_le hrs
  have ht:0<t:=hs.trans_le hst
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have ha:0<a:=by unfold a; positivity
  have hb:0<b:=by unfold b; positivity
  have hc:0<c:=by unfold c; positivity
  have hab:a≤b:=div_le_div_of_nonneg_right (by exact_mod_cast hrs) hn'.le
  have hbc:b≤c:=div_le_div_of_nonneg_right (by exact_mod_cast hst) hn'.le
  have hsum:a+b+c=1:=by unfold a b c n; push_cast; field_simp
  have hratio:a/b=(r:ℝ)/s:=by unfold a b; field_simp
  have hε:0≤ε:=by positivity
  obtain ⟨G,hG,hGe,hGn,hne⟩:=inverseWeighted_recovery r s t hr hrs hst x y w hx hy hnx hny hnw η C K hη hη1 hC hK hmean hnear
  change 1-(inverseL (fractionU b a c) (fractionU₂ b a c) G x)^2≤ε at hne
  obtain ⟨e,p,ζG,hp,hζG,rfl⟩:=hG
  let u:=fractionU a b c
  let v:=fractionU₂ b a c
  have hu: fractionU b a c=u:=by unfold u fractionU; rw [mul_comm]
  rw [hu] at hne
  obtain ⟨x',hframe,hnx',hsupp',hw⟩:=inverseFrame_reduce_support (weightedA u v) (weightedB u v) (r:ℝ) p e ζG hζG x hsupp
  rw [hnx] at hnx'
  have hL:inverseL u v (inversePairedInFrame e p ζG) x=inverseL u v (inversePairedProduct p) x':=by
    unfold inverseL
    rw [hw]
  rw [hL] at hne
  have hnear':1-ε≤(inverseL u v (inversePairedProduct p) x')^2:=by linarith
  obtain ⟨hz,hTlo,hThi,hdiff,ζ,hζ,hclose⟩:=inverseTop_diffuse a b c (r:ℝ) (s:ℝ) p x' hnx' hn (by exact_mod_cast hr) (by exact_mod_cast hrs) hratio ha hab hbc hsum hp hsupp' ε hε hsmall hnear'
  let z:=fun i:Fin n=>inverseProductZ a b c (p i)
  refine ⟨e,z,ζ,hζ,hz,⟨hTlo,hThi,hdiff⟩,?_⟩
  change ‖x'-ζ • inversePairedProduct (fun i=>inverseTopProbability (z i))‖^2≤26*ε at hclose
  rw [inversePairedInFrame,←hframe,←map_smul,←map_sub,frameExteriorMap_norm]
  exact hclose

end YangEvenCuts
