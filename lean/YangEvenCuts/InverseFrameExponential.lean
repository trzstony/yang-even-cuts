import YangEvenCuts.InversePairedExponential
import YangEvenCuts.InverseDiffuseFrame
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def inverseExteriorExponential (v:Form (2*n) 2):PlaneFock n:=
  ∑ j∈Finset.range (n+1),((j.factorial:ℂ)⁻¹) • gradeEmbed (twoPower v j)

theorem inverseFrame_twoPower_embed (e:Frame (2*n)) (v:Form (2*n) 2) (j:ℕ):
    gradeEmbed (twoPower (frameExteriorForm e v) j)=frameExteriorMap e (gradeEmbed (twoPower v j)):=by
  induction j with
  | zero =>
    have he (w:Form (2*n) 2):gradeEmbed (twoPower w 0)=fockDelta ∅:=by
      ext S
      rw [gradeEmbed_at,fockDelta_apply]
      by_cases h:S.card=0
      · rw [dif_pos h,ite_eq_left (Finset.card_eq_zero.mp h)]
        rfl
      · rw [dif_neg h,ite_eq_right (fun H=>h (by rw [H]; rfl))]
    rw [he,he,frameExteriorMap_vacuum]
  | succ j ih =>
    rw [twoPower,twoPower,gradeEmbed_regrade,gradeEmbed_regrade,←wedgeFock_grade,←wedgeFock_grade,
      frameExteriorMap_wedge,ih,frameExteriorForm_embed]

theorem inverseFrame_exponential (e:Frame (2*n)) (v:Form (2*n) 2):
    inverseExteriorExponential (frameExteriorForm e v)=frameExteriorMap e (inverseExteriorExponential v):=by
  unfold inverseExteriorExponential
  simp only [map_sum,map_smul,inverseFrame_twoPower_embed]

theorem inversePairForm_normSq (z:Fin n→ℝ):normSq (inversePairForm z)=∑ i,z i^2:=by
  rw [inversePairForm_eq_monomial,embedPaired_normSq]
  unfold normSq
  apply Fintype.sum_equiv (singletonEquiv n).symm _ _
  intro I
  obtain ⟨i,rfl⟩:=singletonIndex_surjective n I
  have he: (singletonEquiv n).symm (singletonIndex i)=i:=Equiv.symm_apply_apply (singletonEquiv n) i
  rw [he]
  simp [inversePairedMonomial,singletonIndex,Complex.normSq_ofReal]

theorem inverseWeighted_exp_endpoint (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t)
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
    ∃ (e:Frame (2*n)) (twt:Fin n→ℝ) (v:Form (2*n) 2) (T:ℝ) (ζ:ℂ),
      (∀ i,0≤twt i) ∧ (∑ i,twt i)=1 ∧ normSq v=1 ∧
      v=(∑ i,(Real.sqrt (twt i):ℂ) • wedge (e.vec (evenCoord i)) (e.vec (oddCoord i))) ∧ 0<T ∧
      (r:ℝ)/4≤T^2 ∧ T^2≤13832*(r:ℝ) ∧ ‖ζ‖=1 ∧
      (r:ℝ)*(s:ℝ)*(∑ i:Fin n,(twt i-1/(n:ℝ))^2)≤64*500000000^2*(ε/(1-ε)) ∧
      ‖x-ζ • ((‖inverseExteriorExponential ((T:ℂ) • v)‖:ℂ)⁻¹ • inverseExteriorExponential ((T:ℂ) • v))‖^2≤26*ε:=by
  let n:=r+s+t
  let D:=max 1 (2^32*K*(1+Real.log (2+3*C)+12/η)^3)
  let ε:=K*(r:ℝ)^(-η)+Real.sqrt (24*D*(r:ℝ)^(-η/2))
  obtain ⟨e,z,ζ,hζ,hz,⟨hlo,hhi,hdiff⟩,hclose⟩:=inverseWeighted_diffuse r s t hr hrs hst x y w hx hy hnx hny hnw η C K hη hη1 hC hK hmean hnear hsupp hsmall
  let S:=∑ i:Fin n,(z i)^2
  let T:=Real.sqrt S
  let twt:=fun i:Fin n=>(z i)^2/S
  let vraw:=frameExteriorForm e (inversePairForm z)
  let v:Form (2*n) 2:=((T:ℂ)⁻¹) • vraw
  have hS:0<S:=lt_of_lt_of_le (by positivity : 0<(r:ℝ)/4) hlo
  have hT:0<T:=Real.sqrt_pos.2 hS
  have hT2:T^2=S:=Real.sq_sqrt hS.le
  have hTc:(T:ℂ)≠0:=by exact_mod_cast hT.ne'
  have htwt (i:Fin n):0≤twt i:=div_nonneg (sq_nonneg _) hS.le
  have hsum:(∑ i:Fin n,twt i)=1:=by unfold twt; rw [←Finset.sum_div]; exact div_self hS.ne'
  have hvraw:normSq vraw=S:=by unfold vraw; rw [frameExteriorForm_normSq,inversePairForm_normSq]
  have hv:normSq v=1:=by
    rw [←gradeEmbed_norm,show gradeEmbed v=((T:ℂ)⁻¹) • gradeEmbed vraw by rw [gradeEmbed_smul],norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hT,mul_pow,inv_pow,hT2,gradeEmbed_norm,hvraw,inv_mul_cancel₀ hS.ne']
  have hvs:(T:ℂ) • v=vraw:=by unfold v; rw [smul_smul,mul_inv_cancel₀ hTc,one_smul]
  have hvframe:v=(∑ i,(Real.sqrt (twt i):ℂ) • wedge (e.vec (evenCoord i)) (e.vec (oddCoord i))) :=by
    unfold v vraw
    rw [inverseFramePairForm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_smul]
    congr 1
    rw [show Real.sqrt (twt i)=z i / T by unfold twt T; rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (hz i)]]
    push_cast
    ring
  refine ⟨e,twt,v,T,ζ,htwt,hsum,hv,hvframe,hT,?_,?_,hζ,hdiff,?_⟩
  · rw [hT2]; exact hlo
  · rw [hT2]; exact hhi
  rw [hvs,show vraw=frameExteriorForm e (inversePairForm z) from rfl,inverseFrame_exponential]
  change ‖x-ζ • ((‖frameExteriorMap e (inversePairedExponential z)‖:ℂ)⁻¹ • frameExteriorMap e (inversePairedExponential z))‖^2≤26*ε
  rw [frameExteriorMap_norm,←map_smul,←inversePairedExponential_normalized z hz]
  exact hclose

end YangEvenCuts
