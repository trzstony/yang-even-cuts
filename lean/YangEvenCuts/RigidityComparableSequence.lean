import YangEvenCuts.RigidityPowerLimit
namespace YangEvenCuts
open Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem rigidity_inv3_limit (r s t:ℕ→ℕ) (H:∀ i,i+2≤r i∧r i≤s i∧s i≤t i):
    Tendsto (fun i=>1/(((r i+s i+t i:ℕ):ℝ)-3)) atTop (𝓝 0):=by
  apply squeeze_zero _ _ rigidity_eta_tendsto
  · intro i
    have Hi:=H i
    have H1:((i:ℝ)+4)≤((r i+s i+t i:ℕ):ℝ):=by exact_mod_cast (show i+4≤r i+s i+t i by omega)
    positivity [show 0≤((r i+s i+t i:ℕ):ℝ)-3 by linarith]
  · intro i
    unfold rigidityEta
    have Hi:=H i
    have H1:((i:ℝ)+4)≤((r i+s i+t i:ℕ):ℝ):=by exact_mod_cast (show i+4≤r i+s i+t i by omega)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

theorem rigidity_comparable_diffuse (r s t:ℕ→ℕ) (H:∀ i,i+2≤r i∧r i≤s i∧s i≤t i)
    (U:(i:ℕ)→RigidityBadDatum (r i) (s i) (t i) (rigidityEta i))
    (δ:ℝ) (hδ:0<δ) (hrel:∀ i,δ*(s i:ℝ)≤r i):
    Tendsto (fun i=>(s i:ℝ)*(U i).d) atTop (𝓝 0) ∧
    Tendsto (fun i=>((r i+s i:ℕ):ℝ)*(U i).d) atTop (𝓝 0):=by
  have hrD:=(rigidity_seq_diffuse r s t H U).1
  have hS:Tendsto (fun i=>(s i:ℝ)*(U i).d) atTop (𝓝 0):=by
    have Hlim:Tendsto (fun i=>((r i:ℝ)*(U i).d)/δ) atTop (𝓝 0):=by simpa using hrD.div_const δ
    apply squeeze_zero (fun i=>mul_nonneg (Nat.cast_nonneg _) (rigidity_datum_diffuse (U i)).1) _ Hlim
    intro i
    apply (le_div_iff₀ hδ).mpr
    have H1:=mul_le_mul_of_nonneg_right (hrel i) (rigidity_datum_diffuse (U i)).1
    nlinarith only [H1]
  refine ⟨hS,?_⟩
  simpa only [Nat.cast_add,add_mul,zero_add] using hrD.add hS

theorem rigidity_alpha_tendsto (p:ℕ→ℝ) (hp:Tendsto p atTop (𝓝 0)):
    Tendsto (fun i=>8*Real.exp 1*p i+68*Real.exp 2*(p i)^2) atTop (𝓝 0):=by
  simpa using (hp.const_mul (8*Real.exp 1)).add ((hp.pow 2).const_mul (68*Real.exp 2))

theorem rigidity_half_mass_positive {n j:ℕ} (hn:0<n) (hj:j≤n)
    (w:Fin n→ℝ) (he:subsetFlat n j/2≤subsetElem Finset.univ w j):
    0<subsetElem Finset.univ w j:=lt_of_lt_of_le (by positivity [stringFlat_pos n j hn hj]) he

theorem rigidity_datum_v_unit {r s t:ℕ} {η:ℝ} (u:RigidityBadDatum r s t η):
    IsUnit (inversePairForm (fun i=>Real.sqrt (u.w i))):=by
  unfold IsUnit
  rw [inversePairForm_normSq]
  simp_rw [Real.sq_sqrt (u.hw _)]
  exact u.hws

theorem rigidity_comparable_seq_impossible (r s t:ℕ→ℕ) (H:∀ i,i+2≤r i∧r i≤s i∧s i≤t i)
    (U:(i:ℕ)→RigidityBadDatum (r i) (s i) (t i) (rigidityEta i))
    (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (hrel:∀ i,δ*(s i:ℝ)≤r i):
    False:=by
  let n:=fun i=>r i+s i+t i
  let d:=fun i=>(U i).d
  let p:=fun i=>((r i+s i:ℕ):ℝ)*d i
  let κ:=fun i=>32*Real.exp 2*(p i)^2
  let ε:=fun i=>2*(rigidityEta i+κ i)
  let β:=1-Real.exp (-δ/12)
  let err:=fun i=>max (rigidityEta i) (Real.sqrt (10*ε i/β)+Real.sqrt (2*ε i)+ε i)
  let αr:=fun i=>8*Real.exp 1*((r i:ℝ)*d i)+68*Real.exp 2*((r i:ℝ)*d i)^2
  let αs:=fun i=>8*Real.exp 1*((s i:ℝ)*d i)+68*Real.exp 2*((s i:ℝ)*d i)^2
  let ζ:=fun i=>2*Real.exp 3*p i
  let ν:=fun i=>1/((n i:ℝ)-1)
  let μ:=fun i=>1/((n i:ℝ)-3)
  obtain ⟨hRD,hD,hOff,hν⟩:=rigidity_seq_diffuse r s t H U
  obtain ⟨hSD,hp⟩:=rigidity_comparable_diffuse r s t H U δ hδ hrel
  have hμ:Tendsto μ atTop (𝓝 0):=rigidity_inv3_limit r s t H
  have hκ:Tendsto κ atTop (𝓝 0):=by simpa [κ,p,d] using (hp.pow 2).const_mul (32*Real.exp 2)
  have hε:Tendsto ε atTop (𝓝 0):=by simpa using (rigidity_eta_tendsto.add hκ).const_mul 2
  have hβ:0<β:=by unfold β; have H1:=Real.exp_lt_exp.mpr (show -δ/12<0 by linarith); rw [Real.exp_zero] at H1; linarith
  have hErr:Tendsto err atTop (𝓝 0):=by
    have H1:Tendsto (fun i=>Real.sqrt (10*ε i/β)) atTop (𝓝 0):=by simpa [Real.sqrt_zero] using ((hε.const_mul 10).div_const β).sqrt
    have H2:Tendsto (fun i=>Real.sqrt (2*ε i)) atTop (𝓝 0):=by simpa [Real.sqrt_zero] using (hε.const_mul 2).sqrt
    simpa [err] using rigidity_eta_tendsto.max ((H1.add H2).add hε)
  have hαr:Tendsto αr atTop (𝓝 0):=rigidity_alpha_tendsto _ hRD
  have hαs:Tendsto αs atTop (𝓝 0):=rigidity_alpha_tendsto _ hSD
  have hζ:Tendsto ζ atTop (𝓝 0):=by simpa [ζ,p,d] using hp.const_mul (2*Real.exp 3)
  have hK:=rigidity_comparable_deflate_limit μ αs κ hμ hαs hκ
  have hsmall:=rigidity_comparable_errors_limit ν αr ζ err hν hαr hζ hErr δ hδ
  have hDst:∀ᶠ i in atTop,d i≤1/8:=hD.eventually_le_const (by norm_num)
  have hSDst:∀ᶠ i in atTop,4*((s i:ℝ)*d i)≤1:=by
    have H':Tendsto (fun i=>4*((s i:ℝ)*d i)) atTop (𝓝 0):=by simpa using hSD.const_mul 4
    exact H'.eventually_le_const (by norm_num)
  have hκst:∀ᶠ i in atTop,κ i≤1/2:=hκ.eventually_le_const (by norm_num)
  have hεst:∀ᶠ i in atTop,ε i≤1:=hε.eventually_le_const (by norm_num)
  have hηst:∀ᶠ i in atTop,rigidityEta i≤1:=rigidity_eta_tendsto.eventually_le_const (by norm_num)
  have hνst:∀ᶠ i in atTop,ν i≤δ/12:=hν.eventually_le_const (by positivity)
  have Hfinal:=hK.and (hsmall.and (hDst.and (hSDst.and (hκst.and (hεst.and (hηst.and hνst))))))
  obtain ⟨i,hKi,hsmi,hdi,hsdi,hκi,hεi,hηi,hνi⟩:=Hfinal.exists
  let ri:=r i
  let si:=s i
  let ti:=t i
  let ni:=n i
  let u:=U i
  let v:=inversePairForm (fun j=>Real.sqrt (u.w j))
  let ρ:=transportRho ri si ti
  have Hri:=H i
  have hnEq:ni=ri+si+ti:=rfl
  have hr:0<ri:=by unfold ri; omega
  have hs:0<si:=by unfold si; omega
  have hst:si≤ti:=Hri.2.2
  have hrs:ri≤si:=Hri.2.1
  have hn6:6≤ni:=by unfold ni n; omega
  have hd0:0≤u.d:=(rigidity_datum_diffuse u).1
  have hκ0:0≤κ i:=by unfold κ; positivity
  have hη0:0≤rigidityEta i:=by unfold rigidityEta; positivity
  have hε0:0≤ε i:=by unfold ε; positivity
  have hd2:u.d^2=subsetDeviation Finset.univ (1/(ni:ℝ)) u.w:=by unfold RigidityBadDatum.d; exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have Hdiff (j:ℕ) (hj:j≤ri+si):2*Real.exp 2*(j:ℝ)^2*subsetDeviation Finset.univ (1/(ni:ℝ)) u.w≤κ i:=by
    rw [←hd2]
    have H1:(j:ℝ)≤((ri+si:ℕ):ℝ):=by exact_mod_cast hj
    have H2:=pow_le_pow_left₀ (Nat.cast_nonneg j) H1 2
    have H3:=mul_le_mul_of_nonneg_right H2 (show 0≤2*Real.exp 2*u.d^2 by positivity)
    unfold κ p d
    nlinarith only [H3,show 0≤Real.exp 2*((ri+si:ℕ):ℝ)^2*u.d^2 by positivity]
  obtain ⟨hpr,her,hcr,hcr1,_⟩:=rigidity_stringC_diffuse ri (by omega:4≤ni) (by omega) u.w u.hw u.hws (κ i) hκ0 hκi (Hdiff ri (by omega))
  obtain ⟨hps,hes,hcs,hcs1,_⟩:=rigidity_stringC_diffuse si (by omega:4≤ni) (by omega) u.w u.hw u.hws (κ i) hκ0 hκi (Hdiff si (by omega))
  obtain ⟨hpm,hem,hcm,hcm1,_⟩:=rigidity_stringC_diffuse (si+ri) (by omega:4≤ni) (by unfold ni n ri si; omega) u.w u.hw u.hws (κ i) hκ0 hκi (Hdiff (si+ri) (by omega))
  have hρ1:1≤ρ:=transportRho_one_le _ _ _
  have hρ2:ρ≤2:=u.hρ
  have hρmax:maxVolume (2*ni) (2*ri) (2*si) (2*ti)=ρ*Real.sqrt (yang ri si ti):=by
    unfold ρ transportRho
    field_simp [Real.sqrt_pos.2 (yang_pos ri si ti) |>.ne']
    rfl
  have hvol:‖fullVolume u.X u.Y u.Z‖=ρ*Real.sqrt (yang ri si ti):=u.hvol.trans hρmax
  have Hnear:=rigidity_string_near ri si ti rfl hr u.w (rigidity_datum_v_unit u) u.X u.Y u.Z u.hx u.hy u.hz u.hy1 u.hz1
    ρ (rigidityEta i) (κ i) hρ1 hη0 hηi hκ0 (by linarith) u.ξ u.hξ u.hclose hvol hρmax hpr hcr hcr1
  dsimp only at Hnear
  have Hratio:=rigidity_string_ratio v ri si (κ i) hκ0 hκi (by change 0<stringC v si; linarith) hcs1 hcm
  have Hratio':1-ε i≤(stringC v (si+ri)/stringC v si)^2:=by unfold ε; linarith
  have herr0:0≤err i:=hη0.trans (le_max_left _ _)
  obtain ⟨⟨ξ2,hξ2,hY⟩,⟨ξ3,hξ3,hZ⟩⟩:=rigidity_comparable_partners ri si ti rfl (by omega) hr hrs hst δ hδ
    ((le_div_iff₀ (by exact_mod_cast hs)).mpr (hrel i)) hνi u.w (rigidity_datum_v_unit u) u.Y u.Z u.hy u.hz u.hy1 u.hz1
    (ε i) hε0 hεi hps hpm Hratio' Hnear.1 Hnear.2
  have Hxclose:=rigidity_reference_close ri u.X (subsetQ u.w ri) u.hx (rigiditySubsetQ_paired _ _) u.ξ (err i)
    (u.hclose.trans (le_max_left _ _))
  have Hyclose:=rigidity_reference_close si u.Y (subsetQ u.w si) u.hy (rigiditySubsetQ_paired _ _) ξ2 (err i)
    (hY.trans (show Real.sqrt (10*ε i/β)≤err i by
      unfold err
      exact (by linarith [Real.sqrt_nonneg (2*ε i)] : Real.sqrt (10*ε i/β)≤Real.sqrt (10*ε i/β)+Real.sqrt (2*ε i)+ε i).trans (le_max_right _ _)))
  have Hzclose:=rigidity_reference_close ti u.Z (rigidityDual (subsetQ u.w (ri+si))) u.hz
    (rigidityDual_paired _ ti (ri+si) (by omega) (rigiditySubsetQ_paired _ _)) ξ3 (err i)
    (hZ.trans (le_max_right _ _))
  have Hsδ:4*(si:ℝ)*u.d≤1:=by change 4*((si:ℝ)*u.d)≤1 at hsdi; linarith
  have HsmallS:2*Real.exp 2*(si:ℝ)^2*u.d^2≤1/2:=by rw [hd2]; exact (Hdiff si (by omega)).trans hκi
  have HsmallRS:32*Real.exp 2*((ri-1+si:ℕ):ℝ)^2*u.d^2≤κ i:=by
    have H1:((ri-1+si:ℕ):ℝ)≤((ri+si:ℕ):ℝ):=by exact_mod_cast (show ri-1+si≤ri+si by omega)
    have H2:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) H1 2) (show 0≤32*Real.exp 2*u.d^2 by positivity)
    unfold κ p d
    nlinarith only [H2]
  have HKB:=stringDeflate_comparable_B ni ri si (by omega) hrs (by omega)
  have HKB':stringB (ni-2) (ri-1) si≤Real.exp (1/2+3*μ i/2)/2:=by
    refine HKB.trans_eq ?_
    congr 2
    change (1:ℝ)/2+3/(2*((ni:ℝ)-3))=1/2+3*(1/((ni:ℝ)-3))/2
    have hN:(3:ℝ)<ni:=by exact_mod_cast (show 3<ni by omega)
    field_simp [show (ni:ℝ)-3≠0 by linarith]
    <;> ring
  have Hαs:αs i=8*Real.exp 1*(si:ℝ)*u.d+68*Real.exp 2*(si:ℝ)^2*u.d^2:=by unfold αs d; ring
  have Hαr:αr i=8*Real.exp 1*(ri:ℝ)*u.d+68*Real.exp 2*(ri:ℝ)^2*u.d^2:=by unfold αr d; ring
  have HKsmall: let a:=8*Real.exp 1*(si:ℝ)*u.d+68*Real.exp 2*(si:ℝ)^2*u.d^2
      max (((1+a)*(stringB (ni-2) (ri-1) si+κ i))/(1-κ i)^2) ((3/4:ℝ)*(1+a))≤rigidityGamma^2:=by
    dsimp only
    rw [←Hαs]
    apply le_trans _ hKi
    apply max_le_max _ (le_refl _)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add HKB' (le_refl _)) (by unfold αs; positivity)) (sq_nonneg _)
  have HsmallFinal:let b:=(1-rigidityGamma)*δ/16
      let a:=8*Real.exp 1*(ri:ℝ)*u.d+68*Real.exp 2*(ri:ℝ)^2*u.d^2
      let z:=2*Real.exp 3*((ri+si:ℕ):ℝ)*u.d
      ‖rigidityOff u.X‖≤b/32∧‖rigidityOff u.Y‖≤b/32∧‖rigidityOff u.Z‖≤b/32∧
      Real.sqrt (1/((ni:ℝ)-1)+2*z+z^2)+Real.sqrt a+2*err i≤b/16:=by
    dsimp only
    rw [←Hαr]
    refine ⟨Hxclose.2.trans hsmi.2,Hyclose.2.trans hsmi.2,Hzclose.2.trans hsmi.2,?_⟩
    simpa [ν,ζ,p,d,ni,n,ri,si,u,mul_assoc] using hsmi.1
  have Hresult:=rigidityComparable_endpoint ri si ti rfl hn6 hr hrs hst u.w u.hw u.hws
    (rigidity_half_mass_positive (by omega) (by omega) _ her)
    (rigidity_half_mass_positive (by omega) (by omega) _ hes)
    (by simpa only [Nat.add_comm si ri] using hem) u.d rfl hdi Hsδ HsmallS (κ i) hκ0 hκi HsmallRS
    u.X u.Y u.Z u.hx u.hy u.hz u.hx1 u.hy1 u.hz1 u.htan δ rigidityGamma (err i) ρ hδ hδ1 (hrel i)
    rigidityGamma_bounds.1 rigidityGamma_bounds.2.1 herr0 hρ1 hρ2 u.ξ ξ2 ξ3 u.hξ hξ2 hξ3
    Hxclose.1 Hyclose.1 Hzclose.1 hvol hρmax HKsmall HsmallFinal
  exact u.hOff0 Hresult.1

end YangEvenCuts
