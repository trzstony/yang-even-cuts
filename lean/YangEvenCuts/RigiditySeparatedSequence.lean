import YangEvenCuts.RigidityReindex
import YangEvenCuts.RigidityPowerLimit
import YangEvenCuts.RigidityComparableSequence
namespace YangEvenCuts
open Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem rigidity_q_order_eventually (r s:ℕ→ℕ) (hs:∀ i,0<s i)
    (hLam:Tendsto (fun i=>(r i:ℝ)/(s i:ℝ)) atTop (𝓝 0)) (K:ℕ):
    ∀ᶠ i in atTop,(2*K+1)*r i≤s i:=by
  have H:Tendsto (fun i=>(((2*K+1:ℕ):ℝ))*((r i:ℝ)/(s i:ℝ))) atTop (𝓝 0):=by simpa using hLam.const_mul ((2*K+1:ℕ):ℝ)
  filter_upwards [H.eventually_le_const (by norm_num : (0:ℝ)<1)] with i hi
  have hs0:0<(s i:ℝ):=by exact_mod_cast hs i
  have H1:((2*K+1:ℕ):ℝ)*(r i:ℝ)≤s i:=by
    apply (div_le_one hs0).mp
    simpa only [mul_div_assoc] using hi
  exact_mod_cast H1

theorem rigidity_separated_seq_impossible (r s t:ℕ→ℕ) (H:∀ i,i+2≤r i∧r i≤s i∧s i≤t i)
    (U:(i:ℕ)→RigidityBadDatum (r i) (s i) (t i) (rigidityEta i))
    (hOffSmall:∀ i,‖rigidityOff (U i).X‖≤1/2)
    (hLam:Tendsto (fun i=>(r i:ℝ)/(s i:ℝ)) atTop (𝓝 0)):False:=by
  classical
  let n:=fun i=>r i+s i+t i
  let V: (i:ℕ)→RigiditySeparatedData (r i) (s i) (t i) (rigidityEta i) (U i):=
    fun i=>Classical.choice (rigidity_make_separated_data_off (U i) (hOffSmall i))
  let d:=fun i=>(U i).d
  let p:=fun i=>(r i:ℝ)*d i
  let κ:=fun i=>2*Real.exp 2*(p i)^2
  let e:=fun i=>2*(rigidityEta i+κ i)
  let v:=fun i=>inversePairForm (fun j=>Real.sqrt ((U i).w j))
  let lam:=fun i=>(r i:ℝ)/(s i:ℝ)
  let Δ:=fun i=>(V i).Δ
  let ρ:=fun i=>transportRho (r i) (s i) (t i)
  let E1:=fun (K:ℕ) i=>2*Real.exp 1*((K:ℝ)+1)*e i
  let errY:=fun (K:ℕ) i=>Real.sqrt (2*E1 K i)+Real.sqrt (2*e i)+|1/stringC (v i) (K*r i)-1|
  let errZ:=fun (K:ℕ) i=>Real.sqrt (2*(E1 K i+e i))+Real.sqrt (2*e i)+|1/stringC (v i) (K*r i)-1|
  obtain ⟨hp,hD,hOff,hν⟩:=rigidity_seq_diffuse r s t H U
  have hs (i:ℕ):0<s i:=by have Hi:=H i; omega
  have hκ:Tendsto κ atTop (𝓝 0):=by simpa [κ,p,d] using (hp.pow 2).const_mul (2*Real.exp 2)
  have he:Tendsto e atTop (𝓝 0):=by simpa using (rigidity_eta_tendsto.add hκ).const_mul 2
  have hΔ:Tendsto Δ atTop (𝓝 0):=by
    have Hlim:Tendsto (fun i=>4*rigidityEta i) atTop (𝓝 0):=by simpa using rigidity_eta_tendsto.const_mul 4
    exact squeeze_zero (fun i=>(rigidity_separated_data_delta (V i)).1) (fun i=>(rigidity_separated_data_delta (V i)).2) Hlim
  have Hq (K:ℕ):∀ᶠ i in atTop,K*r i≤K*r i ∧ K*r i≤r i+s i+t i:=by
    filter_upwards [rigidity_q_order_eventually r s hs hLam K] with i hi
    have hh:(2*K+1)*r i=2*(K*r i)+r i:=by ring
    rw [hh] at hi
    exact ⟨le_rfl,by omega⟩
  have Hpow (K:ℕ):Tendsto (fun i=>|1/stringC (v i) (K*r i)-1|) atTop (𝓝 0):=(rigidity_fixed_power_limit r s t (fun i=>K*r i) H U K (Hq K)).2
  have hE (K:ℕ):Tendsto (E1 K) atTop (𝓝 0):=by simpa [E1] using he.const_mul (2*Real.exp 1*((K:ℝ)+1))
  have hYerr (K:ℕ):Tendsto (errY K) atTop (𝓝 0):=by
    simpa [errY,Real.sqrt_zero] using ((((hE K).const_mul 2).sqrt).add ((he.const_mul 2).sqrt)).add (Hpow K)
  have hZerr (K:ℕ):Tendsto (errZ K) atTop (𝓝 0):=by
    simpa [errZ,Real.sqrt_zero] using (((((hE K).add he).const_mul 2).sqrt).add ((he.const_mul 2).sqrt)).add (Hpow K)
  obtain ⟨K,hK,hsmall⟩:=rigidity_separated_numeric_eventually lam Δ ρ hLam hΔ (Eventually.of_forall (fun i=>(U i).hρ)) errY errZ hYerr hZerr
  let q:=fun i=>K*r i
  let pK:=fun i=>(K:ℝ)*p i
  let pK1:=fun i=>((K:ℝ)+1)*p i
  let κK:=fun i=>32*Real.exp 2*(pK1 i)^2
  let αK:=fun i=>8*Real.exp 1*pK i+68*Real.exp 2*(pK i)^2
  have hpK:Tendsto pK atTop (𝓝 0):=by simpa [pK] using hp.const_mul (K:ℝ)
  have hpK1:Tendsto pK1 atTop (𝓝 0):=by simpa [pK1] using hp.const_mul ((K:ℝ)+1)
  have hκK:Tendsto κK atTop (𝓝 0):=by simpa [κK] using (hpK1.pow 2).const_mul (32*Real.exp 2)
  have hαK:Tendsto αK atTop (𝓝 0):=rigidity_alpha_tendsto _ hpK
  have hqord:=rigidity_q_order_eventually r s hs hLam K
  have hinv:=rigidity_s_inv_limit r s t H
  have hinterval:Tendsto (fun i=>8*(((K:ℝ)+1)*lam i+1/(s i:ℝ))) atTop (𝓝 0):=by
    simpa using ((hLam.const_mul ((K:ℝ)+1)).add hinv).const_mul 8
  have hinterval1:=hinterval.eventually_le_const (by norm_num:(0:ℝ)<1)
  have hκK1:=hκK.eventually_le_const (by norm_num:(0:ℝ)<1/2)
  have hκKK:=hκK.eventually_le_const (by positivity:0<1/((K:ℝ)+1))
  have hαK1:=hαK.eventually_le_const (by norm_num:(0:ℝ)<1)
  have hqδ:∀ᶠ i in atTop,4*pK i≤1:=by
    have Hlim:Tendsto (fun i=>4*pK i) atTop (𝓝 0):=by simpa using hpK.const_mul 4
    exact Hlim.eventually_le_const (by norm_num)
  have hη1:=rigidity_eta_tendsto.eventually_le_const (by norm_num:(0:ℝ)<1)
  have hd1:=hD.eventually_le_const (by norm_num:(0:ℝ)<1/8)
  have he1:=he.eventually_le_const (by norm_num:(0:ℝ)<1/2)
  have hκ1:=hκ.eventually_le_const (by norm_num:(0:ℝ)<1/2)
  have hesmall:∀ᶠ i in atTop,(2*Real.exp 1*((K:ℝ)+1)+1)*e i<1:=by
    have Hlim:Tendsto (fun i=>(2*Real.exp 1*((K:ℝ)+1)+1)*e i) atTop (𝓝 0):=by simpa using he.const_mul (2*Real.exp 1*((K:ℝ)+1)+1)
    exact Hlim.eventually_lt_const (by norm_num)
  have HpR:=(rigidity_fixed_power_limit r s t r H U 1 (Eventually.of_forall (fun i=>by have Hi:=H i; exact ⟨by simp,by omega⟩))).1
  have HpQ:=(rigidity_fixed_power_limit r s t q H U K (Hq K)).1
  have Hfinal:=hsmall.and (hqord.and (hinterval1.and (hκK1.and (hκKK.and (hαK1.and (hqδ.and (hη1.and (hd1.and (he1.and (hκ1.and (hesmall.and (HpR.and HpQ))))))))))))
  obtain ⟨i,hsm,hord,hinterval',hκK',hκKK',hαK',hqδ',hη',hd',he',hκ',hesmall',hPr,hPq⟩:=Hfinal.exists
  let ri:=r i
  let si:=s i
  let ti:=t i
  let ni:=n i
  let u:=U i
  let W:=V i
  have Hi:=H i
  have hr:0<ri:=by unfold ri; omega
  have hs4:4≤si:=by
    have H':(2*K+1)*ri=2*(K*ri)+ri:=by ring
    rw [H'] at hord
    have Hq:ri≤K*ri:=by
      exact Nat.le_mul_of_pos_left _ hK
    change 2*(K*ri)+ri≤si at hord
    unfold ri si at *
    omega
  have hn6:6≤ni:=by unfold ni n; omega
  have hq0:K*ri≤si:=by
    have H':(2*K+1)*ri=2*(K*ri)+ri:=by ring
    rw [H'] at hord
    omega
  have hq_n:((K*ri:ℕ):ℝ)≤((ni-2:ℕ):ℝ)-1:=by
    have H1:K*ri+3≤ni:=by unfold ni n; omega
    have H2:((K*ri:ℕ):ℝ)+1≤((ni-2:ℕ):ℝ):=by exact_mod_cast (show K*ri+1≤ni-2 by omega)
    linarith
  have hinterval'':((ri+K*ri+1:ℕ):ℝ)*8/(si:ℝ)≤1:=by
    change 8*(((K:ℝ)+1)*((ri:ℝ)/(si:ℝ))+1/(si:ℝ))≤1 at hinterval'
    have H1:((ri+K*ri+1:ℕ):ℝ)*8/(si:ℝ)=8*(((K:ℝ)+1)*((ri:ℝ)/(si:ℝ))+1/(si:ℝ)):=by push_cast; ring
    rwa [H1]
  have hd0:0≤u.d:=(rigidity_datum_diffuse u).1
  have hκK0:0≤κK i:=by unfold κK; positivity
  have he0:0≤e i:=by unfold e κ rigidityEta; positivity
  have hdef:32*Real.exp 2*((ri-1+K*ri:ℕ):ℝ)^2*u.d^2≤κK i:=by
    have H1:((ri-1+K*ri:ℕ):ℝ)≤((K:ℝ)+1)*(ri:ℝ):=by
      have H':ri-1+K*ri≤(K+1)*ri:=by rw [Nat.add_mul,one_mul]; omega
      exact_mod_cast H'
    have HH:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) H1 2) (show 0≤32*Real.exp 2*u.d^2 by positivity)
    unfold κK pK1 p d
    nlinarith only [HH]
  have hqδ'':4*((K*ri:ℕ):ℝ)*u.d≤1:=by unfold pK p d at hqδ'; push_cast; nlinarith only [hqδ']
  have hα:8*Real.exp 1*((K*ri:ℕ):ℝ)*u.d+68*Real.exp 2*((K*ri:ℕ):ℝ)^2*u.d^2≤1:=by
    unfold αK pK p d at hαK'
    push_cast
    nlinarith only [hαK']
  have hρ1:1≤ρ i:=transportRho_one_le _ _ _
  have hρmax:maxVolume (2*ni) (2*ri) (2*si) (2*ti)=ρ i*Real.sqrt (yang ri si ti):=by
    change maxVolume (2*ni) (2*ri) (2*si) (2*ti)=maxVolume (2*ni) (2*ri) (2*si) (2*ti)/Real.sqrt (yang ri si ti)*Real.sqrt (yang ri si ti)
    field_simp [(Real.sqrt_pos.2 (yang_pos ri si ti)).ne']
  have hvol:‖fullVolume u.X u.Y u.Z‖=ρ i*Real.sqrt (yang ri si ti):=u.hvol.trans hρmax
  have hPr0:0<normSq (twoPower (v i) ri):=hPr.1
  have hPr1:1-κ i≤stringC (v i) ri:=hPr.2.2.1
  have hPr2:stringC (v i) ri≤1:=hPr.2.2.2.1
  have Hnear:=rigidity_string_near ri si ti rfl hr u.w (rigidity_datum_v_unit u) u.X u.Y u.Z u.hx u.hy u.hz u.hy1 u.hz1
    (ρ i) (rigidityEta i) (κ i) hρ1 (by unfold rigidityEta; positivity) hη' (by unfold κ; positivity) (by linarith)
    u.ξ u.hξ u.hclose hvol hρmax hPr0 hPr1 hPr2
  dsimp only at Hnear
  have HTn:1-e i≤‖stringMap (v i) si ri u.Y‖^2:=Hnear.1
  have HTz:1-e i≤‖Inner.inner ℂ W.z (stringMap (v i) si ri u.Y)‖:=by
    rw [W.hzEq,inner_smul_left,norm_mul]
    change 1-e i≤‖star W.ζ‖* _
    rw [norm_star,W.hζ,one_mul]
    exact Hnear.2
  have ht1:=rigidityIndex_tangent (fun j=>Real.sqrt (u.w j)) (ri-1) 1 (rigidityOff u.X) u.htan
  have hh:0<‖rigidityOff u.X‖:=norm_pos_iff.mpr u.hOff0
  apply rigidity_separated_endpoint ri si ti K rfl hn6 hr hs4 hK Hi.2.2 hord hinterval'' u.w u.hw u.hws (rigidity_datum_v_unit u)
    W.P (rigidityOff u.X) u.Y W.z W.hP (rigidityOff_support _ _ u.hx) u.hy W.hzg
    W.hP1 u.hy1 W.hz1 (rigidityOff_paired_zero _) hh W.a W.ha W.ha1 W.hsq W.hmax ht1 u.d rfl hd' hqδ''
    (κK i) hκK0 hκK' hκKK' hdef hα hq_n (e i) he0 he' HTn HTz hesmall' hPq.1
  exact hsm

end YangEvenCuts
