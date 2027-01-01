import YangEvenCuts.RigiditySeparatedEndpoint
namespace YangEvenCuts
open Filter Topology
set_option maxHeartbeats 900000

theorem rigidity_separated_numeric_eventually (lam Δ ρ:ℕ→ℝ)
    (hLam:Tendsto lam atTop (𝓝 0)) (hΔ:Tendsto Δ atTop (𝓝 0)) (hρ:∀ᶠ i in atTop,ρ i≤2)
    (errY errZ:ℕ→ℕ→ℝ)
    (hy:∀ K,Tendsto (errY K) atTop (𝓝 0)) (hz:∀ K,Tendsto (errZ K) atTop (𝓝 0)):
    ∃ K:ℕ,0<K∧∀ᶠ i in atTop,
      let η:=Real.sqrt (Real.sqrt (Δ i))+Real.sqrt (lam i)
      let C:=Real.sqrt (768*Real.exp 3)
      let ξ:=C*Real.sqrt (η+2*lam i)
      lam i≤1/4∧η+lam i≤1∧ξ≤1/4∧
      ρ i*18*Real.sqrt (Real.sqrt (Δ i))+60*ξ*max 1 (2*C)+
        rigiditySeparatedCoefficient ((K:ℝ)+1) (6/((K:ℝ)+1)) (errY K i) (errZ K i)*Real.sqrt 18≤1/2:=by
  obtain ⟨K,hK,hKsmall⟩:=rigidity_large_K_small (1/8) (by norm_num)
  refine ⟨K,hK,?_⟩
  let C:=Real.sqrt (768*Real.exp 3)
  let η:=fun i:ℕ=>Real.sqrt (Real.sqrt (Δ i))+Real.sqrt (lam i)
  let ξ:=fun i:ℕ=>C*Real.sqrt (η i+2*lam i)
  have hD: Tendsto (fun i=>Real.sqrt (Real.sqrt (Δ i))) atTop (𝓝 0):=by
    simpa only [Real.sqrt_zero] using hΔ.sqrt.sqrt
  have hLam': Tendsto (fun i=>Real.sqrt (lam i)) atTop (𝓝 0):=by simpa only [Real.sqrt_zero] using hLam.sqrt
  have hEta:Tendsto η atTop (𝓝 0):=by simpa only [zero_add] using hD.add hLam'
  have hηL:Tendsto (fun i=>η i+lam i) atTop (𝓝 0):=by simpa only [zero_add] using hEta.add hLam
  have hηL2:Tendsto (fun i=>η i+2*lam i) atTop (𝓝 0):=by
    simpa only [mul_zero,zero_add] using hEta.add (tendsto_const_nhds.mul hLam : Tendsto (fun i=>(2:ℝ)*lam i) atTop (𝓝 (2*0)))
  have hXi:Tendsto ξ atTop (𝓝 0):=by
    simpa only [Real.sqrt_zero,mul_zero] using (tendsto_const_nhds.mul hηL2.sqrt : Tendsto (fun i=>C*Real.sqrt (η i+2*lam i)) atTop (𝓝 (C*Real.sqrt 0)))
  have hDsmall:∀ᶠ i in atTop,(36:ℝ)*Real.sqrt (Real.sqrt (Δ i))≤1/8:=by
    have H:Tendsto (fun i=>(36:ℝ)*Real.sqrt (Real.sqrt (Δ i))) atTop (𝓝 0):=by simpa only [mul_zero] using tendsto_const_nhds.mul hD
    exact H.eventually_le_const (by norm_num)
  have hHigher:∀ᶠ i in atTop,60*ξ i*max 1 (2*C)≤1/8:=by
    have H:Tendsto (fun i=>(60:ℝ)*ξ i*max 1 (2*C)) atTop (𝓝 0):=by
      simpa only [mul_zero,zero_mul] using (tendsto_const_nhds.mul hXi).mul (tendsto_const_nhds (x:=max 1 (2*C)))
    exact H.eventually_le_const (by norm_num)
  have herr:∀ᶠ i in atTop,(3*Real.sqrt (2304*Real.exp 3)*errY K i+Real.sqrt (1536*Real.exp 3)*errZ K i)*Real.sqrt 18≤1/8:=by
    have H:Tendsto (fun i=>(3*Real.sqrt (2304*Real.exp 3)*errY K i+Real.sqrt (1536*Real.exp 3)*errZ K i)*Real.sqrt 18) atTop (𝓝 0):=by
      simpa only [mul_zero,zero_mul,zero_add] using (((tendsto_const_nhds.mul (hy K)).add (tendsto_const_nhds.mul (hz K))).mul (tendsto_const_nhds (x:=Real.sqrt 18)))
    exact H.eventually_le_const (by norm_num)
  filter_upwards [hLam.eventually_le_const (by norm_num : (0:ℝ)<1/4),hηL.eventually_le_const (by norm_num : (0:ℝ)<1),hXi.eventually_le_const (by norm_num : (0:ℝ)<1/4),hDsmall,hHigher,herr,hρ] with i h1 h2 h3 h4 h5 h6 h7
  dsimp only
  refine ⟨h1,h2,h3,?_⟩
  change ρ i*18*Real.sqrt (Real.sqrt (Δ i))+60*ξ i*max 1 (2*C)+rigiditySeparatedCoefficient ((K:ℝ)+1) (6/((K:ℝ)+1)) (errY K i) (errZ K i)*Real.sqrt 18≤1/2
  have H1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7 (by norm_num :0≤(18:ℝ))) (Real.sqrt_nonneg (Real.sqrt (Δ i)))
  rw [rigidity_separated_coefficient_rate] at hKsmall ⊢
  simp only [mul_zero,add_zero] at hKsmall
  nlinarith only [hKsmall,h4,h5,h6,H1]

end YangEvenCuts
