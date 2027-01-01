import YangEvenCuts.RigidityDeflateRate
import YangEvenCuts.RigidityPowerLimit
namespace YangEvenCuts
open Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

/-- Explicit upper coefficient for the paper's separated regime, tending to 1/(K+1). -/
noncomputable def rigidityDeflateCoefficient (K:ℕ) (u α ε:ℝ):ℝ :=
  Real.sqrt ((1+α)*(1/((K:ℝ)+1))*((Real.exp u/((K:ℝ)+1)+ε)/(1-ε)^2))

theorem rigidity_deflate_exact_B (n r K:ℕ) (hn:6≤n) (hr:0<r):
    stringB (n-2) (r-1) (K*r)≤Real.exp (((K*r:ℕ):ℝ)/(((n-2:ℕ):ℝ)-1))/((K:ℝ)+1):=by
  have H:=stringB_exp_bound (n-2) (r-1) (K*r) (by omega)
  have hrat:((r-1:ℕ):ℝ)/(((r-1:ℕ):ℝ)+((K*r:ℕ):ℝ))≤1/((K:ℝ)+1):=by
    by_cases h:r-1+K*r=0
    · have h0:r-1=0:=by omega
      rw [h0,Nat.cast_zero,zero_div]
      positivity
    · have hd':0<((r-1:ℕ):ℝ)+((K*r:ℕ):ℝ):=by exact_mod_cast (show 0<r-1+K*r by omega)
      apply (div_le_div_iff₀ hd' (by positivity)).mpr
      push_cast
      have hh:((r-1:ℕ):ℝ)≤(r:ℝ):=by exact_mod_cast Nat.sub_le r 1
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤(K:ℝ) by positivity)]
  refine H.trans ?_
  rw [mul_div_assoc,div_eq_mul_inv (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hrat) (by positivity)

theorem rigidity_deflate_exact_numeric (n r K b:ℕ) (hn:6≤n) (hr:0<r) (hb:0<b)
    (α ε:ℝ) (hα:0≤α) (hε:0≤ε) (_hε1:ε≤1/2):
    (1+α)*((r:ℝ)*(b:ℝ)/((((K*r:ℕ):ℝ)+(r:ℝ))*(((K*r:ℕ):ℝ)+(b:ℝ))))*
      ((stringB (n-2) (r-1) (K*r)+ε)/(1-ε)^2)≤
    (1+α)*(1/((K:ℝ)+1))*((Real.exp (((K*r:ℕ):ℝ)/(((n-2:ℕ):ℝ)-1))/((K:ℝ)+1)+ε)/(1-ε)^2):=by
  have H1:(r:ℝ)/(((K*r:ℕ):ℝ)+(r:ℝ))=1/((K:ℝ)+1):=by
    have hrR:0<(r:ℝ):=by exact_mod_cast hr
    push_cast
    field_simp
  have H2:(b:ℝ)/(((K*r:ℕ):ℝ)+(b:ℝ))≤1:=by
    apply (div_le_one (by positivity)).mpr
    linarith [show 0≤((K*r:ℕ):ℝ) by positivity]
  have Hrat:(r:ℝ)*(b:ℝ)/((((K*r:ℕ):ℝ)+(r:ℝ))*(((K*r:ℕ):ℝ)+(b:ℝ)))≤1/((K:ℝ)+1):=by
    rw [←div_mul_div_comm,H1]
    exact mul_le_of_le_one_right (by positivity) H2
  have hB:0≤stringB (n-2) (r-1) (K*r):=by
    have H:(2:ℝ)≤((n-2:ℕ):ℝ):=by exact_mod_cast (show 2≤n-2 by omega)
    unfold stringB
    positivity [show 0≤((n-2:ℕ):ℝ)-1 by linarith]
  exact mul_le_mul (mul_le_mul_of_nonneg_left Hrat (by positivity))
    (div_le_div_of_nonneg_right (add_le_add (rigidity_deflate_exact_B n r K hn hr) (le_refl ε)) (sq_nonneg _))
    (by positivity) (by positivity)

theorem rigidity_deflate_exact_rate (r s t K:ℕ) (hn:n=r+s+t) (hn6:6≤n) (hr:0<r) (hK:0<K)
    (hq:K*r≤s) (hqt:0<s-K*r+t)
    (_hqn:((K*r:ℕ):ℝ)≤((n-2:ℕ):ℝ)-1)
    (w:Fin n→ℝ) (hw:∀ i,0≤w i) (hws:∑ i,w i=1)
    (E:PlaneFock n) (he:sectorGradeSupport r E) (he1:sectorSinglesDegree 1 E)
    (htan:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (w i))) (r-1)) (gradeEmbed u)) E=0)
    (d:ℝ) (hd:d=Real.sqrt (subsetDeviation Finset.univ (1/(n:ℝ)) w)) (hdsmall:d≤1/8)
    (hkδ:4*((K*r:ℕ):ℝ)*d≤1)
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1/2) 
    (hsmall:32*Real.exp 2*((r-1+K*r:ℕ):ℝ)^2*d^2≤ε)
    :
    ‖wedgeFock (subsetQ w (K*r)) E‖≤rigidityDeflateCoefficient K (((K*r:ℕ):ℝ)/(((n-2:ℕ):ℝ)-1)) (8*Real.exp 1*((K*r:ℕ):ℝ)*d+68*Real.exp 2*((K*r:ℕ):ℝ)^2*d^2) ε*Real.sqrt (yang (K*r) r (s-K*r+t))*‖E‖:=by
  let q:=K*r
  let b:=s-q+t
  let α:=8*Real.exp 1*(q:ℝ)*d+68*Real.exp 2*(q:ℝ)^2*d^2
  have hq0:0<q:=Nat.mul_pos hK hr
  have hb:0<b:=hqt
  have hE:sectorGradeSupport (r-1+1) E:=by rwa [Nat.sub_add_cancel (by omega)]
  have H:=stringDeflate_endpoint n (r-1) q (b-1) (by omega) hn6 w hw hws E hE he1 htan (by omega) d hd hdsmall hkδ ε hε hε1 hsmall
  dsimp only at H
  have hd0:0≤d:=by rw [hd]; positivity
  have hN:(2:ℝ)≤((n-2:ℕ):ℝ):=by exact_mod_cast (show 2≤n-2 by omega)
  have hN0:0≤((n-2:ℕ):ℝ)-1:=by linarith
  have hB:0≤stringB (n-2) (r-1) q:=by unfold stringB; positivity
  have Hnum:=rigidity_deflate_exact_numeric n r K b hn6 hr hb α ε (by unfold α; positivity) hε hε1
  have Hcast1:((r-1:ℕ):ℝ)+1=(r:ℝ):=by exact_mod_cast Nat.sub_add_cancel (show 1≤r by omega)
  have Hcast2:((b-1:ℕ):ℝ)+1=(b:ℝ):=by exact_mod_cast Nat.sub_add_cancel (show 1≤b by omega)
  have Hcast3:(q:ℝ)+((r-1:ℕ):ℝ)+1=(q:ℝ)+(r:ℝ):=by linarith
  have Hcast4:(q:ℝ)+((b-1:ℕ):ℝ)+1=(q:ℝ)+(b:ℝ):=by linarith
  rw [Hcast3,Hcast4,Hcast1,Hcast2,Nat.sub_add_cancel (show 1≤r by omega),Nat.sub_add_cancel (show 1≤b by omega)] at H
  change _≤(1+α)*_ *yang q r b*_*_ at H
  apply le_of_sq_le_sq _ (by unfold rigidityDeflateCoefficient; positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (yang_pos _ _ _).le]
  rw [rigidityDeflateCoefficient,Real.sq_sqrt (by positivity)]
  have HH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Hnum (yang_pos q r b).le) (sq_nonneg ‖E‖)
  refine H.trans ?_
  exact (le_of_eq (by ring)).trans HH


theorem rigidity_deflate_coefficient_limit (K:ℕ) (u α ε:ℕ→ℝ)
    (hu:Tendsto u atTop (𝓝 0)) (hα:Tendsto α atTop (𝓝 0)) (hε:Tendsto ε atTop (𝓝 0)):
    Tendsto (fun i=>rigidityDeflateCoefficient K (u i) (α i) (ε i)) atTop (𝓝 (1/((K:ℝ)+1))):=by
  let c:ℝ:=1/((K:ℝ)+1)
  have hc:0<c:=by unfold c; positivity
  have hu':Tendsto (fun i=>Real.exp (u i)) atTop (𝓝 1):=by simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp hu)
  have he:Tendsto (fun i=>Real.exp (u i)/((K:ℝ)+1)+ε i) atTop (𝓝 c):=by
    simpa only [c,add_zero] using (hu'.div_const ((K:ℝ)+1)).add hε
  have hd:Tendsto (fun i=>(1-ε i)^2) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds.sub hε : Tendsto (fun i=>1-ε i) atTop (𝓝 (1-0))).pow 2
  have hQ:Tendsto (fun i=>(Real.exp (u i)/((K:ℝ)+1)+ε i)/(1-ε i)^2) atTop (𝓝 c):=by
    have HH:=he.div hd one_ne_zero
    rw [div_one] at HH
    exact HH
  have hA:Tendsto (fun i=>(1+α i)*c) atTop (𝓝 c):=by
    simpa using (tendsto_const_nhds.add hα : Tendsto (fun i=>1+α i) atTop (𝓝 (1+0))).mul_const c
  have H: Tendsto (fun i=>Real.sqrt ((1+α i)*c*((Real.exp (u i)/((K:ℝ)+1)+ε i)/(1-ε i)^2))) atTop (𝓝 (Real.sqrt (c*c))):=(hA.mul hQ).sqrt
  rw [←pow_two,Real.sqrt_sq hc.le] at H
  exact H

/-- The exact asymptotic coefficient along the paper's separated sequences. -/
theorem rigidity_deflate_separated_coefficient (r s t:ℕ→ℕ)
    (H:∀ i,i+2≤r i∧r i≤s i∧s i≤t i) (K:ℕ)
    (U:(i:ℕ)→RigidityBadDatum (r i) (s i) (t i) (rigidityEta i))
    (hLam:Tendsto (fun i=>(r i:ℝ)/(s i:ℝ)) atTop (𝓝 0)):
    let u:=fun i=>((K*r i:ℕ):ℝ)/(((r i+s i+t i-2:ℕ):ℝ)-1)
    let p:=fun i=>(K:ℝ)*((r i:ℝ)*(U i).d)
    let α:=fun i=>8*Real.exp 1*p i+68*Real.exp 2*(p i)^2
    let ε:=fun i=>32*Real.exp 2*(((K:ℝ)+1)*((r i:ℝ)*(U i).d))^2
    Tendsto (fun i=>rigidityDeflateCoefficient K (u i) (α i) (ε i)) atTop (𝓝 (1/((K:ℝ)+1))):=by
  dsimp only
  have hp: Tendsto (fun i=>(r i:ℝ)*(U i).d) atTop (𝓝 0):=(rigidity_seq_diffuse r s t H U).1
  have hK:Tendsto (fun i=>(K:ℝ)*((r i:ℝ)*(U i).d)) atTop (𝓝 0):=by simpa using hp.const_mul (K:ℝ)
  have hK1:Tendsto (fun i=>((K:ℝ)+1)*((r i:ℝ)*(U i).d)) atTop (𝓝 0):=by simpa using hp.const_mul ((K:ℝ)+1)
  have hA:Tendsto (fun i=>8*Real.exp 1*((K:ℝ)*((r i:ℝ)*(U i).d))+68*Real.exp 2*((K:ℝ)*((r i:ℝ)*(U i).d))^2) atTop (𝓝 0):=by
    simpa using (hK.const_mul (8*Real.exp 1)).add ((hK.pow 2).const_mul (68*Real.exp 2))
  have hE:Tendsto (fun i=>32*Real.exp 2*(((K:ℝ)+1)*((r i:ℝ)*(U i).d))^2) atTop (𝓝 0):=by
    simpa using (hK1.pow 2).const_mul (32*Real.exp 2)
  have hRat:Tendsto (fun i=>(K:ℝ)*((r i:ℝ)/(s i:ℝ))) atTop (𝓝 0):=by simpa using hLam.const_mul (K:ℝ)
  have hu:Tendsto (fun i=>((K*r i:ℕ):ℝ)/(((r i+s i+t i-2:ℕ):ℝ)-1)) atTop (𝓝 0):=by
    apply squeeze_zero' _ _ hRat
    · exact Eventually.of_forall (fun i=>by
        have hi:=H i
        have HH:(2:ℝ)≤((r i+s i+t i-2:ℕ):ℝ):=by exact_mod_cast (show 2≤r i+s i+t i-2 by omega)
        positivity [show 0≤((r i+s i+t i-2:ℕ):ℝ)-1 by linarith])
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with i hi
      have hh:=H i
      have hs:0<(s i:ℝ):=by exact_mod_cast (show 0<s i by omega)
      have hle:(s i:ℝ)+1≤((r i+s i+t i-2:ℕ):ℝ):=by exact_mod_cast (show s i+1≤r i+s i+t i-2 by omega)
      rw [Nat.cast_mul,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hs (by linarith)) (by positivity)
  exact rigidity_deflate_coefficient_limit K _ _ _ hu hA hE

end YangEvenCuts
