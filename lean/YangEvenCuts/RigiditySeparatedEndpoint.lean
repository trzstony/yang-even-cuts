import YangEvenCuts.RigidityStringBridge
import YangEvenCuts.RigiditySeparatedCutoff
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_separated_endpoint (r s t K:ℕ) (hn:n=r+s+t) (hn6:6≤n) (hr:0<r) (hs:4≤s)
    (hK:0<K) (hst:s≤t) (hord:(2*K+1)*r≤s)
    (hsmall:((r+K*r+1:ℕ):ℝ)*8/(s:ℝ)≤1)
    (w:Fin n→ℝ) (hw:∀ i,0≤w i) (hws:∑ i,w i=1) (hv:IsUnit (inversePairForm (fun i=>Real.sqrt (w i))))
    (X E y z:PlaneFock n) (hX:sectorPairedSupport r X) (he:sectorGradeSupport r E) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z)
    (hX1:‖X‖=1) (hy1:‖y‖=1) (hz1:‖z‖=1) (hoff:∀ I:Finset (Fin n),E (pairCoords I)=0) (hE:0<‖E‖)
    (a:ℝ) (ha:1/2≤a) (ha1:a≤1) (hsq:a^2+‖E‖^2=1)
    (Hmax:Real.sqrt (yang r s t)≤(Inner.inner ℂ z (wedgeFock ((a:ℂ) • X+E) y)).re)
    (htan:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (w i))) (r-1)) (gradeEmbed u)) (rigidityIndex 1 E)=0)
    (d:ℝ) (hd:d=Real.sqrt (subsetDeviation Finset.univ (1/(n:ℝ)) w)) (hdsmall:d≤1/8)
    (hkδ:4*((K*r:ℕ):ℝ)*d≤1)
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1/2) (hεK:ε≤1/((K:ℝ)+1))
    (hδ:32*Real.exp 2*((r-1+K*r:ℕ):ℝ)^2*d^2≤ε)
    (hα:8*Real.exp 1*((K*r:ℕ):ℝ)*d+68*Real.exp 2*((K*r:ℕ):ℝ)^2*d^2≤1)
    (hqn:((K*r:ℕ):ℝ)≤((n-2:ℕ):ℝ)-1)
    (e:ℝ) (he0:0≤e) (he1:e≤1/2)
    (hTn:1-e≤‖stringMap (inversePairForm (fun i=>Real.sqrt (w i))) s r y‖^2)
    (hTz:1-e≤‖Inner.inner ℂ z (stringMap (inversePairForm (fun i=>Real.sqrt (w i))) s r y)‖)
    (hesmall:(2*Real.exp 1*((K:ℝ)+1)+1)*e<1)
    (hqpower:0<normSq (twoPower (inversePairForm (fun i=>Real.sqrt (w i))) (K*r)))
    (Hsmall:
      let Δ:=1-(Inner.inner ℂ z (wedgeFock X y)).re/Real.sqrt (yang r s t)
      let lam:ℝ:=(r:ℝ)/(s:ℝ)
      let η:=Real.sqrt (Real.sqrt Δ)+Real.sqrt lam
      let C:=Real.sqrt (768*Real.exp 3)
      let ξ:=C*Real.sqrt (η+2*lam)
      let A:ℝ:=(K:ℝ)+1
      let v:=inversePairForm (fun i=>Real.sqrt (w i))
      let Le:=2*Real.exp 1*A*e
      let errY:=Real.sqrt (2*Le)+Real.sqrt (2*e)+|1/stringC v (K*r)-1|
      let errZ:=Real.sqrt (2*(Le+e))+Real.sqrt (2*e)+|1/stringC v (K*r)-1|
      lam≤1/4 ∧ η+lam≤1 ∧ ξ≤1/4 ∧
        (maxVolume (2*n) (2*r) (2*s) (2*t)/Real.sqrt (yang r s t))*18*Real.sqrt (Real.sqrt Δ)+
        60*ξ*max 1 (2*C)+rigiditySeparatedCoefficient A (6/A) errY errZ*Real.sqrt 18≤1/2):
    False:=by
  let q:=K*r
  let Δ:=1-(Inner.inner ℂ z (wedgeFock X y)).re/Real.sqrt (yang r s t)
  let lam:ℝ:=(r:ℝ)/(s:ℝ)
  let η:=Real.sqrt (Real.sqrt Δ)+Real.sqrt lam
  let L:=⌊η/lam⌋₊
  let C:=Real.sqrt (768*Real.exp 3)
  let ξ:=C*Real.sqrt (η+2*lam)
  let A:ℝ:=(K:ℝ)+1
  let v:=inversePairForm (fun i=>Real.sqrt (w i))
  let Le:=2*Real.exp 1*A*e
  let errY:=Real.sqrt (2*Le)+Real.sqrt (2*e)+|1/stringC v q-1|
  let errZ:=Real.sqrt (2*(Le+e))+Real.sqrt (2*e)+|1/stringC v q-1|
  have hord':q+r≤s-q:=by
    have H:(2*K+1)*r=2*q+r:=by unfold q; ring
    rw [H] at hord
    omega
  have hq0:q≤s:=by
    have H:(2*K+1)*r=2*q+r:=by unfold q; ring
    rw [H] at hord
    omega
  have hhalf:s≤2*(s-q):=by
    have H:(2*K+1)*r=2*q+r:=by unfold q; ring
    rw [H] at hord
    omega
  have hfloor:(s:ℝ)/2≤((s-q:ℕ):ℝ):=by
    have H:(s:ℝ)≤2*((s-q:ℕ):ℝ):=by exact_mod_cast hhalf
    linarith
  have hceil:(s:ℝ)/2≤(n:ℝ)-((s+r+q:ℕ):ℝ):=by
    have H:s-q≤t-q:=by omega
    have H':((s-q:ℕ):ℝ)≤((t-q:ℕ):ℝ):=by exact_mod_cast H
    have H'':((t-q:ℕ):ℝ)=(n:ℝ)-((s+r+q:ℕ):ℝ):=by
      push_cast [Nat.cast_sub (show q≤t by omega)]
      have HN:(n:ℝ)=(r:ℝ)+s+t:=by exact_mod_cast hn
      linarith
    linarith
  have hΔ:0<Δ:=rigidity_zero_loss_contradiction r s t (n+1) hn hr (by omega) hst (by omega) X E y z hX he hy hz hX1 hy1 hz1 hoff hE a (by linarith) ha1 hsq Hmax
  have hlam:0<lam:=by unfold lam; positivity
  try dsimp only at Hsmall
  obtain ⟨hL1,hL2,hL3,hL4,hL5⟩:=rigidity_cutoff lam Δ hlam Hsmall.1 hΔ Hsmall.2.1
  try dsimp only at hL1 hL2 hL3 hL4 hL5
  obtain ⟨⟨y',hy',hy'1,hyerr⟩,⟨z',hz',hz'1,hzerr⟩⟩:=rigidity_extend_short r s t K hn hr hs hq0 hfloor hceil hsmall w hv y z hy hy1 hz1 e he0 he1 hTn hTz hesmall hqpower
  have Hdef:=rigidity_deflate_rate r s t K hn hn6 hr hK hq0 (by omega) hqn w hw hws (rigidityIndex 1 E) (rigidityIndex_grade r 1 E he) (rigidityIndex_singles 1 E) htan d hd hdsmall hkδ ε hε hε1 hεK hδ hα
  have Hdef':‖wedgeFock (subsetQ w q) (rigidityIndex 1 E)‖≤(6/A)*Real.sqrt (yang q r (s-q+t))*‖E‖:=
    Hdef.trans (mul_le_mul_of_nonneg_left (rigidityIndex_norm_le r 1 E he) (by positivity))
  have hrq:((r+q:ℕ):ℝ)≤A*(r:ℝ):=by unfold q A; push_cast; ring_nf; rfl
  apply rigidity_separated_contradiction r s t q (n+1) L hn hr (by omega) hst hq0 (by omega) hhalf hord' (by omega)
      X (subsetQ w q) E y y' z z' hX (rigiditySubsetQ_paired w q) he hy hy' hz hz' hX1 hy1 hz1 hy'1 hz'1 hoff hE a ha ha1 hsq Hmax
      η A (6/A) errY errZ (by unfold η; positivity) (by unfold A; positivity) (by unfold A; positivity)
      hrq Hdef' hyerr hzerr hL2 hL4 hL3 Hsmall.2.2.1
  try dsimp only
  have hρ:0≤maxVolume (2*n) (2*r) (2*s) (2*t)/Real.sqrt (yang r s t):=
    div_nonneg (maxVolume_nonneg (by omega) (by omega) (by omega)) (Real.sqrt_nonneg _)
  have H1:=mul_le_mul_of_nonneg_left hL5 (show 0≤(maxVolume (2*n) (2*r) (2*s) (2*t)/Real.sqrt (yang r s t))*9 by positivity)
  have H2:(maxVolume (2*n) (2*r) (2*s) (2*t)/Real.sqrt (yang r s t))*9*(Real.sqrt Δ/min 1 (lam*(L:ℝ)))≤
      (maxVolume (2*n) (2*r) (2*s) (2*t)/Real.sqrt (yang r s t))*18*Real.sqrt (Real.sqrt Δ):=H1.trans_eq (by ring)
  change (maxVolume (2*n) (2*r) (2*s) (2*t)/Real.sqrt (yang r s t))*9*Real.sqrt Δ/min 1 (lam*(L:ℝ))+60*ξ*max 1 (2*C)+rigiditySeparatedCoefficient A (6/A) errY errZ*Real.sqrt 18≤1/2
  rw [mul_div_assoc]
  have H3:=Hsmall.2.2.2
  change (maxVolume (2*n) (2*r) (2*s) (2*t)/Real.sqrt (yang r s t))*18*Real.sqrt (Real.sqrt Δ)+60*ξ*max 1 (2*C)+rigiditySeparatedCoefficient A (6/A) errY errZ*Real.sqrt 18≤1/2 at H3
  linarith only [H2,H3]

end YangEvenCuts
