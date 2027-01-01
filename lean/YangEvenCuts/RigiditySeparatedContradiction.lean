import YangEvenCuts.RigiditySingleAssembly
import YangEvenCuts.RigidityZeroLoss
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

noncomputable def rigiditySeparatedCoefficient (A c errY errZ:ℝ):ℝ:=
  3*Real.sqrt (768*Real.exp 3)*Real.sqrt (6*A)*c+Real.sqrt (768*Real.exp 3)*Real.sqrt (4*A)*c+
    3*Real.sqrt (2304*Real.exp 3)*errY+Real.sqrt (1536*Real.exp 3)*errZ

theorem rigidity_separated_contradiction (r s t q m L:ℕ) (hn:n=r+s+t) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (hq:q≤s) (hqt:q≤t) (hhalf:s≤2*(s-q)) (hord:q+r≤s-q) (hm:r+s<m)
    (X Q E y y' z z':PlaneFock n) (hX:sectorPairedSupport r X) (hQ:sectorPairedSupport q Q)
    (he:sectorGradeSupport r E) (hy:sectorGradeSupport s y) (hy':sectorGradeSupport (s-q) y') (hz:sectorGradeSupport (r+s) z) (hz':sectorGradeSupport (q+r+s) z')
    (hX1:‖X‖=1) (hy1:‖y‖=1) (hz1:‖z‖=1) (hy'1:‖y'‖=1) (hz'1:‖z'‖=1)
    (hoff:∀ I:Finset (Fin n),E (pairCoords I)=0) (hE:0<‖E‖)
    (a:ℝ) (ha:1/2≤a) (ha1:a≤1) (hsq:a^2+‖E‖^2=1)
    (Hmax:Real.sqrt (yang r s t)≤(Inner.inner ℂ z (wedgeFock ((a:ℂ) • X+E) y)).re)
    (η A c errY errZ:ℝ) (hη:0≤η) (hA:0≤A) (hc:0≤c) (hrq:((r+q:ℕ):ℝ)≤A*(r:ℝ))
    (hdef:‖wedgeFock Q (rigidityIndex 1 E)‖≤c*Real.sqrt (yang q r (s-q+t))*‖E‖)
    (herrY:‖y-rigidityExtMap Q (Real.sqrt (yang q (s-q) (r+t))) y'‖≤errY)
    (herrZ:‖z-star (rigidityExtMap Q (Real.sqrt (yang q (r+s) (t-q)))) z'‖≤errZ)
    (hL:(r:ℝ)/(s:ℝ)*(L:ℝ)≤η) (hw:0<min 1 ((r:ℝ)/(s:ℝ)*(L:ℝ)))
    (hsat:(r:ℝ)/(s:ℝ)*((L:ℝ)+1)≤1)
    (hξ:Real.sqrt (768*Real.exp 3)*Real.sqrt (η+2*((r:ℝ)/(s:ℝ)))≤1/4)
    (Hsmall:
      let Δ:=1-(Inner.inner ℂ z (wedgeFock X y)).re/Real.sqrt (yang r s t)
      let C:=Real.sqrt (768*Real.exp 3)
      let ξ:=C*Real.sqrt (η+2*((r:ℝ)/(s:ℝ)))
      (maxVolume (2*n) (2*r) (2*s) (2*t)/Real.sqrt (yang r s t))*9*Real.sqrt Δ/(min 1 ((r:ℝ)/(s:ℝ)*(L:ℝ)))+
      60*ξ*max 1 (2*C)+rigiditySeparatedCoefficient A c errY errZ*Real.sqrt 18≤1/2):
    False:=by
  let Δ:=1-(Inner.inner ℂ z (wedgeFock X y)).re/Real.sqrt (yang r s t)
  let C:=Real.sqrt (768*Real.exp 3)
  let ξ:=C*Real.sqrt (η+2*((r:ℝ)/(s:ℝ)))
  let ρ:=maxVolume (2*n) (2*r) (2*s) (2*t)/Real.sqrt (yang r s t)
  let w:=min 1 ((r:ℝ)/(s:ℝ)*(L:ℝ))
  have hΔ:0<Δ:=rigidity_zero_loss_contradiction r s t m hn hr hrs hst hm X E y z hX he hy hz hX1 hy1 hz1 hoff hE a (by linarith) ha1 hsq Hmax
  have Hneed:=rigidity_separated_need_physical r s t hn X E y z hX he hy hz hX1 hy1 hz1 a (by linarith) ha1 hsq Hmax
  have HL:=rigidity_weighted_loss_physical r s t m hn hr hrs hst hm X y z hX hy hz hX1 hy1 hz1
  dsimp only at HL
  have HS:=rigidity_single_assembly r s t q m L hn hr (by omega) hq hqt hhalf hord hst hm hsat Q E y y' z z' hQ he hy hy' hz hz' hy'1 hz'1 A c errY errZ hA hc hrq hdef herrY herrZ Δ hΔ.le HL
  have HU:=rigidity_separated_upper_with_one r s t m L hn hr hrs hst hm E y z he hy hz hy1 hz1 hoff Δ η hΔ.le hη hL hw hξ HL
  dsimp only at HU Hneed
  change _≤rigiditySeparatedCoefficient A c errY errZ*‖E‖*Real.sqrt (18*Δ) at HS
  rw [Real.sqrt_mul (by norm_num :0≤(18:ℝ))] at HS
  have Hbound:=HU.trans (add_le_add (add_le_add (le_refl _) HS) (le_refl _))
  have Hbound':‖Inner.inner ℂ z (wedgeFock E y)‖/Real.sqrt (yang r s t)≤
      (ρ*9*Real.sqrt Δ/w+60*ξ*max 1 (2*C)+rigiditySeparatedCoefficient A c errY errZ*Real.sqrt 18)*(‖E‖*Real.sqrt Δ):=by
    refine Hbound.trans_eq ?_
    have Hsq:=Real.sq_sqrt hΔ.le
    change ρ*‖E‖*(9*Δ/w)+_+60*ξ*max 1 (2*C)*‖E‖*Real.sqrt Δ=_
    nth_rw 1 [←Hsq]
    ring
  have HB:=Hbound'.trans (mul_le_mul_of_nonneg_right Hsmall (by positivity))
  exact rigidity_need_contradiction a ‖E‖ Δ _ ha hE hΔ.le Hneed.2 (HB.trans_eq (by ring))

end YangEvenCuts
