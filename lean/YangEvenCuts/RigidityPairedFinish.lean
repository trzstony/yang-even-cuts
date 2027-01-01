import YangEvenCuts.RigidityCoordinateData
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000

theorem rigidity_paired_max_common (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (e:Frame (2*(r+s+t))) (x y z:PlaneFock (r+s+t))
    (hx:sectorGradeSupport r x) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport t z)
    (hx1:‖x‖=1) (hy1:‖y‖=1) (hz1:‖z‖=1)
    (hvol:‖fullVolume x y z‖=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t))
    (hpaired:rigidityOff (frameExteriorMap (inverseModeFrame e) x)=0):
    maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t)^2=yang r s t ∧
      ∃ (f:Frame (2*(r+s+t))) (a b c:ℂ),‖a‖=1∧‖b‖=1∧‖c‖=1∧
      x=a • gradeEmbed (Q (flatTwoForm f) r)∧y=b • gradeEmbed (Q (flatTwoForm f) s)∧
      z=c • gradeEmbed (Q (flatTwoForm f) t):=by
  let X:=frameExteriorMap (inverseModeFrame e) x
  let Y:=frameExteriorMap (inverseModeFrame e) y
  let Z:=frameExteriorMap (inverseModeFrame e) z
  have hXg:=rigidityFrame_grade r (inverseModeFrame e) x hx
  have hYg:=rigidityFrame_grade s (inverseModeFrame e) y hy
  have hZg:=rigidityFrame_grade t (inverseModeFrame e) z hz
  have hX:‖X‖=1:=by unfold X; rw [frameExteriorMap_norm,hx1]
  have hY:‖Y‖=1:=by unfold Y; rw [frameExteriorMap_norm,hy1]
  have hZ:‖Z‖=1:=by unfold Z; rw [frameExteriorMap_norm,hz1]
  have Hvol:‖fullVolume X Y Z‖=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):=by
    unfold X Y Z
    rw [rigidityFrame_volume r s t rfl (inverseModeFrame e) x y z hx hy hz,hvol]
  have Hp:sectorPairedSupport r X:=by
    have H:rigidityPaired X=X:=by change X-rigidityPaired X=0 at hpaired; exact (sub_eq_zero.mp hpaired).symm
    rw [←H]
    exact rigidityPaired_support r X hXg
  have Hupper:=sector_paired_arbitrary r s t rfl X Y Hp hYg
  rw [hX,hY,one_pow,mul_one,mul_one] at Hupper
  have Hpair:=fullVolume_pair_bound X Y Z
  rw [hZ,mul_one] at Hpair
  have H2:=pow_le_pow_left₀ (norm_nonneg _) Hpair 2
  have H3:‖fullVolume X Y Z‖^2≤yang r s t:=H2.trans Hupper
  rw [Hvol] at H3
  have H4:=maxVolume_yang_lower r s t
  unfold maximalVolumeSq at H4
  have Heq:=le_antisymm H3 H4
  refine ⟨Heq,?_⟩
  obtain ⟨f,a,b,c,ha,hb,hc,hXX,hYY,hZZ⟩:=sector_triple_common r s t rfl hr (by omega) (by omega) X Y Z hX hY hZ Hp hYg hZg (by rwa [Hvol])
  exact ⟨rigidityFrameCompose e f,a,b,c,ha,hb,hc,rigidityFrame_common r s t e f x y z a b c hXX hYY hZZ⟩

end YangEvenCuts
