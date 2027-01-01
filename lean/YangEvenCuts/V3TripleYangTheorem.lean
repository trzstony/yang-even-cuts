import YangEvenCuts.RigidityAllMaxTheorem
import YangEvenCuts.RigidityCommonFrame
import YangEvenCuts.TripleYangTheorem
import YangEvenCuts.V3RigidityAllMaxTheorem
import YangEvenCuts.V3Statements
namespace YangEvenCuts
open MeasureTheory Filter Topology
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
theorem v3Sharp_yang_triple : TripleYangV3Claim:=by
  obtain ⟨N,hN,H⟩:=v3Rigidity_all_max
  refine ⟨N,hN,?_⟩
  intro r s t hr hrs hst
  have hr0:0<r:=by omega
  obtain ⟨u,v,w,hu,hv,hw,hpos⟩:=maximizing_positive_phase r s t
  have hAbs:‖volume3 (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)‖=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):=by
    rw [hpos,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (maxVolume_pos r s t)]
  obtain ⟨e,he⟩:=H r s t hr hrs hst u v w hu hv hw hpos
  have Hmax: maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t)^2=yang r s t:=
    (rigidity_common_of_paired_embedding r s t hr0 hrs hst u v w hu hv hw hAbs e he).1
  constructor
  · intro x y z hx hy hz
    unfold IsUnit at hx hy hz
    let X:HilbertForm (2*(r+s+t)) (2*r):=WithLp.toLp 2 x
    let Y:HilbertForm (2*(r+s+t)) (2*s):=WithLp.toLp 2 y
    let Z:HilbertForm (2*(r+s+t)) (2*t):=WithLp.toLp 2 z
    have hX:‖X‖=1:=by have HH:=hilbertForm_normSq X; change ‖X‖^2=normSq x at HH; rw [hx] at HH; nlinarith [norm_nonneg X]
    have hY:‖Y‖=1:=by have HH:=hilbertForm_normSq Y; change ‖Y‖^2=normSq y at HH; rw [hy] at HH; nlinarith [norm_nonneg Y]
    have hZ:‖Z‖=1:=by have HH:=hilbertForm_normSq Z; change ‖Z‖^2=normSq z at HH; rw [hz] at HH; nlinarith [norm_nonneg Z]
    have Hb:=maxVolume_upper (by omega :2*r≤2*(r+s+t)) (by omega :2*s≤2*(r+s+t)) (by omega :2*t≤2*(r+s+t)) X Y Z hX hY hZ
    unfold fullVolumeAbs at Hb
    change ‖fullVolume (gradeEmbed x) (gradeEmbed y) (gradeEmbed z)‖≤_ at Hb
    rw [←volume3_fullVolume] at Hb
    have Hbound:‖volume3 x y z‖^2≤yang r s t:=(pow_le_pow_left₀ (norm_nonneg _) Hb 2).trans_eq Hmax
    refine ⟨Hbound,?_⟩
    constructor
    · intro heq
      have Habs:‖volume3 (WithLp.ofLp X) (WithLp.ofLp Y) (WithLp.ofLp Z)‖=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):=by
        change ‖volume3 x y z‖=_
        nlinarith [norm_nonneg (volume3 x y z),maxVolume_pos r s t]
      obtain ⟨a,ha,hphase⟩:=rigidity_phase_form r s t X Y Z Habs
      have haX:‖a • X‖=1:=by rw [norm_smul,ha,hX,one_mul]
      obtain ⟨f,hf⟩:=H r s t hr hrs hst (a • X) Y Z haX hY hZ hphase
      have Habs':‖volume3 (WithLp.ofLp (a • X)) (WithLp.ofLp Y) (WithLp.ofLp Z)‖=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):=by
        rw [hphase,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (maxVolume_pos r s t)]
      have HC:CommonFrame (WithLp.ofLp (a • X)) (WithLp.ofLp Y) (WithLp.ofLp Z):=
        (rigidity_common_of_paired_embedding r s t hr0 hrs hst (a • X) Y Z haX hY hZ Habs' f hf).2
      exact rigidity_common_unphase r s t X Y Z a ha HC
    · exact rigidity_CommonFrame_value r s t x y z
  · exact flat_attainment r s t

#print axioms v3Sharp_yang_triple

end YangEvenCuts
