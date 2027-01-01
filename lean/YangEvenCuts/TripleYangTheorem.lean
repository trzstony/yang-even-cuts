import YangEvenCuts.RigidityAllMaxTheorem
import YangEvenCuts.RigidityCommonFrame
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 1000000

theorem rigidity_common_of_paired_embedding (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t)
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t))
    (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (hvol:‖volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)‖=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t))
    (e:Frame (2*(r+s+t))) (he:rigidityOff (frameExteriorMap (inverseModeFrame e) (gradeEmbed (WithLp.ofLp x)))=0):
    maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t)^2=yang r s t ∧
      CommonFrame (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z):=by
  have hgrade (p:ℕ) (u:Form (2*(r+s+t)) (2*p)):sectorGradeSupport p (gradeEmbed u):=by
    intro S hS
    by_contra H
    exact hS (gradeEmbed_support u S H)
  have H:=rigidity_paired_max_common r s t hr hrs hst e (gradeEmbed (WithLp.ofLp x)) (gradeEmbed (WithLp.ofLp y)) (gradeEmbed (WithLp.ofLp z))
    (hgrade _ _) (hgrade _ _) (hgrade _ _) (physicalSlot_norm x y z hx hy hz 0) (physicalSlot_norm x y z hx hy hz 1)
    (physicalSlot_norm x y z hx hy hz 2) (by rwa [←volume3_fullVolume]) he
  obtain ⟨Hmax,f,a,b,c,ha,hb,hc,hX,hY,hZ⟩:=H
  refine ⟨Hmax,f,a,b,c,ha,hb,hc,rigidityFlatPower_pos f r (by omega),rigidityFlatPower_pos f s (by omega),rigidityFlatPower_pos f t (by omega),?_,?_,?_⟩
  · rw [←gradeEmbed_smul] at hX
    exact fun I=> congrFun (gradeEmbed_injective hX) I
  · rw [←gradeEmbed_smul] at hY
    exact fun I=> congrFun (gradeEmbed_injective hY) I
  · rw [←gradeEmbed_smul] at hZ
    exact fun I=> congrFun (gradeEmbed_injective hZ) I

theorem rigidity_phase_form (r s t:ℕ)
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t))
    (hvol:‖volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)‖=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t)):
    ∃ a:ℂ,‖a‖=1∧volume3 (WithLp.ofLp (a • x)) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ):=by
  let q:=volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)
  have hq0:0<‖q‖:=by unfold q; rw [hvol]; exact maxVolume_pos r s t
  let a:ℂ:=star q/(‖q‖:ℂ)
  have ha:‖a‖=1:=by unfold a; rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq0,div_self hq0.ne']
  refine ⟨a,ha,?_⟩
  rw [WithLp.ofLp_smul,volume3_smul₁]
  change a*q=_
  unfold a
  rw [div_mul_eq_mul_div,mul_comm (star q),Complex.star_def,Complex.mul_conj',pow_two,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hq0.ne'),show ‖q‖=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t) from hvol]

theorem rigidity_common_unphase (r s t:ℕ)
    (x:HilbertForm (2*(r+s+t)) (2*r)) (y:HilbertForm (2*(r+s+t)) (2*s)) (z:HilbertForm (2*(r+s+t)) (2*t))
    (a:ℂ) (ha:‖a‖=1)
    (H:CommonFrame (WithLp.ofLp (a • x)) (WithLp.ofLp y) (WithLp.ofLp z)):
    CommonFrame (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z):=by
  obtain ⟨e,b,c,d,hb,hc,hd,hpr,hps,hpt,hX,hY,hZ⟩:=H
  have ha0:a≠0:=by intro H; rw [H,norm_zero] at ha; norm_num at ha
  refine ⟨e,a⁻¹*b,c,d,by rw [norm_mul,norm_inv,ha,hb]; norm_num,hc,hd,hpr,hps,hpt,?_,hY,hZ⟩
  intro I
  have H1:=hX I
  change a*(WithLp.ofLp x I)=b*Q (flatTwoForm e) r I at H1
  apply mul_left_cancel₀ ha0
  rw [H1,←mul_assoc,←mul_assoc,mul_inv_cancel₀ ha0,one_mul]

theorem sharp_yang_triple : TripleYangClaim:=by
  intro C hC
  obtain ⟨N,hN,H⟩:=rigidity_all_max C hC
  refine ⟨N,hN,?_⟩
  intro r s t hr hrs hst hC
  have hr0:0<r:=by omega
  obtain ⟨u,v,w,hu,hv,hw,hpos⟩:=maximizing_positive_phase r s t
  have hAbs:‖volume3 (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)‖=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):=by
    rw [hpos,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (maxVolume_pos r s t)]
  obtain ⟨e,he⟩:=H r s t hr hrs hst hC u v w hu hv hw hpos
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
      obtain ⟨f,hf⟩:=H r s t hr hrs hst hC (a • X) Y Z haX hY hZ hphase
      have Habs':‖volume3 (WithLp.ofLp (a • X)) (WithLp.ofLp Y) (WithLp.ofLp Z)‖=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):=by
        rw [hphase,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (maxVolume_pos r s t)]
      have HC:CommonFrame (WithLp.ofLp (a • X)) (WithLp.ofLp Y) (WithLp.ofLp Z):=
        (rigidity_common_of_paired_embedding r s t hr0 hrs hst (a • X) Y Z haX hY hZ Habs' f hf).2
      exact rigidity_common_unphase r s t X Y Z a ha HC
    · exact rigidity_CommonFrame_value r s t x y z
  · exact flat_attainment r s t

#print axioms sharp_yang_triple

end YangEvenCuts
