import YangEvenCuts.RigiditySequenceLimits
import YangEvenCuts.RigidityDeficitRate
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000

theorem rigidity_phase_align_dual (r s t:ℕ) (X Y Z:PlaneFock (r+s+t))
    (hz:sectorGradeSupport t Z) (hz1:‖Z‖=1)
    (H:‖fullVolume X Y Z‖=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t)):
    ∃ ζ:ℂ,‖ζ‖=1∧sectorGradeSupport (r+s) (ζ • rigidityDual Z)∧‖ζ • rigidityDual Z‖=1∧
      Inner.inner ℂ (ζ • rigidityDual Z) (wedgeFock X Y)=(maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t):ℂ):=by
  let a:=fullVolume X Y Z
  have ha:0<‖a‖:=by unfold a; rw [H]; exact maxVolume_pos r s t
  let ζ:=a/(‖a‖:ℂ)
  have hζ:‖ζ‖=1:=by unfold ζ; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.le,div_self ha.ne']
  refine ⟨ζ,hζ,rigidityGrade_smul _ _ _ (rigidityDual_grade Z (r+s) t rfl hz),by rw [norm_smul,hζ,rigidityDual_norm,hz1,one_mul],?_⟩
  rw [inner_smul_left,rigidityDual_volume]
  change star (a/(‖a‖:ℂ))*a=_
  rw [Complex.star_def,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,mul_comm (starRingEnd ℂ a),Complex.mul_conj',pow_two,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr ha.ne'),show ‖a‖=maxVolume (2*(r+s+t)) (2*r) (2*s) (2*t) from H]

structure RigiditySeparatedData (r s t:ℕ) (η:ℝ) (U:RigidityBadDatum r s t η) where
  P : PlaneFock (r+s+t)
  z : PlaneFock (r+s+t)
  a : ℝ
  ζ : ℂ
  hζ : ‖ζ‖=1
  hzEq : z=ζ • rigidityDual U.Z
  hP : sectorPairedSupport r P
  hP1 : ‖P‖=1
  hzg : sectorGradeSupport (r+s) z
  hz1 : ‖z‖=1
  ha : 1/2≤a
  ha1 : a≤1
  hsq : a^2+‖rigidityOff U.X‖^2=1
  hxEq : U.X=(a:ℂ) • P+rigidityOff U.X
  hmax : Real.sqrt (yang r s t)≤(Inner.inner ℂ z (wedgeFock ((a:ℂ) • P+rigidityOff U.X) U.Y)).re

theorem rigidity_make_separated_data {r s t:ℕ} {η:ℝ} (U:RigidityBadDatum r s t η)
    (hη:η≤1/2):Nonempty (RigiditySeparatedData r s t η U):=by
  obtain ⟨P,a,hP,hP1,ha,ha1,hsq,hxeq⟩:=rigidity_normalized_split r U.X U.hx U.hx1 (U.hOff.trans hη)
  obtain ⟨ζ,hζ,hzg,hz1,hinner⟩:=rigidity_phase_align_dual r s t U.X U.Y U.Z U.hz U.hz1 U.hvol
  refine ⟨⟨P,ζ • rigidityDual U.Z,a,ζ,hζ,rfl,hP,hP1,hzg,hz1,ha,ha1,hsq,hxeq,?_⟩⟩
  rw [←hxeq,hinner,Complex.ofReal_re]
  apply le_of_sq_le_sq _ (maxVolume_nonneg (by omega) (by omega) (by omega))
  rw [Real.sq_sqrt (yang_pos _ _ _).le]
  exact maxVolume_yang_lower r s t

noncomputable def RigiditySeparatedData.Δ {r s t:ℕ} {η:ℝ} {U:RigidityBadDatum r s t η}
    (V:RigiditySeparatedData r s t η U):ℝ:=1-(Inner.inner ℂ V.z (wedgeFock V.P U.Y)).re/Real.sqrt (yang r s t)

theorem rigidity_separated_data_delta {r s t:ℕ} {η:ℝ} {U:RigidityBadDatum r s t η}
    (V:RigiditySeparatedData r s t η U):0≤V.Δ∧V.Δ≤4*η:=by
  have H:=rigidity_deficit_rate r s t rfl V.P (rigidityOff U.X) U.Y V.z V.hP (rigidityOff_support r U.X U.hx)
    U.hy V.hzg V.hP1 U.hy1 V.hz1 V.a V.ha V.ha1 V.hsq V.hmax U.hρ
  exact ⟨H.1,H.2.trans (mul_le_mul_of_nonneg_left U.hOff (by norm_num))⟩

end YangEvenCuts
