import YangEvenCuts.TransportVolumeBound
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d k k' l m m':ℕ}
local notation "H" => Reused.Fk (Fin d)

theorem transport_wedge_sub_left (a b y:H):wedgeFock (a-b) y=wedgeFock a y-wedgeFock b y:=(wedgeFockLeft y).map_sub a b

theorem transport_wedge_sub_right (a b y:H):wedgeFock a (b-y)=wedgeFock a b-wedgeFock a y:=(wedgeFockRight a).map_sub b y

theorem transport_volume_sub_first (a b y z:H):
    fullVolume (a-b) y z=fullVolume a y z-fullVolume b y z:=by
  simp only [transport_fullVolume_wedge,transport_wedge_sub_left,PiLp.sub_apply]

theorem transport_volume_sub_third (a y b c:H):
    fullVolume a y (b-c)=fullVolume a y b-fullVolume a y c:=by
  simp only [transport_fullVolume_wedge,transport_wedge_sub_right,PiLp.sub_apply]

theorem transport_volume_smul_first (α:ℂ) (a y z:H):
    fullVolume (α • a) y z=α*fullVolume a y z:=by
  simpa using transport_fullVolume_smul α 1 1 a y z

theorem transport_volume_smul_third (α:ℂ) (a y z:H):
    fullVolume a y (α • z)=α*fullVolume a y z:=by
  simpa using transport_fullVolume_smul 1 1 α a y z

theorem transport_volume_exchange_bound
    (hk:k≤d) (hk':k'≤d) (hl:l≤d) (hm:m≤d) (hm':m'≤d)
    (a b y c z La Lz:H) (α β D D' ρ e₁ e₃:ℝ)
    (hα:0<α) (hβ:0<β) (hD:0<D) (hD':0<D') (hρ:0≤ρ) (he₁:0≤e₁) (he₃:0≤e₃)
    (hscale:α*D'=β*D)
    (hmax:maxVolume d k l m≤ρ*D) (hmax':maxVolume d k' l m'≤ρ*D')
    (ha:gradeProject d k a=a) (hb:gradeProject d k' b=b)
    (hy:gradeProject d l y=y) (hc:gradeProject d m c=c) (hz:gradeProject d m' z=z)
    (hLa:gradeProject d k' La=La) (hLz:gradeProject d m Lz=Lz)
    (hn_a:‖a‖≤2) (hn_y:‖y‖≤1) (hn_z:‖z‖≤1)
    (hex:fullVolume La y z=fullVolume a y Lz)
    (herr₁:‖La-(α:ℂ) • b‖≤e₁) (herr₃:‖Lz-(β:ℂ) • c‖≤e₃):
    ‖fullVolume b y z/(D':ℂ)-fullVolume a y c/(D:ℂ)‖≤ρ*(e₁/α+2*e₃/β):=by
  have hres₁:gradeProject d k' (La-(α:ℂ) • b)=La-(α:ℂ) • b:=by rw [map_sub,map_smul,hLa,hb]
  have hres₃:gradeProject d m (Lz-(β:ℂ) • c)=Lz-(β:ℂ) • c:=by rw [map_sub,map_smul,hLz,hc]
  have h₁:=transport_volume_grade_bound hk' hl hm' _ _ _ hres₁ hy hz
  have h₃:=transport_volume_grade_bound hk hl hm _ _ _ ha hy hres₃
  have h₁':‖fullVolume (La-(α:ℂ) • b) y z‖≤ρ*D'*e₁:=by
    apply h₁.trans
    calc
      _≤ρ*D'*e₁*1*1:=by gcongr
      _=_:=by ring
  have h₃':‖fullVolume a y (Lz-(β:ℂ) • c)‖≤ρ*D*2*e₃:=by
    apply h₃.trans
    calc
      _≤ρ*D*2*1*e₃:=by gcongr
      _=_:=by ring
  have h₁₀:‖fullVolume (La-(α:ℂ) • b) y z/((α*D':ℝ):ℂ)‖≤ρ*(e₁/α):=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hα hD')]
    apply (div_le_div_of_nonneg_right h₁' (mul_nonneg hα.le hD'.le)).trans
    field_simp
    <;> ring_nf <;> rfl
  have h₃₀:‖fullVolume a y (Lz-(β:ℂ) • c)/((β*D:ℝ):ℂ)‖≤ρ*(2*e₃/β):=by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hβ hD)]
    apply (div_le_div_of_nonneg_right h₃' (mul_nonneg hβ.le hD.le)).trans
    field_simp
    <;> ring_nf <;> rfl
  have he:fullVolume b y z/(D':ℂ)-fullVolume a y c/(D:ℂ)=
      fullVolume a y (Lz-(β:ℂ) • c)/((β*D:ℝ):ℂ)-
      fullVolume (La-(α:ℂ) • b) y z/((α*D':ℝ):ℂ):=by
    rw [transport_volume_sub_first,transport_volume_sub_third,transport_volume_smul_first,transport_volume_smul_third,hex]
    have hscale':(α:ℂ)*(D':ℂ)=(β:ℂ)*(D:ℂ):=by exact_mod_cast hscale
    push_cast
    rw [sub_div,sub_div,←hscale']
    have hA:(α:ℂ)≠0:=by exact_mod_cast hα.ne'
    have hB:(β:ℂ)≠0:=by exact_mod_cast hβ.ne'
    have hD0:(D:ℂ)≠0:=by exact_mod_cast hD.ne'
    have hD1:(D':ℂ)≠0:=by exact_mod_cast hD'.ne'
    have he₁:(α:ℂ)*fullVolume b y z/((α:ℂ)*(D':ℂ))=fullVolume b y z/(D':ℂ):=by field_simp
    have he₃:(β:ℂ)*fullVolume a y c/((α:ℂ)*(D':ℂ))=fullVolume a y c/(D:ℂ):=by rw [hscale']; field_simp
    rw [he₁,he₃]
    ring
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith [add_le_add h₁₀ h₃₀])
end
end YangEvenCuts
