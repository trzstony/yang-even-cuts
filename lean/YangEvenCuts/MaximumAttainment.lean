import YangEvenCuts.MaximumSymmetry
import YangEvenCuts.FlatAttainment

/-! The manuscript's exact maximizing triple, with positive real phase.
Flat Yang attainment proves F > 0 before the Hessian is normalized. -/
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable (r s t:ℕ)
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)

theorem maxVolume_yang_lower :
    yang r s t≤maximalVolumeSq d (2*r) (2*s) (2*t) := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := flat_attainment r s t
  let u:X := WithLp.toLp 2 x
  let v:Y := WithLp.toLp 2 y
  let w:Z := WithLp.toLp 2 z
  have hu : ‖u‖=1 := by
    have hh : ‖u‖^2=1 := hilbertForm_normSq u |>.trans hx
    nlinarith [norm_nonneg u]
  have hv : ‖v‖=1 := by
    have hh : ‖v‖^2=1 := hilbertForm_normSq v |>.trans hy
    nlinarith [norm_nonneg v]
  have hw : ‖w‖=1 := by
    have hh : ‖w‖^2=1 := hilbertForm_normSq w |>.trans hz
    nlinarith [norm_nonneg w]
  have hh := maxVolume_upper (by omega : 2*r≤d) (by omega : 2*s≤d) (by omega : 2*t≤d) u v w hu hv hw
  have ha : fullVolumeAbs (u,v,w)=‖volume3 x y z‖ := by
    unfold fullVolumeAbs
    change ‖fullVolume (gradeEmbed x) (gradeEmbed y) (gradeEmbed z)‖=_
    rw [← volume3_fullVolume]
  rw [ha] at hh
  exact he ▸ pow_le_pow_left₀ (norm_nonneg _) hh 2

theorem maxVolume_pos : 0<maxVolume d (2*r) (2*s) (2*t) := by
  have h := maxVolume_yang_lower r s t
  have hY := yang_pos r s t
  have hN := @maxVolume_nonneg d (2*r) (2*s) (2*t) (by omega) (by omega) (by omega)
  unfold maximalVolumeSq at h
  by_contra! h'
  have he : maxVolume d (2*r) (2*s) (2*t)=0 := le_antisymm h' hN
  rw [he,zero_pow (by decide : (2:ℕ)≠0)] at h
  linarith

theorem maximizing_positive_phase :
    ∃ (x:X) (y:Y) (z:Z),
      ‖x‖=1 ∧ ‖y‖=1 ∧ ‖z‖=1 ∧
      volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume d (2*r) (2*s) (2*t):ℂ) := by
  obtain ⟨p,hp,he⟩ := @maxVolume_attained d (2*r) (2*s) (2*t) (by omega) (by omega) (by omega)
  have hp' : ‖p.1‖=1 ∧ ‖p.2.1‖=1 ∧ ‖p.2.2‖=1 := by simpa [gradeUnitTriples] using hp
  let q := volume3 (WithLp.ofLp p.1) (WithLp.ofLp p.2.1) (WithLp.ofLp p.2.2)
  have hq : ‖q‖=maxVolume d (2*r) (2*s) (2*t) := by
    unfold fullVolumeAbs at he
    rw [← volume3_fullVolume] at he
    exact he
  have hp0 := maxVolume_pos r s t
  have hq0 : ‖q‖≠0 := by rw [hq]; exact hp0.ne'
  let a : ℂ := star q/(‖q‖:ℂ)
  have ha : ‖a‖=1 := by
    change ‖star q/(‖q‖:ℂ)‖=1
    rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self hq0]
  refine ⟨a • p.1,p.2.1,p.2.2,by rw [norm_smul,ha,hp'.1,mul_one],hp'.2.1,hp'.2.2,?_⟩
  rw [WithLp.ofLp_smul,volume3_smul₁]
  change a*q=_
  change (star q/(‖q‖:ℂ))*q=_
  rw [div_mul_eq_mul_div,mul_comm (star q),Complex.star_def,Complex.mul_conj',pow_two,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hq0),hq]

end
end YangEvenCuts
