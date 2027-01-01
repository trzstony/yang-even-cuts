import YangEvenCuts.TransportSpectralExpansion
import YangEvenCuts.MaximumTransfer
import YangEvenCuts.TransportGradeDomination
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d k l m:ℕ}
local notation "H" => Reused.Fk (Fin d)

theorem transport_fullVolume_smul (a b c:ℂ) (x y z:H):
    fullVolume (a • x) (b • y) (c • z)=(a*b*c)*fullVolume x y z:=by
  simp only [transport_fullVolume_wedge,wedgeFock_smul_left,wedgeFock_smul_right,PiLp.smul_apply,smul_eq_mul]
  ring

theorem transport_volume_grade_unit (hk:k≤d) (hl:l≤d) (hm:m≤d) (x y z:H)
    (hx:gradeProject d k x=x) (hy:gradeProject d l y=y) (hz:gradeProject d m z=z)
    (hx1:‖x‖=1) (hy1:‖y‖=1) (hz1:‖z‖=1):
    ‖fullVolume x y z‖≤maxVolume d k l m:=by
  obtain ⟨a,ha⟩:=transport_grade_fixed_exists x hx
  obtain ⟨b,hb⟩:=transport_grade_fixed_exists y hy
  obtain ⟨c,hc⟩:=transport_grade_fixed_exists z hz
  have hn {j:ℕ} (v:Form d j) (h:‖gradeEmbed v‖=1):‖(WithLp.toLp 2 v:HilbertForm d j)‖=1:=by
    have hs:=gradeEmbed_norm v
    rw [h,one_pow] at hs
    have he:‖(WithLp.toLp 2 v:HilbertForm d j)‖^2=normSq v:=by
      rw [EuclideanSpace.norm_sq_eq]
      rfl
    rw [←hs] at he
    nlinarith [norm_nonneg (WithLp.toLp 2 v:HilbertForm d j)]
  rw [←ha,←hb,←hc]
  exact maxVolume_upper hk hl hm (WithLp.toLp 2 a) (WithLp.toLp 2 b) (WithLp.toLp 2 c)
    (hn a (by rw [ha]; exact hx1)) (hn b (by rw [hb]; exact hy1)) (hn c (by rw [hc]; exact hz1))

theorem transport_volume_grade_bound (hk:k≤d) (hl:l≤d) (hm:m≤d) (x y z:H)
    (hx:gradeProject d k x=x) (hy:gradeProject d l y=y) (hz:gradeProject d m z=z):
    ‖fullVolume x y z‖≤maxVolume d k l m*‖x‖*‖y‖*‖z‖:=by
  by_cases hx0:x=0
  · subst x
    simp [transport_fullVolume_wedge,wedgeFock_zero_left,wedgeFock_zero_right]
  by_cases hy0:y=0
  · subst y
    simp [transport_fullVolume_wedge,wedgeFock_zero_left,wedgeFock_zero_right]
  by_cases hz0:z=0
  · subst z
    simp [transport_fullVolume_wedge,wedgeFock_zero_left,wedgeFock_zero_right]
  let X:=((‖x‖:ℂ)⁻¹) • x
  let Y:=((‖y‖:ℂ)⁻¹) • y
  let Z:=((‖z‖:ℂ)⁻¹) • z
  have hn (v:H) (h:v≠0):‖((‖v‖:ℂ)⁻¹) • v‖=1:=by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  have hf (v:H) (h:v≠0): (‖v‖:ℂ) • ((‖v‖:ℂ)⁻¹ • v)=v:=by
    rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr h),one_smul]
  have hh:=transport_volume_grade_unit hk hl hm X Y Z
    (by rw [show X=((‖x‖:ℂ)⁻¹) • x from rfl,map_smul,hx])
    (by rw [show Y=((‖y‖:ℂ)⁻¹) • y from rfl,map_smul,hy])
    (by rw [show Z=((‖z‖:ℂ)⁻¹) • z from rfl,map_smul,hz])
    (hn x hx0) (hn y hy0) (hn z hz0)
  have he:fullVolume x y z=((‖x‖:ℂ)*(‖y‖:ℂ)*(‖z‖:ℂ))*fullVolume X Y Z:=by
    rw [←transport_fullVolume_smul]
    rw [hf x hx0,hf y hy0,hf z hz0]
  rw [he,norm_mul,norm_mul,norm_mul]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  calc
    _≤‖x‖*‖y‖*‖z‖*maxVolume d k l m:=mul_le_mul_of_nonneg_left hh (by positivity)
    _=_:=by ring
end
end YangEvenCuts
