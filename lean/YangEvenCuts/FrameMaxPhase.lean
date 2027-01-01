import YangEvenCuts.FrameExteriorVolume
import YangEvenCuts.MaximumAttainment

namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {r s t:ℕ}
local notation "d" => 2*(r+s+t)
local notation "X" => HilbertForm d (2*r)
local notation "Y" => HilbertForm d (2*s)
local notation "Z" => HilbertForm d (2*t)

theorem frameExteriorForm_preimage_unit (e:Frame d) {k:ℕ} (u:HilbertForm d k) (hu:‖u‖=1) :
    ∃ v:HilbertForm d k, ‖v‖=1 ∧ frameExteriorForm e (WithLp.ofLp v)=WithLp.ofLp u := by
  obtain ⟨v,hv⟩:=frameExteriorForm_surjective e k (WithLp.ofLp u)
  have hSq:normSq v=1:=by
    rw [←frameExteriorForm_normSq e v,hv,←hilbertForm_normSq u,hu,one_pow]
  refine ⟨WithLp.toLp 2 v,?_,hv⟩
  have hh:‖(WithLp.toLp 2 v:HilbertForm d k)‖^2=1:=(hilbertForm_normSq _).trans hSq
  exact le_antisymm (le_of_sq_le_sq (by simpa using hh.le) (by norm_num))
    (le_of_sq_le_sq (by simpa using hh.ge) (norm_nonneg _))

theorem frame_maximizer_preimage_middle (e:Frame d) (x:X) (y:Y) (z:Z)
    (hx:‖x‖=1) (hy:‖y‖=1) (hz:‖z‖=1)
    (he:volume3 (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)=(maxVolume d (2*r) (2*s) (2*t):ℂ)) :
    ∃ (x':X) (y':Y) (z':Z), ‖x'‖=1 ∧ ‖y'‖=1 ∧ ‖z'‖=1 ∧
      frameExteriorForm e (WithLp.ofLp y')=WithLp.ofLp y ∧
      volume3 (WithLp.ofLp x') (WithLp.ofLp y') (WithLp.ofLp z')=(maxVolume d (2*r) (2*s) (2*t):ℂ) := by
  obtain ⟨u,hu,hex⟩:=frameExteriorForm_preimage_unit e x hx
  obtain ⟨v,hv,hey⟩:=frameExteriorForm_preimage_unit e y hy
  obtain ⟨w,hw,hez⟩:=frameExteriorForm_preimage_unit e z hz
  let q:=volume3 (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)
  have hq:‖q‖=maxVolume d (2*r) (2*s) (2*t):=by
    have hh := frameExterior_volume3_norm e (WithLp.ofLp u) (WithLp.ofLp v) (WithLp.ofLp w)
    rw [hex,hey,hez,he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (maxVolume_pos r s t).le] at hh
    exact hh.symm
  have hq0:‖q‖≠0:=by rw [hq]; exact (maxVolume_pos r s t).ne'
  let a:ℂ:=star q/(‖q‖:ℂ)
  have ha:‖a‖=1:=by
    change ‖star q/(‖q‖:ℂ)‖=1
    rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self hq0]
  refine ⟨a • u,v,w,by rw [norm_smul,ha,hu,mul_one],hv,hw,hey,?_⟩
  rw [WithLp.ofLp_smul,volume3_smul₁]
  change (star q/(‖q‖:ℂ))*q=_
  rw [div_mul_eq_mul_div,mul_comm (star q),Complex.star_def,Complex.mul_conj',pow_two,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hq0),hq]

end
end YangEvenCuts
