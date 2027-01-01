import YangEvenCuts.RigidityPairedFinish
import YangEvenCuts.CoordinateFrame
import YangEvenCuts.VolumeMultilinear
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityFrame_standard_compose (e:Frame (2*n)):
    rigidityFrameCompose e (standardFrame (2*n))=e:=by
  have H (i:Fin (2*n)):frameExteriorForm e ((standardFrame (2*n)).vec i)=e.vec i:=by
    apply gradeEmbed_injective
    rw [frameExteriorForm_embed]
    change frameExteriorMap e (gradeEmbed (detBasis (singletonIndex i)))=gradeEmbed (e.vec i)
    rw [gradeEmbed_detBasis_one,inverseMode_word_single]
  cases e with
  | mk f hf =>
    change Frame.mk (fun i=>frameExteriorForm (Frame.mk f hf) ((standardFrame (2*n)).vec i)) _=Frame.mk f hf
    congr
    funext i
    exact H i

theorem rigidityFrame_flat_coordinate (e:Frame (2*n)):
    flatTwoForm e=frameExteriorForm e (coordinatePair n):=by
  rw [←flatTwoForm_standard,rigidityFrame_flat,rigidityFrame_standard_compose]

theorem rigidityFlatPower_pos (e:Frame (2*n)) (j:ℕ) (hj:j≤n):
    0<normSq (twoPower (flatTwoForm e) j):=by
  rw [rigidityFrame_flat_coordinate,←gradeEmbed_norm,inverseFrame_twoPower_embed,frameExteriorMap_norm,gradeEmbed_norm]
  exact coordinatePower_nonzero hj

theorem rigidityFlatVolume_value (r s t:ℕ) (e:Frame (2*(r+s+t))):
    ‖volume3 (Q (flatTwoForm e) r) (Q (flatTwoForm e) s) (Q (flatTwoForm e) t)‖^2=yang r s t:=by
  have H (j:ℕ):Q (flatTwoForm e) j=frameExteriorForm e (Q (coordinatePair (r+s+t)) j):=by
    apply gradeEmbed_injective
    rw [frameExteriorForm_embed,rigidityFrame_Q,←rigidityFrame_flat_coordinate]
  rw [H r,H s,H t,frameExterior_volume3_norm]
  rw [Q_coordinatePair (by omega),Q_coordinatePair (by omega),Q_coordinatePair (by omega),embedded_flat_volume]
  have hr : (0 : ℝ) < (r+s+t).choose r := by exact_mod_cast Nat.choose_pos (by omega : r ≤ r+s+t)
  have hs : (0 : ℝ) < (r+s+t).choose s := by exact_mod_cast Nat.choose_pos (by omega : s ≤ r+s+t)
  have ht : (0 : ℝ) < (r+s+t).choose t := by exact_mod_cast Nat.choose_pos (by omega : t ≤ r+s+t)
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg, Real.sqrt_nonneg, mul_pow, inv_pow,
    Real.sq_sqrt hr.le, Real.sq_sqrt hs.le, Real.sq_sqrt ht.le]
  rw [← flat_count_constant]
  field_simp <;> ring

theorem rigidity_CommonFrame_value (r s t:ℕ)
    (x:Form (2*(r+s+t)) (2*r)) (y:Form (2*(r+s+t)) (2*s)) (z:Form (2*(r+s+t)) (2*t))
    (H:CommonFrame x y z):‖volume3 x y z‖^2=yang r s t:=by
  obtain ⟨e,a,b,c,ha,hb,hc,_,_,_,hx,hy,hz⟩:=H
  have hX:x=a • Q (flatTwoForm e) r:=funext hx
  have hY:y=b • Q (flatTwoForm e) s:=funext hy
  have hZ:z=c • Q (flatTwoForm e) t:=funext hz
  rw [hX,hY,hZ,volume3_smul₁,volume3_smul₂,volume3_smul₃,norm_mul,norm_mul,norm_mul,ha,hb,hc,one_mul,one_mul,one_mul]
  exact rigidityFlatVolume_value r s t e

end YangEvenCuts
