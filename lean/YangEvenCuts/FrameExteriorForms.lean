import YangEvenCuts.FrameExteriorWedge

namespace YangEvenCuts
open scoped BigOperators
section
variable {n:ℕ}

noncomputable def frameExteriorForm (e:Frame (2*n)) {k:ℕ} (x:Form (2*n) k) : Form (2*n) k :=
  fun I=>frameExteriorMap e (gradeEmbed x) I.val

theorem frameExteriorForm_embed (e:Frame (2*n)) {k:ℕ} (x:Form (2*n) k) :
    gradeEmbed (frameExteriorForm e x)=frameExteriorMap e (gradeEmbed x) := by
  ext S
  rw [gradeEmbed_at]
  by_cases h:S.card=k
  · rw [dif_pos h]; rfl
  · rw [dif_neg h,frameExteriorMap_grade e x S h]

theorem frameExteriorForm_normSq (e:Frame (2*n)) {k:ℕ} (x:Form (2*n) k) :
    normSq (frameExteriorForm e x)=normSq x := by
  rw [←gradeEmbed_norm,frameExteriorForm_embed,frameExteriorMap_norm,gradeEmbed_norm]

theorem frameExteriorForm_wedge (e:Frame (2*n)) {k l:ℕ} (x:Form (2*n) k) (y:Form (2*n) l) :
    frameExteriorForm e (wedge x y)=wedge (frameExteriorForm e x) (frameExteriorForm e y) := by
  apply gradeEmbed_injective
  rw [frameExteriorForm_embed,←wedgeFock_grade,frameExteriorMap_wedge,←frameExteriorForm_embed,←frameExteriorForm_embed,wedgeFock_grade]

theorem frameExteriorForm_injective (e:Frame (2*n)) (k:ℕ) :
    Function.Injective (frameExteriorForm e (k:=k)) := by
  intro x y h
  apply gradeEmbed_injective
  have he:=congrArg gradeEmbed h
  rw [frameExteriorForm_embed,frameExteriorForm_embed] at he
  have hn:‖frameExteriorMap e (gradeEmbed x-gradeEmbed y)‖=0:=by rw [map_sub,he,sub_self,norm_zero]
  rw [frameExteriorMap_norm,norm_eq_zero,sub_eq_zero] at hn
  exact hn

noncomputable def frameExteriorFormLinear (e:Frame (2*n)) (k:ℕ) :
    Form (2*n) k →ₗ[ℂ] Form (2*n) k where
  toFun := frameExteriorForm e
  map_add' x y := by
    ext I
    unfold frameExteriorForm
    rw [gradeEmbed_add,map_add]
    rfl
  map_smul' c x := by
    ext I
    unfold frameExteriorForm
    rw [gradeEmbed_smul,map_smul]
    rfl

theorem frameExteriorForm_surjective (e:Frame (2*n)) (k:ℕ) :
    Function.Surjective (frameExteriorForm e (k:=k)) :=
  (LinearMap.injective_iff_surjective (f:=frameExteriorFormLinear e k)).mp (frameExteriorForm_injective e k)

end
end YangEvenCuts
