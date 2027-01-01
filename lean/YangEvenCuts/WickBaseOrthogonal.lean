import YangEvenCuts.WickQuadraticSpace

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem wickQuadCreEmbed_normSq (w:Form d 2) :
    normSq (wickQuadCreEmbed w)=normSq w := by
  rw [wickQuad_mass,wickQuadCreEmbed_coeff,wickQuadCreEmbed_ann_zero,wickQuadCreEmbed_mix_zero]
  simp [normSq,wickHSsq]

theorem wickQuadAnnEmbed_normSq (w:Form d 2) :
    normSq (wickQuadAnnEmbed w)=normSq w := by
  rw [wickQuad_mass,wickQuadAnnEmbed_coeff,wickQuadAnnEmbed_cre_zero,wickQuadAnnEmbed_mix_zero]
  simp [normSq,wickHSsq]

theorem wickQuad_embed_orthogonal (w:Form d 2) :
    Inner.inner ℂ (gradeEmbed (wickQuadCreEmbed w)) (gradeEmbed (wickQuadAnnEmbed w))=0 := by
  rw [gradeEmbed_inner,wickQuadCreEmbed_inner,wickQuadAnnEmbed_cre_zero]
  simp [inner]

theorem wickQuad_embed_norms (w:Form d 2) (hw:IsUnit w) :
    ‖gradeEmbed (wickQuadCreEmbed w)‖=1 ∧ ‖gradeEmbed (wickQuadAnnEmbed w)‖=1 := by
  have h₁:=gradeEmbed_norm (wickQuadCreEmbed w)
  have h₂:=gradeEmbed_norm (wickQuadAnnEmbed w)
  rw [wickQuadCreEmbed_normSq,show normSq w=1 from hw] at h₁
  rw [wickQuadAnnEmbed_normSq,show normSq w=1 from hw] at h₂
  constructor <;> nlinarith [norm_nonneg (gradeEmbed (wickQuadCreEmbed w)),norm_nonneg (gradeEmbed (wickQuadAnnEmbed w))]

private theorem gradeEmbed_sub_local {k:ℕ} (x y:Form d k) :
    gradeEmbed (x-y)=gradeEmbed x-gradeEmbed y := by
  ext S
  simp only [gradeEmbed_at,PiLp.sub_apply]
  split_ifs <;> simp

theorem wickQuad_orthogonal_decomp (w:Form d 2) (hw:IsUnit w) (v:Form (d+d) 2) :
    ∃ c e:ℂ, ∃ u:Form (d+d) 2,
      v=c•wickQuadCreEmbed w+e•wickQuadAnnEmbed w+u ∧
      inner (wickQuadCreEmbed w) u=0 ∧ inner (wickQuadAnnEmbed w) u=0 ∧
      ‖gradeEmbed v‖^2=‖c‖^2+‖e‖^2+‖gradeEmbed u‖^2 := by
  let z₁:=wickQuadCreEmbed w
  let z₂:=wickQuadAnnEmbed w
  let c:=inner z₁ v
  let e:=inner z₂ v
  let u:=v-c•z₁-e•z₂
  have hnorm := wickQuad_embed_norms w hw
  have h₁:Inner.inner ℂ (gradeEmbed z₁) (gradeEmbed z₁)=1:=by
    rw [inner_self_eq_norm_sq_to_K,hnorm.1]; norm_num
  have h₂:Inner.inner ℂ (gradeEmbed z₂) (gradeEmbed z₂)=1:=by
    rw [inner_self_eq_norm_sq_to_K,hnorm.2]; norm_num
  have h₁₂:Inner.inner ℂ (gradeEmbed z₁) (gradeEmbed z₂)=0:=wickQuad_embed_orthogonal w
  have h₂₁:Inner.inner ℂ (gradeEmbed z₂) (gradeEmbed z₁)=0:=inner_eq_zero_symm.mpr h₁₂
  have hp₁:Inner.inner ℂ (gradeEmbed z₁) (gradeEmbed u)=0:=by
    rw [show gradeEmbed u=gradeEmbed v-c•gradeEmbed z₁-e•gradeEmbed z₂ from by simp [u,gradeEmbed_sub_local,gradeEmbed_smul]]
    rw [inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right,h₁,h₁₂,gradeEmbed_inner]
    simp [c]
  have hp₂:Inner.inner ℂ (gradeEmbed z₂) (gradeEmbed u)=0:=by
    rw [show gradeEmbed u=gradeEmbed v-c•gradeEmbed z₁-e•gradeEmbed z₂ from by simp [u,gradeEmbed_sub_local,gradeEmbed_smul]]
    rw [inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right,h₂₁,h₂,gradeEmbed_inner]
    simp [e]
  have hv:v=c•z₁+e•z₂+u:=by dsimp [u]; abel
  refine ⟨c,e,u,hv,by simpa only [gradeEmbed_inner] using hp₁,by simpa only [gradeEmbed_inner] using hp₂,?_⟩
  have hsum:Inner.inner ℂ (c•gradeEmbed z₁+e•gradeEmbed z₂) (gradeEmbed u)=0:=by
    rw [inner_add_left,inner_smul_left,inner_smul_left,hp₁,hp₂]; simp
  have hce:Inner.inner ℂ (c•gradeEmbed z₁) (e•gradeEmbed z₂)=0:=by
    rw [inner_smul_left,inner_smul_right,h₁₂]; simp
  rw [hv,gradeEmbed_add,gradeEmbed_add,gradeEmbed_smul,gradeEmbed_smul]
  rw [norm_add_sq (𝕜:=ℂ),hsum,RCLike.zero_re,mul_zero,add_zero,norm_add_sq (𝕜:=ℂ),hce,RCLike.zero_re,mul_zero,add_zero]
  have hn₁ : ‖gradeEmbed z₁‖=1 := hnorm.1
  have hn₂ : ‖gradeEmbed z₂‖=1 := hnorm.2
  simp [norm_smul,hn₁,hn₂]

end
end YangEvenCuts
