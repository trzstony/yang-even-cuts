import YangEvenCuts.WickSharpBasis

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

def wickPartnerSet (d:ℕ) : Finset (WickLabel d) ≃ Finset (WickLabel d) :=
  (wickPartnerEquiv d).finsetCongr

noncomputable def wickSharpSign (S:Finset (WickLabel d)) : ℂ :=
  Classical.choose (wickSharp_delta_basis S)

theorem wickSharpSign_cases (S:Finset (WickLabel d)) :
    wickSharpSign S=1∨wickSharpSign S= -1 := (Classical.choose_spec (wickSharp_delta_basis S)).1

theorem wickSharp_delta_signed (S:Finset (WickLabel d)) :
    wickSharp (fockDelta S)=wickSharpSign S • fockDelta (wickPartnerSet d S) :=
  (Classical.choose_spec (wickSharp_delta_basis S)).2

theorem wickSharp_coord (v:Reused.Fk (WickLabel d)) (S:Finset (WickLabel d)) :
    wickSharp v (wickPartnerSet d S)=star (v S)*wickSharpSign S := by
  classical
  have h := congrArg (fun f:Reused.Fk (WickLabel d)=>f (wickPartnerSet d S)) (congrArg wickSharp (fockDelta_span v)).symm
  rw [wickSharp_sum] at h
  simp only [wickSharp_smul,wickSharp_delta_signed,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,fockDelta_apply] at h
  rw [h,Finset.sum_eq_single S]
  · simp
  · intro T _ ht
    have he:wickPartnerSet d S≠wickPartnerSet d T:=fun h=>ht ((wickPartnerSet d).injective h).symm
    simp [he]
  · simp

theorem wickSharp_coord_norm (v:Reused.Fk (WickLabel d)) (S:Finset (WickLabel d)) :
    ‖wickSharp v (wickPartnerSet d S)‖=‖v S‖ := by
  rw [wickSharp_coord,norm_mul,norm_star]
  rcases wickSharpSign_cases S with h|h <;> simp [h]

theorem wickSharp_norm (v:Reused.Fk (WickLabel d)) : ‖wickSharp v‖=‖v‖ := by
  have h : ‖wickSharp v‖^2=‖v‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (wickPartnerSet d).symm _ _ (fun T=>by
      have hh:=wickSharp_coord_norm v ((wickPartnerSet d).symm T)
      rw [Equiv.apply_symm_apply] at hh
      rw [hh])
  nlinarith [norm_nonneg (wickSharp v),norm_nonneg v]

theorem wickSharp_grade {a:ℕ} (v:Form (d+d) a) :
    ∃ w:Form (d+d) a,wickSharp (gradeEmbed v)=gradeEmbed w := by
  let w:Form (d+d) a:=fun I=>wickSharp (gradeEmbed v) I.val
  refine ⟨w,?_⟩
  ext S
  change _=gradeEmbed w S
  by_cases h:S.card=a
  · rw [gradeEmbed_at,dif_pos h]
  · rw [gradeEmbed_support _ _ h]
    have he : ((wickPartnerSet d).symm S).card=S.card:=by
      change (S.map (wickPartnerEquiv d).symm.toEmbedding).card=S.card
      exact Finset.card_map _
    have hh:=wickSharp_coord_norm (gradeEmbed v) ((wickPartnerSet d).symm S)
    rw [Equiv.apply_symm_apply,gradeEmbed_support _ _ (by rw [he]; exact h),norm_zero] at hh
    exact norm_eq_zero.mp hh

end
end YangEvenCuts
