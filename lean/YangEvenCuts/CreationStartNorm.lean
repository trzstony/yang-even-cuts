import YangEvenCuts.HodgeCreationExp
import YangEvenCuts.RotationAngles

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

theorem doubleHodge_tensor_conj {d k l:ℕ} (h:k+l=d) (f:Form d k) :
    doubleHodge (tensorVec (gradeEmbed f) (conjFock (gradeEmbed f)))=
      tensorVec (gradeEmbed (hodge h f)) (conjFock (gradeEmbed (hodge h f))) := by
  ext P
  obtain ⟨S,T⟩:=P
  rw [doubleHodge_apply]
  change _ * star (gradeEmbed f Sᶜ*star (gradeEmbed f Tᶜ))=
      gradeEmbed (hodge h f) S*star (gradeEmbed (hodge h f) T)
  rw [hodge_gradeEmbed,hodge_gradeEmbed,star_mul,star_mul,star_star,hodgeSign_star]
  ring

theorem evenCopy_tensor_conj {d k:ℕ} (f:Form d k) :
    EvenCopy (tensorVec (gradeEmbed f) (conjFock (gradeEmbed f))) := by
  intro S T hn
  change gradeEmbed f S*star (gradeEmbed f T)=0
  by_cases hs:S.card=k
  · have ht:T.card≠k:=by intro ht; apply hn; rw [hs,ht]; exact ⟨k,by omega⟩
    simp [gradeEmbed_at,ht]
  · simp [gradeEmbed_at,hs]

theorem complexContractionVec_const_scale {d l:ℕ} (w:ℝ) (g:Form d l) :
    complexContractionVec (fun _=>w) (gradeEmbed g)=
      (((dilationG w)⁻¹:ℝ):ℂ)^l •
        IsNilpotent.exp (copyContraction (fun _=>w)) (tensorVec (gradeEmbed g) (conjFock (gradeEmbed g))) := by
  unfold complexContractionVec
  rw [← map_smul]
  congr 1
  ext P
  obtain ⟨S,T⟩:=P
  change fockD (exchangeRootB (fun _=>w)) (gradeEmbed g) S*
    fockD (exchangeRootB (fun _=>w)) (conjFock (gradeEmbed g)) T=
      (((dilationG w)⁻¹:ℝ):ℂ)^l*(gradeEmbed g S*star (gradeEmbed g T))
  rw [fockD_apply,fockD_apply,show exchangeRootB (fun _:Fin d=>w)=(fun _=>Real.sqrt (dilationG w)⁻¹) by rfl,fockWeight_const,fockWeight_const]
  by_cases hs:S.card=l <;> by_cases ht:T.card=l
  · rw [hs,ht]
    change _ * (_ * star (gradeEmbed g T))=_
    have he:((Real.sqrt (dilationG w)⁻¹:ℝ):ℂ)^l*((Real.sqrt (dilationG w)⁻¹:ℝ):ℂ)^l=(((dilationG w)⁻¹:ℝ):ℂ)^l:=by
      rw [← mul_pow,← sq,← Complex.ofReal_pow,Real.sq_sqrt (inv_nonneg.mpr (dilationG_pos w).le)]
    calc
      _ = (((Real.sqrt (dilationG w)⁻¹:ℝ):ℂ)^l*((Real.sqrt (dilationG w)⁻¹:ℝ):ℂ)^l)*(gradeEmbed g S*star (gradeEmbed g T)) := by ring
      _ = _ := by rw [he]
  · simp [gradeEmbed_at,ht,conjFock]
  · simp [gradeEmbed_at,hs]
  · simp [gradeEmbed_at,hs]

/-- Normalized ordinary-tensor pair-creation state at ratio angle w.
Here the paper's h_u is 1/√(1+w²), and its u is w/√(1+w²). -/
noncomputable def startingCreationState {d k:ℕ} (w:ℝ) (f:Form d k) : CopyFock (Fin d) :=
  (((dilationG w)⁻¹:ℝ):ℂ)^(d-k) • IsNilpotent.exp (copyCreation (fun _=>w))
    (tensorVec (gradeEmbed f) (conjFock (gradeEmbed f)))

theorem startingCreationState_norm {d k l:ℕ} (h:k+l=d) (w:ℝ) (f:Form d k) :
    ‖startingCreationState w f‖^2=
      (⟪tensorVec (gradeEmbed (hodge h f)) (gradeEmbed (hodge h f)),
        exchangeRotationWeighted (fun _=>w) Finset.univ
          (tensorVec (gradeEmbed (hodge h f)) (gradeEmbed (hodge h f)))⟫_ℂ).re := by
  rw [← doubleHodge_normSq (startingCreationState w f)]
  have he:doubleHodge (startingCreationState w f)=complexContractionVec (fun _=>w) (gradeEmbed (hodge h f)):=by
    unfold startingCreationState
    rw [← Complex.ofReal_pow,doubleHodge_real_smul,doubleHodge_copyCreation_exp _ _ (evenCopy_tensor_conj f),
      doubleHodge_tensor_conj h,complexContractionVec_const_scale,Complex.ofReal_pow,show d-k=l by omega]
  rw [he,← complexContractionVec_norm_eq_inner _ _ l (fun S hS=>by simp [gradeEmbed_at,hS]),Complex.ofReal_re]

end YangEvenCuts
