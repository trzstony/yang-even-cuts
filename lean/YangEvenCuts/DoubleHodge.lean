import YangEvenCuts.HodgeMove
import YangEvenCuts.ComplexRotationReturn

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def doubleHodge (x:CopyFock (Fin d)) : CopyFock (Fin d) :=
  WithLp.toLp 2 (fun P=>hodgeSign P.1ᶜ*hodgeSign P.2ᶜ*star (x (P.1ᶜ,P.2ᶜ)))

theorem doubleHodge_apply (x:CopyFock (Fin d)) (S T:Finset (Fin d)) :
    doubleHodge x (S,T)=hodgeSign Sᶜ*hodgeSign Tᶜ*star (x (Sᶜ,Tᶜ)):=rfl

def setComplEquiv (d:ℕ) : Finset (Fin d) ≃ Finset (Fin d) where
  toFun S:=Sᶜ
  invFun S:=Sᶜ
  left_inv S:=compl_compl S
  right_inv S:=compl_compl S

theorem doubleHodge_inner (x y:CopyFock (Fin d)) :
    ⟪doubleHodge x,doubleHodge y⟫_ℂ=star (⟪x,y⟫_ℂ) := by
  rw [PiLp.inner_apply,PiLp.inner_apply,star_sum]
  apply Fintype.sum_equiv ((setComplEquiv d).prodCongr (setComplEquiv d))
  rintro ⟨S,T⟩
  change (doubleHodge y (S,T))*star (doubleHodge x (S,T))=
    star (y (Sᶜ,Tᶜ)*star (x (Sᶜ,Tᶜ)))
  rw [doubleHodge_apply,doubleHodge_apply,star_mul,star_mul,hodgeSign_star,hodgeSign_star,star_star,star_mul,star_star]
  calc
    _ = (hodgeSign Sᶜ*hodgeSign Sᶜ)*(hodgeSign Tᶜ*hodgeSign Tᶜ)*
      (star (y (Sᶜ,Tᶜ))*x (Sᶜ,Tᶜ)) := by ring
    _ = _ := by rw [hodgeSign_sq,hodgeSign_sq,one_mul,one_mul]; ring

theorem doubleHodge_normSq (x:CopyFock (Fin d)) : ‖doubleHodge x‖^2=‖x‖^2 := by
  have h:=congrArg Complex.re (doubleHodge_inner x x)
  simpa [inner_self_eq_norm_sq_to_K,Complex.mul_re,pow_two] using h

theorem doubleHodge_add (x y:CopyFock (Fin d)) :
    doubleHodge (x+y)=doubleHodge x+doubleHodge y := by
  ext P
  obtain ⟨S,T⟩:=P
  simp only [doubleHodge_apply,PiLp.add_apply,star_add,mul_add]

theorem doubleHodge_real_smul (a:ℝ) (x:CopyFock (Fin d)) :
    doubleHodge ((a:ℂ) • x)=(a:ℂ) • doubleHodge x := by
  ext P
  obtain ⟨S,T⟩:=P
  simp only [doubleHodge_apply,PiLp.smul_apply,smul_eq_mul,star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

theorem hodge_gradeEmbed {k l:ℕ} (h:k+l=d) (f:Form d k) (S:Finset (Fin d)) :
    gradeEmbed (hodge h f) S=hodgeSign Sᶜ*star (gradeEmbed f Sᶜ) := by
  have hc:(Sᶜ).card=d-S.card:=by rw [Finset.card_compl,Fintype.card_fin]
  by_cases hs:S.card=l
  · have hsc:(Sᶜ).card=k:=by omega
    rw [gradeEmbed_at,dif_pos hs,gradeEmbed_at,dif_pos hsc]
    unfold hodge hodgeSign detComplementEquiv detComplement
    rw [compl_compl]
    rfl
  · have hn:(Sᶜ).card≠k:=by have hle:=Finset.card_le_univ S; rw [Fintype.card_fin] at hle; omega
    rw [gradeEmbed_at,dif_neg hs,gradeEmbed_at,dif_neg hn,star_zero,mul_zero]

theorem doubleHodge_tensor {k l:ℕ} (h:k+l=d) (f g:Form d k) :
    doubleHodge (tensorVec (gradeEmbed f) (gradeEmbed g))=
      tensorVec (gradeEmbed (hodge h f)) (gradeEmbed (hodge h g)) := by
  ext P
  obtain ⟨S,T⟩:=P
  rw [doubleHodge_apply]
  change _ * star (gradeEmbed f Sᶜ*gradeEmbed g Tᶜ)=
      gradeEmbed (hodge h f) S*gradeEmbed (hodge h g) T
  rw [hodge_gradeEmbed,hodge_gradeEmbed,star_mul]
  ring

def EvenCopy (x:CopyFock (Fin d)) : Prop :=
  ∀ S T:Finset (Fin d), ¬Even (S.card+T.card)→x (S,T)=0

theorem evenCopy_tensor {k:ℕ} (f g:Form d k) :
    EvenCopy (tensorVec (gradeEmbed f) (gradeEmbed g)) := by
  intro S T hn
  change gradeEmbed f S*gradeEmbed g T=0
  by_cases hs:S.card=k
  · have ht:T.card≠k:=by intro ht; apply hn; rw [hs,ht]; exact ⟨k,by omega⟩
    simp [gradeEmbed_at,ht]
  · simp [gradeEmbed_at,hs]

theorem evenCopy_doubleHodge (x:CopyFock (Fin d)) (hx:EvenCopy x) :
    EvenCopy (doubleHodge x) := by
  intro S T hn
  rw [doubleHodge_apply,hx _ _,star_zero,mul_zero]
  intro he
  have hS:(Sᶜ).card+S.card=d:=by rw [Finset.card_compl,Fintype.card_fin]; have :=Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
  have hT:(Tᶜ).card+T.card=d:=by rw [Finset.card_compl,Fintype.card_fin]; have :=Finset.card_le_univ T; rw [Fintype.card_fin] at this; omega
  obtain ⟨a,ha⟩:=he
  apply hn
  refine ⟨d-a,?_⟩
  omega

end
end YangEvenCuts
