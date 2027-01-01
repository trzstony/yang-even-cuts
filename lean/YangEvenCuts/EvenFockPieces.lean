import YangEvenCuts.WedgeFockBilinear

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

def IsEvenFock (x:Reused.Fk (Fin d)) : Prop :=
  ∀ S,¬Even S.card→x S=0

abbrev PieceIndex (d:ℕ) := Fin (d+1)×Bool

noncomputable def realGradePiece (x:Reused.Fk (Fin d)) (k:PieceIndex d) : Reused.Fk (Fin d) :=
  WithLp.toLp 2 (fun S=> if S.card=k.1.val then
    if k.2 then ((x S).im:ℂ) else ((x S).re:ℂ) else 0)

noncomputable def piecePhase (b:Bool) : ℂ := if b then Complex.I else 1

theorem piecePhase_norm (b:Bool) : ‖piecePhase b‖=1 := by cases b <;> simp [piecePhase]

theorem realGradePiece_real (x:Reused.Fk (Fin d)) (k:PieceIndex d) :
    ∀ S,star (realGradePiece x k S)=realGradePiece x k S := by
  intro S
  change star (if S.card=k.1.val then if k.2 then ((x S).im:ℂ) else ((x S).re:ℂ) else 0)=_
  change star (if S.card=k.1.val then if k.2 then ((x S).im:ℂ) else ((x S).re:ℂ) else 0)=
    (if S.card=k.1.val then if k.2 then ((x S).im:ℂ) else ((x S).re:ℂ) else 0)
  split_ifs <;> simp

theorem realGradePiece_support (x:Reused.Fk (Fin d)) (k:PieceIndex d) :
    ∀ (S : Finset (Fin d)), S.card ≠ k.1.val → realGradePiece x k S = 0 := by
  intro S h
  change (if S.card=k.1.val then _ else _)=_
  simp [h]

theorem realGradePiece_odd_zero (x:Reused.Fk (Fin d)) (h:IsEvenFock x) (k:PieceIndex d)
    (hk:¬ Even k.1.val) : realGradePiece x k=0 := by
  ext S
  by_cases he:S.card=k.1.val
  · have hz:=h S (by rw [he]; exact hk)
    change (if S.card=k.1.val then _ else _)=_
    simp [he,hz]
  · rw [realGradePiece_support x k S he]
    rfl

theorem realGradePiece_decompose (x:Reused.Fk (Fin d)) :
    (∑ k:PieceIndex d,piecePhase k.2 • realGradePiece x k)=x := by
  ext S
  simp only [Fintype.sum_prod_type,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
  have hs:S.card<d+1 := by have h:=Finset.card_le_univ S; simp at h; omega
  let i:Fin (d+1):=⟨S.card,hs⟩
  rw [Finset.sum_eq_single i]
  · simp only [Fintype.sum_bool,piecePhase,if_true,if_false,realGradePiece]
    change _ = x S
    simp [i]
    rw [mul_comm Complex.I]
    rw [add_comm]; exact Complex.re_add_im _
  · intro j hj hji
    have hcard:S.card≠j.val:=fun he=>hji (Fin.ext he.symm)
    simp [realGradePiece_support x (j,false) S hcard,realGradePiece_support x (j,true) S hcard]
  · simp

theorem realGradePiece_sum_normSq (x:Reused.Fk (Fin d)) :
    (∑ k:PieceIndex d,‖realGradePiece x k‖^2)=‖x‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Fintype.sum_prod_type]
  have hs:S.card<d+1 := by have h:=Finset.card_le_univ S; simp at h; omega
  let i:Fin (d+1):=⟨S.card,hs⟩
  rw [Finset.sum_eq_single i]
  · simp [Fintype.sum_bool,realGradePiece,i,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      pow_two]
    have hn:=Complex.sq_norm (x S)
    rw [Complex.normSq_apply] at hn
    nlinarith only [hn]
  · intro j hj hji
    have hcard:S.card≠j.val:=fun he=>hji (Fin.ext he.symm)
    simp [realGradePiece_support x (j,false) S hcard,realGradePiece_support x (j,true) S hcard]
  · simp

end
end YangEvenCuts
