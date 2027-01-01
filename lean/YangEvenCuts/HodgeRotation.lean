import YangEvenCuts.CreationStartNorm

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

theorem evenCopy_generalExchange (i:Fin d) (a b:ℝ) (x:CopyFock (Fin d)) (hx:EvenCopy x) :
    EvenCopy (generalRotation (copyTransfer i) a b x) := by
  intro S T h
  rw [generalExchange_action,hx _ _ h]
  by_cases hs:i∈S <;> by_cases ht:i∈T
  · simp [hs,ht]
  · have he:(S.erase i).card+(insert i T).card=S.card+T.card:=by
      rw [Finset.card_erase_of_mem hs,Finset.card_insert_of_notMem ht]
      have :=Finset.card_pos.mpr ⟨i,hs⟩; omega
    rw [hx (S.erase i) (insert i T) (by rw [he]; exact h)]
    simp [hs,ht]
  · have he:(insert i S).card+(T.erase i).card=S.card+T.card:=by
      rw [Finset.card_insert_of_notMem hs,Finset.card_erase_of_mem ht]
      have :=Finset.card_pos.mpr ⟨i,ht⟩; omega
    rw [hx (insert i S) (T.erase i) (by rw [he]; exact h)]
    simp [hs,ht]
  · simp [hs,ht]

theorem hodgeExchange_sign (S T:Finset (Fin d)) (i:Fin d)
    (hs:i∉S) (ht:i∈T) (he:Even (S.card+T.card)) :
    hodgeSign Sᶜ*hodgeSign Tᶜ*Reused.sg i (Sᶜ.erase i)*Reused.sg i Tᶜ =
      -(Reused.sg i S*Reused.sg i (T.erase i)*hodgeSign (Sᶜ.erase i)*hodgeSign (insert i Tᶜ)) := by
  let K:Finset (Fin d):=(Sᶜ).erase i
  let L:Finset (Fin d):=Tᶜ
  have hK:insert i K=Sᶜ:=Finset.insert_erase (Finset.mem_compl.mpr hs)
  have hks:(Kᶜ).erase i=S:=by rw [show Kᶜ=insert i S from by dsimp [K]; rw [compl_erase_eq_insert,compl_compl],Finset.erase_insert hs]
  have hkM:=hodgeSign_move K i (Finset.notMem_erase _ _)
  rw [hK,hks] at hkM
  have hlM:=hodgeSign_move L i (by simp [L,ht])
  change hodgeSign (insert i L)*Reused.sg i L=(-1:ℂ)^L.card*hodgeSign L*Reused.sg i (Lᶜ.erase i) at hlM
  rw [show Lᶜ=T by simp [L]] at hlM
  have hsg:=Reused.sg_mul_self i L
  have hphase:(-1:ℂ)^K.card*(-1:ℂ)^L.card=-1:=by
    rw [← pow_add]
    have hc:=complement_total_even he
    have hS:=Finset.card_erase_of_mem (Finset.mem_compl.mpr hs)
    have hp:=Finset.card_pos.mpr ⟨i,Finset.mem_compl.mpr hs⟩
    have ho:Odd (K.card+L.card):=by
      obtain ⟨n,hn⟩:=hc
      dsimp [K,L]
      exact ⟨n-1,by omega⟩
    exact ho.neg_one_pow
  change hodgeSign Sᶜ*hodgeSign L*Reused.sg i K*Reused.sg i L=
    -(Reused.sg i S*Reused.sg i (T.erase i)*hodgeSign K*hodgeSign (insert i L))
  have hlR:hodgeSign L*Reused.sg i L=(-1:ℂ)^L.card*hodgeSign (insert i L)*Reused.sg i (T.erase i):=by
    have h₁:=congrArg (fun c:ℂ=>c*((-1:ℂ)^L.card*Reused.sg i L*Reused.sg i (T.erase i))) hlM
    have hp:(-1:ℂ)^L.card*(-1:ℂ)^L.card=1:=by rw [← mul_pow]; norm_num
    calc
      _ = ((-1:ℂ)^L.card*hodgeSign L*Reused.sg i (T.erase i))*
        ((-1:ℂ)^L.card*Reused.sg i L*Reused.sg i (T.erase i)) := by
          calc
            _ = ((-1:ℂ)^L.card*(-1:ℂ)^L.card)*(Reused.sg i (T.erase i)*Reused.sg i (T.erase i))*
              (hodgeSign L*Reused.sg i L) := by rw [hp,Reused.sg_mul_self,one_mul,one_mul]
            _ = _ := by ring
      _ = hodgeSign (insert i L)*Reused.sg i L*((-1:ℂ)^L.card*Reused.sg i L*Reused.sg i (T.erase i)) := h₁.symm
      _ = _ := by
        calc
          _ = (Reused.sg i L*Reused.sg i L)*((-1:ℂ)^L.card*hodgeSign (insert i L)*Reused.sg i (T.erase i)) := by ring
          _ = _ := by rw [hsg,one_mul]
  calc
    _ = (hodgeSign Sᶜ*Reused.sg i K)*(hodgeSign L*Reused.sg i L) := by ring
    _ = _ := by rw [hkM,hlR]; calc
      _ = ((-1:ℂ)^K.card*(-1:ℂ)^L.card)*(Reused.sg i S*Reused.sg i (T.erase i)*hodgeSign K*hodgeSign (insert i L)) := by ring
      _ = _ := by rw [hphase,neg_one_mul]

theorem doubleHodge_generalExchange (i:Fin d) (a b:ℝ) (x:CopyFock (Fin d)) (hx:EvenCopy x) :
    doubleHodge (generalRotation (copyTransfer i) a b x)=generalRotation (copyTransfer i) a b (doubleHodge x) := by
  ext P
  obtain ⟨S,T⟩:=P
  by_cases hE:Even (S.card+T.card)
  · rw [doubleHodge_apply,generalExchange_action,generalExchange_action]
    by_cases hs:i∈S <;> by_cases ht:i∈T
    · simp [hs,ht,doubleHodge_apply]
    · have hsign:=hodgeExchange_sign T S i ht hs (by simpa [add_comm] using hE)
      simp only [hs,ht,Finset.mem_compl,not_true_eq_false,not_false_eq_true,true_and,false_and,and_self,if_false,if_true]
      rw [doubleHodge_apply,doubleHodge_apply,compl_erase_eq_insert,compl_insert_eq_erase]
      simp only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal,Reused.conj_sg]
      change _ = _
      -- The two transfer directions have opposite signs.
      linear_combination (b:ℂ)*(starRingEnd ℂ) (x (insert i Sᶜ,Tᶜ.erase i))*hsign
    · have hsign:=hodgeExchange_sign S T i hs ht hE
      simp only [hs,ht,Finset.mem_compl,not_true_eq_false,not_false_eq_true,true_and,false_and,and_self,if_false,if_true]
      rw [doubleHodge_apply,doubleHodge_apply,compl_erase_eq_insert,compl_insert_eq_erase]
      simp only [star_sub,star_mul,Complex.star_def,Complex.conj_ofReal,Reused.conj_sg]
      linear_combination -(b:ℂ)*(starRingEnd ℂ) (x (Sᶜ.erase i,insert i Tᶜ))*hsign
    · simp [hs,ht,doubleHodge_apply]
  · rw [evenCopy_doubleHodge _ (evenCopy_generalExchange i a b x hx) S T hE,
      evenCopy_generalExchange i a b _ (evenCopy_doubleHodge x hx) S T hE]

set_option backward.isDefEq.respectTransparency false in
theorem doubleHodge_exchangeWeighted (w:Fin d→ℝ) (s:Finset (Fin d)) (x:CopyFock (Fin d)) (hx:EvenCopy x) :
    EvenCopy (exchangeRotationWeighted w s x) ∧
      doubleHodge (exchangeRotationWeighted w s x)=exchangeRotationWeighted w s (doubleHodge x) := by
  induction s using Finset.induction_on with
  | empty => simp [exchangeRotationWeighted,Finset.noncommProd_empty,one_apply_eq_self,hx]
  | insert i s hi ih =>
    rw [exchangeRotationWeighted,Finset.noncommProd_insert_of_notMem _ _ _ _ hi,mul_apply_eq_comp,mul_apply_eq_comp]
    change EvenCopy (generalRotation (copyTransfer i) _ _ (exchangeRotationWeighted w s x)) ∧
      doubleHodge (generalRotation (copyTransfer i) _ _ (exchangeRotationWeighted w s x))=
        generalRotation (copyTransfer i) _ _ (exchangeRotationWeighted w s (doubleHodge x))
    exact ⟨evenCopy_generalExchange _ _ _ _ ih.1,by rw [doubleHodge_generalExchange _ _ _ _ ih.1,ih.2]⟩

theorem hodge_rotation_return {k l:ℕ} (h:k+l=d) (w:Fin d→ℝ) (f:Form d k) :
    (⟪tensorVec (gradeEmbed (hodge h f)) (gradeEmbed (hodge h f)),
      exchangeRotationWeighted w Finset.univ (tensorVec (gradeEmbed (hodge h f)) (gradeEmbed (hodge h f)))⟫_ℂ).re =
    (⟪tensorVec (gradeEmbed f) (gradeEmbed f),
      exchangeRotationWeighted w Finset.univ (tensorVec (gradeEmbed f) (gradeEmbed f))⟫_ℂ).re := by
  rw [← doubleHodge_tensor h f f,← (doubleHodge_exchangeWeighted w Finset.univ _ (evenCopy_tensor f f)).2,
    doubleHodge_inner]
  rfl

theorem startingCreationState_return {k:ℕ} (hk:k≤d) (w:ℝ) (f:Form d k) :
    ‖startingCreationState w f‖^2=
      (⟪tensorVec (gradeEmbed f) (gradeEmbed f),
        exchangeRotationWeighted (fun _=>w) Finset.univ (tensorVec (gradeEmbed f) (gradeEmbed f))⟫_ℂ).re := by
  rw [startingCreationState_norm (show k+(d-k)=d by omega),hodge_rotation_return]

end
end YangEvenCuts
