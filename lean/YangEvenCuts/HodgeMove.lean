import YangEvenCuts.ExchangeShuffleSign
import YangEvenCuts.Hodge

namespace YangEvenCuts
open scoped BigOperators

noncomputable def hodgeSign {d:ℕ} (S:Finset (Fin d)) : ℂ:=shuffleSign S Sᶜ

theorem compl_insert_eq_erase {d:ℕ} (S:Finset (Fin d)) (i:Fin d) :
    (insert i S)ᶜ = (Sᶜ).erase i := by
  ext j
  simp [and_comm]

theorem compl_erase_eq_insert {d:ℕ} (S:Finset (Fin d)) (i:Fin d) :
    (S.erase i)ᶜ = insert i Sᶜ := by
  ext j
  simp [or_comm,not_and_or]

theorem hodgeSign_star {d:ℕ} (S:Finset (Fin d)) : star (hodgeSign S)=hodgeSign S :=
  star_shuffleSign _ _

theorem hodgeSign_sq {d:ℕ} (S:Finset (Fin d)) : hodgeSign S*hodgeSign S=1 :=
  shuffleSign_sq _ _

theorem hodgeSign_move {d:ℕ} (S:Finset (Fin d)) (i:Fin d) (hi:i∉S) :
    hodgeSign (insert i S)*Reused.sg i S=
      (-1:ℂ)^S.card*hodgeSign S*Reused.sg i ((Sᶜ).erase i) := by
  let T:Finset (Fin d):=(Sᶜ).erase i
  have hT: i∉T:=Finset.notMem_erase _ _
  have he:insert i T=Sᶜ:=Finset.insert_erase (Finset.mem_compl.mpr hi)
  have hd:Disjoint S ({i}:Finset (Fin d)):=by simp [hi]
  have hswap:=shuffleSign_swap S {i} hd
  rw [Finset.card_singleton,mul_one] at hswap
  have h₁ : hodgeSign (insert i S)=Reused.sg i T*shuffleSign S T := by
    unfold hodgeSign
    rw [compl_insert_eq_erase,show insert i S={i}∪S by simp,shuffleSign_union_left _ _ _ (by simp [hi])]
    simp [T,shuffleSign_prod_sg]
  have h₂:hodgeSign S=shuffleSign S {i}*shuffleSign S T:=by
    unfold hodgeSign
    rw [← he,show insert i T={i}∪T by simp,shuffleSign_union_right _ _ _ (by simp [hT])]
  have h₃:shuffleSign S {i}=(-1:ℂ)^S.card*Reused.sg i S:=by
    rw [hswap,shuffleSign_prod_sg,Finset.prod_singleton]
  rw [h₁,h₂,h₃]
  change _ = _ * _ * Reused.sg i T
  have hp:(-1:ℂ)^S.card*(-1:ℂ)^S.card=1:=by rw [← mul_pow]; norm_num
  calc
    _ = ((-1:ℂ)^S.card*(-1:ℂ)^S.card)*(Reused.sg i T*shuffleSign S T*Reused.sg i S) := by rw [hp,one_mul]
    _ = _ := by ring

end YangEvenCuts
