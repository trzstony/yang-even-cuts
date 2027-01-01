import YangEvenCuts.StringDeflateInner
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n m:ℕ}

theorem stringLocal_power (e:Fin m↪Fin n) (z:Fin n→ℝ) (a:ℕ):
    stringLocalFock e a (fun I=>subsetPowerF (inversePairForm z) a (pairCoords I))=
      subsetPowerF (inversePairForm (fun i=>z (e i))) a:=by
  unfold stringLocalFock subsetPowerF
  conv_rhs => rw [inversePairForm_twoPower]
  congr 2
  funext I
  unfold stringLocalPaired
  have hI:(pairCoords (I.val.map e)).card=2*a:=by rw [pairCoords_card,Finset.card_map,I.property]
  change gradeEmbed (twoPower (inversePairForm z) a) (pairCoords (I.val.map e))= ((a.factorial:ℂ) • inversePairedMonomial (fun i=>z (e i)) a) I
  rw [gradeEmbed_at,dif_pos hI,inversePairForm_twoPower]
  let J:DetIndex n a:=⟨I.val.map e,by rw [Finset.card_map,I.property]⟩
  change embedPaired ((a.factorial:ℂ) • inversePairedMonomial z a) (pairIndex J)=_
  rw [embedPaired_at]
  simp only [Pi.smul_apply,smul_eq_mul,inversePairedMonomial,J,Finset.prod_map]

theorem stringLocal_tangent_perp (e:Fin m↪Fin n) (M:Finset (Fin (2*n)))
    (he:(Finset.univ:Finset (Fin m)).map e=sectorFreePlanes M)
    (a:ℕ) (z:Fin n→ℝ) (x:PlaneFock n)
    (hM:∀ j∈M,subsetMate j∉M) (hM2:M.card=2)
    (hx:∀ S,x S≠0→subsetSingles S=M∧S.card=M.card+2*a)
    (ht:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm z) a) (gradeEmbed u)) x=0):
    Inner.inner ℂ (subsetPowerF (inversePairForm (fun i=>z (e i))) a)
      (stringLocalFock e a (fun I=>x (M∪pairCoords I)))=0:=by
  rw [←stringLocal_power e z a,stringLocalFock_inner e _ he]
  have H:=ht (detBasis (⟨M,hM2⟩:DetIndex (2*n) 2))
  rw [subset_gradeEmbed_basis,stringBlock_inner M a _ x hM hx] at H
  convert H using 1
  apply Finset.sum_congr rfl
  intro K hK
  rw [stringBlock_tangent_coeff z a M K (Finset.mem_powersetCard.mp hK).1]

theorem stringLocal_normalized_tangent_perp (e:Fin m↪Fin n) (M:Finset (Fin (2*n)))
    (he:(Finset.univ:Finset (Fin m)).map e=sectorFreePlanes M)
    (a:ℕ) (z:Fin n→ℝ) (c:ℝ) (x:PlaneFock n)
    (hM:∀ j∈M,subsetMate j∉M) (hM2:M.card=2)
    (hx:∀ S,x S≠0→subsetSingles S=M∧S.card=M.card+2*a)
    (ht:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm z) a) (gradeEmbed u)) x=0):
    Inner.inner ℂ (subsetPowerF ((c:ℂ) • inversePairForm (fun i=>z (e i))) a)
      (stringLocalFock e a (fun I=>x (M∪pairCoords I)))=0:=by
  rw [subsetPowerF_smul,inner_smul_left,stringLocal_tangent_perp e M he a z x hM hM2 hx ht,mul_zero]

end YangEvenCuts
