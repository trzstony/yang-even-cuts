import YangEvenCuts.StringDeflateScalar
import YangEvenCuts.SectorPairedBridge
import YangEvenCuts.SectorBlockNorm
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 850000
variable {n m:ℕ}

noncomputable def stringLocalPaired (e:Fin m↪Fin n) (a:ℕ) (f:Finset (Fin n)→ℂ):PairedForm m a:=
  fun I=>f (I.val.map e)

theorem stringLocal_map_norm (e:Fin m↪Fin n) (S:Finset (Fin n))
    (he:(Finset.univ:Finset (Fin m)).map e=S) (a:ℕ) (f:Finset (Fin n)→ℂ):
    sectorNormSq S a f=normSq (stringLocalPaired e a f):=by
  rw [←he]
  unfold sectorNormSq normSq
  rw [Finset.powersetCard_map,Finset.sum_map]
  apply Finset.sum_bij (fun I hI=>⟨I,(Finset.mem_powersetCard.mp hI).2⟩)
  · intro I hI
    exact Finset.mem_univ _
  · intro I hI J hJ H
    exact congrArg Subtype.val H
  · intro I hI
    exact ⟨I.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,I.property⟩,Subtype.eta I _⟩
  · intro I hI
    rfl

theorem stringLocal_map_mul (e:Fin m↪Fin n) (a:ℕ) (f g:Finset (Fin n)→ℂ) (K:Finset (Fin m)):
    sectorMul a f g (K.map e)=sectorMul a (fun I=>f (I.map e)) (fun J=>g (J.map e)) K:=by
  unfold sectorMul
  rw [Finset.powersetCard_map,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro I hI
  change f (I.map e)*g (K.map e\I.map e)=f (I.map e)*g ((K\I).map e)
  rw [Finset.map_sdiff]

theorem stringLocal_pairedMul (e:Fin m↪Fin n) (a b:ℕ) (f g:Finset (Fin n)→ℂ)
    (K:DetIndex m (a+b)):
    pairedMul (stringLocalPaired e a f) (stringLocalPaired e b g) K=
      sectorMul a f g (K.val.map e):=by
  rw [stringLocal_map_mul,←sectorMul_pairedMul]
  unfold sectorMul
  apply Finset.sum_congr rfl
  intro I hI
  have hsub:= (Finset.mem_powersetCard.mp hI).1
  have hcard:= (Finset.mem_powersetCard.mp hI).2
  have hcard':(K.val\I).card=b:=by rw [Finset.card_sdiff_of_subset hsub,K.property,hcard]; omega
  rw [show I=(⟨I,hcard⟩:DetIndex m a).val from rfl,sectorExtend_at,
      show K.val\I=(⟨K.val\I,hcard'⟩:DetIndex m b).val from rfl,sectorExtend_at]
  rfl

noncomputable def stringLocalFock (e:Fin m↪Fin n) (a:ℕ) (f:Finset (Fin n)→ℂ):PlaneFock m:=
  gradeEmbed (embedPaired (stringLocalPaired e a f))

theorem stringLocalFock_norm (e:Fin m↪Fin n) (S:Finset (Fin n))
    (he:(Finset.univ:Finset (Fin m)).map e=S) (a:ℕ) (f:Finset (Fin n)→ℂ):
    ‖stringLocalFock e a f‖^2=sectorNormSq S a f:=by
  rw [stringLocalFock,gradeEmbed_norm,embedPaired_normSq,stringLocal_map_norm e S he]

theorem stringLocalFock_mul (e:Fin m↪Fin n) (a b:ℕ) (f g:Finset (Fin n)→ℂ):
    wedgeFock (stringLocalFock e a f) (stringLocalFock e b g)=stringLocalFock e (a+b) (sectorMul a f g):=by
  unfold stringLocalFock
  rw [wedgeFock_grade,←gradeEmbed_regrade (by omega:2*a+2*b=2*(a+b)),wedge_embedded]
  congr 2
  funext K
  exact stringLocal_pairedMul e a b f g K

theorem stringLocal_block_norm (e:Fin m↪Fin n) (M:Finset (Fin (2*n)))
    (he:(Finset.univ:Finset (Fin m)).map e=sectorFreePlanes M)
    (a:ℕ) (x:PlaneFock n) (hM:∀ j∈M,subsetMate j∉M)
    (hx:∀ S,x S≠0→subsetSingles S=M∧S.card=M.card+2*a):
    ‖stringLocalFock e a (fun K=>x (M∪pairCoords K))‖^2=‖x‖^2:=by
  rw [stringLocalFock_norm e _ he,sectorBlock_norm M a x hM hx]

theorem stringLocal_block_mul_norm (e:Fin m↪Fin n) (M:Finset (Fin (2*n)))
    (he:(Finset.univ:Finset (Fin m)).map e=sectorFreePlanes M)
    (a b:ℕ) (x y:PlaneFock n)
    (hM:∀ j∈M,subsetMate j∉M)
    (hx:∀ U,x U≠0→∃ I:Finset (Fin n),I.card=a∧U=pairCoords I)
    (hy:∀ U,y U≠0→subsetSingles U=M ∧ U.card=M.card+2*b):
    ‖wedgeFock (stringLocalFock e a (fun I=>x (pairCoords I))) (stringLocalFock e b (fun K=>y (M∪pairCoords K)))‖^2=
      ‖wedgeFock x y‖^2:=by
  rw [stringLocalFock_mul,stringLocalFock_norm e _ he,
    sectorBlock_norm M (a+b) _ hM (sectorBlock_mul_support M a b x y hx hy)]
  apply sectorNormSq_eq
  intro K hK
  exact (sectorBlock_mul_coeff a x y M K hx hM (Finset.mem_powersetCard.mp hK).1).symm

end YangEvenCuts
