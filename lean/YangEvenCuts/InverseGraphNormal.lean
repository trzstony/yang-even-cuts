import YangEvenCuts.InverseGraphFrame
import YangEvenCuts.InverseVacuumGraph
import YangEvenCuts.InverseGroupParity
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

noncomputable def inversePairForm (b:Fin n→ℝ):Form (2*n) 2:=
  ∑ p,(b p:ℂ) • wedge ((standardFrame (2*n)).vec (evenCoord p)) ((standardFrame (2*n)).vec (oddCoord p))

theorem inverseFrameForm_single (e:Frame (2*n)) (i:Fin (2*n)):
    frameExteriorForm e ((standardFrame (2*n)).vec i)=e.vec i:=by
  apply gradeEmbed_injective
  rw [frameExteriorForm_embed]
  change frameExteriorMap e (gradeEmbed (detBasis (singletonIndex i)))=_
  rw [gradeEmbed_detBasis_one,inverseMode_word_single]

theorem inverseFramePairForm (e:Frame (2*n)) (b:Fin n→ℝ):
    frameExteriorForm e (inversePairForm b)=∑ p,(b p:ℂ) • wedge (e.vec (evenCoord p)) (e.vec (oddCoord p)):=by
  change frameExteriorFormLinear e 2 (∑ p,(b p:ℂ) • wedge ((standardFrame (2*n)).vec (evenCoord p)) ((standardFrame (2*n)).vec (oddCoord p)))=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [map_smul]
  change (b p:ℂ) • frameExteriorForm e (wedge ((standardFrame (2*n)).vec (evenCoord p)) ((standardFrame (2*n)).vec (oddCoord p)))=_
  rw [frameExteriorForm_wedge,inverseFrameForm_single,inverseFrameForm_single]

theorem inverseVacuum_regular_frame (A:InverseCLM n) (hA:A∈inverseOperatorGroup n) (h0:A (fockDelta ∅) ∅≠0):
    ∃ (e:Frame (2*n)) (b:Fin n→ℝ) (B:InverseCLM n),B∈inverseOperatorGroup n ∧
      (∀ i,0 ≤ b i) ∧
      A (fockDelta ∅)=frameExteriorMap e (B (fockDelta ∅)) ∧
      B (fockDelta ∅) ∅=A (fockDelta ∅) ∅ ∧
      inverseGraphForm (B (fockDelta ∅))=inversePairForm b:=by
  let f:=A (fockDelta ∅)
  obtain ⟨e,b,hb,he⟩:=twoForm_frame n (inverseGraphForm f)
  let C:InverseCLM n:=LinearMap.toContinuousLinearMap (frameExteriorMap (inverseModeFrame e))
  let B:=C*A
  have hC:C∈inverseOperatorGroup n:=Submonoid.le_topologicalClosure _ (inverseOperatorMonoid_generator _ (InverseOrbitGenerator.mode _))
  have hB:B∈inverseOperatorGroup n:=Submonoid.mul_mem _ hC hA
  have H:B (fockDelta ∅)=frameExteriorMap (inverseModeFrame e) f:=rfl
  have hf:frameExteriorMap e (B (fockDelta ∅))=f:=by rw [H,inverseModeFrame_inverse]
  refine ⟨e,b,B,hB,hb,hf.symm,?_,?_⟩
  · rw [H,inverseMode_vacuumCoeff]
  · apply frameExteriorForm_injective e 2
    rw [←inverseMode_graphForm,hf,inverseFramePairForm]
    funext I
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using he I

theorem inversePairForm_coeff (b:Fin n→ℝ) (I:DetIndex (2*n) 2):
    inversePairForm b I=∑ p:Fin n,if pairIndex (singletonIndex p)=I then (b p:ℂ) else 0:=by
  unfold inversePairForm
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Pi.smul_apply,standard_pair_coeff]
  split_ifs <;> simp

end YangEvenCuts
