import YangEvenCuts.PhysicalCreationWedge
import YangEvenCuts.FractionMerge

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem physicalCreation_comm (w v:Fin d→ℝ) : Commute (physicalCreation w) (physicalCreation v) := by
  unfold physicalCreation
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  exact (physicalPairCre_comm i j).smul_left _ |>.smul_right _

theorem physicalCreation_add (w v:Fin d→ℝ) :
    physicalCreation (fun i=>w i+v i)=physicalCreation w+physicalCreation v := by
  simp [physicalCreation,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]

theorem physicalGaussian_add (w v:Fin d→ℝ) :
    wedgeFock (physicalCreationGaussian w) (physicalCreationGaussian v)=
      physicalCreationGaussian (fun i=>w i+v i) := by
  rw [← physicalCreation_exp_wedge,physicalCreationGaussian,physicalCreationGaussian,physicalCreation_add,
    IsNilpotent.exp_add_of_commute (physicalCreation_comm w v) (physicalCreation_nilpotent w) (physicalCreation_nilpotent v),
    mul_apply_eq_comp]

theorem fockD_delta (b:Fin d→ℝ) (K:Finset (Fin d)) :
    fockD b (fockDelta K)=fockWeight b K • fockDelta K := by
  ext S
  rw [fockD_apply,fockDelta_apply,PiLp.smul_apply,fockDelta_apply]
  by_cases h:S=K <;> simp [h,smul_eq_mul]

theorem fockD_physicalPairCre (b:Fin (d+d)→ℝ) (i:Fin d) :
    fockD b*physicalPairCre i=
      ((b (Fin.castAdd d i)*b (Fin.natAdd d i):ℝ):ℂ) • (physicalPairCre i*fockD b) := by
  rw [physicalPairCre,← mul_assoc,fockD_cre,smul_mul_assoc,mul_assoc,fockD_cre,mul_smul_comm,
    smul_smul,Complex.ofReal_mul,mul_assoc]

theorem fockD_physicalCreation (b:Fin (d+d)→ℝ) (w:Fin d→ℝ) :
    fockD b*physicalCreation w=physicalCreation (fun i=>w i*b (Fin.castAdd d i)*b (Fin.natAdd d i))*fockD b := by
  unfold physicalCreation
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm,fockD_physicalPairCre,smul_smul,smul_mul_assoc]
  push_cast
  rw [mul_assoc]

theorem fockD_physicalCreation_pow (b:Fin (d+d)→ℝ) (w:Fin d→ℝ) (n:ℕ) :
    fockD b*physicalCreation w^n=
      physicalCreation (fun i=>w i*b (Fin.castAdd d i)*b (Fin.natAdd d i))^n*fockD b := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,fockD_physicalCreation,mul_assoc]

theorem fockD_physicalGaussian (b:Fin (d+d)→ℝ) (w:Fin d→ℝ) :
    fockD b (physicalCreationGaussian w)=
      physicalCreationGaussian (fun i=>w i*b (Fin.castAdd d i)*b (Fin.natAdd d i)) := by
  let v:=fun i=>w i*b (Fin.castAdd d i)*b (Fin.natAdd d i)
  obtain ⟨n,hn⟩:=physicalCreation_nilpotent w
  obtain ⟨m,hm⟩:=physicalCreation_nilpotent v
  have hN:physicalCreation w^(n+m)=0:=by rw [pow_add,hn,zero_mul]
  have hM:physicalCreation v^(n+m)=0:=by rw [pow_add,hm,mul_zero]
  change fockD b (IsNilpotent.exp (physicalCreation w) (fockDelta ∅))=
    IsNilpotent.exp (physicalCreation v) (fockDelta ∅)
  rw [IsNilpotent.exp_eq_sum hN,IsNilpotent.exp_eq_sum hM,LinearMap.sum_apply,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.smul_apply,LinearMap.smul_apply]
  rw [show fockD b (((j.factorial:ℚ)⁻¹) • ((physicalCreation w)^j) (fockDelta ∅))=
    ((j.factorial:ℚ)⁻¹) • fockD b (((physicalCreation w)^j) (fockDelta ∅)) from
      ((fockD b).restrictScalars ℚ).map_smul _ _]
  congr 1
  rw [← mul_apply_eq_comp,fockD_physicalCreation_pow,mul_apply_eq_comp,fockD_delta]
  simp [fockWeight,v]

end
end YangEvenCuts
