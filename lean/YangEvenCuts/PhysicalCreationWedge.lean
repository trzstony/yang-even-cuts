import YangEvenCuts.PhysicalStartingState
import YangEvenCuts.BlockWedgeTensor

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def fockDelta (S:Finset (Fin d)) : Reused.Fk (Fin d):=
  WithLp.toLp 2 (fun T=>if T=S then 1 else 0)

theorem fockDelta_apply (S T:Finset (Fin d)) :
    fockDelta S T=if T=S then 1 else 0:=rfl

theorem wedgeFock_assoc (x y z:Reused.Fk (Fin d)) :
    wedgeFock (wedgeFock x y) z=wedgeFock x (wedgeFock y z) := by
  ext S
  exact congrFun (coefficientWedge_assoc (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)) S

theorem wedgeFock_delta_left (K S:Finset (Fin d)) (x:Reused.Fk (Fin d)) :
    wedgeFock (fockDelta K) x S=
      if K⊆S then shuffleSign K (S\K)*x (S\K) else 0 := by
  rw [wedgeFock_apply,Finset.sum_eq_single K]
  · simp only [fockDelta_apply,if_pos rfl,if_true,mul_one]
    by_cases h:K⊆S
    · rw [if_pos h,Finset.sum_eq_single (S\K)]
      · unfold wedgeKernel
        rw [if_pos ⟨Finset.disjoint_sdiff,Finset.union_sdiff_of_subset h⟩]
      · intro J _ hn
        unfold wedgeKernel
        rw [if_neg (fun hh=>hn (by
          ext i
          constructor
          · intro hi
            exact Finset.mem_sdiff.mpr ⟨hh.2 ▸ Finset.mem_union_right K hi,
              fun hk=>Finset.disjoint_left.mp hh.1 hk hi⟩
          · intro hi
            have := Finset.mem_union.mp (hh.2.symm ▸ (Finset.mem_sdiff.mp hi).1)
            exact this.resolve_left (Finset.mem_sdiff.mp hi).2)),zero_mul]
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro J _
      unfold wedgeKernel
      rw [if_neg (fun (hh:Disjoint K J ∧ K∪J=S)=>h (hh.2 ▸ Finset.subset_union_left)),zero_mul]
  · intro I _ hn
    simp [fockDelta_apply,hn]
  · simp

theorem wedgeFock_vacuum_left (x:Reused.Fk (Fin d)) : wedgeFock (fockDelta ∅) x=x := by
  ext S
  rw [wedgeFock_delta_left]
  simp [shuffleSign]

theorem wedgeFock_vacuum_right (x:Reused.Fk (Fin d)) : wedgeFock x (fockDelta ∅)=x := by
  ext S
  rw [wedgeFock_apply]
  have h (I:Finset (Fin d)) : (∑ J:Finset (Fin d),wedgeKernel I J S*x I*fockDelta ∅ J)=
      if I=S then x I else 0:=by
    rw [Finset.sum_eq_single ∅]
    · simp [fockDelta_apply,wedgeKernel,shuffleSign]
    · intro J _ hn; simp [fockDelta_apply,hn]
    · simp
  simp only [h,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem cre_eq_wedgeFock (i:Fin d) (x:Reused.Fk (Fin d)) :
    Reused.cre i x=wedgeFock (fockDelta {i}) x := by
  ext S
  rw [Reused.cre_apply,wedgeFock_delta_left]
  have he:S\{i}=S.erase i:=by ext j; simp [and_comm]
  rw [he]
  simp [shuffleSign_prod_sg]

theorem wedgeFockRight_mul (x y:Reused.Fk (Fin d)) :
    wedgeFockRight x*wedgeFockRight y=wedgeFockRight (wedgeFock x y) := by
  apply LinearMap.ext
  intro z
  exact (wedgeFock_assoc x y z).symm

noncomputable def pairCreationForm (w:Fin d→ℝ) : Reused.Fk (Fin (d+d)) :=
  ∑ i,(w i:ℂ) • wedgeFock (fockDelta {Fin.castAdd d i}) (fockDelta {Fin.natAdd d i})

theorem physicalCreation_wedge (w:Fin d→ℝ) (x:Reused.Fk (Fin (d+d))) :
    physicalCreation w x=wedgeFock (pairCreationForm w) x := by
  rw [physicalCreation,pairCreationForm,wedgeFock_sum_left,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [wedgeFock_smul_left,LinearMap.smul_apply,physicalPairCre,mul_apply_eq_comp,cre_eq_wedgeFock,cre_eq_wedgeFock,wedgeFock_assoc]

theorem physicalCreation_wedge_assoc (w:Fin d→ℝ) (x y:Reused.Fk (Fin (d+d))) :
    physicalCreation w (wedgeFock x y)=wedgeFock (physicalCreation w x) y := by
  rw [physicalCreation_wedge,physicalCreation_wedge,wedgeFock_assoc]

theorem physicalCreation_pow_wedge_assoc (w:Fin d→ℝ) (n:ℕ) (x y:Reused.Fk (Fin (d+d))) :
    (physicalCreation w^n) (wedgeFock x y)=wedgeFock ((physicalCreation w^n) x) y := by
  induction n with
  | zero => simp [one_apply_eq_self]
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,ih,physicalCreation_wedge_assoc,mul_apply_eq_comp]

theorem physicalCreation_exp_wedge_assoc (w:Fin d→ℝ) (x y:Reused.Fk (Fin (d+d))) :
    IsNilpotent.exp (physicalCreation w) (wedgeFock x y)=wedgeFock (IsNilpotent.exp (physicalCreation w) x) y := by
  obtain ⟨n,hn⟩:=physicalCreation_nilpotent w
  rw [IsNilpotent.exp_eq_sum hn,LinearMap.sum_apply,LinearMap.sum_apply,wedgeFock_sum_left]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.smul_apply,LinearMap.smul_apply,physicalCreation_pow_wedge_assoc]
  exact ((wedgeFockLeft y).restrictScalars ℚ).map_smul _ _ |>.symm

noncomputable def physicalCreationGaussian (w:Fin d→ℝ) : Reused.Fk (Fin (d+d)) :=
  IsNilpotent.exp (physicalCreation w) (fockDelta ∅)

theorem physicalCreation_exp_wedge (w:Fin d→ℝ) (x:Reused.Fk (Fin (d+d))) :
    IsNilpotent.exp (physicalCreation w) x=wedgeFock (physicalCreationGaussian w) x := by
  rw [physicalCreationGaussian,← physicalCreation_exp_wedge_assoc,wedgeFock_vacuum_left]

end
end YangEvenCuts
