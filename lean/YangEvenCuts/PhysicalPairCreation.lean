import YangEvenCuts.HodgeRotation

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}

noncomputable def physicalPairCre (i:Fin d) : Reused.Fk (Fin (d+d))→ₗ[ℂ] Reused.Fk (Fin (d+d)) :=
  Reused.cre (Fin.castAdd d i)*Reused.cre (Fin.natAdd d i)

theorem physicalPairCre_apply (i:Fin d) (x:CopyFock (Fin d)) (S T:Finset (Fin d)) :
    physicalPairCre i (blockIdentify d x) (blockUnion S T)=
      (-1:ℂ)^(S.erase i).card*copyCre i x (S,T) := by
  rw [physicalPairCre,mul_apply_eq_comp,Reused.cre_apply,copyCre_apply]
  simp only [blockUnion_mem_left]
  by_cases hs:i∈S
  · rw [if_pos hs,blockUnion_erase_left,sg_block_left,Reused.cre_apply]
    simp only [blockUnion_mem_right]
    by_cases ht:i∈T
    · rw [if_pos ht,blockUnion_erase_right,sg_block_right,blockIdentify_apply]
      simp [hs,ht]; ring
    · simp [hs,ht]
  · simp [hs]

theorem physicalPairCre_gauge (i:Fin d) (x:CopyFock (Fin d)) :
    physicalPairCre i (gaugeIdentify d x)=-(gaugeIdentify d (copyCre i x)) := by
  ext U
  rw [← blockUnion_split U]
  let S:=blockLeft U
  let T:=blockRight U
  change physicalPairCre i (blockIdentify d (rotationGauge d x)) (blockUnion S T)=
    (-gaugeIdentify d (copyCre i x)) (blockUnion S T)
  rw [physicalPairCre_apply,PiLp.neg_apply,gaugeIdentify_apply,copyCre_apply,copyCre_apply]
  by_cases hs:i∈S <;> by_cases ht:i∈T
  · simp only [hs,ht,and_self,if_true,rotationGauge_apply]
    have hc:S.card=(S.erase i).card+1:=by rw [Finset.card_erase_of_mem hs]; have :=Finset.card_pos.mpr ⟨i,hs⟩; omega
    rw [hc,rotationGaugePhase,pow_succ]
    ring
  · simp [hs,ht]
  · simp [hs,ht]
  · simp [hs,ht]

theorem physicalPairCre_conj (i:Fin d) :
    physicalPairCre i=-(gaugeIdentify d).conj (copyCre i) := by
  apply LinearMap.ext
  intro U
  obtain ⟨x,rfl⟩:=(gaugeIdentify d).surjective U
  simp only [LinearMap.neg_apply,LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
  exact physicalPairCre_gauge i x

theorem physicalPairCre_comm (i j:Fin d) : Commute (physicalPairCre i) (physicalPairCre j) := by
  rw [physicalPairCre_conj,physicalPairCre_conj]
  unfold Commute SemiconjBy
  rw [neg_mul_neg,neg_mul_neg,← gauge_conj_mul,← gauge_conj_mul]
  exact congrArg (fun A=>(gaugeIdentify d).conj A) (copyCre_comm i j).eq

theorem physicalPairCre_sq (i:Fin d) : physicalPairCre i*physicalPairCre i=0 := by
  rw [physicalPairCre_conj,neg_mul_neg,← gauge_conj_mul,copyCre_sq,map_zero]

noncomputable def physicalCreation (w:Fin d→ℝ) : Reused.Fk (Fin (d+d))→ₗ[ℂ] Reused.Fk (Fin (d+d)) :=
  ∑ i,(w i:ℂ) • physicalPairCre i

theorem physicalCreation_conj (w:Fin d→ℝ) :
    physicalCreation w=(gaugeIdentify d).conj (copyCreation (fun i=>-w i)) := by
  rw [physicalCreation,copyCreation_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,physicalPairCre_conj,Complex.ofReal_neg,smul_neg,neg_smul]

theorem physicalCreation_nilpotent (w:Fin d→ℝ) : IsNilpotent (physicalCreation w) := by
  obtain ⟨n,hn⟩:=copyCreation_nilpotent (fun i=>-w i)
  refine ⟨n,?_⟩
  rw [physicalCreation_conj]
  have he:∀ k:ℕ,((gaugeIdentify d).conj (copyCreation (fun i=>-w i)))^k=
    (gaugeIdentify d).conj (copyCreation (fun i=>-w i)^k):=by
    intro k
    induction k with
    | zero => rw [pow_zero,pow_zero]; apply LinearMap.ext; intro x; simp
    | succ k ih => rw [pow_succ,ih,← gauge_conj_mul,pow_succ]
  rw [he,hn,map_zero]

theorem physicalCreation_exp_conj (w:Fin d→ℝ) :
    IsNilpotent.exp (physicalCreation w)=(gaugeIdentify d).conj (IsNilpotent.exp (copyCreation (fun i=>-w i))) := by
  obtain ⟨n,hn⟩:=copyCreation_nilpotent (fun i=>-w i)
  have he:∀ k:ℕ,physicalCreation w ^ k=
    (gaugeIdentify d).conj (copyCreation (fun i=>-w i)^k):=by
    intro k
    induction k with
    | zero => rw [pow_zero,pow_zero]; apply LinearMap.ext; intro x; simp
    | succ k ih => rw [pow_succ,ih,physicalCreation_conj,← gauge_conj_mul,pow_succ]
  have hp:physicalCreation w^n=0:=by rw [he,hn,map_zero]
  rw [IsNilpotent.exp_eq_sum hp,IsNilpotent.exp_eq_sum hn,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [he]
  exact ((gaugeIdentify d).conj.restrictScalars ℚ).map_smul _ _ |>.symm

end
end YangEvenCuts
