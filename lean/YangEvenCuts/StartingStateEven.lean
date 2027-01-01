import YangEvenCuts.StartingStateProduct

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem physicalPairCre_even (i:Fin d) (x:Reused.Fk (Fin (d+d))) (hx:IsEvenFock x) :
    IsEvenFock (physicalPairCre i x) := by
  intro S hs
  rw [physicalPairCre,mul_apply_eq_comp,Reused.cre_apply]
  by_cases hi:Fin.castAdd d i∈S
  · rw [if_pos hi,Reused.cre_apply]
    by_cases hj:Fin.natAdd d i∈S.erase (Fin.castAdd d i)
    · rw [if_pos hj,hx _ _,mul_zero,mul_zero]
      intro he
      obtain ⟨n,hn⟩:=he
      have h₁:=Finset.card_erase_of_mem hi
      have h₂:=Finset.card_erase_of_mem hj
      have h₃:=Finset.card_pos.mpr ⟨Fin.castAdd d i,hi⟩
      have h₄:=Finset.card_pos.mpr ⟨Fin.natAdd d i,hj⟩
      apply hs
      exact ⟨n+1,by omega⟩
    · rw [if_neg hj,mul_zero]
  · rw [if_neg hi]

theorem physicalCreation_even (w:Fin d→ℝ) (x:Reused.Fk (Fin (d+d))) (hx:IsEvenFock x) :
    IsEvenFock (physicalCreation w x) := by
  intro S hs
  rw [physicalCreation,LinearMap.sum_apply]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul]
  exact Finset.sum_eq_zero (fun i _=>by rw [physicalPairCre_even i x hx S hs,mul_zero])

theorem physicalCreation_pow_even (w:Fin d→ℝ) (x:Reused.Fk (Fin (d+d))) (hx:IsEvenFock x) (n:ℕ) :
    IsEvenFock ((physicalCreation w^n) x) := by
  induction n with
  | zero => simpa [one_apply_eq_self] using hx
  | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact physicalCreation_even _ _ ih

theorem physicalCreation_exp_even (w:Fin d→ℝ) (x:Reused.Fk (Fin (d+d))) (hx:IsEvenFock x) :
    IsEvenFock (IsNilpotent.exp (physicalCreation w) x) := by
  intro S hs
  obtain ⟨n,hn⟩:=physicalCreation_nilpotent w
  rw [IsNilpotent.exp_eq_sum hn,LinearMap.sum_apply]
  simp only [WithLp.ofLp_sum,Finset.sum_apply,LinearMap.smul_apply,PiLp.smul_apply]
  exact Finset.sum_eq_zero (fun j _=>by rw [physicalCreation_pow_even w x hx j S hs,smul_zero])

theorem physicalStartingState_even {k:ℕ} (w:ℝ) (f:Form d k) (hk:Even k) :
    IsEvenFock (physicalStartingState w f) := by
  intro S hs
  unfold physicalStartingState
  rw [PiLp.smul_apply]
  change (((dilationG w)⁻¹:ℝ):ℂ)^(d-k) • IsNilpotent.exp (physicalCreation (fun _=>w)) (squaredFock (gradeEmbed f)) S=0
  rw [physicalCreation_exp_even _ _ (squaredFock_even _ (gradeEmbed_even f hk)) S hs,smul_zero]

end
end YangEvenCuts
