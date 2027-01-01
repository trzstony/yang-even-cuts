import YangEvenCuts.WickGaussianPermutation

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
universe u v
variable {ι:Type u} [Fintype ι] [DecidableEq ι]
variable {E:Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {s:ℕ}

noncomputable def wickSymmetricVector (U:(Fin s→ι)→E) (f:Fin s→ι) : E :=
  ((s.factorial:ℂ)⁻¹) • ∑ e:Equiv.Perm (Fin s),U (f∘e)

theorem wickSymmetricVector_perm (U:(Fin s→ι)→E) (f:Fin s→ι)
    (e:Equiv.Perm (Fin s)) :
    wickSymmetricVector U (f∘e)=wickSymmetricVector U f := by
  unfold wickSymmetricVector
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ (fun p=>by rfl)

noncomputable def wickSampleEquiv (e:Equiv.Perm (Fin s)) : (Fin s→ι) ≃ (Fin s→ι) where
  toFun f:=f∘e
  invFun f:=f∘e.symm
  left_inv f:=by funext a; simp
  right_inv f:=by funext a; simp

noncomputable def wickSampleWeight (g:ι→ℝ) (f:Fin s→ι) : ℝ := ∏ k:Fin s,g (f k)

theorem wickSampleWeight_perm (g:ι→ℝ) (f:Fin s→ι) (e:Equiv.Perm (Fin s)) :
    wickSampleWeight g (f∘e)=wickSampleWeight g f := wickSample_weight_perm g f e

theorem wickSymmetricVector_inner_sum (g:ι→ℝ) (U:(Fin s→ι)→E) :
    (∑ f:Fin s→ι,(wickSampleWeight g f:ℂ) * Inner.inner ℂ (wickSymmetricVector U f) (wickSymmetricVector U f))=
      ∑ f:Fin s→ι,(wickSampleWeight g f:ℂ)*Inner.inner ℂ (U f) (wickSymmetricVector U f) := by
  classical
  let P:=Equiv.Perm (Fin s)
  let N:ℂ:=s.factorial
  have hN:N≠0:=by dsimp [N]; exact_mod_cast Nat.factorial_ne_zero s
  have hstar:star (N⁻¹)=N⁻¹:=by simp [N]
  let F:=fun f:Fin s→ι=>(wickSampleWeight g f:ℂ)*Inner.inner ℂ (U f) (wickSymmetricVector U f)
  calc
    _ = N⁻¹*∑ f:Fin s→ι,∑ e:P,(wickSampleWeight g f:ℂ)*Inner.inner ℂ (U (f∘e)) (wickSymmetricVector U f):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      nth_rw 1 [wickSymmetricVector]
      rw [inner_smul_left,show (starRingEnd ℂ) ((s.factorial:ℂ)⁻¹)=N⁻¹ by simp [N],sum_inner,Finset.mul_sum]
      -- collect scalar factors in the same order
      rw [←Finset.mul_sum]
      rw [←Finset.mul_sum]
      ring
    _ = N⁻¹*∑ e:P,∑ f:Fin s→ι,(wickSampleWeight g f:ℂ)*Inner.inner ℂ (U (f∘e)) (wickSymmetricVector U f):=by rw [Finset.sum_comm]
    _ = N⁻¹*∑ e:P,∑ f:Fin s→ι,F f:=by
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      exact Fintype.sum_equiv (wickSampleEquiv e) _ _ (fun f=>by
        unfold F
        change _=(wickSampleWeight g (f∘e):ℂ)*Inner.inner ℂ (U (f∘e)) (wickSymmetricVector U (f∘e))
        rw [wickSampleWeight_perm,wickSymmetricVector_perm])
    _ = _:=by rw [Finset.sum_const,Finset.card_univ,show Fintype.card P=s.factorial by exact (Fintype.card_perm).trans (by rw [Fintype.card_fin]),nsmul_eq_mul]; change N⁻¹*(N*∑ f,F f)=_; rw [←mul_assoc,inv_mul_cancel₀ hN,one_mul]

theorem wickSymmetricVector_matched_moment (g:ι→ℝ) (U:(Fin s→ι)→E) :
    (s.factorial:ℂ)*(∑ f:Fin s→ι,(wickSampleWeight g f:ℂ)*Inner.inner ℂ (wickSymmetricVector U f) (wickSymmetricVector U f))=
    ∑ f:Fin s→ι,∑ e:Equiv.Perm (Fin s),(wickSampleWeight g f:ℂ)*Inner.inner ℂ (U f) (U (f∘e)) := by
  classical
  have hN:(s.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero s
  rw [wickSymmetricVector_inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [wickSymmetricVector,inner_smul_right,inner_sum,←Finset.mul_sum]
  field_simp

end
end YangEvenCuts
