import YangEvenCuts.BlockShuffle
import YangEvenCuts.EvenFockPieces

namespace YangEvenCuts
open scoped BigOperators
section
variable {d e:ℕ}

noncomputable def blockTensor (x:Reused.Fk (Fin d)) (y:Reused.Fk (Fin e)) : Reused.Fk (Fin (d+e)) :=
  WithLp.toLp 2 (fun S=> x (blockLeft S)*y (blockRight S))

theorem blockTensor_apply (x:Reused.Fk (Fin d)) (y:Reused.Fk (Fin e)) (I:Finset (Fin d)) (J:Finset (Fin e)) :
    blockTensor x y (blockUnion I J)=x I*y J := by
  change x (blockLeft (blockUnion I J))*y (blockRight (blockUnion I J))=_
  rw [blockLeft_union,blockRight_union]

theorem blockTensor_norm_sq (x:Reused.Fk (Fin d)) (y:Reused.Fk (Fin e)) :
    ‖blockTensor x y‖^2=‖x‖^2*‖y‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ P:Finset (Fin d)×Finset (Fin e),‖x P.1*y P.2‖^2 :=
      Fintype.sum_equiv (blockSetEquiv d e) _ _ (fun S=>by rfl)
    _ = _ := by
      simp only [Fintype.sum_prod_type,norm_mul,mul_pow]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro I hI
      rw [Finset.mul_sum]

def blockWeights (a:Fin d→ℝ) (b:Fin e→ℝ) : Fin (d+e)→ℝ := Fin.addCases a b

@[simp] theorem blockWeights_left (a:Fin d→ℝ) (b:Fin e→ℝ) (i:Fin d) :
    blockWeights a b (Fin.castAdd e i)=a i := by simp [blockWeights]
@[simp] theorem blockWeights_right (a:Fin d→ℝ) (b:Fin e→ℝ) (i:Fin e) :
    blockWeights a b (Fin.natAdd d i)=b i := by simp [blockWeights]

theorem blockWeights_positive (a:Fin d→ℝ) (b:Fin e→ℝ) (ha:∀ i,0<a i) (hb:∀ i,0<b i) :
    ∀ i,0<blockWeights a b i := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j; simpa using ha j
  · intro j; simpa using hb j

theorem blockWeight_product (a:Fin d→ℝ) (b:Fin e→ℝ) (I:Finset (Fin d)) (J:Finset (Fin e)) :
    fockWeight (blockWeights a b) (blockUnion I J)=fockWeight a I*fockWeight b J := by
  unfold fockWeight blockUnion
  rw [Finset.prod_union (blockMap_disjoint I J),Finset.prod_map,Finset.prod_map]
  change (∏ i∈I,(blockWeights a b (Fin.castAdd e i):ℂ))*
    (∏ j∈J,(blockWeights a b (Fin.natAdd d j):ℂ))=_
  simp

theorem blockTensor_weight (a:Fin d→ℝ) (b:Fin e→ℝ) (x:Reused.Fk (Fin d)) (y:Reused.Fk (Fin e)) :
    fockD (blockWeights a b) (blockTensor x y)=blockTensor (fockD a x) (fockD b y) := by
  ext S
  rw [← blockUnion_split S]
  rw [fockD_apply,blockTensor_apply,blockWeight_product,blockTensor_apply,fockD_apply,fockD_apply]
  ring

theorem blockTensor_even (x:Reused.Fk (Fin d)) (y:Reused.Fk (Fin e))
    (hx:IsEvenFock x) (hy:IsEvenFock y) : IsEvenFock (blockTensor x y) := by
  intro S hS
  rw [← blockUnion_split S,blockTensor_apply]
  by_cases hI:Even (blockLeft S).card
  · have hn:¬Even (blockRight S).card := by
      intro hh
      apply hS
      rw [← blockUnion_split S,blockUnion_card]
      exact hI.add hh
    rw [hy _ hn,mul_zero]
  · rw [hx _ hI,zero_mul]

theorem blockWeight_prod_univ (a:Fin d→ℝ) (b:Fin e→ℝ) (f:ℝ→ℝ) :
    (∏ i:Fin (d+e), f (blockWeights a b i))=(∏ i:Fin d,f (a i))*(∏ j:Fin e,f (b j)) := by
  rw [Fin.prod_univ_add]
  simp

end
end YangEvenCuts
