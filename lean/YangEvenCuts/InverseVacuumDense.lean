import YangEvenCuts.InverseGraphNormalize
namespace YangEvenCuts
open Set
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n d:ℕ}

def inverseEvenVacuumSet (n:ℕ):Set (PlaneFock n):=
  {x| x∈inverseOrbit (fockDelta ∅) ∧ InverseFixedParity 0 x}

def inverseRegularVacuumSet (n:ℕ):Set (PlaneFock n):=
  {x|x∈inverseEvenVacuumSet n ∧ x ∅≠0}

theorem inversePlaneRotation_zero (i j:Fin d) (ζ:ℂ) (f:Reused.Fk (Fin d)):
    inversePairRotation i j ζ 0 f=f:=by simp [inversePairRotation,generalRotation]

theorem inversePlaneRotation_continuous (i j:Fin d) (ζ:ℂ) (f:Reused.Fk (Fin d)):
    Continuous (fun t:ℝ=>inversePairRotation i j ζ t f):=by
  let C:=ζ • inversePairCreator i j
  have he:(fun t:ℝ=>inversePairRotation i j ζ t f)=
      fun t=>f+((Real.cos t-1:ℝ):ℂ) • ((C*star C+star C*C) f)+(Real.sin t:ℂ) • ((C-star C) f):=by
    funext t
    simp only [inversePairRotation,generalRotation,LinearMap.add_apply,LinearMap.smul_apply,one_apply_eq_self]
    rfl
  rw [he]
  exact (continuous_const.add ((Complex.continuous_ofReal.comp (Real.continuous_cos.sub continuous_const)).smul continuous_const)).add
    ((Complex.continuous_ofReal.comp Real.continuous_sin).smul continuous_const)

theorem inversePlaneRotation_diff (i j:Fin d) (t:ℝ) (f:Reused.Fk (Fin d)):
    inversePairRotation i j 1 t f-inversePairRotation i j 1 (-t) f=
      (2*(Real.sin t:ℂ)) • ((inversePairCreator i j-star (inversePairCreator i j)) f):=by
  unfold inversePairRotation generalRotation
  simp only [one_smul,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,neg_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.neg_apply,one_apply_eq_self]
  module

theorem inversePairGenerator_empty_nonzero (i j:Fin d) (hij:i≠j) (f:Reused.Fk (Fin d)) (T:Finset (Fin d))
    (hi:i∉T) (hj:j∉T) (h:f (insert i (insert j T))≠0):
    ((inversePairCreator i j-star (inversePairCreator i j)) f) T≠0:=by
  unfold inversePairCreator
  have hstar (i:Fin d):star (Reused.cre i)=Reused.ann i:=by rw [←Reused.star_ann,star_star]
  rw [LinearMap.sub_apply,PiLp.sub_apply,star_mul,hstar,hstar,mul_apply_eq_comp,mul_apply_eq_comp,Reused.cre_apply,if_neg hi,Reused.ann_apply,if_neg hj,Reused.ann_apply,if_neg (by simp [hij,hi])]
  simp only [zero_sub,neg_ne_zero]
  exact mul_ne_zero (by unfold Reused.sg; exact pow_ne_zero _ (by norm_num)) (mul_ne_zero (by unfold Reused.sg; exact pow_ne_zero _ (by norm_num)) h)

theorem inverseEvenVacuum_plane (f:PlaneFock n) (hf:f∈inverseEvenVacuumSet n) (i j:Fin (2*n)) (hij:i≠j) (t:ℝ):
    inversePairRotation i j 1 t f∈inverseEvenVacuumSet n:=by
  obtain ⟨h₁,h₂⟩:=hf
  refine ⟨inverseOrbit_step _ f _ (InverseOrbitGenerator.plane i j hij 1 (by simp) t) h₁,?_⟩
  apply (inverseParityEigen _ _).2
  rw [←mul_apply_eq_comp,(inversePairParity_commute i j 1 t).eq,mul_apply_eq_comp,(inverseParityEigen f 0).1 h₂,pow_zero,one_smul,one_smul]

theorem inverseRegularVacuum_dense (n:ℕ):
    inverseEvenVacuumSet n⊆closure (inverseRegularVacuumSet n):=by
  have H:∀ k:ℕ,∀ (f:PlaneFock n) (S:Finset (Fin (2*n))),S.card=k→Even k→f∈inverseEvenVacuumSet n→f S≠0→f∈closure (inverseRegularVacuumSet n):=by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih=>
      intro f S hk he hf hS
      by_cases h:S.card=0
      · have H:S=∅:=Finset.card_eq_zero.mp h
        subst S
        exact subset_closure ⟨hf,hS⟩
      · have hk2:2 ≤ k:=by rw [←hk]; have he':Even S.card:=hk.symm ▸ he; rw [Nat.even_iff] at he'; omega
        have hne:S.Nonempty:=Finset.card_ne_zero.mp h
        obtain ⟨i,hi⟩:=hne
        have hne':(S.erase i).Nonempty:=by apply Finset.card_ne_zero.mp; rw [Finset.card_erase_of_mem hi,hk]; omega
        obtain ⟨j,hj⟩:=hne'
        have hij:i≠j:=(Finset.ne_of_mem_erase hj).symm
        have hjS:j∈S:=Finset.mem_of_mem_erase hj
        let T:Finset (Fin (2*n)):=(S.erase i).erase j
        have hT:T.card=k-2:=by unfold T; rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem hi,hk]; omega
        have hTi:i∉T:=by simp [T]
        have hTj:j∉T:=Finset.notMem_erase _ _
        have hTS:insert i (insert j T)=S:=by unfold T; rw [Finset.insert_erase hj,Finset.insert_erase hi]
        have he':Even (k-2):=by rw [Nat.even_iff] at ⊢ he; omega
        by_cases hsmall:f T≠0
        · exact ih (k-2) (by omega) f T hT he' hf hsmall
        · rw [Metric.mem_closure_iff]
          intro ε hε
          have hcont:ContinuousAt (fun t:ℝ=>inversePairRotation i j 1 t f) 0:=(inversePlaneRotation_continuous i j 1 f).continuousAt
          rw [Metric.continuousAt_iff] at hcont
          obtain ⟨δ,hδ,hδclose⟩:=hcont ε hε
          let t:=min (δ/2) (Real.pi/2)
          have ht:0 < t:=lt_min (by linarith) (by linarith [Real.pi_pos])
          have htδ:t< δ:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have htπ:t< Real.pi:=lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
          have htclose:dist t 0< δ:=by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; exact htδ
          have htclose':dist (-t) 0< δ:=by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos ht]; exact htδ
          have hnear:=hδclose htclose
          have hnear':=hδclose htclose'
          rw [inversePlaneRotation_zero] at hnear hnear'
          let g:=inversePairRotation i j 1 t f
          let g':=inversePairRotation i j 1 (-t) f
          have hor:g T≠0∨g' T≠0:=by
            by_contra! H
            have Hdiff:=congrArg (fun x:PlaneFock n=>x T) (inversePlaneRotation_diff i j t f)
            change g T-g' T=(2*(Real.sin t:ℂ)) • ((inversePairCreator i j-star (inversePairCreator i j)) f) T at Hdiff
            rw [H.1,H.2,sub_self,smul_eq_mul] at Hdiff
            have hnz:=inversePairGenerator_empty_nonzero i j hij f T hTi hTj (hTS ▸ hS)
            exact (mul_ne_zero (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht htπ).ne')) hnz) Hdiff.symm
          -- To use the induction result we need a regular point within ε, not just a closure point.
          rcases hor with hg|hg'
          · have hgc:=ih (k-2) (by omega) g T hT he' (inverseEvenVacuum_plane f hf i j hij t) hg
            have hdist:dist g f< ε:=hnear
            rw [Metric.mem_closure_iff] at hgc
            obtain ⟨y,hy,hyg⟩:=hgc (ε-dist g f) (sub_pos.mpr hdist)
            exact ⟨y,hy,by linarith [dist_triangle f g y,dist_comm f g,dist_comm y g]⟩
          · have hgc:=ih (k-2) (by omega) g' T hT he' (inverseEvenVacuum_plane f hf i j hij (-t)) hg'
            have hdist:dist g' f< ε:=hnear'
            rw [Metric.mem_closure_iff] at hgc
            obtain ⟨y,hy,hyg⟩:=hgc (ε-dist g' f) (sub_pos.mpr hdist)
            exact ⟨y,hy,by linarith [dist_triangle f g' y,dist_comm f g',dist_comm y g']⟩
  intro f hf
  have hn:‖f‖=1:=(inverseOrbit_norm _ _ hf.1).trans (norm_fockDelta _)
  have hex:∃ S:Finset (Fin (2*n)),f S≠0:=by
    by_contra! H
    have hz:f=0:=by ext S; exact H S
    rw [hz,norm_zero] at hn
    norm_num at hn
  obtain ⟨S,hS⟩:=hex
  have he:Even S.card:=by
    rw [Nat.even_iff]
    by_contra h
    exact hS (hf.2 _ (by simpa using h))
  exact H S.card f S rfl he hf hS

end YangEvenCuts
