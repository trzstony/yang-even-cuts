import YangEvenCuts.SubsetPolarSelection
import YangEvenCuts.TransportYNorm
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 600000
variable {n:ℕ}

theorem subsetGradeProject_other (k l:ℕ) (x:PlaneFock n)
    (hx:gradeProject (2*n) l x=x) (hne:k≠l):gradeProject (2*n) k x=0:=by
  ext S
  rw [gradeProject_apply]
  by_cases h:S.card=k
  · rw [ite_eq_left h]
    have H:=congrArg (fun z:PlaneFock n=>z S) hx
    rw [gradeProject_apply,ite_eq_right (by omega)] at H
    exact H.symm
  · rw [ite_eq_right h]
    rfl

theorem subsetGradeProject_sum (s:Finset ℕ) (f:ℕ→PlaneFock n) (hf:∀ j∈s,gradeProject (2*n) (2*j) (f j)=f j)
    (k:ℕ) (hk:k∈s): gradeProject (2*n) (2*k) (∑ j∈s,f j)=f k:=by
  rw [map_sum,Finset.sum_eq_single k]
  · exact hf k hk
  · intro j hj hne
    exact subsetGradeProject_other _ _ _ (hf j hj) (by omega)
  · exact fun h=>False.elim (h hk)

theorem subsetGradeProject_mass (s:Finset ℕ) (x:PlaneFock n):
    ∑ j∈s,‖gradeProject (2*n) (2*j) x‖^2≤‖x‖^2:=by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S hS
  simp only [gradeProject_apply]
  by_cases h: ∃ j∈s,S.card=2*j
  · obtain ⟨j,hj,he⟩:=h
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left he]
    · intro k hk hne
      rw [ite_eq_right (by omega),norm_zero,zero_pow (by decide)]
    · exact fun hn=>False.elim (hn hj)
  · push_neg at h
    have H:(∑ j∈s,‖if S.card=2*j then x S else 0‖^2)=0:=by
      apply Finset.sum_eq_zero
      intro j hj
      rw [ite_eq_right (h j hj),norm_zero,zero_pow (by decide)]
    rw [H]
    positivity

theorem subsetTransport_component (w:Form (2*n) 2) (r:ℕ) (K u:ℝ) (X:PlaneFock n)
    (hX:gradeProject (2*n) (2*r) X=X) (j:ℕ) (hj:j∈transportYSupport n r K):
    gradeProject (2*n) (2*j) (transportY w r K u X)=transportYComponent w r j u X:=by
  unfold transportY
  exact subsetGradeProject_sum _ _ (fun k _=>transportYComponent_grade w r k u X hX) j hj

theorem subsetTransport_defect (w:Form (2*n) 2) (r:ℕ) (hr:r≤n) (K u:ℝ)
    (X:PlaneFock n) (hX:gradeProject (2*n) (2*r) X=X) (hNX:‖X‖≤1)
    (s:Finset ℕ) (hs:s⊆transportYSupport n r K):
    let g:=fun j=>transportBinomWeight n j ((r:ℝ)/(n:ℝ))
    ∑ j∈s,((g j)^2-‖transportYComponent w r j u X‖^2)≤1-‖transportY w r K u X‖^2:=by
  dsimp only
  have hnon (j:ℕ):0≤(transportBinomWeight n j ((r:ℝ)/(n:ℝ)))^2-‖transportYComponent w r j u X‖^2:=by
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (transportYComponent_norm w r j u X hNX) 2)
  have H:=Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _=>hnon j)
  apply H.trans
  rw [Finset.sum_sub_distrib,←transportY_norm_sq w r K u X hX]
  have ha:0≤(r:ℝ)/(n:ℝ):=by positivity
  have ha1:(r:ℝ)/(n:ℝ)≤1:=by
    by_cases hn:n=0
    · simp [hn]
    · exact (div_le_one (by positivity :0<(n:ℝ))).mpr (by exact_mod_cast hr)
  have HH:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun h:ℕ=>|(h:ℝ)-(r:ℝ)|≤3*K*Real.sqrt (particleR n r)) (Finset.range (n+1))) (fun j _ _=>sq_nonneg (transportBinomWeight n j ((r:ℝ)/(n:ℝ))))
  change (∑ j∈transportYSupport n r K,(transportBinomWeight n j ((r:ℝ)/(n:ℝ)))^2)≤_ at HH
  rw [transport_binomial_squares n _ ha ha1] at HH
  linarith

end YangEvenCuts
