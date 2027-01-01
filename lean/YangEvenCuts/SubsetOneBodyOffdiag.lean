import YangEvenCuts.SubsetOneBodySingles
import YangEvenCuts.SubsetOneBodyVariance
import YangEvenCuts.IteratedPairComm
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

noncomputable def subsetActiveTransfers (t:Fin n→ℝ) (j:ℕ) (S:Finset (Fin (2*n))):Finset (Fin (2*n)×Fin (2*n)):=
  Finset.univ.filter (fun p=>p.1≠p.2 ∧ Reused.cre p.1 (Reused.ann p.2 (subsetQ t j)) S≠0)

theorem subsetActive_card (t:Fin n→ℝ) (j:ℕ) (S:Finset (Fin (2*n))):
    (subsetActiveTransfers t j S).card≤2:=by
  let A:=subsetActiveTransfers t j S
  have H (p:Fin (2*n)×Fin (2*n)) (hp:p∈A):
      subsetSingles S={p.1,subsetMate p.2} ∧ p.1≠subsetMate p.2:=by
    have hh:= (Finset.mem_filter.mp hp).2
    exact subset_transfer_singles t j p.1 p.2 hh.1 S hh.2
  have hcard:A.card≤(subsetSingles S).card:=by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      change p.1∈subsetSingles S
      rw [(H p hp).1]
      simp
    · intro p hp q hq hpq
      have e: p.1=q.1:=hpq
      have h1:=H p hp
      have h2:=H q hq
      have he:subsetMate p.2∈({q.1,subsetMate q.2}:Finset (Fin (2*n))):=by rw [←h2.1,h1.1]; simp
      have hm:subsetMate p.2=subsetMate q.2:=by
        rcases Finset.mem_insert.mp he with hh|hh
        · exact False.elim (h1.2 (e.trans hh.symm))
        · exact Finset.mem_singleton.mp hh
      have h2:p.2=q.2:=by rw [←subsetMate_involutive p.2,hm,subsetMate_involutive]
      exact Prod.ext e h2
  by_cases h:A.Nonempty
  · obtain ⟨p,hp⟩:=h
    rw [(H p hp).1,Finset.card_pair (H p hp).2] at hcard
    exact hcard
  · have hh:A=∅:=Finset.not_nonempty_iff_eq_empty.mp h
    simp [A,hh]

noncomputable def subsetOffdiagAction (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (x:PlaneFock n):PlaneFock n:=
  ∑ p:Fin (2*n)×Fin (2*n),if p.1≠p.2 then H p.1 p.2 • Reused.cre p.1 (Reused.ann p.2 x) else 0

theorem subsetOffdiag_coeff (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (t:Fin n→ℝ) (j:ℕ) (S:Finset (Fin (2*n))):
    subsetOffdiagAction H (subsetQ t j) S=
      ∑ p∈subsetActiveTransfers t j S,H p.1 p.2*Reused.cre p.1 (Reused.ann p.2 (subsetQ t j)) S:=by
  unfold subsetOffdiagAction subsetActiveTransfers
  rw [WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h:p.1=p.2
  · simp [h]
  · by_cases h0:Reused.cre p.1 (Reused.ann p.2 (subsetQ t j)) S=0
    · simp [h,h0,PiLp.smul_apply]
    · simp [h,h0,PiLp.smul_apply]

theorem subsetOffdiag_zero_paired (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (t:Fin n→ℝ) (j:ℕ) (I:Finset (Fin n)):
    subsetOffdiagAction H (subsetQ t j) (pairCoords I)=0:=by
  rw [subsetOffdiag_coeff]
  apply Finset.sum_eq_zero
  intro p hp
  have hh:=(Finset.mem_filter.mp hp).2
  obtain ⟨he,hne⟩:=subset_transfer_singles t j p.1 p.2 hh.1 _ hh.2
  rw [subsetSingles_paired] at he
  have Hmem:p.1∈({p.1,subsetMate p.2}:Finset (Fin (2*n))):=by simp
  rw [←he] at Hmem
  simp at Hmem

theorem subsetActive_sum_sq (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (t:Fin n→ℝ) (j:ℕ) (S:Finset (Fin (2*n))):
    ‖subsetOffdiagAction H (subsetQ t j) S‖^2≤
      2*(∑ p:Fin (2*n)×Fin (2*n), if p.1≠p.2 then ‖H p.1 p.2*Reused.cre p.1 (Reused.ann p.2 (subsetQ t j)) S‖^2 else 0):=by
  rw [subsetOffdiag_coeff]
  let A:=subsetActiveTransfers t j S
  let f:=fun p:Fin (2*n)×Fin (2*n)=>H p.1 p.2*Reused.cre p.1 (Reused.ann p.2 (subsetQ t j)) S
  have H1:=pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le A f) 2
  have H2:=Finset.sum_mul_sq_le_sq_mul_sq A (fun _=>(1:ℝ)) (fun p=>‖f p‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at H2
  have hA:(A.card:ℝ)≤2:=by exact_mod_cast subsetActive_card t j S
  have H3:=mul_le_mul_of_nonneg_right hA (show 0≤∑ p∈A,‖f p‖^2 from Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  apply H1.trans (H2.trans (H3.trans ?_))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _=∑ p∈A,if p.1≠p.2 then ‖f p‖^2 else 0:=by
      apply Finset.sum_congr rfl; intro p hp; rw [ite_eq_left (Finset.mem_filter.mp hp).2.1]
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _=>by split_ifs <;> positivity)

end YangEvenCuts
