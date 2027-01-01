import YangEvenCuts.SubsetOneBodyOffdiag
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem subsetOffdiag_norm (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ)
    (he:0<subsetElem Finset.univ t j):
    ‖subsetOffdiagAction H (subsetQ t j)‖^2≤
      2*(∑ p:Fin (2*n)×Fin (2*n),if p.1≠p.2 then ‖H p.1 p.2‖^2 else 0):=by
  let x:=subsetQ t j
  have hx:‖x‖=1:=subsetQ_norm t ht j he
  rw [EuclideanSpace.norm_sq_eq]
  have H1:=Finset.sum_le_sum (fun S (_:S∈(Finset.univ:Finset (Finset (Fin (2*n)))))=>subsetActive_sum_sq H t j S)
  apply H1.trans
  rw [←Finset.mul_sum,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro p hp
  by_cases h:p.1=p.2
  · simp [h]
  · simp only [h,ne_eq,not_false_eq_true,ite_true]
    rw [←show ‖H p.1 p.2 • Reused.cre p.1 (Reused.ann p.2 x)‖^2=
        ∑ S:Finset (Fin (2*n)),‖H p.1 p.2*Reused.cre p.1 (Reused.ann p.2 x) S‖^2 from by
          rw [EuclideanSpace.norm_sq_eq]; rfl,norm_smul,mul_pow]
    have hn:‖Reused.cre p.1 (Reused.ann p.2 x)‖≤1:=by
      rw [←Reused.star_ann]
      exact (cre_contraction _ _).trans ((ann_contraction _ _).trans hx.le)
    have H2:=pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [one_pow] at H2
    exact mul_le_of_le_one_right (sq_nonneg _) H2

theorem subsetOneBody_split (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (x:PlaneFock n):
    physicalOneBody H x=physicalOneBody (Matrix.diagonal (fun i=>H i i)) x+subsetOffdiagAction H x:=by
  unfold physicalOneBody subsetOffdiagAction
  rw [LinearMap.sum_apply,LinearMap.sum_apply,Fintype.sum_prod_type]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,mul_apply_eq_comp]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h:i=j
  · subst j; simp
  · simp [h,Matrix.diagonal_apply_ne _ h]

theorem subsetOneBody_covariance_coord (H:Matrix (Fin (2*n)) (Fin (2*n)) ℂ) (hH:H.IsHermitian)
    (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ) (he:0<subsetElem Finset.univ t j):
    let z:=fun i:Fin n=>(H (evenCoord i) (evenCoord i)).re+(H (oddCoord i) (oddCoord i)).re
    let μ:=∑ i:Fin n,z i*subsetInclusion Finset.univ t j {i}
    ‖physicalOneBody H (subsetQ t j)-(μ:ℂ) • subsetQ t j‖^2≤4*(∑ p:Fin (2*n)×Fin (2*n),‖H p.1 p.2‖^2):=by
  dsimp only
  let h:=fun i:Fin (2*n)=>(H i i).re
  let z:=fun i:Fin n=>h (evenCoord i)+h (oddCoord i)
  let μ:=∑ i:Fin n,z i*subsetInclusion Finset.univ t j {i}
  let x:=subsetQ t j
  let D:=physicalOneBody (Matrix.diagonal (fun i=>(h i:ℂ))) x-(μ:ℂ) • x
  let O:=subsetOffdiagAction H x
  have hdiag (i:Fin (2*n)):H i i=(h i:ℂ):=by
    have HH:=congrFun (congrFun hH i) i
    change star (H i i)=H i i at HH
    apply Complex.ext
    · simp [h]
    · have HIm:=congrArg Complex.im HH
      rw [Complex.star_def,Complex.conj_im] at HIm
      simp only [Complex.ofReal_im]; linarith
  have heq:physicalOneBody H x-(μ:ℂ) • x=D+O:=by
    rw [subsetOneBody_split]
    have H1:(fun i=>H i i)=(fun i=>(h i:ℂ)):=funext hdiag
    rw [H1]
    unfold D O
    abel
  have hd:‖D‖^2≤4*(∑ i:Fin (2*n),h i^2):=subsetDiagonal_variance_bound t ht j he h
  have ho:‖O‖^2≤2*(∑ p:Fin (2*n)×Fin (2*n),if p.1≠p.2 then ‖H p.1 p.2‖^2 else 0):=subsetOffdiag_norm H t ht j he
  have horth:Inner.inner ℂ D O=0:=by
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro S hS
    by_cases hh:∃ I:Finset (Fin n),pairCoords I=S
    · obtain ⟨I,rfl⟩:=hh
      have H0:O (pairCoords I)=0:=subsetOffdiag_zero_paired H t j I
      simp [H0]
    · have H0:x S=0:=subsetQ_nonpaired _ _ _ (fun I hI=>hh ⟨I,hI⟩)
      have H1:D S=0:=by unfold D; rw [PiLp.sub_apply,PiLp.smul_apply,subsetPhysicalDiagonal_apply,H0,mul_zero,smul_zero,sub_zero]
      simp [H1]
  have Hsum:(∑ p:Fin (2*n)×Fin (2*n),‖H p.1 p.2‖^2)=
      (∑ i:Fin (2*n),h i^2)+∑ p:Fin (2*n)×Fin (2*n),if p.1≠p.2 then ‖H p.1 p.2‖^2 else 0:=by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←Finset.sum_erase_add Finset.univ (fun k:Fin (2*n)=>‖H i k‖^2) (Finset.mem_univ i)]
    rw [←Finset.sum_erase_add Finset.univ (fun k:Fin (2*n)=>if i≠k then ‖H i k‖^2 else 0) (Finset.mem_univ i)]
    simp only [ne_eq,not_true_eq_false,ite_false,add_zero,hdiag i,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [ite_eq_left (Ne.symm (Finset.ne_of_mem_erase hk))]
  change ‖physicalOneBody H x-(μ:ℂ) • x‖^2≤_
  rw [heq,norm_add_sq (𝕜:=ℂ),horth,Hsum]
  simp only [map_zero,mul_zero,add_zero]
  have Hnon:0≤∑ p:Fin (2*n)×Fin (2*n),if p.1≠p.2 then ‖H p.1 p.2‖^2 else 0:=Finset.sum_nonneg (fun p _=>by split_ifs <;> positivity)
  linarith only [hd,ho,Hnon]

end YangEvenCuts
