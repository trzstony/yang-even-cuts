import YangEvenCuts.SubsetOneBodyDiagonal
import YangEvenCuts.WickPhysicalDerivative
import YangEvenCuts.WickEulerMass
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 650000
variable {n:ℕ}

theorem subsetPairCoords_sum (I:Finset (Fin n)) (h:Fin (2*n)→ℝ):
    ∑ k∈pairCoords I,h k=∑ i∈I,(h (evenCoord i)+h (oddCoord i)):=by
  unfold pairCoords
  have hd:Disjoint (I.image evenCoord) (I.image oddCoord):=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hx
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hy
    exact even_ne_odd i j (hi.trans hj.symm)
  rw [Finset.sum_union hd,Finset.sum_image (fun a _ b _ h=>evenCoord_injective n h),
    Finset.sum_image (fun a _ b _ h=>oddCoord_injective n h),Finset.sum_add_distrib]

theorem subsetPhysicalDiagonal_apply (h:Fin (2*n)→ℝ) (x:PlaneFock n) (S:Finset (Fin (2*n))):
    physicalOneBody (Matrix.diagonal (fun i=>(h i:ℂ))) x S=
      ((∑ i∈S,h i:ℝ):ℂ)*x S:=by
  classical
  unfold physicalOneBody
  simp only [LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  have H (i:Fin (2*n)):(∑ j:Fin (2*n),((Matrix.diagonal fun k=>(h k:ℂ)) i j • (Reused.cre i*Reused.ann j)) x S)=
      (h i:ℂ)*(if i∈S then x S else 0):=by
    rw [Finset.sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq,LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul,mul_apply_eq_comp,wickEuler_phys_cre_ann_coord]
    · intro j hj hji
      rw [Matrix.diagonal_apply_ne _ hji.symm,zero_smul,LinearMap.zero_apply,PiLp.zero_apply]
    · simp
  simp_rw [H,mul_ite,mul_zero,←Finset.sum_filter]
  rw [show Finset.univ.filter (fun i:Fin (2*n)=>i∈S)=S by ext i; simp,←Finset.sum_mul]
  push_cast
  rfl

theorem subsetDiagonal_variance (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ) (he:0<subsetElem Finset.univ t j)
    (h:Fin (2*n)→ℝ):
    let z:=fun i=>h (evenCoord i)+h (oddCoord i)
    let μ:=∑ i:Fin n,z i*subsetInclusion Finset.univ t j {i}
    ‖physicalOneBody (Matrix.diagonal (fun i=>(h i:ℂ))) (subsetQ t j)-(μ:ℂ) • subsetQ t j‖^2=
      subsetLinearVariance Finset.univ t z j:=by
  dsimp only
  let z:=fun i:Fin n=>h (evenCoord i)+h (oddCoord i)
  let μ:=∑ i:Fin n,z i*subsetInclusion Finset.univ t j {i}
  let x:=subsetQ t j
  let y:=physicalOneBody (Matrix.diagonal (fun i=>(h i:ℂ))) x-(μ:ℂ) • x
  have hy (S:Finset (Fin (2*n))):y S=(((∑ i∈S,h i)-μ:ℝ):ℂ)*x S:=by
    unfold y
    rw [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,subsetPhysicalDiagonal_apply]
    push_cast
    ring
  have hY (S:Finset (Fin (2*n))) (hS:∀ I:Finset (Fin n),I.card=j→pairCoords I≠S):y S=0:=by
    rw [hy]
    have hzero:x S=0:=by
      by_cases hc:S.card=2*j
      · apply subsetQ_nonpaired
        intro I hi
        have hc':=congrArg Finset.card hi
        rw [pairCoords_card,hc] at hc'
        exact hS I (by omega) hi
      · exact subsetQ_grade _ _ _ hc
    rw [hzero,mul_zero]
  change ‖y‖^2=subsetLinearVariance Finset.univ t z j
  rw [subsetPaired_norm_sum y j hY]
  unfold subsetLinearVariance
  apply Finset.sum_congr rfl
  intro I hi
  rw [hy,subsetPairCoords_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  change ((∑ i∈I,z i)-μ)^2*‖subsetQ t j (pairCoords I)‖^2=_
  rw [subsetQ_coeff_normSq t ht j he I (Finset.mem_powersetCard.mp hi).2]
  have H:subsetLinearSample Finset.univ z I=∑ i∈I,z i:=by unfold subsetLinearSample; rw [←Finset.sum_filter]; simp
  rw [H]
  ring

theorem subsetDiagonal_variance_bound (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ) (he:0<subsetElem Finset.univ t j)
    (h:Fin (2*n)→ℝ):
    let z:=fun i=>h (evenCoord i)+h (oddCoord i)
    let μ:=∑ i:Fin n,z i*subsetInclusion Finset.univ t j {i}
    ‖physicalOneBody (Matrix.diagonal (fun i=>(h i:ℂ))) (subsetQ t j)-(μ:ℂ) • subsetQ t j‖^2≤4*(∑ k:Fin (2*n),(h k)^2):=by
  dsimp only
  rw [subsetDiagonal_variance t ht j he h]
  let z:=fun i:Fin n=>h (evenCoord i)+h (oddCoord i)
  have H:=subsetLinearVariance_bound (Finset.univ:Finset (Fin n)) t z j he (fun i _=>ht i)
  refine H.trans ?_
  have hP:pairCoords (Finset.univ:Finset (Fin n))=Finset.univ:=by
    ext k
    obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
    simp [coord_mem]
  have hsum:=subsetPairCoords_sum (Finset.univ:Finset (Fin n)) (fun k=>h k^2)
  rw [hP] at hsum
  rw [hsum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  let p:=subsetInclusion (Finset.univ:Finset (Fin n)) t j {i}
  have hp:=subsetInclusion_bounds (Finset.univ:Finset (Fin n)) t j {i} he (fun k _=>ht k)
  have hp1:p*(1-p)≤1:=by nlinarith [sq_nonneg p]
  have H1:=mul_le_mul_of_nonneg_right hp1 (sq_nonneg (z i))
  have H2:(z i)^2≤2*(h (evenCoord i)^2+h (oddCoord i)^2):=by unfold z; nlinarith [sq_nonneg (h (evenCoord i)-h (oddCoord i))]
  change 2*(p*(1-p)*(z i)^2)≤_
  nlinarith only [H1,H2]

end YangEvenCuts
