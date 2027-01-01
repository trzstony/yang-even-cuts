import YangEvenCuts.SectorThreeCost
import YangEvenCuts.SectorColorStrip
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 900000
variable {ι:Type*} [DecidableEq ι] [Fintype ι]

noncomputable def sectorArraySq (a:ℕ) (u:Finset ι→ℝ):ℝ:=
    ∑ P∈(Finset.univ:Finset ι).powersetCard a,(u P)^2
noncomputable def sectorArrayConv (a:ℕ) (u v:Finset ι→ℝ) (B:Finset ι):ℝ:=
    ∑ P∈B.powersetCard a,u P*v (B\P)
noncomputable def sectorArrayTriple (a q:ℕ) (u v w:Finset ι→ℝ):ℝ:=
    ∑ B∈(Finset.univ:Finset ι).powersetCard (a+q),sectorArrayConv a u v B*w B

theorem sectorArraySq_nonneg (a:ℕ) (u:Finset ι→ℝ):0≤sectorArraySq a u:=
    Finset.sum_nonneg (fun _ _=>sq_nonneg _)

theorem sectorArraySq_cast (a:ℕ) (u:Finset ι→ℝ):
    sectorNormSq Finset.univ a (fun P=>(u P:ℂ))=sectorArraySq a u:=by
  unfold sectorNormSq sectorArraySq
  apply Finset.sum_congr rfl
  intro P hP
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem sectorArrayConv_cast (a:ℕ) (u v:Finset ι→ℝ) (B:Finset ι):
    sectorMul a (fun P=>(u P:ℂ)) (fun P=>(v P:ℂ)) B=(sectorArrayConv a u v B:ℂ):=by
  simp [sectorMul,sectorArrayConv]

theorem sectorArrayTriple_bound (a q t:ℕ) (hn:Fintype.card ι=a+q+t)
    (u v w:Finset ι→ℝ):
    sectorArrayTriple a q u v w ≤ Real.sqrt (yang a q t)*Real.sqrt (sectorArraySq a u)*
      Real.sqrt (sectorArraySq q v)*Real.sqrt (sectorArraySq (a+q) w):=by
  have H:=sector_paired_bound (Finset.univ:Finset ι) a q t (by simpa using hn)
    (fun P=>(u P:ℂ)) (fun P=>(v P:ℂ))
  have he:sectorNormSq Finset.univ (a+q) (sectorMul a (fun P=>(u P:ℂ)) (fun P=>(v P:ℂ)))=
      sectorArraySq (a+q) (sectorArrayConv a u v):=by
    unfold sectorNormSq sectorArraySq
    apply Finset.sum_congr rfl
    intro P hP
    rw [sectorArrayConv_cast,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [he,sectorArraySq_cast,sectorArraySq_cast] at H
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) ((Finset.univ:Finset ι).powersetCard (a+q))
    (sectorArrayConv a u v) w
  change sectorArrayTriple a q u v w ^ 2≤sectorArraySq (a+q) (sectorArrayConv a u v)*sectorArraySq (a+q) w at hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (yang_pos _ _ _).le,
    Real.sq_sqrt (sectorArraySq_nonneg _ _),Real.sq_sqrt (sectorArraySq_nonneg _ _),Real.sq_sqrt (sectorArraySq_nonneg _ _)]
  exact hc.trans (mul_le_mul_of_nonneg_right H (sectorArraySq_nonneg _ _))

theorem sectorArraySq_sum_le (Q:Finset ℕ) (f:ℕ→ℕ) (hf:Set.InjOn f ↑Q) (u:Finset ι→ℝ):
    ∑ q∈Q,sectorArraySq (f q) u≤∑ P,(u P)^2:=by
  classical
  unfold sectorArraySq
  rw [←Finset.sum_biUnion]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  · intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro P hP hP'
    have H:(f a)=(f b):=(Finset.mem_powersetCard.mp hP).2.symm.trans (Finset.mem_powersetCard.mp hP').2
    exact hab (hf ha hb H)

theorem sectorArray_grouped_bound (a:ℕ) (Q:Finset ℕ) (L:ℝ) (hL:0≤L)
    (ht:∀ q∈Q,a+q≤Fintype.card ι)
    (hY:∀ q∈Q,yang a q (Fintype.card ι-a-q)≤L)
    (u v w:Finset ι→ℝ):
    ∑ q∈Q,sectorArrayTriple a q u v w≤ Real.sqrt L*
      Real.sqrt (∑ P,(u P)^2)*Real.sqrt (∑ P,(v P)^2)*Real.sqrt (∑ P,(w P)^2):=by
  let U:=Real.sqrt (∑ P,(u P)^2)
  let V:=fun q=>Real.sqrt (sectorArraySq q v)
  let W:=fun q=>Real.sqrt (sectorArraySq (a+q) w)
  have hU:Real.sqrt (sectorArraySq a u)≤U:=by
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  have H:∑ q∈Q,sectorArrayTriple a q u v w≤∑ q∈Q,Real.sqrt L*U*V q*W q:=by
    apply Finset.sum_le_sum
    intro q hq
    refine (sectorArrayTriple_bound a q (Fintype.card ι-a-q) (by have H:=ht q hq; omega) u v w).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt (hY q hq)) hU (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hv:∑ q∈Q,(V q)^2≤∑ P,(v P)^2:=by
    simp only [V,Real.sq_sqrt (sectorArraySq_nonneg _ _)]
    exact sectorArraySq_sum_le Q id (fun _ _ _ _ H=>H) v
  have hw:∑ q∈Q,(W q)^2≤∑ P,(w P)^2:=by
    simp only [W,Real.sq_sqrt (sectorArraySq_nonneg _ _)]
    exact sectorArraySq_sum_le Q (fun q=>a+q) (fun i _ j _ H=>Nat.add_left_cancel H) w
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Q V W
  have hc':∑ q∈Q,V q*W q ≤ Real.sqrt (∑ P,(v P)^2)*Real.sqrt (∑ P,(w P)^2):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _)),Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
    exact hc.trans (mul_le_mul hv hw (Finset.sum_nonneg (fun _ _=>sq_nonneg _)) (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))
  calc
    _≤_:=H
    _=Real.sqrt L*U*(∑ q∈Q,V q*W q):=by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
    _≤_:=by
      have H:=mul_le_mul_of_nonneg_left hc' (show 0≤Real.sqrt L*U by positivity)
      convert H using 1
      ring
end YangEvenCuts
