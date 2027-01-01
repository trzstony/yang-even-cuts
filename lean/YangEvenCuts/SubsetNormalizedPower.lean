import YangEvenCuts.InverseWeightedPower
import YangEvenCuts.SubsetVarianceBound
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem subset_monomial_normSq (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ):
    normSq (inversePairedMonomial (fun i=>Real.sqrt (t i)) j)=subsetElem Finset.univ t j:=by
  unfold normSq subsetElem
  apply Finset.sum_bij (fun I _=>I.val)
  · intro I hI
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,I.property⟩
  · intro I _ J _ h
    exact Subtype.ext h
  · intro S hS
    exact ⟨⟨S,(Finset.mem_powersetCard.mp hS).2⟩,Finset.mem_univ _,rfl⟩
  · intro I hI
    unfold inversePairedMonomial
    rw [norm_prod,←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (ht i)]

theorem subset_power_normSq (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ):
    normSq (twoPower (inversePairForm (fun i=>Real.sqrt (t i))) j)=
      (j.factorial:ℝ)^2*subsetElem Finset.univ t j:=by
  rw [inversePairForm_twoPower,embedPaired_normSq]
  unfold normSq
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  rw [←Finset.mul_sum]
  simp only [Complex.norm_natCast,Nat.cast_ofNat]
  congr 1
  exact subset_monomial_normSq t ht j

noncomputable def subsetQ (t:Fin n→ℝ) (j:ℕ):PlaneFock n:=
  gradeEmbed (Q (inversePairForm (fun i=>Real.sqrt (t i))) j)

theorem subsetQ_coeff (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ) (he:0<subsetElem Finset.univ t j) (I:Finset (Fin n)) (hI:I.card=j):
    subsetQ t j (pairCoords I)=((Real.sqrt (subsetElem Finset.univ t j):ℂ)⁻¹)*∏ i∈I,(Real.sqrt (t i):ℂ):=by
  unfold subsetQ Q
  rw [gradeEmbed_at,dite_eq_left (by rw [pairCoords_card,hI])]
  unfold normForm
  rw [subset_power_normSq t ht j,inversePairForm_twoPower]
  change ((Real.sqrt ((j.factorial:ℝ)^2*subsetElem Finset.univ t j))⁻¹:ℝ)*embedPaired ((j.factorial:ℂ) • inversePairedMonomial (fun i=>Real.sqrt (t i)) j) (pairIndex (⟨I,hI⟩:DetIndex n j))=_
  rw [embedPaired_at,Pi.smul_apply,smul_eq_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
  unfold inversePairedMonomial
  push_cast
  have hfac:(j.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero j
  have hE:(Real.sqrt (subsetElem Finset.univ t j):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 he).ne'
  field_simp
  <;> ring

theorem subsetQ_nonpaired (t:Fin n→ℝ) (j:ℕ) (S:Finset (Fin (2*n)))
    (hS:∀ I:Finset (Fin n),pairCoords I≠S):subsetQ t j S=0:=by
  unfold subsetQ Q
  rw [gradeEmbed_at]
  split_ifs with h
  · unfold normForm
    rw [inversePairForm_twoPower]
    have hh:∀ I:DetIndex n j,pairIndex I≠(⟨S,h⟩:DetIndex (2*n) (2*j)):=by
      intro I he
      exact hS I.val (congrArg (fun K:DetIndex (2*n) (2*j)=>K.val) he)
    rw [embedPaired_zero _ _ hh,mul_zero]
  · rfl

theorem subsetQ_grade (t:Fin n→ℝ) (j:ℕ) (S:Finset (Fin (2*n))) (h:S.card≠2*j):subsetQ t j S=0:=gradeEmbed_support _ _ h

theorem subsetQ_norm (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ) (he:0<subsetElem Finset.univ t j):
    ‖subsetQ t j‖=1:=by
  have hn:0<normSq (twoPower (inversePairForm (fun i=>Real.sqrt (t i))) j):=by
    rw [subset_power_normSq t ht j]
    exact mul_pos (sq_pos_of_ne_zero (by exact_mod_cast Nat.factorial_ne_zero j)) he
  let v:=twoPower (inversePairForm (fun i=>Real.sqrt (t i))) j
  have H:normForm v=((Real.sqrt (normSq v):ℂ)⁻¹) • v:=by
    funext I
    unfold normForm
    simp
  change ‖gradeEmbed (normForm v)‖=1
  rw [H,gradeEmbed_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have heq:‖gradeEmbed v‖=Real.sqrt (normSq v):=by
    have hh:=gradeEmbed_norm v
    exact (Real.sqrt_sq (norm_nonneg (gradeEmbed v))).symm.trans (congrArg Real.sqrt hh)
  rw [heq,inv_mul_cancel₀ (Real.sqrt_pos.2 hn).ne']

end YangEvenCuts
