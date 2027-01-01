import YangEvenCuts.CutShuffle

/-! The square-root binomial factor in the actual physical particle cut.
The sorted block equality plus alternation of the particle factors gives
the full coordinate factorization. -/
namespace YangEvenCuts
open scoped BigOperators

theorem sqrt_cut_factorial (k l : ℕ) :
    Real.sqrt ((k+l).factorial : ℝ) =
      Real.sqrt ((k+l).choose k : ℝ) * Real.sqrt (k.factorial : ℝ) *
        Real.sqrt (l.factorial : ℝ) := by
  rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ (k+l).choose k),
      ← Real.sqrt_mul (by positivity : (0:ℝ) ≤ ((k+l).choose k : ℝ) * k.factorial)]
  congr 1
  have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ k+l by omega)
  rw [show k+l-k=l by omega] at h
  exact_mod_cast h.symm

noncomputable def cutTensor {d k l : ℕ} (ψ : Form d (k+l))
    (T : TensorIndex d k) (U : TensorIndex d l) : ℂ :=
  ∑ I, ∑ J, normalizedCutCoeff ψ I J * antiBasis I T * antiBasis J U

theorem cutTensor_at {d k l : ℕ} (ψ : Form d (k+l)) (I : DetIndex d k) (J : DetIndex d l)
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) :
    cutTensor ψ (detTuple I σ) (detTuple J τ) =
      normalizedCutCoeff ψ I J *
        ((((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ)*permPhase σ) *
        ((((Real.sqrt (l.factorial : ℝ))⁻¹ : ℝ) : ℂ)*permPhase τ) := by
  classical
  unfold cutTensor
  rw [Finset.sum_eq_single I]
  · rw [Finset.sum_eq_single J,antiBasis_at,antiBasis_at]
    · intro J' _ hn
      rw [antiBasis_zero J' _ (fun η he => detTuple_disjoint J' J hn η τ he),mul_zero]
    · simp
  · intro I' _ hn
    apply Finset.sum_eq_zero
    intro J' _
    rw [antiBasis_zero I' _ (fun η he => detTuple_disjoint I' I hn η σ he),mul_zero,zero_mul]
  · simp

theorem cutTensor_sorted {d k l : ℕ} (ψ : Form d (k+l)) (I : DetIndex d k) (J : DetIndex d l) :
    antiEmbed ψ (Fin.append (detTuple I 1) (detTuple J 1)) =
      cutTensor ψ (detTuple I 1) (detTuple J 1) := by
  classical
  rw [cutTensor_at,permPhase_one,permPhase_one,mul_one,mul_one]
  by_cases h : Disjoint I.val J.val
  · let c : DisjointCut d k l := ⟨(I,J),h⟩
    obtain ⟨σ,hσ⟩ := append_sorted_detTuple c
    change detTuple (cutUnion c) σ = Fin.append (detTuple I 1) (detTuple J 1) at hσ
    rw [← hσ,antiEmbed_at_tuple,append_sorted_phase c σ hσ]
    unfold normalizedCutCoeff cutCoeff
    rw [dif_pos h]
    have hh : Real.sqrt ((k+l).factorial : ℝ) =
      Real.sqrt ((k+l).choose k : ℝ) * Real.sqrt (k.factorial : ℝ) * Real.sqrt (l.factorial : ℝ) :=
      sqrt_cut_factorial k l
    rw [hh]
    push_cast
    rw [mul_inv,mul_inv]
    ring
  · have hni : ¬Function.Injective (Fin.append (detTuple I 1) (detTuple J 1)) := by
      intro hi
      apply h
      refine Finset.disjoint_left.mpr (fun a ha hb => ?_)
      have hI : a ∈ Finset.univ.image (detTuple I 1) := by rwa [detTuple_image]
      have hJ : a ∈ Finset.univ.image (detTuple J 1) := by rwa [detTuple_image]
      obtain ⟨i,_,hi'⟩ := Finset.mem_image.mp hI
      obtain ⟨j,_,hj'⟩ := Finset.mem_image.mp hJ
      exact (Fin.append_injective_iff.mp hi).2.2 i j (hi'.trans hj'.symm)
    rw [antiEmbed_repeated_zero ψ _ hni]
    simp [normalizedCutCoeff,cutCoeff,h]

noncomputable def cutPerm {k l : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) :
    Equiv.Perm (Fin (k+l)) :=
  (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)).permCongr (Equiv.Perm.sumCongr σ τ)

theorem cutPerm_phase {k l : ℕ} (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) :
    permPhase (cutPerm σ τ) = permPhase σ * permPhase τ := by
  simp [cutPerm,permPhase,Equiv.Perm.sign_sumCongr]

theorem append_comp_cutPerm {d k l : ℕ} (T : TensorIndex d k) (U : TensorIndex d l)
    (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l)) :
    Fin.append (T ∘ σ) (U ∘ τ) = Fin.append T U ∘ cutPerm σ τ := by
  funext a
  refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · simp [cutPerm,Function.comp_apply,Equiv.permCongr,Fin.append_left]
  · simp [cutPerm,Function.comp_apply,Equiv.permCongr,Fin.append_right]

theorem cutTensor_left_zero {d k l : ℕ} (ψ : Form d (k+l)) (T : TensorIndex d k)
    (U : TensorIndex d l) (h : ¬Function.Injective T) : cutTensor ψ T U = 0 := by
  unfold cutTensor
  apply Finset.sum_eq_zero
  intro I _
  apply Finset.sum_eq_zero
  intro J _
  have hn (σ : Equiv.Perm (Fin k)) : detTuple I σ ≠ T := by
    intro he
    rw [← he] at h
    exact h (detTuple_injective_factors I σ)
  rw [antiBasis_zero I T hn,mul_zero,zero_mul]

theorem cutTensor_right_zero {d k l : ℕ} (ψ : Form d (k+l)) (T : TensorIndex d k)
    (U : TensorIndex d l) (h : ¬Function.Injective U) : cutTensor ψ T U = 0 := by
  unfold cutTensor
  apply Finset.sum_eq_zero
  intro I _
  apply Finset.sum_eq_zero
  intro J _
  have hn (σ : Equiv.Perm (Fin l)) : detTuple J σ ≠ U := by
    intro he
    rw [← he] at h
    exact h (detTuple_injective_factors J σ)
  rw [antiBasis_zero J U hn,mul_zero]

/-- Exact physical particle-factor embedding of a determinant form,
expanded in normalized determinant tensor products. -/
theorem physical_cut_factorization {d k l : ℕ} (ψ : Form d (k+l))
    (T : TensorIndex d k) (U : TensorIndex d l) :
    antiEmbed ψ (Fin.append T U) = cutTensor ψ T U := by
  by_cases hT : Function.Injective T
  · by_cases hU : Function.Injective U
    · obtain ⟨I,σ,rfl⟩ := tuple_det_exists T hT
      obtain ⟨J,τ,rfl⟩ := tuple_det_exists U hU
      have hI : detTuple I 1 ∘ σ = detTuple I σ := by funext i; rfl
      have hJ : detTuple J 1 ∘ τ = detTuple J τ := by funext j; rfl
      rw [← hI,← hJ,append_comp_cutPerm,antiEmbed_alternating,cutPerm_phase,cutTensor_sorted,hI,hJ]
      rw [cutTensor_at,cutTensor_at,permPhase_one,permPhase_one,mul_one,mul_one]
      ring
    · rw [cutTensor_right_zero ψ T U hU]
      exact antiEmbed_repeated_zero ψ _ (fun h => hU (Fin.append_injective_iff.mp h).2.1)
  · rw [cutTensor_left_zero ψ T U hT]
    exact antiEmbed_repeated_zero ψ _ (fun h => hT (Fin.append_injective_iff.mp h).1)

#print axioms physical_cut_factorization
end YangEvenCuts
