import YangEvenCuts.CutFactor

/-! The determinant-coordinate reduced matrix is exactly the physical
particle partial trace conjugated into the normalized exterior embedding. -/
namespace YangEvenCuts
open scoped BigOperators ComplexOrder

noncomputable def leftContract {d k l : ℕ} (ψ : Form d (k+l)) (T : TensorIndex d k) : Form d l :=
  fun J => ∑ I, normalizedCutCoeff ψ I J * antiBasis I T

theorem cutTensor_as_embed {d k l : ℕ} (ψ : Form d (k+l))
    (T : TensorIndex d k) (U : TensorIndex d l) :
    cutTensor ψ T U = antiEmbed (leftContract ψ T) U := by
  unfold cutTensor antiEmbed leftContract
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

theorem normalizedCut_pair {d k l : ℕ} (ψ : Form d (k+l))
    (I I' : DetIndex d k) (J : DetIndex d l) :
    ((k+l).choose k : ℂ) * (normalizedCutCoeff ψ I J * star (normalizedCutCoeff ψ I' J)) =
      cutCoeff ψ I J * star (cutCoeff ψ I' J) := by
  have hp : (0:ℝ) < (k+l).choose k := by exact_mod_cast Nat.choose_pos (show k ≤ k+l by omega)
  have hc : (Real.sqrt ((k+l).choose k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  unfold normalizedCutCoeff
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
  push_cast
  have hs : (Real.sqrt ((k+l).choose k : ℝ) : ℂ) ^ 2 = ((k+l).choose k : ℂ) := by
    exact_mod_cast Real.sq_sqrt hp.le
  rw [← hs]
  field_simp

theorem physicalCut_rankOne_bridge {d k l : ℕ} (ψ : Form d (k+l)) :
    (physicalCut (Matrix.vecMulVec ψ (star ψ)) : Matrix (TensorIndex d k) (TensorIndex d k) ℂ) =
      tensorDensity (pureCutMatrix ψ) := by
  ext T U
  unfold physicalCut particleTrace
  rw [tensorDensity_rankOne]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,
    physical_cut_factorization,cutTensor_as_embed]
  have he : (∑ V : TensorIndex d l, antiEmbed (leftContract ψ T) V * star (antiEmbed (leftContract ψ U) V)) =
      ∑ J : DetIndex d l, leftContract ψ T J * star (leftContract ψ U J) := by
    have h := antiEmbed_isometry (leftContract ψ U) (leftContract ψ T)
    unfold tensorInner inner at h
    simpa only [mul_comm] using h
  change ((k+l).choose k : ℂ) * (∑ V : TensorIndex d l, antiEmbed (leftContract ψ T) V * star (antiEmbed (leftContract ψ U) V)) = _
  rw [he]
  unfold tensorDensity pureCutMatrix pureCutRDM leftContract
  simp only [star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  calc
    (∑ J, ∑ I', ∑ I, ((k+l).choose k : ℂ) *
       (normalizedCutCoeff ψ I J * antiBasis I T *
        (star (antiBasis I' U) * star (normalizedCutCoeff ψ I' J)))) =
      ∑ I, ∑ I', ∑ J, ((k+l).choose k : ℂ) *
       (normalizedCutCoeff ψ I J * antiBasis I T *
        (star (antiBasis I' U) * star (normalizedCutCoeff ψ I' J))) := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ I', ∑ I, ∑ J, _ := by
          apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro I _
      apply Finset.sum_congr rfl; intro I' _
      apply Finset.sum_congr rfl; intro J _
      rw [show ((k+l).choose k : ℂ) *
        (normalizedCutCoeff ψ I J * antiBasis I T *
          (star (antiBasis I' U) * star (normalizedCutCoeff ψ I' J))) =
        antiBasis I T * (((k+l).choose k : ℂ) *
          (normalizedCutCoeff ψ I J * star (normalizedCutCoeff ψ I' J))) * star (antiBasis I' U) by ring]
      rw [normalizedCut_pair]

theorem physicalCut_bridge {d k l : ℕ} (ρ : Matrix (DetIndex d (k+l)) (DetIndex d (k+l)) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (physicalCut ρ : Matrix (TensorIndex d k) (TensorIndex d k) ℂ) = tensorDensity (mixedCutRDM ρ) := by
  obtain ⟨m,v,hv,_⟩ := density_decompose ρ hp ht
  rw [hv,mixedCutRDM_sum,tensorDensity_sum]
  simp only [mixedCutRDM_rankOne]
  have hsum : (physicalCut (∑ i, Matrix.vecMulVec (v i) (star (v i))) :
      Matrix (TensorIndex d k) (TensorIndex d k) ℂ) =
      ∑ i, physicalCut (Matrix.vecMulVec (v i) (star (v i))) := by
    unfold physicalCut
    rw [tensorDensity_sum,particleTrace_sum,Finset.smul_sum]
  rw [hsum]
  exact Finset.sum_congr rfl (fun i _ => physicalCut_rankOne_bridge (v i))

#print axioms physicalCut_bridge
end YangEvenCuts
