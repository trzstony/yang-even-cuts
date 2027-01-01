import YangEvenCuts.AlternatingSpace
import YangEvenCuts.MixedDensity
import Mathlib.Logic.Equiv.Fin.Basic

/-! Physical density matrices on all ordered particle factors.  This is an
actual partial trace, defined prior to any determinant-coordinate formula.
The remaining comparison with mixedCutRDM is the determinant shuffle identity. -/
namespace YangEvenCuts
open scoped BigOperators ComplexOrder

noncomputable def tensorDensity {d k : ℕ} (ρ : Matrix (DetIndex d k) (DetIndex d k) ℂ) :
    Matrix (TensorIndex d k) (TensorIndex d k) ℂ :=
  fun T U => ∑ I, ∑ J, antiBasis I T * ρ I J * star (antiBasis J U)

noncomputable def particleTrace {d k l : ℕ}
    (ρ : Matrix (TensorIndex d (k+l)) (TensorIndex d (k+l)) ℂ) :
    Matrix (TensorIndex d k) (TensorIndex d k) ℂ :=
  fun T U => ∑ V : TensorIndex d l, ρ (Fin.append T V) (Fin.append U V)

noncomputable def physicalCut {d k l : ℕ}
    (ρ : Matrix (DetIndex d (k+l)) (DetIndex d (k+l)) ℂ) :
    Matrix (TensorIndex d k) (TensorIndex d k) ℂ :=
  ((k+l).choose k : ℂ) • particleTrace (tensorDensity ρ)

theorem tensorDensity_rankOne {d k : ℕ} (ψ : Form d k) :
    tensorDensity (Matrix.vecMulVec ψ (star ψ)) =
      Matrix.vecMulVec (antiEmbed ψ) (star (antiEmbed ψ)) := by
  classical
  ext T U
  unfold tensorDensity antiEmbed Matrix.vecMulVec
  simp only [Matrix.of_apply,Pi.star_apply,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  -- Orient the two finite sums explicitly rather than relying on simp's order.
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.sum_congr rfl
  intro I _
  ring

noncomputable def physicalColumn {d k l : ℕ} (ψ : Form d (k+l))
    (V : TensorIndex d l) : TensorVec d k :=
  fun T => antiEmbed ψ (Fin.append T V)

theorem physicalPure_gram {d k l : ℕ} (ψ : Form d (k+l)) :
    particleTrace (tensorDensity (Matrix.vecMulVec ψ (star ψ))) =
      ∑ V : TensorIndex d l, Matrix.vecMulVec (physicalColumn ψ V) (star (physicalColumn ψ V)) := by
  rw [tensorDensity_rankOne]
  ext T U
  simp [particleTrace,physicalColumn,Matrix.vecMulVec,Matrix.sum_apply]

theorem physicalPure_positive {d k l : ℕ} (ψ : Form d (k+l)) :
    (particleTrace (tensorDensity (Matrix.vecMulVec ψ (star ψ))) :
      Matrix (TensorIndex d k) (TensorIndex d k) ℂ).PosSemidef := by
  rw [physicalPure_gram]
  exact Matrix.posSemidef_sum _ fun V _ => Matrix.posSemidef_vecMulVec_self_star (physicalColumn ψ V)

theorem tensorInner_self_real {d k : ℕ} (x : TensorVec d k) :
    (tensorInner x x).re = ∑ T, ‖x T‖^2 := by
  unfold tensorInner
  simp only [Complex.re_sum,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem detInner_self_real {d k : ℕ} (x : Form d k) :
    (inner x x).re = normSq x := by
  unfold inner normSq
  simp only [Complex.re_sum,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem tensorDensity_trace_pure {d k : ℕ} (ψ : Form d k) :
    (tensorDensity (Matrix.vecMulVec ψ (star ψ))).trace.re = normSq ψ := by
  rw [tensorDensity_rankOne]
  simp only [Matrix.trace,Matrix.diag,Matrix.vecMulVec,Matrix.of_apply,Pi.star_apply,
    Complex.re_sum,Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re]
  rw [← tensorInner_self_real,antiEmbed_isometry,detInner_self_real]

theorem particleTrace_trace {d k l : ℕ} (ρ : Matrix (TensorIndex d (k+l)) (TensorIndex d (k+l)) ℂ) :
    (particleTrace ρ : Matrix (TensorIndex d k) (TensorIndex d k) ℂ).trace = ρ.trace := by
  unfold Matrix.trace Matrix.diag particleTrace
  calc
    (∑ T : TensorIndex d k, ∑ V : TensorIndex d l, ρ (Fin.append T V) (Fin.append T V)) =
      ∑ p : TensorIndex d k × TensorIndex d l, ρ (Fin.append p.1 p.2) (Fin.append p.1 p.2) := by
        exact (Fintype.sum_prod_type (fun p : TensorIndex d k × TensorIndex d l =>
          ρ (Fin.append p.1 p.2) (Fin.append p.1 p.2))).symm
    _ = _ := Fintype.sum_equiv (Fin.appendEquiv k l) _ _ (fun T => rfl)

theorem tensorDensity_sum {d k : ℕ} {ι : Type*} [Fintype ι]
    (ρ : ι → Matrix (DetIndex d k) (DetIndex d k) ℂ) :
    tensorDensity (∑ a, ρ a) = ∑ a, tensorDensity (ρ a) := by
  ext T U
  simp only [tensorDensity,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]
  calc
    (∑ I, ∑ J, ∑ a, antiBasis I T * ρ a I J * star (antiBasis J U)) =
      ∑ I, ∑ a, ∑ J, antiBasis I T * ρ a I J * star (antiBasis J U) := by
        apply Finset.sum_congr rfl; intro I _; exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem particleTrace_sum {d k l : ℕ} {ι : Type*} [Fintype ι]
    (ρ : ι → Matrix (TensorIndex d (k+l)) (TensorIndex d (k+l)) ℂ) :
    particleTrace (∑ a, ρ a) = ∑ a, particleTrace (ρ a : Matrix (TensorIndex d (k+l)) (TensorIndex d (k+l)) ℂ) := by
  ext T U
  simp only [particleTrace,Matrix.sum_apply]
  exact Finset.sum_comm

theorem physicalCut_positive_trace {d k l : ℕ}
    (ρ : Matrix (DetIndex d (k+l)) (DetIndex d (k+l)) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (physicalCut ρ : Matrix (TensorIndex d k) (TensorIndex d k) ℂ).PosSemidef ∧
      (physicalCut ρ : Matrix (TensorIndex d k) (TensorIndex d k) ℂ).trace.re = (k+l).choose k := by
  obtain ⟨m,v,hv,hvn⟩ := density_decompose ρ hp ht
  unfold physicalCut
  rw [hv,tensorDensity_sum]
  constructor
  · rw [particleTrace_sum]
    have hp' : (∑ i, particleTrace (tensorDensity (Matrix.vecMulVec (v i) (star (v i)))) :
        Matrix (TensorIndex d k) (TensorIndex d k) ℂ).PosSemidef :=
      Matrix.posSemidef_sum _ fun i _ => physicalPure_positive (v i)
    exact hp'.smul (by positivity)
  · rw [Matrix.trace_smul,particleTrace_trace,Matrix.trace_sum]
    simp only [smul_eq_mul]
    rw [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.re_sum]
    simp only [tensorDensity_trace_pure,hvn,mul_one]

/-- Each physical reduced-state column lies in the antisymmetric left
particle space. This is the support assertion, with the actual tensor
embedding and arbitrary PSD mixed states. -/
theorem physicalCut_column_alternating {d k l : ℕ}
    (ρ : Matrix (DetIndex d (k+l)) (DetIndex d (k+l)) ℂ)
    (U : TensorIndex d k) :
    IsAlternatingTensor (fun T => physicalCut ρ T U) := by
  intro T σ
  let τ : Equiv.Perm (Fin (k+l)) := (finSumFinEquiv : Fin k ⊕ Fin l ≃ Fin (k+l)).permCongr
    (Equiv.Perm.sumCongr σ (1 : Equiv.Perm (Fin l)))
  have hτ : permPhase τ = permPhase σ := by
    simp [τ,permPhase,Equiv.Perm.sign_sumCongr]
  have happ (V : TensorIndex d l) :
      Fin.append (T ∘ σ) V = Fin.append T V ∘ τ := by
    funext a
    refine Fin.addCases (fun i => ?_) (fun j => ?_) a
    · simp [τ,Function.comp_apply,Equiv.permCongr,Fin.append_left]
    · simp [τ,Function.comp_apply,Equiv.permCongr,Fin.append_right]
  simp only [physicalCut,Matrix.smul_apply,smul_eq_mul,particleTrace,tensorDensity]
  simp_rw [happ,antiBasis_alternating,hτ]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro V _
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  ring

theorem physicalCut_support {d k l : ℕ}
    (ρ : Matrix (DetIndex d (k+l)) (DetIndex d (k+l)) ℂ)
    (U : TensorIndex d k) :
    ∃ ψ : Form d k, antiEmbed ψ = fun T => physicalCut ρ T U :=
  (antiEmbed_range_iff _).2 (physicalCut_column_alternating ρ U)

#print axioms physicalCut_positive_trace
#print axioms physicalCut_support
end YangEvenCuts
