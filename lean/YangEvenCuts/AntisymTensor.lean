import YangEvenCuts.CoordinateFrame
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign

/-! Physical ordered particle tensor coordinates and the normalized
antisymmetric determinant basis. Exact cut factorization is separate. -/
namespace YangEvenCuts
open scoped BigOperators

abbrev TensorIndex (d k : ℕ) := Fin k → Fin d
abbrev TensorVec (d k : ℕ) := TensorIndex d k → ℂ

def detTuple {d k : ℕ} (I : DetIndex d k) (σ : Equiv.Perm (Fin k)) : TensorIndex d k :=
  fun a => I.val.orderEmbOfFin I.property (σ a)

theorem detTuple_injective {d k : ℕ} (I : DetIndex d k) :
    Function.Injective (detTuple I) := by
  intro σ τ h
  ext a
  exact congrArg Fin.val ((I.val.orderEmbOfFin I.property).injective (congrFun h a))

theorem detTuple_image {d k : ℕ} (I : DetIndex d k) (σ : Equiv.Perm (Fin k)) :
    Finset.univ.image (detTuple I σ) = I.val := by
  ext i
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    exact I.val.orderEmbOfFin_mem I.property (σ a)
  · intro hi
    have h_range : i ∈ Set.range (I.val.orderEmbOfFin I.property) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨a,ha⟩ := h_range
    exact Finset.mem_image.mpr ⟨σ.symm a, Finset.mem_univ _, by simp [detTuple,ha]⟩

theorem detTuple_disjoint {d k : ℕ} (I J : DetIndex d k) (hne : I ≠ J)
    (σ τ : Equiv.Perm (Fin k)) : detTuple I σ ≠ detTuple J τ := by
  intro h
  apply hne
  apply Subtype.ext
  rw [← detTuple_image I σ, ← detTuple_image J τ, h]

noncomputable def permPhase {k : ℕ} (σ : Equiv.Perm (Fin k)) : ℂ :=
  (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)

theorem permPhase_norm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ‖permPhase σ‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [permPhase,h]
  · simp [permPhase,h]

/-- The normalized Slater determinant in the full ordered particle tensor
basis, with the physical 1/√(k!) coefficient on each permutation. -/
noncomputable def antiBasis {d k : ℕ} (I : DetIndex d k) : TensorVec d k :=
  fun T => ∑ σ : Equiv.Perm (Fin k),
    if detTuple I σ = T then (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ)*permPhase σ else 0

noncomputable def tensorInner {d k : ℕ} (x y : TensorVec d k) : ℂ :=
  ∑ T, star (x T) * y T

theorem antiBasis_at {d k : ℕ} (I : DetIndex d k) (σ : Equiv.Perm (Fin k)) :
    antiBasis I (detTuple I σ) = (((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ)*permPhase σ := by
  classical
  unfold antiBasis
  have h (τ : Equiv.Perm (Fin k)) : detTuple I τ = detTuple I σ ↔ τ=σ :=
    ⟨fun he => detTuple_injective I he, congrArg (detTuple I)⟩
  simp [h]

theorem antiBasis_zero {d k : ℕ} (I : DetIndex d k) (T : TensorIndex d k)
    (h : ∀ σ : Equiv.Perm (Fin k), detTuple I σ ≠ T) :
    antiBasis I T = 0 := by
  classical
  simp [antiBasis,h]

theorem antiBasis_sq_norm {d k : ℕ} (I : DetIndex d k) :
    ∑ T, ‖antiBasis I T‖^2 = 1 := by
  classical
  let im := (Finset.univ : Finset (Equiv.Perm (Fin k))).image (detTuple I)
  have hpos : (0 : ℝ) < k.factorial := by positivity
  calc
    (∑ T, ‖antiBasis I T‖^2) = ∑ T ∈ im, ‖antiBasis I T‖^2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro T _ hnot
      rw [antiBasis_zero I T (fun σ he => hnot (Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,he⟩))]
      simp
    _ = ∑ σ : Equiv.Perm (Fin k), ‖antiBasis I (detTuple I σ)‖^2 := by
      apply Finset.sum_image
      intro σ _ τ _ he
      exact detTuple_injective I he
    _ = 1 := by
      simp only [antiBasis_at,norm_mul,permPhase_norm,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,
        Real.sq_sqrt hpos.le,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
        Fintype.card_fin,nsmul_eq_mul]
      field_simp

/-- Distinct physical determinant basis tensors have disjoint supports. -/
theorem antiBasis_orthogonal {d k : ℕ} (I J : DetIndex d k) (hne : I ≠ J) :
    tensorInner (antiBasis I) (antiBasis J) = 0 := by
  classical
  unfold tensorInner
  apply Finset.sum_eq_zero
  intro T _
  by_cases h : ∃ σ : Equiv.Perm (Fin k), detTuple I σ = T
  · obtain ⟨σ,rfl⟩ := h
    rw [antiBasis_zero J _ (fun τ he => detTuple_disjoint I J hne σ τ he.symm),mul_zero]
  · rw [antiBasis_zero I T (fun σ he => h ⟨σ,he⟩)]
    simp

/-- The Slater determinant tensors are genuinely orthonormal in the
physical ordered-tensor inner product. -/
theorem antiBasis_inner {d k : ℕ} (I J : DetIndex d k) :
    tensorInner (antiBasis I) (antiBasis J) = if I=J then 1 else 0 := by
  classical
  by_cases h : I=J
  · subst J
    rw [if_pos rfl]
    unfold tensorInner
    have he : (∑ T, star (antiBasis I T)*antiBasis I T) =
        ((∑ T, ‖antiBasis I T‖^2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro T _
      simp [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [he,antiBasis_sq_norm,Complex.ofReal_one]
  · rw [if_neg h,antiBasis_orthogonal I J h]

noncomputable def antiEmbed {d k : ℕ} (ψ : Form d k) : TensorVec d k :=
  fun T => ∑ I, ψ I * antiBasis I T

private theorem finite_orthonormal_sum {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] (u : ι → τ → ℂ) (x y : ι → ℂ)
    (hu : ∀ i j, (∑ t, star (u i t) * u j t) = if i=j then 1 else 0) :
    (∑ t, star (∑ i, x i * u i t) * (∑ j, y j * u j t)) =
      ∑ i, star (x i) * y i := by
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [show (∑ j, ∑ t, ∑ i, star (x i * u i t) * (y j * u j t)) =
      ∑ i, ∑ j, ∑ t, star (x i * u i t) * (y j * u j t) by
    calc
      _ = ∑ j, ∑ i, ∑ t, star (x i * u i t) * (y j * u j t) := by
        apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, ∑ t, star (x i * u i t) * (y j * u j t)) =
      ∑ j, star (x i) * y j * (∑ t, star (u i t) * u j t) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        simp only [star_mul]
        ring
    _ = star (x i) * y i := by
      rw [Finset.sum_eq_single i]
      · rw [hu]; simp
      · intro j _ h
        rw [hu]; simp [Ne.symm h]
      · simp

/-- The physical particle-tensor embedding preserves the determinant
inner product, including its normalization. -/
theorem antiEmbed_isometry {d k : ℕ} (x y : Form d k) :
    tensorInner (antiEmbed x) (antiEmbed y) = inner x y := by
  classical
  exact finite_orthonormal_sum antiBasis x y antiBasis_inner

/-- The phase is multiplicative under composition of permutation indices. -/
theorem permPhase_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    permPhase (σ*τ) = permPhase σ * permPhase τ := by
  unfold permPhase
  simp

/-- The physical determinant vector has the required alternating symmetry
under every permutation of its particle factors. -/
theorem antiBasis_alternating {d k : ℕ} (I : DetIndex d k) (T : TensorIndex d k)
    (τ : Equiv.Perm (Fin k)) :
    antiBasis I (T ∘ τ) = permPhase τ * antiBasis I T := by
  classical
  by_cases h : ∃ σ : Equiv.Perm (Fin k), detTuple I σ = T
  · obtain ⟨σ,rfl⟩ := h
    have he : detTuple I σ ∘ τ = detTuple I (σ*τ) := by
      funext a
      rfl
    rw [he,antiBasis_at,antiBasis_at,permPhase_mul]
    ring
  · have hcomp : ∀ σ : Equiv.Perm (Fin k), detTuple I σ ≠ T ∘ τ := by
      intro σ he
      apply h
      refine ⟨σ*τ.symm,?_⟩
      funext a
      have e := congrFun he (τ.symm a)
      simpa [detTuple,Function.comp_apply] using e
    rw [antiBasis_zero _ _ hcomp, antiBasis_zero _ _ (fun σ he => h ⟨σ,he⟩),mul_zero]

theorem antiEmbed_alternating {d k : ℕ} (ψ : Form d k) (T : TensorIndex d k)
    (τ : Equiv.Perm (Fin k)) :
    antiEmbed ψ (T ∘ τ) = permPhase τ * antiEmbed ψ T := by
  unfold antiEmbed
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [antiBasis_alternating]
  ring

#print axioms antiBasis_sq_norm
#print axioms antiBasis_orthogonal
#print axioms antiEmbed_isometry
#print axioms antiEmbed_alternating
end YangEvenCuts
