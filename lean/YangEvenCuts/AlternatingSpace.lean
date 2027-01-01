import YangEvenCuts.AntisymTensor

/-! The image of the normalized determinant embedding is exactly the
alternating subspace of ordered particle tensors, not merely contained in it. -/
namespace YangEvenCuts
open scoped BigOperators

theorem detTuple_injective_factors {d k : ℕ} (I : DetIndex d k) (σ : Equiv.Perm (Fin k)) :
    Function.Injective (detTuple I σ) :=
  (I.val.orderEmbOfFin I.property).injective.comp σ.injective

/-- Every tuple of distinct orbitals is a permutation of one increasing
determinant, via its image finset. -/
theorem tuple_det_exists {d k : ℕ} (T : TensorIndex d k) (hT : Function.Injective T) :
    ∃ (I : DetIndex d k) (σ : Equiv.Perm (Fin k)), detTuple I σ = T := by
  classical
  let I : DetIndex d k := ⟨Finset.univ.image T, by rw [Finset.card_image_of_injective _ hT,Finset.card_univ,Fintype.card_fin]⟩
  let F : Fin k → I.val := fun i => ⟨T i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      exact hT (congrArg Subtype.val h)
    · intro v
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp v.property
      exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective F hF
  let σ : Equiv.Perm (Fin k) := e.trans (I.val.orderIsoOfFin I.property).toEquiv.symm
  refine ⟨I,σ,?_⟩
  funext a
  change (I.val.orderEmbOfFin I.property) (σ a) = T a
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp [σ,e,F]

theorem antiEmbed_at_tuple {d k : ℕ} (x : Form d k) (I : DetIndex d k)
    (σ : Equiv.Perm (Fin k)) :
    antiEmbed x (detTuple I σ) =
      x I * ((((Real.sqrt (k.factorial : ℝ))⁻¹ : ℝ) : ℂ)*permPhase σ) := by
  classical
  unfold antiEmbed
  rw [Finset.sum_eq_single I]
  · rw [antiBasis_at]
  · intro J _ hne
    rw [antiBasis_zero J _ (fun τ he => detTuple_disjoint J I hne τ σ he),mul_zero]
  · simp

theorem antiEmbed_repeated_zero {d k : ℕ} (x : Form d k) (T : TensorIndex d k)
    (hT : ¬Function.Injective T) : antiEmbed x T = 0 := by
  unfold antiEmbed
  apply Finset.sum_eq_zero
  intro I _
  have hnone (σ : Equiv.Perm (Fin k)) : detTuple I σ ≠ T := by
    intro he
    rw [← he] at hT
    exact hT (detTuple_injective_factors I σ)
  rw [antiBasis_zero I T hnone,mul_zero]

theorem permPhase_one (k : ℕ) : permPhase (1 : Equiv.Perm (Fin k)) = 1 := by
  simp [permPhase]

theorem permPhase_swap {k : ℕ} (i j : Fin k) (hij : i ≠ j) :
    permPhase (Equiv.swap i j) = -1 := by
  simp [permPhase,Equiv.Perm.sign_swap hij]

def IsAlternatingTensor {d k : ℕ} (x : TensorVec d k) : Prop :=
  ∀ (T : TensorIndex d k) (σ : Equiv.Perm (Fin k)), x (T ∘ σ) = permPhase σ * x T

theorem alternating_repeated_zero {d k : ℕ} (x : TensorVec d k)
    (hx : IsAlternatingTensor x) (T : TensorIndex d k) (hT : ¬Function.Injective T) :
    x T = 0 := by
  classical
  unfold Function.Injective at hT
  push Not at hT
  obtain ⟨i,j,hij,hne⟩ := hT
  have hcomp : T ∘ Equiv.swap i j = T := by
    funext a
    by_cases ha : a = i
    · subst a; simp [hij]
    by_cases hb : a = j
    · subst a; simp [hij]
    simp [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ha hb]
  have h := hx T (Equiv.swap i j)
  rw [hcomp,permPhase_swap i j hne,neg_one_mul] at h
  linear_combination h / 2

/-- Explicit inverse on the alternating subspace, by coefficients of
the increasing tuple multiplied by √(k!). -/
noncomputable def antiExtract {d k : ℕ} (x : TensorVec d k) : Form d k :=
  fun I => (Real.sqrt (k.factorial : ℝ) : ℂ) * x (detTuple I 1)

theorem antiExtract_embed {d k : ℕ} (x : Form d k) : antiExtract (antiEmbed x) = x := by
  funext I
  unfold antiExtract
  rw [antiEmbed_at_tuple,permPhase_one,mul_one]
  have hn : (Real.sqrt (k.factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by positivity : 0 < (k.factorial : ℝ))))
  push_cast
  field_simp

theorem antiEmbed_extract {d k : ℕ} (x : TensorVec d k) (hx : IsAlternatingTensor x) :
    antiEmbed (antiExtract x) = x := by
  funext T
  by_cases hT : Function.Injective T
  · obtain ⟨I,σ,rfl⟩ := tuple_det_exists T hT
    have he : detTuple I 1 ∘ σ = detTuple I σ := by funext a; rfl
    rw [antiEmbed_at_tuple,← he,hx]
    unfold antiExtract
    have hn : (Real.sqrt (k.factorial : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by positivity : 0 < (k.factorial : ℝ))))
    push_cast
    field_simp <;> ring
  · rw [antiEmbed_repeated_zero _ _ hT,alternating_repeated_zero x hx T hT]

theorem antiEmbed_range_iff {d k : ℕ} (x : TensorVec d k) :
    (∃ ψ : Form d k, antiEmbed ψ = x) ↔ IsAlternatingTensor x := by
  constructor
  · rintro ⟨ψ,rfl⟩
    exact antiEmbed_alternating ψ
  · intro hx
    exact ⟨antiExtract x,antiEmbed_extract x hx⟩

#print axioms antiEmbed_range_iff
#print axioms antiExtract_embed
end YangEvenCuts
