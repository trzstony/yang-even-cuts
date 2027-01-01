import YangEvenCuts.FrameCAR

/-! Isometric embedding of each determinant-coordinate exterior grade
into the full Fock Hilbert space, and the actual singleton creator wedge. -/
namespace YangEvenCuts
open scoped BigOperators

noncomputable def gradeEmbed {d k : ℕ} (v : Form d k) : Reused.Fk (Fin d) :=
  WithLp.toLp 2 fun S => if h:S.card=k then v ⟨S,h⟩ else 0

theorem gradeEmbed_at {d k : ℕ} (v : Form d k) (S : Finset (Fin d)) :
    gradeEmbed v S = if h:S.card=k then v ⟨S,h⟩ else 0 := rfl

theorem gradeEmbed_norm {d k : ℕ} (v : Form d k) : ‖gradeEmbed v‖^2=normSq v := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  unfold normSq
  let P : Finset (Fin d) → Prop := fun S => S.card=k
  let f : Finset (Fin d) → ℝ := fun S => ‖gradeEmbed v S‖^2
  have h := Fintype.sum_subtype_add_sum_subtype P f
  have h0 : (∑ S : {S : Finset (Fin d) // ¬P S}, f S)=0 := by
    apply Finset.sum_eq_zero
    intro S _
    simp [f,gradeEmbed_at,P,S.property]
  rw [h0,add_zero] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro S _
  simp [f,gradeEmbed_at,P,S.property]

theorem gradeEmbed_injective {d k : ℕ} : Function.Injective (gradeEmbed (d:=d) (k:=k)) := by
  intro u v he
  funext I
  have h := congrArg (fun f : Reused.Fk (Fin d) => f I.val) he
  simpa [gradeEmbed_at,I.property] using h

theorem singleton_shuffleSign {d : ℕ} (a : Fin d) (J : Finset (Fin d)) :
    shuffleSign {a} J=occSign a J := by
  unfold shuffleSign occSign
  rw [show ({a} : Finset (Fin d)).product J = J.map (Function.Embedding.sectR a _) from Finset.singleton_product,Finset.filter_map,Finset.card_map]
  rfl

theorem singleton_wedge_coeff {d k : ℕ} (a : Fin d) (v : Form d k)
    (K : DetIndex d (1+k)) :
    wedge (detBasis (singletonIndex a)) v K =
      if h : a∈K.val then
        shuffleSign {a} (K.val.erase a) * v ⟨K.val.erase a,by rw [Finset.card_erase_of_mem h,K.property]; omega⟩
      else 0 := by
  classical
  unfold wedge detBasis
  rw [Finset.sum_eq_single (singletonIndex a)]
  · by_cases ha : a∈K.val
    · let J : DetIndex d k := ⟨K.val.erase a,by rw [Finset.card_erase_of_mem ha,K.property]; omega⟩
      rw [dif_pos ha,Finset.sum_eq_single J]
      · have hd : Disjoint (singletonIndex a).val J.val := by
          simp [singletonIndex,J]
        have hu : (singletonIndex a).val ∪ J.val=K.val := by
          simp [singletonIndex,J,Finset.insert_erase ha]
        rw [if_pos ⟨hd,hu⟩]
        simp [singletonIndex,J]
      · intro J' _ hne
        have hn : ¬(Disjoint (singletonIndex a).val J'.val ∧
            (singletonIndex a).val ∪ J'.val = K.val) := by
          intro h
          apply hne
          apply Subtype.ext
          change J'.val=K.val.erase a
          ext b
          constructor
          · intro hb
            have hba : b≠a := by
              intro he; subst b
              exact Finset.disjoint_left.mp h.1 (by simp [singletonIndex]) hb
            exact Finset.mem_erase.mpr ⟨hba,by rw [← h.2]; exact Finset.mem_union_right _ hb⟩
          · intro hb
            have he := Finset.mem_erase.mp hb
            have hb' : b∈(singletonIndex a).val ∪ J'.val := by rw [h.2]; exact he.2
            exact (Finset.mem_union.mp hb').resolve_left (by simpa [singletonIndex] using he.1)
        rw [if_neg hn]
      · simp
    · rw [dif_neg ha]
      apply Finset.sum_eq_zero; intro J _
      apply if_neg
      intro h
      apply ha
      rw [← h.2]
      exact Finset.mem_union_left _ (by simp [singletonIndex])
  · intro I _ hi
    apply Finset.sum_eq_zero; intro J _
    split_ifs <;> simp [hi]
  · simp

/-- A canonical creator is exactly wedge by the corresponding coordinate
one-form, on every grade, including input outside the target support. -/
theorem gradeEmbed_creation {d k : ℕ} (a:Fin d) (v:Form d k) :
    Reused.cre a (gradeEmbed v)=gradeEmbed (wedge (detBasis (singletonIndex a)) v) := by
  ext S
  rw [Reused.cre_apply,gradeEmbed_at (wedge (detBasis (singletonIndex a)) v) S]
  by_cases hS : S.card=1+k
  · rw [dif_pos hS,singleton_wedge_coeff]
    by_cases ha:a∈S
    · rw [if_pos ha,dif_pos ha,gradeEmbed_at]
      have hcard : (S.erase a).card=k := by rw [Finset.card_erase_of_mem ha,hS]; omega
      rw [dif_pos hcard,singleton_shuffleSign]
      rfl
    · rw [if_neg ha,dif_neg ha]
  · rw [dif_neg hS]
    by_cases ha:a∈S
    · rw [if_pos ha,gradeEmbed_at]
      have hcard : (S.erase a).card≠k := by
        rw [Finset.card_erase_of_mem ha]
        have hs : 0<S.card := Finset.card_pos.mpr ⟨a,ha⟩
        omega
      rw [dif_neg hcard,mul_zero]
    · rw [if_neg ha]

#print axioms gradeEmbed_norm
#print axioms gradeEmbed_creation
end YangEvenCuts
