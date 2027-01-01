import YangEvenCuts.WickNormalBound
import YangEvenCuts.WickDerivativeMatrix

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

def emptyDet (d:ℕ) : DetIndex d 0 := ⟨∅,Finset.card_empty⟩

instance zeroDet_unique (d:ℕ) : Unique (DetIndex d 0) where
  default := emptyDet d
  uniq I := Subtype.ext (Finset.card_eq_zero.mp I.property)

noncomputable def wickComponent (b:ℝ) {a:ℕ} (v:Form (d+d) a) (h:Fin (a+1)) : WickOp d :=
  ∑ P:DetIndex d h.val×DetIndex d (a-h.val), normalCoeff v h P •
    wickWord b (blockUnion P.1.val P.2.val).sort

theorem wickFock_component_decomp (b:ℝ) {a:ℕ} (v:Form (d+d) a) :
    wickFock b (gradeEmbed v)=∑ h:Fin (a+1),wickComponent b v h := by
  rw [wickFock_grade,wickOnForm]
  have he:(∑ I:DetIndex (d+d) a,v I • wickWord b I.val.sort)=
      ∑ P:(Σ h:Fin (a+1),DetIndex d h.val×DetIndex d (a-h.val)),
        normalCoeff v P.1 P.2 • wickWord b (blockUnion P.2.1.val P.2.2.val).sort := by
    symm
    apply Fintype.sum_equiv (normalIndexEquiv d a).symm
    intro P
    rfl
  rw [he,Fintype.sum_sigma]
  rfl

noncomputable def wickQuadCreCoeff (v:Form (d+d) 2) : Form d 2 :=
  fun I=>normalCoeff v (2:Fin 3) (I,emptyDet d)

noncomputable def wickQuadAnnCoeff (v:Form (d+d) 2) : Form d 2 :=
  fun I=>-star (normalCoeff v (0:Fin 3) (emptyDet d,I))

noncomputable def wickQuadMixCoeff (v:Form (d+d) 2) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j=>normalCoeff v (1:Fin 3) (singletonIndex i,singletonIndex j)

theorem wickQuad_mass (v:Form (d+d) 2) :
    normSq v=normSq (wickQuadCreCoeff v)+normSq (wickQuadAnnCoeff v)+wickHSsq (wickQuadMixCoeff v) := by
  classical
  rw [←normalCoeff_mass,Fin.sum_univ_three]
  simp only [normSq,wickQuadAnnCoeff,norm_neg,norm_star,wickQuadCreCoeff,wickHSsq,wickQuadMixCoeff]
  have h0:(∑ P:DetIndex d 0×DetIndex d 2, ‖normalCoeff v (0:Fin 3) P‖^2)=
       ∑ I:DetIndex d 2, ‖normalCoeff v (0:Fin 3) (emptyDet d,I)‖^2 := by
    rw [Fintype.sum_prod_type,Fintype.sum_unique]
    rfl
  have h1:(∑ P:DetIndex d 1×DetIndex d 1, ‖normalCoeff v (1:Fin 3) P‖^2)=
       ∑ i:Fin d,∑ j:Fin d,‖normalCoeff v (1:Fin 3) (singletonIndex i,singletonIndex j)‖^2 := by
    rw [Fintype.sum_prod_type]
    symm
    apply Fintype.sum_equiv (singletonEquiv d)
    intro i
    apply Fintype.sum_equiv (singletonEquiv d)
    intro j
    rfl
  have h2:(∑ P:DetIndex d 2×DetIndex d 0, ‖normalCoeff v (2:Fin 3) P‖^2)=
       ∑ I:DetIndex d 2, ‖normalCoeff v (2:Fin 3) (I,emptyDet d)‖^2 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    rfl
  change (∑ P:DetIndex d 0×DetIndex d 2,‖normalCoeff v (0:Fin 3) P‖^2)+
    (∑ P:DetIndex d 1×DetIndex d 1,‖normalCoeff v (1:Fin 3) P‖^2)+
    (∑ P:DetIndex d 2×DetIndex d 0,‖normalCoeff v (2:Fin 3) P‖^2)=_
  rw [h0,h1,h2]
  ring

end
end YangEvenCuts
