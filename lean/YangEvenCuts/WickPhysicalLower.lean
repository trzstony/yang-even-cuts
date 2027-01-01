import YangEvenCuts.WickDerivativeMatrix
import YangEvenCuts.SkewNorm

namespace YangEvenCuts
open scoped BigOperators
section
variable {n:ℕ}

noncomputable def lowerSkewMatrix (w:Form (2*n) 2):Matrix (Fin (2*n)) (Fin (2*n)) ℂ :=
  fun i j=>star (skewOfForm w i j)

theorem lowerSkewMatrix_anti (w:Form (2*n) 2) (i j:Fin (2*n)) :
    lowerSkewMatrix w j i= -lowerSkewMatrix w i j := by
  rw [lowerSkewMatrix,lowerSkewMatrix,skewOfForm_antisymm w j i,star_neg]

theorem physicalSkewLower_twoForm (w:Form (2*n) 2) :
    physicalSkewLower (lowerSkewMatrix w)=twoFormLower w := rfl

theorem lowerSkewMatrix_HS (w:Form (2*n) 2) :
    wickHSsq (lowerSkewMatrix w)=2*normSq w := by
  simp only [wickHSsq,lowerSkewMatrix,norm_star]
  exact skewNormSq w

theorem twoFormLower_letter_comm (w:Form (2*n) 2) (t:WickLabel (2*n)) :
    wickComm (twoFormLower w) (wickLetter (2*n) t)=
      wickLetterLinear (fun s=>lowerLabelMatrix (lowerSkewMatrix w) s t) := by
  rw [←physicalSkewLower_twoForm w]
  exact lowerLabelMatrix_action _ (lowerSkewMatrix_anti w) t

theorem twoFormLower_label_HS (w:Form (2*n) 2) :
    wickHSsq (lowerLabelMatrix (lowerSkewMatrix w))=2*normSq w := by
  rw [lowerLabelMatrix_HS,lowerSkewMatrix_HS]

end
end YangEvenCuts
