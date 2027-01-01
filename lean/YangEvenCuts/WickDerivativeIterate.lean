import YangEvenCuts.WickDerivativePieces

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickPieceVec (L:List (WickGradePiece d)) : Reused.Fk (WickLabel d) :=
  (L.map WickGradePiece.vec).sum
noncomputable def wickPieceSize (L:List (WickGradePiece d)) : ℝ :=
  (L.map WickGradePiece.size).sum

noncomputable def wickDerivativeList (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (L:List (WickGradePiece d)) : List (WickGradePiece d) :=
  L.flatMap (wickDerivativePieces b M)

theorem wickDerivativeList_vec (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (L:List (WickGradePiece d)) :
    wickPieceVec (wickDerivativeList b M L)=wickAuxDerivative b M (wickPieceVec L) := by
  induction L with
  | nil=>simp [wickDerivativeList,wickPieceVec]
  | cons p L ih=>
    simp only [wickDerivativeList,List.flatMap_cons,wickPieceVec,List.map_append,List.sum_append,List.map_cons,List.sum_cons,map_add]
    rw [wickDerivativePieces_sum]
    exact congrArg (fun x=>wickAuxDerivative b M p.vec+x) ih

theorem wickDerivativeList_deg (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (L:List (WickGradePiece d)) (a:ℕ) (hL:∀ p∈L,p.deg≤a) :
    ∀ p∈wickDerivativeList b M L,p.deg≤a := by
  intro p hp
  obtain ⟨z,hz,he⟩:=List.mem_flatMap.mp hp
  exact (wickDerivativePieces_deg b M z p he).trans (hL z hz)

theorem wickDerivativeList_bound (b:ℝ) (hb:0≤b) (hb':b≤1)
    (M:Matrix (WickLabel d) (WickLabel d) ℂ) (L:List (WickGradePiece d)) (a:ℕ)
    (hL:∀ p∈L,p.deg≤a) :
    wickPieceSize (wickDerivativeList b M L)≤(2*(a+1:ℝ)*Real.sqrt (wickHSsq M))*wickPieceSize L := by
  induction L with
  | nil=>simp [wickDerivativeList,wickPieceSize]
  | cons p L ih=>
    simp only [wickDerivativeList,List.flatMap_cons,wickPieceSize,List.map_append,List.sum_append,List.map_cons,List.sum_cons,mul_add]
    have hh:=add_le_add (wickDerivativePieces_bound b hb hb' M p a (hL p List.mem_cons_self))
      (ih (fun z hz=>hL z (List.mem_cons_of_mem _ hz)))
    dsimp only [wickPieceSize,wickDerivativeList] at hh
    convert hh using 1 <;> ring

noncomputable def wickDerivativeIter (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (p:WickGradePiece d) : ℕ→List (WickGradePiece d)
  | 0=>[p]
  | k+1=>wickDerivativeList b M (wickDerivativeIter b M p k)

theorem wickDerivativeIter_vec (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (p:WickGradePiece d) (k:ℕ) :
    wickPieceVec (wickDerivativeIter b M p k)=((wickAuxDerivative b M)^k) p.vec := by
  induction k with
  | zero=>simp [wickDerivativeIter,wickPieceVec]
  | succ k ih=>rw [wickDerivativeIter,wickDerivativeList_vec,ih,pow_succ',mul_apply_eq_comp]

theorem wickDerivativeIter_deg (b:ℝ) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (p:WickGradePiece d) (k:ℕ) :
    ∀ z∈wickDerivativeIter b M p k,z.deg≤p.deg := by
  induction k with
  | zero=>intro z hz; simp [wickDerivativeIter] at hz; simpa [hz]
  | succ k ih=>exact wickDerivativeList_deg b M _ _ ih

theorem wickDerivativeIter_bound (b:ℝ) (hb:0≤b) (hb':b≤1)
    (M:Matrix (WickLabel d) (WickLabel d) ℂ) (p:WickGradePiece d) (k:ℕ) :
    wickPieceSize (wickDerivativeIter b M p k)≤(2*(p.deg+1:ℝ)*Real.sqrt (wickHSsq M))^k*p.size := by
  induction k with
  | zero=>simp [wickDerivativeIter,wickPieceSize]
  | succ k ih=>
    rw [wickDerivativeIter,pow_succ',mul_assoc]
    exact (wickDerivativeList_bound b hb hb' M _ p.deg (wickDerivativeIter_deg b M p k)).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

theorem wickComm_iter_exact (b:ℝ) (B:WickOp d) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (hM:∀ t,wickComm B (wickLetter d t)=wickLetterLinear (fun s=>M s t))
    (x:Reused.Fk (WickLabel d)) (k:ℕ) :
    ((wickCommLinear B)^k) (wickFock b x)=wickFock b (((wickAuxDerivative b M)^k) x) := by
  induction k with
  | zero=>simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_apply_eq_comp]
    change wickComm B _=_
    rw [wickDifferential_exact b B M hM,wickAuxDerivative,LinearMap.add_apply,map_add]

end
end YangEvenCuts
