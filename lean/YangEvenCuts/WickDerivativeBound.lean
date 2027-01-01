import YangEvenCuts.WickDerivativeIterate

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickPieceVec_bound (b:ℝ) {a q:ℕ} (hq:2≤q) (ha:a≤q)
    (hb:0≤b) (hd:b^2*(d:ℝ)≤q) (L:List (WickGradePiece d))
    (hL:∀ p∈L,p.deg≤a) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE (2*q) ξ) :
    ‖wickFock b (wickPieceVec L) ξ‖≤(q:ℝ)^(6*a)*wickPieceSize L*‖ξ‖ := by
  induction L with
  | nil=>simp [wickPieceVec,wickPieceSize]
  | cons p L ih=>
    simp only [wickPieceVec,List.map_cons,List.sum_cons,map_add,LinearMap.add_apply,wickPieceSize,mul_add,add_mul]
    have hp:p.deg≤a:=hL p List.mem_cons_self
    have hq':(1:ℝ)≤q:=by exact_mod_cast (show 1≤q by omega)
    have hh:=wickFock_crude_bound b hq (hp.trans ha) hb hd p.coeff ξ hξ
    have hpbound:‖wickFock b p.vec ξ‖≤(q:ℝ)^(6*a)*p.size*‖ξ‖:=by
      refine hh.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq' (by omega)) (norm_nonneg _)) (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add hpbound (ih (fun z hz=>hL z (List.mem_cons_of_mem _ hz))))

theorem wickComm_iter_bound (b:ℝ) {a q:ℕ} (hq:2≤q) (ha:a≤q)
    (hb:0≤b) (hb':b≤1) (hd:b^2*(d:ℝ)≤q)
    (B:WickOp d) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (hM:∀ t,wickComm B (wickLetter d t)=wickLetterLinear (fun s=>M s t))
    (v:Form (d+d) a) (k:ℕ) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE (2*q) ξ) :
    ‖((wickCommLinear B)^k) (wickFock b (gradeEmbed v)) ξ‖≤
      (q:ℝ)^(6*a)*(2*(a+1:ℝ)*Real.sqrt (wickHSsq M))^k*‖gradeEmbed v‖*‖ξ‖ := by
  let p:WickGradePiece d:=⟨a,v⟩
  let L:=wickDerivativeIter b M p k
  rw [wickComm_iter_exact b B M hM]
  change ‖wickFock b (((wickAuxDerivative b M)^k) p.vec) ξ‖≤_
  rw [←wickDerivativeIter_vec]
  calc
    _ ≤ (q:ℝ)^(6*a)*wickPieceSize L*‖ξ‖:=wickPieceVec_bound b hq ha hb hd L (wickDerivativeIter_deg b M p k) ξ hξ
    _ ≤ (q:ℝ)^(6*a)*((2*(a+1:ℝ)*Real.sqrt (wickHSsq M))^k*‖gradeEmbed v‖)*‖ξ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wickDerivativeIter_bound b hb hb' M p k) (by positivity)) (norm_nonneg _)
    _ = _:=by ring

end
end YangEvenCuts
