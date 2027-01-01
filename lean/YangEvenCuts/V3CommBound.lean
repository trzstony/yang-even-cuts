import YangEvenCuts.V3NormalizedLetter
import YangEvenCuts.WickDerivativeBound

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem v3_wickPieceVec_bound (b B:ℝ) {a p q:ℕ} (hp:2≤p) (hpq:p≤q)
    (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hB:(q:ℝ)/4≤B) (ha:a≤2*wickJ p)
    (hb:0≤b) (hb':b≤1) (hd:b^2*(d:ℝ)≤q) (L:List (WickGradePiece d))
    (hL:∀ z∈L,z.deg≤a) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE (2*q) ξ) :
    ‖wickFock b (wickPieceVec L) ξ‖≤(v3CrudeK p (wickJ p)*wickT B (wickJ p) a)*wickPieceSize L*‖ξ‖ := by
  induction L with
  | nil=>simp [wickPieceVec,wickPieceSize]
  | cons z L ih=>
    simp only [wickPieceVec,List.map_cons,List.sum_cons,map_add,LinearMap.add_apply,wickPieceSize,mul_add,add_mul]
    have hz:z.deg≤a:=hL z List.mem_cons_self
    have h:=v3_wick_normalized_action b B hp hpq hlarge hB hb hb' hd hz ha z.coeff ξ hξ
    exact (norm_add_le _ _).trans (add_le_add h (ih (fun z hz=>hL z (List.mem_cons_of_mem _ hz))))

theorem v3_wickComm_iter_bound (b B:ℝ) {a p q:ℕ} (hp:2≤p) (hpq:p≤q)
    (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hB:(q:ℝ)/4≤B) (ha:a≤2*wickJ p)
    (hb:0≤b) (hb':b≤1) (hd:b^2*(d:ℝ)≤q)
    (U:WickOp d) (M:Matrix (WickLabel d) (WickLabel d) ℂ)
    (hM:∀ t,wickComm U (wickLetter d t)=wickLetterLinear (fun s=>M s t))
    (v:Form (d+d) a) (k:ℕ) (ξ:Reused.Fk (Fin d)) (hξ:FockDegreeLE (2*q) ξ):
    ‖((wickCommLinear U)^k) (wickFock b (gradeEmbed v)) ξ‖≤
      (v3CrudeK p (wickJ p)*wickT B (wickJ p) a)*(2*(a+1:ℝ)*Real.sqrt (wickHSsq M))^k*‖gradeEmbed v‖*‖ξ‖ := by
  let z:WickGradePiece d:=⟨a,v⟩
  let L:=wickDerivativeIter b M z k
  have hJ:1≤wickJ p:=(wickStableNumeric hp hlarge).1
  have hB0:0<B:=by
    have hq:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    linarith
  have hC:0≤v3CrudeK p (wickJ p)*wickT B (wickJ p) a:=mul_nonneg
    (by unfold v3CrudeK; positivity) (wickT_pos hB0 hJ _).le
  rw [wickComm_iter_exact b U M hM]
  change ‖wickFock b (((wickAuxDerivative b M)^k) z.vec) ξ‖≤_
  rw [←wickDerivativeIter_vec]
  calc
    _≤(v3CrudeK p (wickJ p)*wickT B (wickJ p) a)*wickPieceSize L*‖ξ‖:=
      v3_wickPieceVec_bound b B hp hpq hlarge hB ha hb hb' hd L (wickDerivativeIter_deg b M z k) ξ hξ
    _≤(v3CrudeK p (wickJ p)*wickT B (wickJ p) a)*((2*(a+1:ℝ)*Real.sqrt (wickHSsq M))^k*‖gradeEmbed v‖)*‖ξ‖:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (wickDerivativeIter_bound b hb hb' M z k) hC) (norm_nonneg _)
    _=_:=by ring
end
end YangEvenCuts
