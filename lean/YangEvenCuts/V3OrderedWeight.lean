import YangEvenCuts.V3CommBound
import YangEvenCuts.WickOrderedWeight
namespace YangEvenCuts
open scoped BigOperators
theorem v3_wickLower_ordered_weight (b B:ℝ) {a p q n:ℕ} {d':ℕ} (hp:2≤p) (hpq:p≤q)
    (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hB:(q:ℝ)/4≤B) (ha:a≤2*wickJ p)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*d'):ℝ)≤q)
    (w:Form (2*d') 2) (v:Form ((2*d')+(2*d')) a) (ξ:Reused.Fk (Fin (2*d')))
    (hξ:FockDegreeLE (2*q) ξ) (u:ℝ) (hu:0≤u) :
    Real.sqrt (orderedH (twoFormLower w) n (wickFock b (gradeEmbed v) ξ) u)≤
      ((v3CrudeK p (wickJ p)*wickT B (wickJ p) a)*‖gradeEmbed v‖)*Real.exp (u*(2*(a+1:ℝ)*Real.sqrt (2*normSq w)))*
      Real.sqrt (orderedH (twoFormLower w) n ξ u) := by
  let T:=twoFormLower w
  let M:=lowerLabelMatrix (lowerSkewMatrix w)
  let C:ℝ:=(v3CrudeK p (wickJ p)*wickT B (wickJ p) a)*‖gradeEmbed v‖
  let K:ℝ:=2*(a+1:ℝ)*Real.sqrt (wickHSsq M)
  have hM:∀ t,wickComm T (wickLetter (2*d') t)=wickLetterLinear (fun s=>M s t):=twoFormLower_letter_comm w
  have ht:∀ x:Reused.Fk (Fin (2*d')),FockDegreeLE (2*q) x→FockDegreeLE (2*q) (T x):=by
    intro x hx
    rw [show T=physicalSkewLower (lowerSkewMatrix w) from (physicalSkewLower_twoForm w).symm]
    exact physicalSkewLower_support _ _ x hx
  have hbound:∀ h l:ℕ,‖((wickCommLinear T)^l) (wickFock b (gradeEmbed v)) ((T^h) ξ)‖≤C*K^l*‖(T^h) ξ‖:=by
    intro h l
    have he:=v3_wickComm_iter_bound b B hp hpq hlarge hB ha hb hb' (by push_cast; exact hd) T M hM v l _ (wickOp_pow_support T _ ht ξ hξ h)
    exact he.trans (by dsimp [C,K]; ring_nf; exact le_rfl)
  have hB0:0<B:=by
    have hq:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    linarith
  have hT:=wickT_pos hB0 (wickStableNumeric hp hlarge).1 a
  have hS:0≤v3CrudeK p (wickJ p):=by unfold v3CrudeK; positivity
  have he:=wickOrderedH_weight T (wickFock b (gradeEmbed v)) C K u (by dsimp [C]; positivity [hT.le]) (by dsimp [K]; positivity) hu ξ n hbound
  exact he.trans_eq (by dsimp [C,K,M,T]; rw [twoFormLower_label_HS])


end YangEvenCuts
