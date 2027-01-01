import YangEvenCuts.V3OrderedWeight
import YangEvenCuts.WickLowerExpWeight
namespace YangEvenCuts
open scoped BigOperators
variable {n:ℕ}
theorem v3_wickLower_exp_weight (b B:ℝ) {a p q:ℕ} (hp:2≤p) (hpq:p≤q)
    (hlarge:600002≤(p:ℝ)^(1/1000:ℝ)) (hB:(q:ℝ)/4≤B) (ha:a≤2*wickJ p)
    (hb:0≤b) (hb':b≤1) (hd:b^2*((2*n):ℝ)≤q)
    (w:Form (2*n) 2) (hw:IsUnit w) (v:Form ((2*n)+(2*n)) a)
    (ξ:Reused.Fk (Fin (2*n))) (hξ:FockDegreeLE (2*q) ξ)
    (α:ℝ) (hα:0≤α) (hr:2*α≤orderedRadius) :
    ‖expGram (twoFormLower w) α (wickFock b (gradeEmbed v) ξ)‖≤
      3*((v3CrudeK p (wickJ p)*wickT B (wickJ p) a)*‖gradeEmbed v‖)*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt (2*normSq w)))*
      ‖expGram (twoFormLower w) α ξ‖ := by
  let A:=twoFormLower w
  let y:=wickFock b (gradeEmbed v) ξ
  let C:ℝ:=(v3CrudeK p (wickJ p)*wickT B (wickJ p) a)*‖gradeEmbed v‖*Real.exp (2*α*(2*(a+1:ℝ)*Real.sqrt (2*normSq w)))
  have hB0:0<B:=by
    have hq:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
    linarith
  have hT:=wickT_pos hB0 (wickStableNumeric hp hlarge).1 a
  have hS:0≤v3CrudeK p (wickJ p):=by unfold v3CrudeK; positivity
  have hC:0≤C:=by dsimp [C]; positivity [hT.le]
  have hmid:Real.sqrt (orderedH A n y (2*α))≤C*Real.sqrt (orderedH A n ξ (2*α)):=
    v3_wickLower_ordered_weight b B (n:=n) (d':=n) hp hpq hlarge hB ha hb hb' hd w v ξ hξ (2*α) (by positivity)
  have hh := wickLower_ordered_to_exp w hw ξ y α C hα hr hC hmid
  have he (a b c d:ℝ):3*(a*b*c)*d=3*(a*b)*c*d:=by ring
  exact hh.trans_eq (he _ _ _ _)


end YangEvenCuts
