import YangEvenCuts.WickLeftContract

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}
abbrev WickBilinear d := Reused.Fk (WickLabel d)→ₗ[ℂ] Reused.Fk (WickLabel d)→ₗ[ℂ] WickOp d

noncomputable def wickWedgeBilinear (b:ℝ) : WickBilinear d where
  toFun v:=(wickFock b).comp (wedgeFockRight v)
  map_add' v w:=by
    apply LinearMap.ext
    intro u
    change wickFock b (wedgeFock (v+w) u)=wickFock b (wedgeFock v u)+wickFock b (wedgeFock w u)
    rw [←map_add]
    exact congrArg (wickFock b) ((wedgeFockLeft u).map_add v w)
  map_smul' c v:=by
    apply LinearMap.ext
    intro u
    change wickFock b (wedgeFock (c • v) u)=c • wickFock b (wedgeFock v u)
    rw [wedgeFock_smul_left,map_smul]

noncomputable def wickProductBilinear (b:ℝ) : WickBilinear d where
  toFun v:={
    toFun u:=wickFock b v*wickFock b u
    map_add' u w:=by rw [map_add,mul_add]
    map_smul' c u:=by rw [map_smul,mul_smul_comm]; rfl}
  map_add' v w:=by
    apply LinearMap.ext
    intro u
    change wickFock b (v+w)*wickFock b u=wickFock b v*wickFock b u+wickFock b w*wickFock b u
    rw [map_add,add_mul]
  map_smul' c v:=by
    apply LinearMap.ext
    intro u
    change wickFock b (c • v)*wickFock b u=c • (wickFock b v*wickFock b u)
    rw [map_smul,smul_mul_assoc]

theorem wickWedgeBilinear_apply (b:ℝ) (v u:Reused.Fk (WickLabel d)) :
    wickWedgeBilinear b v u=wickFock b (wedgeFock v u):=rfl

theorem wickProductBilinear_apply (b:ℝ) (v u:Reused.Fk (WickLabel d)) :
    wickProductBilinear b v u=wickFock b v*wickFock b u:=rfl

theorem wickSubsetTerm_bilinear (s:ℂ) (b:ℝ) (B:WickBilinear d)
    (L R:List (WickLabel d)) (I:Finset (WickLabel d)) (hn:L.Nodup) :
    wickSubsetTerm s b (fun X Y=>B (wickExteriorWord X) (wickExteriorWord Y)) L I R =
      (s^(L.filter (·∈I)).length *
        (-1:ℂ)^((L.filter (·∈I)).length*(L.filter (·∉I)).length+((L.filter (·∈I)).length).choose 2) *
        wickDeleteWeight b (L.filter (·∈I))) •
          B (wickOrderedAnn (L.filter (·∈I)) (wickExteriorWord L))
            (wickOrderedAnn ((L.filter (·∈I)).map (wickPartner d)) (wickExteriorWord R)) := by
  rw [wickSubsetTerm_phase]
  rw [wickMultiDelete_linear b _ (B (wickExteriorWord (L.filter (·∉I)))) R]
  rw [wickLeftContract_word I L hn,map_smul,LinearMap.smul_apply,smul_smul,smul_smul,wickPhase_sign]
  congr 1
  ring

end
end YangEvenCuts
