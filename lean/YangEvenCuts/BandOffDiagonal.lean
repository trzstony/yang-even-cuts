import YangEvenCuts.BandProjection
import YangEvenCuts.IteratedNBound
import YangEvenCuts.BandDecayScalar

/-! Exact operator estimate for off-diagonal spectral blocks at distance
at least two, with the paper's dimension-free exponential decay. -/
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem bandBlock_power_upper (A : EndOp E) (j k : ℝ) (hj:1≤j) (hk:j+1<k)
    (hIter : ∀ v : List Bool, ∀ y : E, ‖alIter A v y‖≤2^v.length*‖y‖)
    (u : Bool) (h : ℕ) (hh:1≤h) (x:gramBand A j) :
    ‖bandBlock A k j (alLetter A u) x‖≤
      (40^h*(h.factorial:ℝ)*(j+1+(h:ℝ))^h/(k^2-(j+1)^2)^h)*‖x‖ := by
  classical
  by_cases hs : Subsingleton (gramBand A j)
  · letI := hs
    rw [Subsingleton.elim x 0,LinearMap.map_zero]; simp
  · letI : Nontrivial (gramBand A j) := not_subsingleton_iff_nontrivial.mp hs
    let M : ℝ := 40^h*(h.factorial:ℝ)*(j+1+(h:ℝ))^h
    have hsep : (j+1)^2<k^2 := by nlinarith [mul_pos (sub_pos.mpr hk) (show 0<k+j+1 by linarith)]
    have hleft (v:gramBand A k) :
      k^2*‖v‖^2≤(Inner.inner ℂ v (bandN A k v)).re :=
      (gramBand_quadratic A k v v.property).1
    have hright (v:gramBand A j) :
      (Inner.inner ℂ v (bandN A j v)).re≤(j+1)^2*‖v‖^2 :=
      (gramBand_quadratic A j v v.property).2
    have hres (v:gramBand A j) :
      ‖((sylvester (bandN A k) (bandN A j))^[h] (bandBlock A k j (alLetter A u))) v‖≤M*‖v‖ := by
      rw [bandBlock_iter]
      change ‖bandProj A k (((opComm (alN A))^[h] (alLetter A u)) v)‖≤M*‖(v:E)‖
      exact (bandProj_contract A k _).trans (iteratedN_band_bound A j hj hIter u h hh v v.property)
    exact separated_sylvester_iterate (bandN A k) (bandN A j)
      (bandBlock A k j (alLetter A u)) (k^2) ((j+1)^2) M hsep
      (by dsimp [M]; positivity) hleft hright h hres x

theorem bandBlock_exp_upper (A : EndOp E) (j k:ℕ) (hj:1≤j) (hk:j+2≤k)
    (hIter : ∀ v : List Bool, ∀ y : E, ‖alIter A v y‖≤2^v.length*‖y‖)
    (u:Bool) (x:gramBand A (j:ℝ)) :
    ‖bandBlock A k j (alLetter A u) x‖≤80*Real.exp (-decayRate*((k:ℝ)-(j:ℝ)))*‖x‖ := by
  obtain ⟨h,hh,hs⟩ := offBand_scalar j k hj hk
  have hj' : (1:ℝ)≤j := by exact_mod_cast hj
  have hk' : (j:ℝ)+1<k := by exact_mod_cast (by omega : j+1<k)
  have hb := bandBlock_power_upper A j k hj' hk' hIter u h hh x
  exact hb.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

#print axioms bandBlock_exp_upper
end
end YangEvenCuts
