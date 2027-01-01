import YangEvenCuts.WickFactorialWeight
import YangEvenCuts.OrderedPowerODE
import YangEvenCuts.WickDerivativeBound
import YangEvenCuts.WickCommBinomial

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickOrderedSeq (T:WickOp d) (x:Reused.Fk (Fin d)) (u:ℝ) (h:ℕ):ℝ :=
  u^h / Real.sqrt ((2*h).factorial:ℝ)*‖(T^h) x‖

theorem wickOrderedSeq_nonneg (T:WickOp d) (x:Reused.Fk (Fin d)) (u:ℝ) (hu:0≤u) (h:ℕ) :
    0≤wickOrderedSeq T x u h:=by unfold wickOrderedSeq; positivity

theorem wickOrderedSeq_sq (T:WickOp d) (x:Reused.Fk (Fin d)) (u:ℝ) (h:ℕ) :
    (wickOrderedSeq T x u h)^2=u^(2*h)/((2*h).factorial:ℝ)*‖(T^h) x‖^2:=by
  unfold wickOrderedSeq
  rw [mul_pow,div_pow,Real.sq_sqrt (by positivity),←pow_mul,mul_comm h 2]

theorem orderedH_seq (T:WickOp d) (m:ℕ) (x:Reused.Fk (Fin d)) (u:ℝ) :
    orderedH T m x u=∑ h∈Finset.range (m+1),(wickOrderedSeq T x u h)^2 := by
  simp only [orderedH,wickOrderedSeq_sq]

theorem physicalSkewLower_support (M:Matrix (Fin d) (Fin d) ℂ) (n:ℕ)
    (x:Reused.Fk (Fin d)) (hx:FockDegreeLE n x):
    FockDegreeLE n (physicalSkewLower M x) := by
  rw [physicalSkewLower,LinearMap.smul_apply,LinearMap.sum_apply]
  apply FockDegreeLE_smul
  apply FockDegreeLE_sum
  intro i _
  rw [LinearMap.sum_apply]
  apply FockDegreeLE_sum
  intro j _
  rw [LinearMap.smul_apply,mul_apply_eq_comp]
  exact FockDegreeLE_smul _ _ (physicalAnn_singleton_support n _ (physicalAnn_singleton_support n x hx i) j)

theorem wickOp_pow_support (T:WickOp d) (n:ℕ)
    (hT:∀ x:Reused.Fk (Fin d),FockDegreeLE n x→FockDegreeLE n (T x)) (x:Reused.Fk (Fin d))
    (hx:FockDegreeLE n x) (h:ℕ):FockDegreeLE n ((T^h) x) := by
  induction h with
  | zero=>simpa using hx
  | succ h ih=>rw [pow_succ',mul_apply_eq_comp]; exact hT _ ih

theorem wickOrderedSeq_term (T X:WickOp d) (C K u:ℝ) (hC:0≤C) (hK:0≤K) (hu:0≤u)
    (ξ:Reused.Fk (Fin d)) (hbound:∀ h l:ℕ,‖((wickCommLinear T)^l) X ((T^h) ξ)‖≤C*K^l*‖(T^h) ξ‖)
    (h:ℕ) :
    wickOrderedSeq T (X ξ) u h≤C*∑ l∈Finset.range (h+1),
      ((u*K)^l/(l.factorial:ℝ))*wickOrderedSeq T ξ u (h-l) := by
  have hn:0≤u^h / Real.sqrt ((2*h).factorial:ℝ):=by positivity
  unfold wickOrderedSeq at ⊢
  have he:=congrArg (fun Y:WickOp d=>Y ξ) (wickComm_binomial T X h)
  simp only [mul_apply_eq_comp,LinearMap.sum_apply,LinearMap.smul_apply] at he
  rw [he]
  calc
    _ ≤ (u^h/Real.sqrt ((2*h).factorial:ℝ))*(∑ l∈Finset.range (h+1),
        ‖(h.choose l:ℂ) • (((wickCommLinear T)^l) X ((T^(h-l)) ξ))‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hn
    _ ≤ _ := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l hl
      have hh:l≤h:=by simp at hl; omega
      rw [norm_smul,Complex.norm_natCast]
      have hterm:=hbound (h-l) l
      have hs:0<Real.sqrt ((2*h).factorial:ℝ):=Real.sqrt_pos.2 (by positivity)
      have hs':0<Real.sqrt ((2*(h-l)).factorial:ℝ):=Real.sqrt_pos.2 (by positivity)
      calc
        _ ≤ (u^h/Real.sqrt ((2*h).factorial:ℝ))*
            ((h.choose l:ℝ)*(C*K^l*‖(T^(h-l)) ξ‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm (by positivity)) hn
        _ = (C*(u*K)^l*u^(h-l)*‖(T^(h-l)) ξ‖)*((h.choose l:ℝ)/Real.sqrt ((2*h).factorial:ℝ)) := by
          rw [mul_pow]
          have he:u^l*u^(h-l)=u^h:=by rw [←pow_add,show l+(h-l)=h by omega]
          rw [←he]
          ring
        _ ≤ (C*(u*K)^l*u^(h-l)*‖(T^(h-l)) ξ‖)*(1/(l.factorial:ℝ)/Real.sqrt ((2*(h-l)).factorial:ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply (div_le_div_iff₀ hs hs').mpr
          have hh:=factorial_weight_bound h l hh
          convert hh using 1 <;> ring
        _ = _:=by ring


end
end YangEvenCuts
