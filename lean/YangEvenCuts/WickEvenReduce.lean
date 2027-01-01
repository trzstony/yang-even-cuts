import YangEvenCuts.WickEvenCloseNumeric

namespace YangEvenCuts

theorem wickEven_reduce_scalar {q j:ℕ} (hq:2≤q) (hlarge:600002≤(q:ℝ)^(1/1000:ℝ))
    (hj:j≤wickJ q) (hj0:1≤j) {S μ T F:ℝ} (hS:0<S) (hT:0<T) (hF:0<F)
    (hμ:0≤μ) (hμ2:μ≤2) (hu:2*S*wickTau q μ*T^2<(j:ℝ)*F^2)
    (h:(j:ℝ)^2*F^2*(1-(q:ℝ)^(-(2/5:ℝ)))^2≤
       2*S*(1+(q:ℝ)^(-(2/5:ℝ)))*
       (T^2*(2*S*(μ+21*(q:ℝ)^(-(1/6:ℝ)))*T^2/F^2+(q:ℝ)^(-(1/25:ℝ)))+
         (q:ℝ)^(-(2/5:ℝ))*T^2*(j:ℝ))) : False := by
  let u:ℝ:=(j:ℝ)*F^2/(2*S*T^2)
  let ε:ℝ:=(q:ℝ)^(-(2/5:ℝ))
  let δ:ℝ:=(q:ℝ)^(-(1/6:ℝ))
  let η:ℝ:=(q:ℝ)^(-(1/25:ℝ))
  have hjp:0<(j:ℝ):=by exact_mod_cast (show 0<j by omega)
  have hU:0<u:=by unfold u; positivity
  have hτ:wickTau q μ<u:=(lt_div_iff₀ (by positivity)).mpr (by nlinarith only [hu])
  change (j:ℝ)^2*F^2*(1-ε)^2≤2*S*(1+ε)*(T^2*(2*S*(μ+21*δ)*T^2/F^2+η)+ε*T^2*(j:ℝ)) at h
  have H:(u*(1-ε)^2)≤(1+ε)*((μ+21*δ)/u+η/(j:ℝ)+ε):=by
    apply le_of_mul_le_mul_right _ (show 0<2*S*T^2*(j:ℝ) by positivity)
    calc
      _ = (j:ℝ)^2*F^2*(1-ε)^2:=by unfold u; field_simp <;> ring
      _ ≤ _:=h
      _ = _:=by unfold u; field_simp <;> ring
  apply wickEven_scalar_contradiction hq hlarge hj μ u hμ hμ2 hτ
  apply H.trans
  have hj1:1≤(j:ℝ):=by exact_mod_cast hj0
  have hη:0≤η:=by unfold η; positivity
  have hε:0≤ε:=by unfold ε; positivity
  have hηj:η/(j:ℝ)≤η:=div_le_self hη hj1
  have hεj:ε≤(j:ℝ)*ε:=by nlinarith only [mul_le_mul_of_nonneg_right hj1 hε]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hηj _) hεj) (by positivity)

end YangEvenCuts
