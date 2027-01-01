import YangEvenCuts.OneBodyParameters

namespace YangEvenCuts

theorem oneBody_starting_slope (a b c:ℝ) (ha:0<a) (hb:0<b) (hc:0<c) (h:a+b+c=1) :
    let γ:=oneBodyGamma b c
    let z:=fractionU₂ a b c/dilationH (fractionU₂ a b c)
    let w:=a*(1-a)/(c*(1-c))
    0<z ∧ z<γ ∧ z<1 ∧ w=1-2*γ*z+γ^2 ∧
      oneBodyLprime γ w 0=2*a := by
  let γ:=oneBodyGamma b c
  let v:=fractionU₂ a b c
  let z:=v/dilationH v
  let w:=a*(1-a)/(c*(1-c))
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have hc1:c<1:=by linarith
  have hγ:0<γ:=Real.sqrt_pos.2 (by positivity)
  have hv:0<v:=Real.sqrt_pos.2 (by positivity)
  have hz:0<z:=div_pos hv (dilationH_pos _)
  have hγ2:γ^2=b*(1-b)/(c*(1-c)):=Real.sq_sqrt (by positivity)
  have hv2:v^2=b*c/a:=Real.sq_sqrt (by positivity)
  have hh:(dilationH v)^2=(1-b)*(1-c)/a:=by
    rw [dilationH_sq,hv2]
    field_simp
    nlinarith only [h]
  have hz2:z^2=b*c/((1-b)*(1-c)):=by
    unfold z
    rw [div_pow,hv2,hh]
    field_simp
  have hrat:z/γ=c/(1-b):=by
    apply le_antisymm
    all_goals
      apply le_of_sq_le_sq _ (by positivity)
      simp only [div_pow]
      rw [hz2,hγ2]
      field_simp <;> ring_nf <;> norm_num
  have hzg:γ*z=b/(1-c):=by
    apply le_antisymm
    all_goals
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,hγ2,hz2]
      field_simp <;> ring_nf <;> norm_num
  have hzγ:z<γ:=by
    apply (div_lt_one hγ).mp
    rw [hrat]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hz1:z<1:=by
    have hh : z^2<1 := by
      rw [hz2,div_lt_one (by positivity)]
      nlinarith only [h,ha]
    by_contra! hn
    nlinarith [sq_nonneg (z-1)]
  have hw:w=1-2*γ*z+γ^2:=by
    rw [show 2*γ*z=2*(γ*z) by ring,hzg,hγ2]
    unfold w
    field_simp
    rw [show a=1-b-c by linarith]
    ring
  change 0<z ∧ z<γ ∧ z<1 ∧ w=1-2*γ*z+γ^2 ∧ oneBodyLprime γ w 0=2*a
  refine ⟨hz,hzγ,hz1,hw,?_⟩
  have hW:oneBodyW w 0=w:=by simp [oneBodyW]
  have hZ:oneBodyZ γ w 0=z:=by
    rw [oneBodyZ,hW,hw]
    field_simp
    ring
  have hden:1-z^2=a/((1-b)*(1-c)) := by
    rw [hz2]
    field_simp
    nlinarith only [h]
  unfold oneBodyLprime
  rw [hW,hZ,show 2*w*z/(γ*(1-z^2))=2*w*(z/γ)/(1-z^2) by rw [div_mul_eq_div_div,mul_div_assoc],hrat,hden]
  unfold w
  field_simp
  ring

end YangEvenCuts
