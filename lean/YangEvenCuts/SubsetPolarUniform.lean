import YangEvenCuts.SubsetPolarTelescope
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 600000
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem subset_polar_uniform (A:EndOp E) (x y:E) (b:ℂ) (hb:1/4≤‖b‖) (hb2:‖b‖≤2)
    (e:ℝ) (he:0≤e) (h1:‖A x-b • y‖≤e) (h2:‖star A y-star b • x‖≤e)
    (h3:‖star A (A x-b • y)‖≤2*‖A x-b • y‖)
    (h4:‖A (star A y-star b • x)‖≤2*‖star A y-star b • x‖):
    ‖transportPolar A x-(b/(‖b‖:ℂ)) • y‖≤68*e ∧
      ‖star (transportPolar A) y-(star b/(‖b‖:ℂ)) • x‖≤68*e ∧
      ‖(A*star A) y-((‖b‖^2:ℝ):ℂ) • y‖≤4*e:=by
  have hpos:0<‖b‖:=by linarith
  have H1:=subset_gram_approx A x y b e e 2 h1 h2 (by norm_num) h3
  have H2:=subset_gram_star_approx A x y b e e 2 h1 h2 (by norm_num) h4
  have H1':‖(star A*A) x-((‖b‖^2:ℝ):ℂ) • x‖≤4*e:=H1.trans (by nlinarith [mul_le_mul_of_nonneg_right hb2 he])
  have H2':‖(A*star A) y-((‖b‖^2:ℝ):ℂ) • y‖≤4*e:=H2.trans (by nlinarith [mul_le_mul_of_nonneg_right hb2 he])
  have J1:=subset_polar_approx A x y b hpos e (4*e) h1 H1'
  have J2:=subset_polar_star_approx A x y b hpos e (4*e) h2 H2'
  have J: (e+4*e/‖b‖)/‖b‖≤68*e:=by
    have HH:4*e/‖b‖≤16*e:=by
      apply (div_le_iff₀ hpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hb (show 0≤16*e by positivity)]
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [HH,mul_le_mul_of_nonneg_right hb (show 0≤68*e by positivity)]
  exact ⟨J1.trans J,J2.trans J,H2'⟩

theorem subset_phase_mul_pos (a:ℂ) (d:ℝ) (ha:0<‖a‖) (hd:0<d):
    (a*(d:ℂ))/(‖a*(d:ℂ)‖:ℂ)=a/(‖a‖:ℂ) ∧
      star (a*(d:ℂ))/(‖a*(d:ℂ)‖:ℂ)=star a/(‖a‖:ℂ):=by
  have ha':(‖a‖:ℂ)≠0:=by exact_mod_cast ha.ne'
  have hd':(d:ℂ)≠0:=by exact_mod_cast hd.ne'
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,Complex.ofReal_mul]
  constructor
  · field_simp
  · rw [star_mul]
    simp only [Complex.star_def,Complex.conj_ofReal]
    field_simp

end
end YangEvenCuts
