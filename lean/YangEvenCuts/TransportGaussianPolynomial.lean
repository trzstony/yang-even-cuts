import YangEvenCuts.TransportGaussianLineCost
namespace YangEvenCuts
open scoped BigOperators

noncomputable def transportGaussPoly (a b c d:ℝ) (i j:ℕ) (p:ℝ × ℝ):ℂ :=
  ((a*p.1+b*p.2:ℝ):ℂ)^i * ((c*p.1+d*p.2:ℝ):ℂ)^j *
    Complex.exp (-((a*p.1+b*p.2:ℝ):ℂ)^2/2-((c*p.1+d*p.2:ℝ):ℂ)^2/2)

theorem transportCost_gauss_poly (S:Set (ℝ × ℝ)) (a b c d:ℝ) (i j:ℕ) (hi:i+j≤3):
    TransportFourierCost S (transportGaussPoly a b c d i j) (transportGaussianCost^2):=by
  have h₁:=transportCost_gaussian_line S a b (⟨i,by omega⟩:Fin 4)
  have h₂:=transportCost_gaussian_line S c d (⟨j,by omega⟩:Fin 4)
  have hh:=transportCost_product h₁ h₂
  rw [←pow_two] at hh
  apply transportCost_congr hh
  intro p _
  unfold transportGaussPoly
  rw [sub_eq_add_neg,Complex.exp_add]
  ring

theorem transportCost_gauss_linear_power (S:Set (ℝ × ℝ)) (a b c d:ℝ) (q:ℂ) (k i j:ℕ)
    (hi:k+i+j≤3):
    TransportFourierCost S (fun p=>(((a*p.1+b*p.2:ℝ):ℂ)+q*((c*p.1+d*p.2:ℝ):ℂ))^k*
      transportGaussPoly a b c d i j p) (transportGaussianCost^2*(1+‖q‖)^k):=by
  induction k generalizing i j with
  | zero =>
    simpa using transportCost_gauss_poly S a b c d i j (by omega)
  | succ k ih =>
    have h₁:=ih (i+1) j (by omega)
    have h₂:=transportCost_scale (ih i (j+1) (by omega)) q
    have hh:=transportCost_add h₁ h₂
    have heq:transportGaussianCost^2*(1+‖q‖)^k+‖q‖*(transportGaussianCost^2*(1+‖q‖)^k)=
        transportGaussianCost^2*(1+‖q‖)^(k+1):=by rw [pow_succ]; ring
    rw [heq] at hh
    apply transportCost_congr hh
    intro p _
    unfold transportGaussPoly
    simp only [pow_succ]
    ring

theorem transportCost_gaussian_scaled (S:Set (ℝ × ℝ)) (a b ρ:ℝ) (hρ:|ρ|≤1/2)
    (i j:ℕ) (hij:i+j≤3):
    TransportFourierCost S (fun p=>((a*p.1:ℝ):ℂ)^i*((b*p.2:ℝ):ℂ)^j*
       Complex.exp (-((a*p.1:ℝ):ℂ)^2/2-(ρ:ℂ)*((a*p.1:ℝ):ℂ)*((b*p.2:ℝ):ℂ)-((b*p.2:ℝ):ℂ)^2/2))
      (transportGaussianCost^2*2^(i+j)):=by
  let c:=Real.sqrt (1-ρ^2)
  have hn:ρ^2≤1/4:=by
    have h:=abs_le.mp hρ
    nlinarith [mul_nonneg (show 0≤1/2-ρ by linarith [h.2]) (show 0≤1/2+ρ by linarith [h.1])]
  have hc:0<c:=Real.sqrt_pos.2 (by linarith)
  have hc2:c^2=1-ρ^2:=Real.sq_sqrt (by linarith)
  have hc₁:1/2≤c:=by nlinarith [hc2,sq_nonneg (c-1/2)]
  have hquot:‖((-ρ/c:ℝ):ℂ)‖≤1:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hc]
    exact (div_le_one hc).2 (hρ.trans hc₁)
  have hinv:‖((c⁻¹:ℝ):ℂ)‖≤2:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hc.le),←one_div,div_le_iff₀ hc]
    linarith
  have hh:=transportCost_scale
    (transportCost_gauss_linear_power S a (ρ*b) 0 (c*b) ((-ρ/c:ℝ):ℂ) i 0 j (by omega)) (((c⁻¹:ℝ):ℂ)^j)
  have heq (p:ℝ × ℝ):
    ((a*p.1+ρ*b*p.2:ℝ):ℂ)+((-ρ/c:ℝ):ℂ)*((0*p.1+c*b*p.2:ℝ):ℂ)=((a*p.1:ℝ):ℂ):=by
    push_cast
    field_simp [show (c:ℂ)≠0 by exact_mod_cast hc.ne']
    <;> ring
  have hpow (p:ℝ × ℝ):((c⁻¹:ℝ):ℂ)^j*((0*p.1+c*b*p.2:ℝ):ℂ)^j=((b*p.2:ℝ):ℂ)^j:=by
    rw [←mul_pow]
    congr 1
    push_cast
    field_simp [show (c:ℂ)≠0 by exact_mod_cast hc.ne']
    <;> ring
  have hex (p:ℝ × ℝ):
    -((a*p.1+ρ*b*p.2:ℝ):ℂ)^2/2-((0*p.1+c*b*p.2:ℝ):ℂ)^2/2=
      -((a*p.1:ℝ):ℂ)^2/2-(ρ:ℂ)*((a*p.1:ℝ):ℂ)*((b*p.2:ℝ):ℂ)-((b*p.2:ℝ):ℂ)^2/2:=by
    have hc2':(c:ℂ)^2=1-(ρ:ℂ)^2:=by exact_mod_cast hc2
    push_cast
    ring_nf
    linear_combination -(b:ℂ)^2*(p.2:ℂ)^2/2*hc2'
  refine transportCost_mono (transportCost_congr hh ?_) ?_
  · intro p _
    rw [heq]
    unfold transportGaussPoly
    rw [pow_zero,one_mul,hex]
    rw [←hpow p]
    simp only [zero_mul,zero_add]
    ring
  · rw [norm_pow,pow_add]
    calc
      _≤2^j*(transportGaussianCost^2*2^i):=by
        gcongr
        linarith only [hquot]
      _=_:=by ring
end YangEvenCuts
