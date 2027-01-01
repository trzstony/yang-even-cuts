import YangEvenCuts.TransportGaussianPolynomial
import YangEvenCuts.TransportSmoothCutoff
import YangEvenCuts.TransportCostPower
import YangEvenCuts.TransportCostSupport
namespace YangEvenCuts

noncomputable def transportGaussianSymbol (a b ρ:ℝ) (p:ℝ × ℝ):ℂ :=
  Complex.exp (-((a*p.1:ℝ):ℂ)^2/2-(ρ:ℂ)*((a*p.1:ℝ):ℂ)*((b*p.2:ℝ):ℂ)-((b*p.2:ℝ):ℂ)^2/2)

theorem transportCost_gaussian_unscaled (S:Set (ℝ × ℝ)) (a b ρ:ℝ) (ha:0<a) (hb:0<b) (hρ:|ρ|≤1/2)
    (i j:ℕ) (hij:i+j≤3):
    TransportFourierCost S (fun p=>(p.1:ℂ)^i*(p.2:ℂ)^j*transportGaussianSymbol a b ρ p)
      (transportGaussianCost^2*(2/a)^i*(2/b)^j):=by
  have hh:=transportCost_scale (transportCost_gaussian_scaled S a b ρ hρ i j hij)
    (((a:ℂ)⁻¹)^i*((b:ℂ)⁻¹)^j)
  have heq:‖((a:ℂ)⁻¹)^i*((b:ℂ)⁻¹)^j‖*(transportGaussianCost^2*2^(i+j))=
      transportGaussianCost^2*(2/a)^i*(2/b)^j:=by
    rw [norm_mul,norm_pow,norm_pow,norm_inv,norm_inv,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb,pow_add,div_pow,div_pow]
    rw [div_eq_mul_inv,div_eq_mul_inv,inv_pow,inv_pow]
    ring
  rw [heq] at hh
  apply transportCost_congr hh
  intro p _
  unfold transportGaussianSymbol
  push_cast
  rw [mul_pow,mul_pow]
  have h₁:((a:ℂ)⁻¹)^i*(a:ℂ)^i=1:=by rw [←mul_pow,inv_mul_cancel₀ (by exact_mod_cast ha.ne'),one_pow]
  have h₂:((b:ℂ)⁻¹)^j*(b:ℂ)^j=1:=by rw [←mul_pow,inv_mul_cancel₀ (by exact_mod_cast hb.ne'),one_pow]
  calc
    _=(((a:ℂ)⁻¹)^i*(a:ℂ)^i)*(((b:ℂ)⁻¹)^j*(b:ℂ)^j)*((p.1:ℂ)^i*(p.2:ℂ)^j*
       Complex.exp (-((a:ℂ)*(p.1:ℂ))^2/2-(ρ:ℂ)*((a:ℂ)*(p.1:ℂ))*((b:ℂ)*(p.2:ℂ))-((b:ℂ)*(p.2:ℂ))^2/2)):=by ring
    _=_:=by rw [h₁,h₂,one_mul,one_mul]

noncomputable def transportDerivativeCost:ℝ:=max 2 transportLinearCost
theorem transportDerivativeCost_pos:0<transportDerivativeCost:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem transportCost_min_scale (eps a b ρ:ℝ) (he:0<eps) (ha:0<a) (hb:0<b) (hρ:|ρ|≤1/2)
    (i j:ℕ) (hij:i+j≤3):
    TransportFourierCost (transportBox eps) (fun p=>(p.1:ℂ)^i*(p.2:ℂ)^j*transportGaussianSymbol a b ρ p)
      (transportGaussianCost^2*(transportDerivativeCost*min eps a⁻¹)^i*(transportDerivativeCost*min eps b⁻¹)^j):=by
  let S:=transportBox eps
  let C:=transportDerivativeCost
  let ia:=if eps≤a⁻¹ then 0 else i
  let jb:=if eps≤b⁻¹ then 0 else j
  have hia : ia ≤ i :=by unfold ia; split_ifs <;> omega
  have hjb : jb ≤ j :=by unfold jb; split_ifs <;> omega
  have hg:=transportCost_gaussian_unscaled S a b ρ ha hb hρ ia jb (by omega)
  have hg':TransportFourierCost S (fun p=>(p.1:ℂ)^ia*(p.2:ℂ)^jb*transportGaussianSymbol a b ρ p)
      (transportGaussianCost^2*(C/a)^ia*(C/b)^jb):=by
    refine transportCost_mono hg ?_
    unfold C transportDerivativeCost
    gcongr <;> exact le_max_left _ _
  have hx:=transportCost_pow (transportCost_mono
    (transportCost_coord_small_first S eps he (fun p hp=>hp.1))
     (show eps*transportLinearCost≤C*eps by rw [mul_comm C eps]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) he.le)) (i-ia)
  have hy:=transportCost_pow (transportCost_mono
    (transportCost_coord_small_second S eps he (fun p hp=>hp.2))
     (show eps*transportLinearCost≤C*eps by rw [mul_comm C eps]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) he.le)) (j-jb)
  have h:=transportCost_product (transportCost_product hx hy) hg'
  have heq:((C*eps)^(i-ia)*(C*eps)^(j-jb))*(transportGaussianCost^2*(C/a)^ia*(C/b)^jb)=
      transportGaussianCost^2*(C*min eps a⁻¹)^i*(C*min eps b⁻¹)^j:=by
    unfold ia jb
    by_cases hA:eps≤a⁻¹ <;> by_cases hB:eps≤b⁻¹ <;>
      simp [hA,hB,min_eq_left,min_eq_right,le_of_not_ge,div_eq_mul_inv] <;> ring
  rw [heq] at h
  apply transportCost_congr h
  intro p _
  have hi : i-ia+ia=i :=Nat.sub_add_cancel hia
  have hj : j-jb+jb=j :=Nat.sub_add_cancel hjb
  calc
    _=((p.1:ℂ)^(i-ia)*(p.1:ℂ)^ia)*((p.2:ℂ)^(j-jb)*(p.2:ℂ)^jb)*transportGaussianSymbol a b ρ p:=by ring
    _=_:=by rw [←pow_add,←pow_add,hi,hj]
end YangEvenCuts
