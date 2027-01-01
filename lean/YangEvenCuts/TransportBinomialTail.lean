import YangEvenCuts.PrimitiveBinomial
import YangEvenCuts.TransportLocalTaylor
namespace YangEvenCuts
open Set
open scoped BigOperators
set_option maxHeartbeats 500000

theorem transport_log_one_sub_lower (x:ℝ) (hx:0≤x) (hx1:x<1):
    -x-x^2/(2*(1-x))≤Real.log (1-x):=by
  let f:=fun y:ℝ=>Real.log (1-y)+y+y^2/(2*(1-y))
  have hd (y:ℝ) (hy:y∈Icc (0:ℝ) x):
      HasDerivAt f (y^2/(2*(1-y)^2)) y:=by
    have hy1:0<1-y:=by linarith [hy.2]
    have h₀:HasDerivAt (fun z:ℝ=>1-z) (-1) y:=by
      change HasDerivAt ((fun _ : ℝ=>(1:ℝ))-id) (-1) y
      simpa only [zero_sub] using (hasDerivAt_const y (1:ℝ)).sub (hasDerivAt_id y)
    have hlog:HasDerivAt (fun z:ℝ=>Real.log (1-z)) (-(1-y)⁻¹) y:=by
      simpa only [Function.comp_def,mul_neg,mul_one] using (Real.hasDerivAt_log hy1.ne').comp y h₀
    have hh:= (hlog.add (hasDerivAt_id y)).add
      (((hasDerivAt_id y).pow 2).div (h₀.const_mul 2) (by positivity))
    convert hh using 1
    · funext z; rfl
    · simp only [id,Pi.pow_apply,Nat.cast_ofNat,one_mul,pow_one, mul_neg]
      field_simp
      <;> ring
  have hm:MonotoneOn f (Icc (0:ℝ) x):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y hy=>(hd y hy).continuousAt.continuousWithinAt)
    · intro y hy
      exact (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y (interior_subset hy)).deriv]
      positivity
  have h:=hm (show (0:ℝ)∈Icc 0 x from ⟨le_rfl,hx⟩) (show x∈Icc 0 x from ⟨hx,le_rfl⟩) hx
  have he:f 0=0:=by unfold f; norm_num
  rw [he] at h
  unfold f at h
  linarith

theorem transport_binomial_markov (n:ℕ) (p z L:ℝ) (hp:0≤p) (hp1:p≤1) (hz:0<z)
    (S:Finset ℕ) (hS:S⊆Finset.range (n+1)) (hL:∀ j∈S,Real.exp L≤z^j):
    ∑ j∈S,primitiveBinomialMass n p j≤Real.exp ((n:ℝ)*p*(z-1)-L):=by
  have hmark:Real.exp L*(∑ j∈S,primitiveBinomialMass n p j)≤
      ∑ j∈Finset.range (n+1),primitiveBinomialMass n p j*z^j:=by
    rw [Finset.mul_sum]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun j _ _=>mul_nonneg (primitiveBinomialMass_nonneg n p hp hp1 j) (pow_nonneg hz.le _)))
    apply Finset.sum_le_sum
    intro j hj
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hL j hj) (primitiveBinomialMass_nonneg n p hp hp1 j)
  have h:=hmark.trans (primitiveBinomial_mgf_bound n p z hp hp1 hz)
  rw [Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using h)

theorem transport_binomial_upper_cutoff (n:ℕ) (p u:ℝ) (hp:0≤p) (hp1:p≤1)
    (hμ:0<(n:ℝ)*p) (hu:0≤u) (huμ:u≤(n:ℝ)*p/2):
    ∑ j∈(Finset.range (n+1)).filter (fun j:ℕ=>(n:ℝ)*p+u≤j),primitiveBinomialMass n p j≤
      Real.exp (-u^2/(3*((n:ℝ)*p))):=by
  let μ:ℝ:=(n:ℝ)*p
  have hμ':0<μ:=hμ
  let z:=1+u/μ
  have hz:0<z:=by unfold z; positivity
  have hz1:1≤z:=by unfold z; linarith [div_nonneg hu hμ.le]
  have hlg:0≤Real.log z:=Real.log_nonneg hz1
  let S:Finset ℕ:=(Finset.range (n+1)).filter (fun j:ℕ=>μ+u≤j)
  have hmark:=transport_binomial_markov n p z ((μ+u)*Real.log z) hp hp1 hz S
    (Finset.filter_subset _ _) (fun j hj=>by
      rw [←Real.exp_log (pow_pos hz j),Real.log_pow]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hj).2 hlg))
  change ∑ j∈S,primitiveBinomialMass n p j≤Real.exp (μ*(z-1)-(μ+u)*Real.log z) at hmark
  apply hmark.trans
  apply Real.exp_le_exp.mpr
  have hlog:2*(u/μ)/(u/μ+2)≤Real.log z:=Real.le_log_one_add_of_nonneg (div_nonneg hu hμ.le)
  have hprod:=mul_le_mul_of_nonneg_left hlog (show 0≤μ+u by positivity)
  have hE:μ*(z-1)=u:=by unfold z; field_simp [hμ'.ne']; ring
  have hF:(μ+u)*(2*(u/μ)/(u/μ+2))=u+u^2/(2*μ+u):=by
    have hn:0<u/μ+2:=by positivity
    field_simp [hμ'.ne',hn.ne']
    <;> ring
  rw [hF] at hprod
  rw [hE]
  have hdiv:u^2/(3*μ)≤u^2/(2*μ+u):=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (by linarith)
  change u-(μ+u)*Real.log z≤ -u^2/(3*μ)
  rw [neg_div]
  linarith only [hprod,hdiv]

theorem transport_binomial_lower_cutoff (n:ℕ) (p u:ℝ) (hp:0≤p) (hp1:p≤1)
    (hμ:0<(n:ℝ)*p) (hu:0≤u) (huμ:u≤(n:ℝ)*p/2):
    ∑ j∈(Finset.range (n+1)).filter (fun j:ℕ=>(j:ℝ)≤(n:ℝ)*p-u),primitiveBinomialMass n p j≤
      Real.exp (-u^2/(3*((n:ℝ)*p))):=by
  let μ:ℝ:=(n:ℝ)*p
  have hμ':0<μ:=hμ
  let z:=1-u/μ
  have hx:u/μ≤1/2:=(div_le_iff₀ hμ).2 (by linarith)
  have hz:0<z:=by unfold z; linarith
  have hz1:z≤1:=by unfold z; linarith [div_nonneg hu hμ.le]
  have hlg:Real.log z≤0:=Real.log_nonpos hz.le hz1
  let S:Finset ℕ:=(Finset.range (n+1)).filter (fun j:ℕ=>(j:ℝ)≤μ-u)
  have hmark:=transport_binomial_markov n p z ((μ-u)*Real.log z) hp hp1 hz S
    (Finset.filter_subset _ _) (fun j hj=>by
      rw [←Real.exp_log (pow_pos hz j),Real.log_pow]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (Finset.mem_filter.mp hj).2 hlg))
  change ∑ j∈S,primitiveBinomialMass n p j≤Real.exp (μ*(z-1)-(μ-u)*Real.log z) at hmark
  apply hmark.trans
  apply Real.exp_le_exp.mpr
  have hlog:=transport_log_one_sub_lower (u/μ) (div_nonneg hu hμ.le) (by linarith)
  have hprod:=mul_le_mul_of_nonneg_left hlog (show 0≤μ-u by linarith)
  have hE:μ*(z-1)= -u:=by unfold z; field_simp [hμ'.ne']; ring
  have hF:(μ-u)*(-u/μ-(u/μ)^2/(2*(1-u/μ)))= -u+u^2/(2*μ):=by
    have hne:1-u/μ≠0:=hz.ne'
    have hne':μ-u≠0:=by linarith
    have hne'':-u+μ≠0:=by linarith
    field_simp [hμ'.ne',hne,hne',hne'']
    <;> ring
  rw [show -(u/μ)= -u/μ by ring,hF] at hprod
  rw [hE]
  have hdiv:u^2/(3*μ)≤u^2/(2*μ):=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  change -u-(μ-u)*Real.log z≤ -u^2/(3*μ)
  change -u+u^2/(2*μ)≤(μ-u)*Real.log z at hprod
  rw [neg_div]
  linarith only [hprod,hdiv]
end YangEvenCuts
