import YangEvenCuts.TransportYNorm
import YangEvenCuts.ManyFractionVolume
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
variable {n:ℕ}

noncomputable def transportWeightedSlot (b:ℕ) (x:PlaneFock n):PlaneFock n:=
  ((Real.sqrt (1-(b:ℝ)/n):ℂ)^n)⁻¹ • fockD (fun _=>fractionV ((b:ℝ)/n)) x

noncomputable def transportWeightedVolume (r s t:ℕ) (x y z:PlaneFock n):ℂ:=
  fullVolume (transportWeightedSlot r x) (transportWeightedSlot s y) (transportWeightedSlot t z)

theorem transport_weighted_volume_bound (r s t:ℕ) (hr:0<r) (hs:0<s) (ht:0<t)
    (x y z:PlaneFock (r+s+t)) (hx:IsEvenFock x) (hy:IsEvenFock y) (hz:IsEvenFock z):
    ‖transportWeightedVolume r s t x y z‖≤‖x‖*‖y‖*‖z‖:=by
  let n:=r+s+t
  let a:ℝ:=(r:ℝ)/n
  let b:ℝ:=(s:ℝ)/n
  let c:ℝ:=(t:ℝ)/n
  have hn:0<(n:ℝ):=by unfold n; positivity
  have ha:0<a:=by unfold a; positivity
  have hb:0<b:=by unfold b; positivity
  have hc:0<c:=by unfold c; positivity
  have hsum:a+b+c=1:=by unfold a b c n; push_cast; field_simp
  have ha1:a<1:=by linarith
  have hb1:b<1:=by linarith
  have hc1:c<1:=by linarith
  let L:List (FractionInput (2*n)):=[(a,x),(b,y),(c,z)]
  have hvalid:validFractionInputs L:=by
    intro p hp
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨ha,hx⟩
    · exact ⟨hb,hy⟩
    · exact ⟨hc,hz⟩
  have HH:=manyFraction_volume_squared L (by simp [L]) hvalid (by simpa [L,fractionSum,add_assoc] using hsum)
  have he: fractionWeightedProduct L Finset.univ=
    fullVolume (fockD (fun _=>fractionV a) x) (fockD (fun _=>fractionV b) y) (fockD (fun _=>fractionV c) z):=by
    unfold L fractionWeightedProduct
    rw [transport_fullVolume_wedge,wedgeFock_assoc]
    rfl
  have hsprod:fractionScaleProd L=
    ((Real.sqrt (1-a))^n)^2*‖x‖^2*(((Real.sqrt (1-b))^n)^2*‖y‖^2)*
      (((Real.sqrt (1-c))^n)^2*‖z‖^2):=by
    unfold L fractionScaleProd fracNormScale
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    simp only [←pow_mul,Nat.mul_comm n 2]
    ring
  rw [he,hsprod] at HH
  unfold transportWeightedVolume transportWeightedSlot
  rw [transport_fullVolume_smul,norm_mul,norm_mul,norm_mul,norm_inv,norm_inv,norm_inv,norm_pow,norm_pow,norm_pow,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow,inv_pow]
  change (((Real.sqrt (1-a))^n)^2)⁻¹ * (((Real.sqrt (1-b))^n)^2)⁻¹ * (((Real.sqrt (1-c))^n)^2)⁻¹ * _ ≤ _
  have haP:0<((Real.sqrt (1-a))^n)^2:=by positivity
  have hbP:0<((Real.sqrt (1-b))^n)^2:=by positivity
  have hcP:0<((Real.sqrt (1-c))^n)^2:=by positivity
  rw [←mul_inv,←mul_inv,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  convert HH using 1 <;> ring

theorem transportWeightedSlot_sum (b:ℕ) (K u:ℝ) (w:Form (2*n) 2) (x:PlaneFock n):
    transportWeightedSlot b (transportY w b K u x)=
      ∑ h∈transportYSupport n b K,transportWeightedSlot b (transportYComponent w b h u x):=by
  unfold transportWeightedSlot transportY
  rw [map_sum,Finset.smul_sum]

theorem transportWeightedSlot_grade {k:ℕ} (b:ℕ) (x:PlaneFock n)
    (hx:gradeProject (2*n) k x=x):
    transportWeightedSlot b x=
      (((fractionV ((b:ℝ)/n))^k/(Real.sqrt (1-(b:ℝ)/n))^n:ℝ):ℂ) • x:=by
  obtain ⟨v,hv⟩:=transport_grade_fixed_exists x hx
  rw [←hv,transportWeightedSlot,fockD_const_grade,smul_smul]
  push_cast
  congr 1
  rw [div_eq_mul_inv]
  ring

end YangEvenCuts
