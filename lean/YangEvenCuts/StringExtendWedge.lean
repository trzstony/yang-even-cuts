import YangEvenCuts.StringExtendInterval
import YangEvenCuts.StringDeflateOperator
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

noncomputable def stringNormalizedWedge (v:Form (2*n) 2) (p k:ℕ):FockOp n:=
    ((Real.sqrt (yang k p (n-p-k)):ℂ)⁻¹) • wedgeFockRight (gradeEmbed (Q v k))

theorem stringMap_wedge_operator (v:Form (2*n) 2) (p k:ℕ) (hn:0<n) (h:p+k≤n)
    (hk:0<normSq (twoPower v k)):
    stringMap v p k=(stringC v k:ℂ) • stringNormalizedWedge v p k:=by
  apply LinearMap.ext
  intro x
  rw [stringMap_normalized_operator v p k hn h hk]
  change _=((stringC v k:ℂ) • (((Real.sqrt (yang k p (n-p-k)):ℂ)⁻¹) • wedgeFockRight (gradeEmbed (Q v k)))) x
  rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_smul,Complex.ofReal_div,div_eq_mul_inv]
  rfl

theorem stringWedge_difference (v:Form (2*n) 2) (p k:ℕ) (hn:0<n) (h:p+k≤n)
    (hk:0<normSq (twoPower v k)) (hv:IsUnit v)
    (x:PlaneFock n) (hx:x∈stringGrade n p) (hx1:‖x‖=1):
    ‖stringNormalizedWedge v p k x-stringMap v p k x‖≤|1/stringC v k-1|:=by
  have hc:0<stringC v k:=stringC_pos v k hn (by omega) hk
  have hc0:(stringC v k:ℂ)≠0:=by exact_mod_cast hc.ne'
  have H:=stringMap_wedge_operator v p k hn h hk
  have H':stringNormalizedWedge v p k x=((stringC v k:ℂ)⁻¹) • stringMap v p k x:=by
    rw [H,LinearMap.smul_apply,smul_smul,inv_mul_cancel₀ hc0,one_smul]
  rw [H']
  have HE:((stringC v k:ℂ)⁻¹) • stringMap v p k x-stringMap v p k x=
      ((stringC v k:ℂ)⁻¹-1) • stringMap v p k x:=by rw [sub_smul,one_smul]
  rw [HE,norm_smul,←Complex.ofReal_inv,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [one_div]
  have hcap:=stringMap_contraction v hv p k h x hx
  rw [hx1] at hcap
  exact mul_le_of_le_one_right (abs_nonneg _) hcap

theorem stringWedge_adjoint_difference (v:Form (2*n) 2) (p k:ℕ) (hn:0<n) (h:p+k≤n)
    (hk:0<normSq (twoPower v k)) (hv:IsUnit v)
    (x:PlaneFock n) (hx:x∈stringGrade n (p+k)) (hx1:‖x‖=1):
    ‖star (stringNormalizedWedge v p k) x-star (stringMap v p k) x‖≤|1/stringC v k-1|:=by
  have hc:0<stringC v k:=stringC_pos v k hn (by omega) hk
  have hc0:(stringC v k:ℂ)≠0:=by exact_mod_cast hc.ne'
  have H:=congrArg star (stringMap_wedge_operator v p k hn h hk)
  rw [star_smul,Complex.star_def,Complex.conj_ofReal] at H
  have H':star (stringNormalizedWedge v p k) x=((stringC v k:ℂ)⁻¹) • star (stringMap v p k) x:=by
    rw [H,LinearMap.smul_apply,smul_smul,inv_mul_cancel₀ hc0,one_smul]
  rw [H']
  have HE:((stringC v k:ℂ)⁻¹) • star (stringMap v p k) x-star (stringMap v p k) x=
      ((stringC v k:ℂ)⁻¹-1) • star (stringMap v p k) x:=by rw [sub_smul,one_smul]
  rw [HE,norm_smul,←Complex.ofReal_inv,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,one_div]
  have hcap:=stringAdjoint_contraction v hv p k h x hx
  rw [hx1] at hcap
  exact mul_le_of_le_one_right (abs_nonneg _) hcap

theorem stringExtend_wedge (v:Form (2*n) 2) (hv:IsUnit v)
    (s r q:ℕ) (hr:0<r) (hs:4≤s) (hq:q≤s)
    (hfloor:(s:ℝ)/2≤((s-q:ℕ):ℝ))
    (hceil:(s:ℝ)/2≤(n:ℝ)-((s+r+q:ℕ):ℝ))
    (y z:PlaneFock n) (hy:y∈stringGrade n s) (hy1:‖y‖=1) (hz1:‖z‖=1)
    (η:ℝ) (hη:0≤η) (hη1:η<1)
    (hTn:1-η≤‖stringMap v s r y‖^2)
    (hTz:1-η≤‖Inner.inner ℂ z (stringMap v s r y)‖)
    (E:ℝ) (hE:E=(r+q:ℕ)*(1+8/(s:ℝ))^(r+q+1)*(-Real.log (‖stringMap v s r y‖^2)/(r:ℝ)))
    (hE1:E+η<1) (hqpower:0<normSq (twoPower v q)):
    (∃ y':PlaneFock n,y'∈stringGrade n (s-q)∧‖y'‖=1∧‖stringNormalizedWedge v (s-q) q y'-y‖≤
      Real.sqrt (2*E)+Real.sqrt (2*η)+|1/stringC v q-1|)∧
    (∃ z':PlaneFock n,z'∈stringGrade n (s+r+q)∧‖z'‖=1∧‖star (stringNormalizedWedge v (s+r) q) z'-z‖≤
      Real.sqrt (2*(E+η))+Real.sqrt (2*η)+|1/stringC v q-1|):=by
  have hn:s+r+q≤n:=by
    have H:((s+r+q:ℕ):ℝ)≤n:=by linarith [show 0≤(s:ℝ) by positivity]
    exact_mod_cast H
  obtain ⟨⟨y',hy',hy'1,hny⟩,⟨z',hz',hz'1,hnz⟩⟩:=stringExtend_interval v hv s r q hr hs hq hfloor hceil y z hy hy1 hz1 η hη hη1 hTn hTz E hE hE1
  constructor
  · refine ⟨y',hy',hy'1,?_⟩
    rw [show stringNormalizedWedge v (s-q) q y'-y=(stringNormalizedWedge v (s-q) q y'-stringMap v (s-q) q y')+(stringMap v (s-q) q y'-y) by abel]
    exact (norm_add_le _ _).trans ((add_le_add (stringWedge_difference v (s-q) q (by omega) (by omega) hqpower hv y' hy' hy'1) hny).trans_eq (by ring))
  · refine ⟨z',hz',hz'1,?_⟩
    rw [show star (stringNormalizedWedge v (s+r) q) z'-z=(star (stringNormalizedWedge v (s+r) q) z'-star (stringMap v (s+r) q) z')+(star (stringMap v (s+r) q) z'-z) by abel]
    exact (norm_add_le _ _).trans ((add_le_add (stringWedge_adjoint_difference v (s+r) q (by omega) hn hqpower hv z' hz' hz'1) hnz).trans_eq (by ring))

end YangEvenCuts
