import YangEvenCuts.StringAdjoint
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 950000
variable {n:ℕ}

theorem stringExtend_lower (v:Form (2*n) 2) (hv:IsUnit v) (s q i:ℕ) (hq:q≤s) (hi:s+i≤n)
    (y:PlaneFock n) (hy:y∈stringGrade n s) (hy1:‖y‖=1)
    (η E:ℝ) (hη:0≤η) (hE:0≤E) (hE1:E<1)
    (hB:0<‖stringMap v s i y‖) (hBn:1-η≤‖stringMap v s i y‖^2)
    (hExt:1-E≤‖star (stringMap v (s-q) (q+i)) (stringNormalize (stringMap v s i y))‖^2):
    ∃ y':PlaneFock n,y'∈stringGrade n (s-q)∧‖y'‖=1∧
      ‖stringMap v (s-q) q y'-y‖≤Real.sqrt (2*E)+Real.sqrt (2*η):=by
  let B:=stringMap v s i
  let U:=stringMap v (s-q) q
  let u:=stringNormalize (B y)
  let w:=star B u
  let vs:=stringNormalize w
  have hu:u∈stringGrade n (s+i):=stringNormalize_grade _ _ (stringMap_grade v s i y hy)
  have hu1:‖u‖=1:=stringNormalize_unit _ hB
  have hw:w∈stringGrade n s:=stringAdjoint_grade v s i u hu
  have hw1:‖w‖≤1:=by rw [←hu1]; exact stringAdjoint_contraction v hv s i hi u hu
  have hBcap:‖B y‖≤1:=by rw [←hy1]; exact stringMap_contraction v hv s i hi y hy
  have HB:=string_normalized_round_trip B y hy1 hB hw1 η hη hBn hBcap
  change 0<‖w‖∧‖vs-y‖≤Real.sqrt (2*η) at HB
  have hvs:vs∈stringGrade n s:=stringNormalize_grade _ _ hw
  have hvs1:‖vs‖=1:=stringNormalize_unit _ HB.1
  have hUw:star (stringMap v (s-q) (q+i)) u=star U w:=by
    rw [stringMap_concat,star_mul,mul_apply_eq_comp,show s-q+q=s by omega]
  change 1-E≤‖star (stringMap v (s-q) (q+i)) u‖^2 at hExt
  rw [hUw] at hExt
  have hvsscale:(‖w‖:ℂ) • vs=w:=stringNormalize_scale w
  have H:‖star U w‖^2=‖w‖^2*‖star U vs‖^2:=by
    conv_lhs => rw [←hvsscale,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg w),mul_pow]
  rw [H] at hExt
  have hnorm:1-E≤‖star U vs‖^2:=by
    have H:=mul_le_mul_of_nonneg_right (show ‖w‖^2≤1 by nlinarith [norm_nonneg w]) (sq_nonneg ‖star U vs‖)
    nlinarith only [hExt,H]
  have hUp:0<‖star U vs‖:=by
    by_contra! H
    have H0:=le_antisymm H (norm_nonneg _)
    rw [H0,zero_pow (by decide)] at hnorm
    linarith
  have hvs':vs∈stringGrade n (s-q+q):=by rwa [show s-q+q=s by omega]
  let y':=stringNormalize (star U vs)
  have hy':y'∈stringGrade n (s-q):=stringNormalize_grade _ _ (stringAdjoint_grade v (s-q) q vs hvs')
  have hy'1:‖y'‖=1:=stringNormalize_unit _ hUp
  have hUcap:‖U y'‖≤1:=by rw [←hy'1]; exact stringMap_contraction v hv (s-q) q (by omega) y' hy'
  have hUstarcap:‖star U vs‖≤1:=by rw [←hvs1]; exact stringAdjoint_contraction v hv (s-q) q (by omega) vs hvs'
  have HR:=string_round_trip (star U) vs hvs1 hUp (by change ‖star (star U) y'‖≤1; rw [star_star]; exact hUcap) E hE hnorm hUstarcap
  change ‖star (star U) y'-vs‖≤Real.sqrt (2*E) at HR
  rw [star_star] at HR
  refine ⟨y',hy',hy'1,?_⟩
  change ‖U y'-y‖≤_
  rw [show U y'-y=(U y'-vs)+(vs-y) by abel]
  exact (norm_add_le _ _).trans (add_le_add HR HB.2)

theorem stringExtend_upper (v:Form (2*n) 2) (hv:IsUnit v) (s r q i:ℕ) (hir:i≤r) (h:s+r+q≤n)
    (y z:PlaneFock n) (hy:y∈stringGrade n s) (hy1:‖y‖=1) (hz1:‖z‖=1)
    (η E:ℝ) (hη:0≤η) (hη1:η<1) (hE:0≤E) (hE1:E+η<1)
    (hB:0<‖stringMap v s i y‖) (hBn:1-η≤‖stringMap v s i y‖^2)
    (hTn:1-η≤‖stringMap v s r y‖^2)
    (hTz:1-η≤‖Inner.inner ℂ z (stringMap v s r y)‖)
    (hExt:1-E≤‖stringMap v (s+i) (r+q-i) (stringNormalize (stringMap v s i y))‖^2):
    ∃ z':PlaneFock n,z'∈stringGrade n (s+r+q)∧‖z'‖=1∧
      ‖star (stringMap v (s+r) q) z'-z‖≤Real.sqrt (2*(E+η))+Real.sqrt (2*η):=by
  let B:=stringMap v s i
  let T:=stringMap v s r
  let U:=stringMap v (s+r) q
  let u:=stringNormalize (B y)
  let w:=stringNormalize (T y)
  have hBcap:‖B y‖≤1:=by rw [←hy1]; exact stringMap_contraction v hv s i (by omega) y hy
  have hTcap:‖T y‖≤1:=by rw [←hy1]; exact stringMap_contraction v hv s r (by omega) y hy
  have hTpos:0<‖T y‖:=by
    by_contra! H
    have H0:=le_antisymm H (norm_nonneg _)
    rw [H0,zero_pow (by decide)] at hTn
    linarith
  have hw:w∈stringGrade n (s+r):=stringNormalize_grade _ _ (stringMap_grade v s r y hy)
  have hw1:‖w‖=1:=stringNormalize_unit _ hTpos
  have H1:stringMap v s (r+q) y=(‖B y‖:ℂ) • stringMap v (s+i) (r+q-i) u:=by
    conv_lhs => rw [show r+q=i+(r+q-i) by omega,stringMap_concat,mul_apply_eq_comp]
    change _=_
    rw [←map_smul,stringNormalize_scale]
  have H2:stringMap v s (r+q) y= (‖T y‖:ℂ) • U w:=by
    rw [stringMap_concat,mul_apply_eq_comp]
    change _=_
    rw [←map_smul,stringNormalize_scale]
  have H3:‖stringMap v s (r+q) y‖^2≥1-(E+η):=by
    rw [H1,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_pow]
    change ‖B y‖^2*‖stringMap v (s+i) (r+q-i) u‖^2≥_
    change 1-E≤‖stringMap v (s+i) (r+q-i) u‖^2 at hExt
    have H:=mul_le_mul hBn hExt (by linarith) (sq_nonneg _)
    nlinarith only [H,mul_nonneg hη hE]
  rw [H2,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_pow] at H3
  have Hnorm:1-(E+η)≤‖U w‖^2:=by
    have H:=mul_le_mul_of_nonneg_right (show ‖T y‖^2≤1 by nlinarith [norm_nonneg (T y)]) (sq_nonneg ‖U w‖)
    nlinarith only [H,H3]
  have hUpos:0<‖U w‖:=by
    by_contra! H
    have h0:=le_antisymm H (norm_nonneg _)
    rw [h0,zero_pow (by decide)] at Hnorm
    linarith
  have hUcap:‖U w‖≤1:=by rw [←hw1]; exact stringMap_contraction v hv (s+r) q h w hw
  let z0:=stringNormalize (U w)
  have hz0:z0∈stringGrade n (s+r+q):=stringNormalize_grade _ _ (stringMap_grade v (s+r) q w hw)
  have hz01:‖z0‖=1:=stringNormalize_unit _ hUpos
  have hAdjcap:‖star U z0‖≤1:=by rw [←hz01]; exact stringAdjoint_contraction v hv (s+r) q h z0 hz0
  have HR:=string_round_trip U w hw1 hUpos hAdjcap (E+η) (by linarith) Hnorm hUcap
  change ‖star U z0-w‖≤Real.sqrt (2*(E+η)) at HR
  have Hinner:1-η≤‖Inner.inner ℂ z w‖:=by
    unfold w stringNormalize
    rw [inner_smul_right,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hTpos]
    have H:1≤‖T y‖⁻¹:=(one_le_inv₀ hTpos).mpr hTcap
    exact hTz.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr H) (norm_nonneg (Inner.inner ℂ z (T y)))])
  obtain ⟨ζ,hζ,hzclose⟩:=subset_overlap_phase w z hw1.le hz1 η hη Hinner
  have hzstar:star ζ*ζ=1:=by rw [Complex.star_def,Complex.conj_mul',hζ]; norm_num
  let z':=star ζ • z0
  refine ⟨z',(stringGrade n (s+r+q)).smul_mem _ hz0,?_,?_⟩
  · unfold z'
    rw [norm_smul,norm_star,hζ,hz01,mul_one]
  · change ‖star U z'-z‖≤_
    unfold z'
    rw [map_smul]
    have HH:star ζ • star U z0-z=star ζ • (star U z0-ζ • z):=by rw [smul_sub,smul_smul,hzstar,one_smul]
    rw [HH,norm_smul,norm_star,hζ,one_mul,show star U z0-ζ • z=(star U z0-w)+(w-ζ • z) by abel]
    exact (norm_add_le _ _).trans (add_le_add HR hzclose)

end YangEvenCuts
