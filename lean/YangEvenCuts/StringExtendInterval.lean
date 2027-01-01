import YangEvenCuts.StringExtendEndpoints
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 950000
variable {n:ℕ}

theorem stringExtend_interval (v:Form (2*n) 2) (hv:IsUnit v)
    (s r q:ℕ) (hr:0<r) (hs:4≤s) (hq:q≤s)
    (hfloor:(s:ℝ)/2≤((s-q:ℕ):ℝ))
    (hceil:(s:ℝ)/2≤(n:ℝ)-((s+r+q:ℕ):ℝ))
    (y z:PlaneFock n) (hy:y∈stringGrade n s) (hy1:‖y‖=1) (hz1:‖z‖=1)
    (η:ℝ) (hη:0≤η) (hη1:η<1)
    (hTn:1-η≤‖stringMap v s r y‖^2)
    (hTz:1-η≤‖Inner.inner ℂ z (stringMap v s r y)‖)
    (E:ℝ) (hE:E=(r+q:ℕ)*(1+8/(s:ℝ))^(r+q+1)*(-Real.log (‖stringMap v s r y‖^2)/(r:ℝ)))
    (hE1:E+η<1):
    (∃ y':PlaneFock n,y'∈stringGrade n (s-q)∧‖y'‖=1∧‖stringMap v (s-q) q y'-y‖≤Real.sqrt (2*E)+Real.sqrt (2*η))∧
    (∃ z':PlaneFock n,z'∈stringGrade n (s+r+q)∧‖z'‖=1∧‖star (stringMap v (s+r) q) z'-z‖≤Real.sqrt (2*(E+η))+Real.sqrt (2*η)):=by
  have hn:s+r+q≤n:=by
    have H:((s+r+q:ℕ):ℝ)≤n:=by linarith [show 0≤(s:ℝ) by positivity]
    exact_mod_cast H
  let C:ℝ:=1+8/(s:ℝ)
  let eps:ℝ:= -Real.log (‖stringMap v s r y‖^2)/(r:ℝ)
  have hC:1≤C:=by
    unfold C
    have H:0≤8/(s:ℝ):=by positivity
    linarith
  have hTpos:0<‖stringMap v s r y‖:=by
    by_contra! H
    have H0:=le_antisymm H (norm_nonneg _)
    rw [H0,zero_pow (by decide)] at hTn
    linarith
  have hTcap:‖stringMap v s r y‖≤1:=by rw [←hy1]; exact stringMap_contraction v hv s r (by omega) y hy
  have heps:0≤eps:=by
    unfold eps
    have HH:‖stringMap v s r y‖^2≤1:=by nlinarith [norm_nonneg (stringMap v s r y)]
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (sq_nonneg _) HH)) (by positivity)
  change E=((r+q:ℕ):ℝ)*C^(r+q+1)*eps at hE
  have hE0:0≤E:=by rw [hE]; positivity [show 0≤C by linarith]
  obtain ⟨i,hi,hsel⟩:=stringPrefix_select v hv s r (by omega) hr y hy hy1 hTpos
  let u:=stringNormalize (stringMap v s i y)
  have hB:0<‖stringMap v s i y‖:=hTpos.trans_le (stringPrefix_nonincreasing v hv s y hy i r hi.le (by omega))
  have hu1:‖u‖=1:=stringNormalize_unit _ hB
  have hu:u∈stringGrade n (s+i):=stringNormalize_grade _ _ (stringMap_grade v s i y hy)
  have hsel':1-‖stringStep v (s+i) u‖^2≤eps:=hsel
  have hBn:1-η≤‖stringMap v s i y‖^2:=hTn.trans (pow_le_pow_left₀ (norm_nonneg _) (stringPrefix_nonincreasing v hv s y hy i r hi.le (by omega)) 2)
  have hfloor':(s:ℝ)/2≤((s+i:ℕ):ℝ):=by
    push_cast
    have H:0≤(s:ℝ):=by positivity
    have H':0≤(i:ℝ):=by positivity
    linarith
  have hceil':(s:ℝ)/2≤(n:ℝ)-((s+i:ℕ):ℝ):=by
    have H:((s+i:ℕ):ℝ)≤((s+r+q:ℕ):ℝ):=by exact_mod_cast (show s+i≤s+r+q by omega)
    linarith
  have hback:= (string_mutual_actual v hv (s+i) (s:ℝ) (by exact_mod_cast hs) hfloor' hceil' u hu hu1).2
  have hback':1-‖stringReverseStep v (s+i-1) u‖^2≤C*eps:=hback.trans (mul_le_mul_of_nonneg_left hsel' (by linarith))
  have hscale:C^(r+q+1)*eps≤E:=by
    rw [hE]
    have H:1≤((r+q:ℕ):ℝ):=by exact_mod_cast (show 1≤r+q by omega)
    have H':=mul_le_mul_of_nonneg_right H (show 0≤C^(r+q+1)*eps by positivity [show 0≤C by linarith])
    simpa [mul_assoc] using H'
  have hfsmall:C^(r+q-i)*eps<1:=by
    have H:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (show r+q-i≤r+q+1 by omega)) heps
    exact (H.trans hscale).trans_lt (by linarith)
  have hbsmall:C^(q+i)*(C*eps)<1:=by
    have H:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (show q+i+1≤r+q+1 by omega)) heps
    have H':C^(q+i)*(C*eps)=C^(q+i+1)*eps:=by rw [pow_succ]; ring
    rw [H']
    exact (H.trans hscale).trans_lt (by linarith)
  have hf:=stringForward_extend v hv (s+i) (r+q-i) (s:ℝ) eps (by exact_mod_cast hs) hfloor'
    (by rw [show s+i+(r+q-i)=s+r+q by omega]; exact hceil) heps hfsmall u hu hu1 hsel'
  have hb:=stringBackward_extend v hv (s+i) (q+i) (s:ℝ) (C*eps) (by exact_mod_cast hs) (by omega)
    (by rw [show s+i-(q+i)=s-q by omega]; exact hfloor) hceil' (by positivity [show 0≤C by linarith]) hbsmall u hu hu1 hback'
  have Hf:(r+q-i:ℕ)*(C^(r+q-i))*eps≤E:=by
    rw [hE]
    have Hm:((r+q-i:ℕ):ℝ)≤((r+q:ℕ):ℝ):=by exact_mod_cast (show r+q-i≤r+q by omega)
    have Hp:=pow_le_pow_right₀ hC (show r+q-i≤r+q+1 by omega)
    exact mul_le_mul_of_nonneg_right (mul_le_mul Hm Hp (by positivity [show 0≤C by linarith]) (by positivity)) heps
  have Hb:(q+i:ℕ)*C^(q+i)*(C*eps)≤E:=by
    rw [hE]
    have Hm:((q+i:ℕ):ℝ)≤((r+q:ℕ):ℝ):=by exact_mod_cast (show q+i≤r+q by omega)
    have Hp:=pow_le_pow_right₀ hC (show q+i+1≤r+q+1 by omega)
    have H:=mul_le_mul_of_nonneg_right (mul_le_mul Hm Hp (by positivity [show 0≤C by linarith]) (by positivity)) heps
    rw [pow_succ] at H
    convert H using 1 <;> ring
  have Hf':1-E≤‖stringMap v (s+i) (r+q-i) u‖^2:=by linarith only [hf.2,Hf]
  have Hb':1-E≤‖star (stringMap v (s-q) (q+i)) u‖^2:=by
    rw [show s+i-(q+i)=s-q by omega] at hb
    linarith only [hb.2,Hb]
  exact ⟨stringExtend_lower v hv s q i hq (by omega) y hy hy1 η E hη hE0 (by linarith) hB hBn Hb',
    stringExtend_upper v hv s r q i hi.le hn y z hy hy1 hz1 η E hη hη1 hE0 hE1 hB hBn hTn hTz Hf'⟩

end YangEvenCuts
