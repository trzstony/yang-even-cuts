import YangEvenCuts.TransportEdgeError
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
namespace YangEvenCuts
open Filter Set
open scoped Topology

noncomputable def transportClamp (m:ℤ) (x:ℝ):ℝ:=max (-(m:ℝ)) (min (m:ℝ) x)
noncomputable def transportFrac (x:ℝ):ℝ:=x-(⌊x⌋:ℤ)
noncomputable def transportLerp (F:ℤ→ℂ) (x:ℝ):ℂ:=
  ((1-transportFrac x:ℝ):ℂ)*F ⌊x⌋+((transportFrac x:ℝ):ℂ)*F (⌊x⌋+1)
noncomputable def transportInterp1 (m:ℤ) (F:ℤ→ℂ) (x:ℝ):ℂ:=transportLerp F (transportClamp m x)
noncomputable def transportInterp2 (m n:ℤ) (F:ℤ→ℤ→ℂ) (x y:ℝ):ℂ:=
  transportInterp1 m (fun i=>transportInterp1 n (F i) y) x

theorem transportFrac_bounds (x:ℝ):0≤transportFrac x ∧ transportFrac x≤1:=by
  unfold transportFrac
  constructor
  · linarith [Int.floor_le x]
  · linarith [Int.lt_floor_add_one x]

theorem transportClamp_eq (m:ℤ) (x:ℝ) (hx:-(m:ℝ)≤x) (hx':x≤m):transportClamp m x=x:=by
  unfold transportClamp
  rw [min_eq_right hx',max_eq_right hx]

theorem transportClamp_lower (m:ℤ) (hm:0≤m) (x:ℝ) (hx:x≤-(m:ℝ)):transportClamp m x=-(m:ℝ):=by
  have hm':0≤(m:ℝ):=by exact_mod_cast hm
  unfold transportClamp
  rw [min_eq_right (by linarith),max_eq_left hx]

theorem transportClamp_upper (m:ℤ) (hm:0≤m) (x:ℝ) (hx:(m:ℝ)≤x):transportClamp m x=m:=by
  have hm':0≤(m:ℝ):=by exact_mod_cast hm
  unfold transportClamp
  rw [min_eq_left hx,max_eq_right (by linarith)]

theorem transportLerp_floor (F:ℤ→ℂ) (x:ℤ):transportLerp F (x:ℝ)=F x:=by
  unfold transportLerp transportFrac
  rw [Int.floor_intCast]
  simp

theorem transportInterp1_bounds (m:ℤ) (F:ℤ→ℂ) (A:ℝ) (hA:0≤A) (h:∀ i,‖F i‖≤A) (x:ℝ):
    ‖transportInterp1 m F x‖≤A:=by
  unfold transportInterp1 transportLerp
  let y:=transportClamp m x
  let s:=transportFrac y
  have hs:=transportFrac_bounds y
  change ‖((1-s:ℝ):ℂ)*F ⌊y⌋+(s:ℂ)*F (⌊y⌋+1)‖≤A
  calc
    _≤‖((1-s:ℝ):ℂ)*F ⌊y⌋‖+‖(s:ℂ)*F (⌊y⌋+1)‖:=norm_add_le _ _
    _=(1-s)*‖F ⌊y⌋‖+s*‖F (⌊y⌋+1)‖:=by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith [hs.2]),abs_of_nonneg hs.1]
    _≤(1-s)*A+s*A:=add_le_add (mul_le_mul_of_nonneg_left (h _) (by linarith [hs.2])) (mul_le_mul_of_nonneg_left (h _) hs.1)
    _=_:=by ring

theorem transportInterp2_bounds (m n:ℤ) (F:ℤ→ℤ→ℂ) (A:ℝ) (hA:0≤A)
    (h:∀ i j,‖F i j‖≤A) (x y:ℝ):‖transportInterp2 m n F x y‖≤A:=
  transportInterp1_bounds m _ A hA (fun i=>transportInterp1_bounds n _ A hA (h i) y) x

theorem transportInterp1_cell (m:ℤ) (F:ℤ→ℂ) (i:ℤ) (x:ℝ) (hm₁:-(m:ℝ)≤x) (hm₂:x≤m)
    (hi:(i:ℝ)≤x) (hi':x<(i:ℝ)+1):
    transportInterp1 m F x=((1-(x-i):ℝ):ℂ)*F i+((x-i:ℝ):ℂ)*F (i+1):=by
  rw [transportInterp1,transportClamp_eq m x hm₁ hm₂,transportLerp,transportFrac,Int.floor_eq_iff.2 ⟨hi,hi'⟩]

theorem transportInterp1_hasDeriv_cell (m:ℤ) (F:ℤ→ℂ) (i:ℤ) (x:ℝ)
    (hm₁:-(m:ℝ)<x) (hm₂:x<m) (hi:(i:ℝ)<x) (hi':x<(i:ℝ)+1):
    HasDerivAt (transportInterp1 m F) (F (i+1)-F i) x:=by
  have hlocal:transportInterp1 m F =ᶠ[𝓝 x]
      (fun y:ℝ=>((1-(y-i):ℝ):ℂ)*F i+((y-i:ℝ):ℂ)*F (i+1)):=by
    filter_upwards [eventually_gt_nhds hm₁,eventually_lt_nhds hm₂,eventually_gt_nhds hi,eventually_lt_nhds hi'] with y h₁ h₂ h₃ h₄
    exact transportInterp1_cell m F i y h₁.le h₂.le h₃.le h₄
  have hlin (y:ℝ):((1-(y-i):ℝ):ℂ)*F i+((y-i:ℝ):ℂ)*F (i+1)=
      ((y:ℂ))* (F (i+1)-F i)+(F i+(i:ℂ)*(F i-F (i+1))):=by push_cast; ring
  have hg:HasDerivAt (fun y:ℝ=>(y:ℂ)*(F (i+1)-F i)+(F i+(i:ℂ)*(F i-F (i+1)))) (F (i+1)-F i) x:=by
    have hr:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 x:=by
      change HasDerivAt (⇑Complex.ofRealCLM) 1 x
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using (Complex.ofRealCLM.hasFDerivAt (x:=x)).hasDerivAt
    simpa using HasDerivAt.add_const (F i+(i:ℂ)*(F i-F (i+1))) (hr.mul_const (F (i+1)-F i))
  apply hg.congr_of_eventuallyEq
  filter_upwards [hlocal] with y hy
  exact hy.trans (hlin y)

theorem transportInterp1_hasDeriv_lower (m:ℤ) (F:ℤ→ℂ) (hm:0≤m) (x:ℝ) (hx:x < -(m:ℝ)):
    HasDerivAt (transportInterp1 m F) 0 x:=by
  apply (hasDerivAt_const x (F (-m))).congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds hx] with y hy
  rw [transportInterp1,transportClamp_lower m hm y hy.le,←Int.cast_neg,transportLerp_floor]

theorem transportInterp1_hasDeriv_upper (m:ℤ) (F:ℤ→ℂ) (hm:0≤m) (x:ℝ) (hx:(m:ℝ)<x):
    HasDerivAt (transportInterp1 m F) 0 x:=by
  apply (hasDerivAt_const x (F m)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [transportInterp1,transportClamp_upper m hm y hy.le,transportLerp_floor]
end YangEvenCuts
