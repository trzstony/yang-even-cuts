import YangEvenCuts.TransportBilinearError
namespace YangEvenCuts
open Filter Set
open scoped Topology

theorem transportLerp_bound (F:ℤ→ℂ) (A:ℝ) (h:∀ i,‖F i‖≤A) (x:ℝ):
    ‖transportLerp F x‖≤A:=by
  unfold transportLerp
  have hs:=transportFrac_bounds x
  calc
    _≤‖((1-transportFrac x:ℝ):ℂ)*F ⌊x⌋‖+‖(transportFrac x:ℂ)*F (⌊x⌋+1)‖:=norm_add_le _ _
    _=(1-transportFrac x)*‖F ⌊x⌋‖+transportFrac x*‖F (⌊x⌋+1)‖:=by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hs.2]),abs_of_nonneg hs.1]
    _≤(1-transportFrac x)*A+transportFrac x*A:=add_le_add (mul_le_mul_of_nonneg_left (h _) (by linarith [hs.2])) (mul_le_mul_of_nonneg_left (h _) hs.1)
    _=_:=by ring

theorem transportLerp_edge (F:ℤ→ℂ) (i:ℤ) (x:ℝ) (h₁:(i:ℝ)≤x) (h₂:x≤(i:ℝ)+1):
    transportLerp F x=F i+((x-i:ℝ):ℂ)*(F (i+1)-F i):=by
  by_cases he:x=(i:ℝ)+1
  · subst x
    rw [←Int.cast_one,←Int.cast_add,transportLerp_floor]
    push_cast
    ring
  · unfold transportLerp transportFrac
    rw [Int.floor_eq_iff.2 ⟨h₁,lt_of_le_of_ne h₂ he⟩]
    push_cast
    ring

theorem transportLerp_edge_lip (F:ℤ→ℂ) (A:ℝ) (h:∀ i,‖F i‖≤A) (i:ℤ) (x y:ℝ)
    (hx:(i:ℝ)≤x) (hx':x≤(i:ℝ)+1) (hy:(i:ℝ)≤y) (hy':y≤(i:ℝ)+1):
    ‖transportLerp F x-transportLerp F y‖≤2*A* |x-y|:=by
  rw [transportLerp_edge F i x hx hx',transportLerp_edge F i y hy hy']
  rw [show F i+((x-i:ℝ):ℂ)*(F (i+1)-F i)-(F i+((y-i:ℝ):ℂ)*(F (i+1)-F i))=
    ((x-y:ℝ):ℂ)*(F (i+1)-F i) by push_cast; ring,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hh:= (norm_sub_le (F (i+1)) (F i)).trans (add_le_add (h _) (h _))
  calc
    _≤|x-y| *(A+A):=mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _=_:=by ring

theorem transportLerp_lip (F:ℤ→ℂ) (A:ℝ) (hA:0≤A) (h:∀ i,‖F i‖≤A) (x y:ℝ):
    ‖transportLerp F x-transportLerp F y‖≤2*A* |x-y|:=by
  wlog hxy:x≤y generalizing x y
  · rw [norm_sub_rev,abs_sub_comm]
    exact this y x (by linarith)
  by_cases hfar:1≤y-x
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub]
    calc
      _≤‖transportLerp F x‖+‖transportLerp F y‖:=norm_sub_le _ _
      _≤A+A:=add_le_add (transportLerp_bound F A h x) (transportLerp_bound F A h y)
      _≤_:=by nlinarith [mul_nonneg hA (show 0≤y-x-1 by linarith)]
  · let i:=⌊x⌋
    have hx:(i:ℝ)≤x:=Int.floor_le x
    have hx':x<(i:ℝ)+1:=Int.lt_floor_add_one x
    by_cases hy:y≤(i:ℝ)+1
    · exact transportLerp_edge_lip F A h i x y hx hx'.le (hx.trans hxy) hy
    · have hlt:y<(i:ℝ)+2:=by linarith
      have h1:(i:ℝ)+1≤y:=le_of_not_ge hy
      have h2:=transportLerp_edge_lip F A h i x ((i:ℝ)+1) hx hx'.le (by linarith) le_rfl
      have h3:=transportLerp_edge_lip F A h (i+1) ((i:ℝ)+1) y (by push_cast; rfl) (by push_cast; linarith) (by push_cast; exact h1) (by push_cast; linarith)
      calc
        _≤‖transportLerp F x-transportLerp F ((i:ℝ)+1)‖+‖transportLerp F ((i:ℝ)+1)-transportLerp F y‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
        _≤2*A* |x-((i:ℝ)+1)|+2*A* |((i:ℝ)+1)-y|:=add_le_add h2 h3
        _=2*A* |x-y|:=by rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; ring

theorem transportClamp_lip (m:ℤ) (x y:ℝ):|transportClamp m x-transportClamp m y|≤|x-y|:=by
  unfold transportClamp
  have h₁:=abs_max_sub_max_le_max (-(m:ℝ)) (min (m:ℝ) x) (-(m:ℝ)) (min (m:ℝ) y)
  have h₂:=abs_min_sub_min_le_max (m:ℝ) x (m:ℝ) y
  simp only [sub_self,abs_zero] at h₁ h₂
  rw [max_eq_right (abs_nonneg (min (m:ℝ) x-min (m:ℝ) y))] at h₁
  rw [max_eq_right (abs_nonneg (x-y))] at h₂
  exact h₁.trans h₂

theorem transportInterp1_lip (m:ℤ) (F:ℤ→ℂ) (A:ℝ) (hA:0≤A) (h:∀ i,‖F i‖≤A) (x y:ℝ):
    ‖transportInterp1 m F x-transportInterp1 m F y‖≤2*A* |x-y|:=by
  unfold transportInterp1
  exact (transportLerp_lip F A hA h _ _).trans (mul_le_mul_of_nonneg_left (transportClamp_lip m x y) (by positivity))

theorem transportInterp2_lip (m n:ℤ) (F:ℤ→ℤ→ℂ) (A:ℝ) (hA:0≤A) (h:∀ i j,‖F i j‖≤A)
    (x x' y y':ℝ):‖transportInterp2 m n F x y-transportInterp2 m n F x' y'‖≤2*A*(|x-x'|+|y-y'|):=by
  have h₁:‖transportInterp2 m n F x y-transportInterp2 m n F x' y‖≤2*A* |x-x'|:=
    transportInterp1_lip m _ A hA (fun i=>transportInterp1_bounds n _ A hA (h i) y) x x'
  have h₂:‖transportInterp2 m n F x' y-transportInterp2 m n F x' y'‖≤2*A*|y-y'|:=by
    rw [transportInterp2_swap m n F x' y,transportInterp2_swap m n F x' y']
    exact transportInterp1_lip n _ A hA (fun j=>transportInterp1_bounds m _ A hA (fun i=>h i j) x') y y'
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
end YangEvenCuts
