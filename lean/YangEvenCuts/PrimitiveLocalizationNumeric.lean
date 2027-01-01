import YangEvenCuts.PrimitiveLocalizationSteps

namespace YangEvenCuts
open scoped BigOperators

theorem primitive_large_scale (p L j:ℝ) (hp:1000000≤p) (hL:0≤L)
    (hLp:L≤p^((1:ℝ)/3)) (hj:0≤j) (hjL:j≤3*L) : 384*j≤p ∧ j≤p := by
  let a:=p^((1:ℝ)/3)
  have hpa:0<p:=by linarith
  have ha:0<a:=Real.rpow_pos_of_pos hpa _
  have ha3:a^3=p:=by
    unfold a
    rw [← Real.rpow_natCast,← Real.rpow_mul hpa.le]
    norm_num
  have ha100:100≤a:=by
    apply le_of_pow_le_pow_left₀ (by decide:(3:ℕ)≠0) ha.le
    rw [ha3]
    norm_num
    exact hp
  have h:1152*a≤p:=by
    rw [← ha3]
    nlinarith [mul_nonneg ha.le (show 0≤a^2-1152 by nlinarith)]
  have hj':j≤3*a:=by linarith
  exact ⟨by linarith,by linarith⟩

theorem primitive_log_cube_large (B L:ℝ) (hB:20000*Real.exp 4≤B) (hL:B^3≤L) :
    20000*B^2≤Real.exp (-4)*L := by
  have hB0:0≤B:=(mul_nonneg (by norm_num) (Real.exp_pos _).le).trans hB
  have h₁:=mul_le_mul_of_nonneg_right hB (sq_nonneg B)
  have h₂:=mul_le_mul_of_nonneg_left (show 20000*Real.exp 4*B^2≤L by nlinarith [h₁,hL]) (Real.exp_pos (-4)).le
  have he:Real.exp (-4)*(20000*Real.exp 4*B^2)=20000*B^2:=by
    rw [Real.exp_neg]
    field_simp
  rw [he] at h₂
  exact h₂

theorem primitive_first_tail_numeric (p L μ:ℝ) (hp:1000000≤p)
    (hB:20000*Real.exp 4≤Real.log (p+2))
    (hL:Real.log (p+2)^3≤L) (hLp:L≤p^((1:ℝ)/3))
    (hμ:Real.exp (-4)*L≤μ) (hμ2:μ≤2*L) :
    24*Real.sqrt (1+μ)*Real.exp (-μ/24)≤Real.exp (-160*Real.log (p+2)^2)/2 := by
  let B:=Real.log (p+2)
  have hB0:20000≤B:=by
    have he:1≤Real.exp (4:ℝ):=Real.one_le_exp (by norm_num)
    linarith
  have heL:20000*B^2≤μ:=(primitive_log_cube_large B L hB hL).trans hμ
  have hμ0:0≤μ:=(mul_nonneg (by norm_num) (sq_nonneg B)).trans heL
  have hLp0:0≤L:=by nlinarith
  have hscale:=primitive_large_scale p L μ hp hLp0 hLp hμ0 (by linarith)
  have hp2:0<p+2:=by linarith
  have hs:Real.sqrt (1+μ)≤p+2:=by
    apply le_of_sq_le_sq _ hp2.le
    rw [Real.sq_sqrt (by linarith)]
    nlinarith [hscale.2]
  have h48:48≤Real.exp (48:ℝ):=by linarith [Real.add_one_le_exp (48:ℝ)]
  have hex:μ/24≥160*B^2+B+48:=by nlinarith [heL,mul_nonneg (show 0≤B-1 by linarith) (show 0≤B by linarith)]
  change _≤Real.exp (-160*B^2)/2
  apply (le_div_iff₀ (by norm_num:0<(2:ℝ))).2
  calc
    _ ≤ 48*(p+2)*Real.exp (-μ/24):=by nlinarith [mul_le_mul_of_nonneg_right hs (Real.exp_pos (-μ/24)).le]
    _ ≤ (Real.exp 48)*(Real.exp B)*Real.exp (-μ/24):=by
      rw [show Real.exp B=p+2 from Real.exp_log hp2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h48 hp2.le) (Real.exp_pos _).le
    _ = Real.exp (48+B-μ/24):=by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ _:=Real.exp_le_exp.mpr (by linarith)

theorem primitive_second_tail_numeric (p q L μ j:ℝ) (hp:1000000≤p) (hq:p≤q)
    (hB:20000*Real.exp 4≤Real.log (p+2))
    (hL:Real.log (p+2)^3≤L) (hLp:L≤p^((1:ℝ)/3))
    (hμ:Real.exp (-4)*L≤μ) (hμ2:μ≤2*L)
    (hjlo:μ/2≤j) (hjhi:j≤3*μ/2) (b:ℝ) (hb:b≤1/2) :
    384*j≤q ∧
      576*(1+j)*Real.exp (8*j^2/q-j*(1-b)/12)≤Real.exp (-160*Real.log (p+2)^2)/8 := by
  let B:=Real.log (p+2)
  have hB0:20000≤B:=by linarith [Real.one_le_exp (by norm_num:0≤(4:ℝ))]
  have heL:20000*B^2≤μ:=(primitive_log_cube_large B L hB hL).trans hμ
  have hμ0:0≤μ:=(mul_nonneg (by norm_num) (sq_nonneg B)).trans heL
  have hj0:0≤j:=by linarith
  have hLp0:0≤L:=by linarith
  have hscale:=primitive_large_scale p L j hp hLp0 hLp hj0 (by linarith)
  have hq0:0<q:=by linarith
  have hqj:384*j≤q:=hscale.1.trans hq
  refine ⟨hqj,?_⟩
  have hex:8*j^2/q-j*(1-b)/12≤ -j/48:=by
    have h1:8*j^2/q≤j/48:=by
      apply (div_le_iff₀ hq0).mpr
      nlinarith [mul_nonneg hj0 (sub_nonneg.mpr hqj)]
    nlinarith [mul_nonneg hj0 (show 0≤1/2-b by linarith)]
  have hp2:0<p+2:=by linarith
  have h4608:4608≤Real.exp (4608:ℝ):=by linarith [Real.add_one_le_exp (4608:ℝ)]
  have hjexp:j/48≥160*B^2+B+4608:=by
    nlinarith [heL,mul_nonneg (show 0≤B-1 by linarith) (show 0≤B by linarith)]
  change _≤Real.exp (-160*B^2)/8
  apply (le_div_iff₀ (by norm_num:0<(8:ℝ))).2
  calc
    _ ≤ 4608*(p+2)*Real.exp (-j/48):=by
      have h1:576*(1+j)≤576*(p+2):=by linarith [hscale.2]
      have h2:=mul_le_mul h1 (Real.exp_le_exp.mpr hex) (Real.exp_pos _).le (by positivity:0≤576*(p+2))
      nlinarith
    _ ≤ (Real.exp 4608)*(Real.exp B)*Real.exp (-j/48):=by
      rw [show Real.exp B=p+2 from Real.exp_log hp2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4608 hp2.le) (Real.exp_pos _).le
    _ = Real.exp (4608+B-j/48):=by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ _:=Real.exp_le_exp.mpr (by linarith)

end YangEvenCuts
