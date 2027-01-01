import YangEvenCuts.SubsetPolarApprox
import YangEvenCuts.TransportPolarPower
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 600000
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem subset_gram_approx (A:EndOp E) (x y:E) (b:ℂ) (e f L:ℝ)
    (he:‖A x-b • y‖≤e) (hf:‖star A y-star b • x‖≤f)
    (hL:0≤L) (hA:‖star A (A x-b • y)‖≤L*‖A x-b • y‖):
    ‖(star A*A) x-((‖b‖^2:ℝ):ℂ) • x‖≤L*e+‖b‖*f:=by
  have hb:b*star b=((‖b‖^2:ℝ):ℂ):=by
    change b*(starRingEnd ℂ) b=_
    rw [Complex.sq_norm,Complex.mul_conj]
  have heq:(star A*A) x-((‖b‖^2:ℝ):ℂ) • x=
      star A (A x-b • y)+b • (star A y-star b • x):=by
    rw [mul_apply_eq_comp,map_sub,map_smul,smul_sub,smul_smul,hb]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans (by rw [norm_smul]; exact add_le_add (hA.trans (mul_le_mul_of_nonneg_left he hL)) (mul_le_mul_of_nonneg_left hf (norm_nonneg _)))

theorem subset_gram_star_approx (A:EndOp E) (x y:E) (b:ℂ) (e f L:ℝ)
    (he:‖A x-b • y‖≤e) (hf:‖star A y-star b • x‖≤f)
    (hL:0≤L) (hA:‖A (star A y-star b • x)‖≤L*‖star A y-star b • x‖):
    ‖(A*star A) y-((‖b‖^2:ℝ):ℂ) • y‖≤L*f+‖b‖*e:=by
  have H:=subset_gram_approx (star A) y x (star b) f e L hf (by simpa only [star_star] using he) hL (by simpa only [star_star] using hA)
  simpa only [star_star,norm_star] using H

theorem subset_telescope (U:EndOp E) (hU:∀ x,‖U x‖≤‖x‖)
    (q:ℕ→E) (a:ℕ→ℂ) (e:ℝ) (m:ℕ)
    (ha:∀ i<m,‖a i‖=1) (hstep:∀ i<m,‖U (q i)-a i • q (i+1)‖≤e):
    ‖(U^m) (q 0)-(∏ i∈Finset.range m,a i) • q m‖≤(m:ℝ)*e:=by
  induction m with
  | zero=>simp
  | succ m ih=>
    have hI:=ih (fun i hi=>ha i (by omega)) (fun i hi=>hstep i (by omega))
    let c:=∏ i∈Finset.range m,a i
    have hc:‖c‖=1:=by
      unfold c
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro i hi
      exact ha i (by have H:=Finset.mem_range.mp hi; omega)
    rw [pow_succ',mul_apply_eq_comp,Finset.prod_range_succ]
    change ‖U ((U^m) (q 0))-(c*a m) • q (m+1)‖≤_
    have heq:U ((U^m) (q 0))-(c*a m) • q (m+1)=
        U ((U^m) (q 0)-c • q m)+c • (U (q m)-a m • q (m+1)):=by
      rw [map_sub,map_smul,smul_sub,smul_smul]
      abel
    rw [heq]
    have H:‖c • (U (q m)-a m • q (m+1))‖≤e:=by rw [norm_smul,hc,one_mul]; exact hstep m (by omega)
    calc
      _≤_:=norm_add_le _ _
      _≤(m:ℝ)*e+e:=add_le_add ((hU _).trans hI) H
      _=_:=by push_cast; ring

theorem subset_overlap_from_shift (U:EndOp E) (x q v:E) (ζ c:ℂ)
    (hq:‖q‖=1) (hv:‖v‖=1) (hx:‖x‖≤1) (hζ:‖ζ‖=1) (hc:‖c‖=1)
    (e f:ℝ) (h1:‖U x-ζ • v‖≤e) (h2:‖star U v-c • q‖≤f):
    1-e-f≤‖Inner.inner ℂ q x‖:=by
  have H1:‖Inner.inner ℂ v (U x)-ζ‖≤e:=by
    have hv1:Inner.inner ℂ v v=1:=by rw [inner_self_eq_norm_sq_to_K]; simp [hv]
    rw [←show Inner.inner ℂ v (ζ • v)=ζ by rw [inner_smul_right,hv1,mul_one],←inner_sub_right]
    exact (norm_inner_le_norm _ _).trans (by rw [hv,one_mul]; exact h1)
  have H2:‖Inner.inner ℂ (star U v) x-Inner.inner ℂ (c • q) x‖≤f:=by
    rw [←inner_sub_left]
    exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx).trans h2)
  rw [inner_smul_left] at H2
  change ‖Inner.inner ℂ (star U v) x-star c*Inner.inner ℂ q x‖≤f at H2
  have H3:Inner.inner ℂ v (U x)=Inner.inner ℂ (star U v) x:=by rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left]
  rw [H3] at H1
  have ha:=norm_sub_le (ζ) (Inner.inner ℂ (star U v) x)
  have hd:1≤‖Inner.inner ℂ (star U v) x‖+e:=by
    have h:=norm_add_le (Inner.inner ℂ (star U v) x) (ζ-Inner.inner ℂ (star U v) x)
    rw [add_sub_cancel] at h
    rw [hζ] at h
    rw [norm_sub_rev] at h
    linarith
  have he:‖Inner.inner ℂ (star U v) x‖≤‖Inner.inner ℂ q x‖+f:=by
    have h:=norm_add_le (star c*Inner.inner ℂ q x) (Inner.inner ℂ (star U v) x-star c*Inner.inner ℂ q x)
    rw [add_sub_cancel,norm_mul,norm_star,hc,one_mul] at h
    linarith
  linarith

end
end YangEvenCuts
