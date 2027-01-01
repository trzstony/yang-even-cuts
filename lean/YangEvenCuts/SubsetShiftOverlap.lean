import YangEvenCuts.SubsetPolarTelescope
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 650000
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem subset_shift_overlap (A:EndOp E) (q:ℕ→E) (r j:ℕ) (x:E) (hx:‖x‖≤1) (hqr:‖q r‖=1) (hqj:‖q j‖=1)
    (p:ℂ) (hp:‖p‖=1) (ζ:ℂ) (hζ:‖ζ‖=1) (e d:ℝ)
    (hclose:‖transportShift A ((j:ℤ)-r) x-ζ • q j‖≤d)
    (hup:∀ k:ℕ,min r j≤k→k<max r j→‖transportPolar A (q k)-p • q (k+1)‖≤e)
    (hdown:∀ k:ℕ,min r j≤k→k<max r j→‖star (transportPolar A) (q (k+1))-star p • q k‖≤e):
    1-d-(((j:ℤ)-r).natAbs:ℝ)*e≤‖Inner.inner ℂ (q r) x‖:=by
  let U:=transportPolar A
  by_cases h:r≤j
  · let m:=j-r
    have hl:0≤(j:ℤ)-r:=by omega
    have hm:((j:ℤ)-r).toNat=m:=by unfold m; omega
    have habs:((j:ℤ)-r).natAbs=m:=by unfold m; omega
    have hshift:transportShift A ((j:ℤ)-r)=U^m:=by unfold transportShift; rw [ite_eq_left hl,hm]
    have H:=subset_telescope (star U) (transportPolar_star_contract A) (fun k=>q (j-k)) (fun _=>star p) e m
      (fun _ _=>by rw [norm_star,hp]) (fun k hk=>by
        have hidx:j-k=(j-k-1)+1:=by omega
        rw [hidx]
        have hn:j-(k+1)=j-k-1:=by omega
        rw [hn]
        exact hdown (j-k-1) (by omega) (by omega))
    have hq: j-m=r:=by unfold m; omega
    rw [Nat.sub_zero,hq] at H
    let c:=∏ i∈Finset.range m,star p
    have hc:‖c‖=1:=by unfold c; rw [norm_prod]; simp [norm_star,hp]
    have hH:‖star (U^m) (q j)-c • q r‖≤(m:ℝ)*e:=by rw [star_pow]; exact H
    rw [hshift] at hclose
    rw [habs]
    exact subset_overlap_from_shift (U^m) x (q r) (q j) ζ c hqr hqj hx hζ hc d ((m:ℝ)*e) hclose hH
  · have h':j<r:=lt_of_not_ge h
    let m:=r-j
    have hl:¬0≤(j:ℤ)-r:=by omega
    have hm:(-((j:ℤ)-r)).toNat=m:=by unfold m; omega
    have habs:((j:ℤ)-r).natAbs=m:=by unfold m; omega
    have hshift:transportShift A ((j:ℤ)-r)=(star U)^m:=by unfold transportShift; rw [ite_eq_right hl,hm]
    have H:=subset_telescope U (transportPolar_contract A) (fun k=>q (j+k)) (fun _=>p) e m
      (fun _ _=>hp) (fun k hk=>by
        change ‖U (q (j+k))-p • q (j+(k+1))‖≤e
        rw [show j+(k+1)=j+k+1 by omega]
        exact hup (j+k) (by omega) (by omega))
    have hq:j+m=r:=by unfold m; omega
    rw [Nat.add_zero,hq] at H
    let c:=∏ i∈Finset.range m,p
    have hc:‖c‖=1:=by unfold c; rw [norm_prod]; simp [hp]
    have hH:‖star ((star U)^m) (q j)-c • q r‖≤(m:ℝ)*e:=by rw [star_pow,star_star]; exact H
    rw [hshift] at hclose
    rw [habs]
    exact subset_overlap_from_shift ((star U)^m) x (q r) (q j) ζ c hqr hqj hx hζ hc d ((m:ℝ)*e) hclose hH

end
end YangEvenCuts
