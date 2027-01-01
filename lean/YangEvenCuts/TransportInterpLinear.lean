import YangEvenCuts.TransportInterpPair
namespace YangEvenCuts
open scoped BigOperators
section
variable {ι:Type*}
theorem transportInterp1_sum_mul (m:ℤ) (s:Finset ι) (F:ι→ℤ→ℂ) (a:ι→ℂ) (x:ℝ):
    transportInterp1 m (fun j=>∑ i∈s,F i j*a i) x=
      ∑ i∈s,transportInterp1 m (F i) x*a i:=by
  simp only [transportInterp1,transportLerp,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem transportInterp2_sum_mul (m n:ℤ) (s:Finset ι) (F:ι→ℤ→ℤ→ℂ) (a:ι→ℂ) (x y:ℝ):
    transportInterp2 m n (fun j k=>∑ i∈s,F i j k*a i) x y=
      ∑ i∈s,transportInterp2 m n (F i) x y*a i:=by
  unfold transportInterp2
  simp_rw [transportInterp1_sum_mul]
end

theorem transport_clamped_grid_bound (m n:ℤ) (hm:0≤m) (hn:0≤n) (F:ℤ→ℤ→ℂ)
    (h:∀ i j,F i j=F (max (-m) (min m i)) (max (-n) (min n j))):
    ∃ A:NNReal,∀ i j,‖F i j‖≤(A:ℝ):=by
  let s:=Finset.Icc (-m) m ×ˢ Finset.Icc (-n) n
  refine ⟨∑ p∈s,‖F p.1 p.2‖₊,?_⟩
  intro i j
  rw [h i j]
  let q:ℤ×ℤ:=(max (-m) (min m i),max (-n) (min n j))
  have hq:q∈s:=by
    simp only [q,s,Finset.mem_product,Finset.mem_Icc]
    exact ⟨⟨le_max_left _ _,max_le (by omega) (min_le_left _ _)⟩,
      ⟨le_max_left _ _,max_le (by omega) (min_le_left _ _)⟩⟩
  have H:=Finset.single_le_sum (f:=fun p:ℤ×ℤ=>‖F p.1 p.2‖₊) (fun _ _=>by positivity) hq
  exact_mod_cast H
end YangEvenCuts
