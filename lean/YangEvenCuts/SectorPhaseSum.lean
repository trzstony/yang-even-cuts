import YangEvenCuts.SectorTriplePairing
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {ι:Type*}

theorem phase_sum_unit_equal (S:Finset ι) (f:ι→ℂ) (hS:S.Nonempty)
    (hf:∀ i∈S,‖f i‖=1) (he:‖∑ i∈S,f i‖=(S.card:ℝ)):
    ∃ ζ:ℂ,‖ζ‖=1∧∀ i∈S,f i=ζ:=by
  classical
  let C:ℝ:=S.card
  let v:ℂ:=∑ i∈S,f i
  have hc:0<C:=by unfold C; exact_mod_cast Finset.card_pos.mpr hS
  let ζ:=v/(C:ℂ)
  have hv:‖v‖=C:=he
  have hζ:‖ζ‖=1:=by unfold ζ; rw [norm_div,hv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,div_self hc.ne']
  have hsum:∑ i∈S,star ζ*f i=(C:ℂ):=by
    rw [←Finset.mul_sum]
    change star ζ*v=_
    unfold ζ
    rw [Complex.star_def,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,Complex.conj_mul',hv]
    push_cast
    field_simp
  have hre:∑ i∈S,(star ζ*f i).re=C:=by
    rw [←Complex.re_sum,hsum,Complex.ofReal_re]
  have hle (i:ι) (hi:i∈S):(star ζ*f i).re≤1:=by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_star,hζ,hf i hi,one_mul]
  have H:∑ i∈S,(1-(star ζ*f i).re)=0:=by rw [Finset.sum_sub_distrib,hre,Finset.sum_const,nsmul_eq_mul,mul_one]; simp [C]
  refine ⟨ζ,hζ,?_⟩
  intro i hi
  have H1:=Finset.single_le_sum (f:=fun j=>1-(star ζ*f j).re) (fun j hj=>sub_nonneg.mpr (hle j hj)) hi
  rw [H] at H1
  have H2:(star ζ*f i).re=1:=by linarith [hle i hi]
  have Hn:‖star ζ*f i‖=1:=by rw [norm_mul,norm_star,hζ,hf i hi,one_mul]
  have Hz:star ζ*f i=1:=by
    apply Complex.ext
    · exact H2
    · have HH:=Complex.sq_norm (star ζ*f i)
      rw [Hn,Complex.normSq_apply,H2] at HH
      simp only [Complex.one_im]
      nlinarith
  have hmul:ζ*star ζ=1:=by rw [Complex.star_def,Complex.mul_conj',hζ]; norm_num
  calc
    f i=ζ*(star ζ*f i):=by rw [←mul_assoc,hmul,one_mul]
    _=ζ:=by rw [Hz,mul_one]

end YangEvenCuts
