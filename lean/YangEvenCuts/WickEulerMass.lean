import YangEvenCuts.WickEulerDiagonal
import YangEvenCuts.WickDegreeBand
import YangEvenCuts.WickExpectationProduct

namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {d:ℕ}
set_option maxHeartbeats 800000

noncomputable def wickEulerMass (b:ℝ) (x:Reused.Fk (Fin d)) : ℝ :=
  ∑ t:WickLabel d,‖star (wickEulerR b t) x‖^2

theorem wickEuler_ann_cre_coord (t:Fin d) (x:Reused.Fk (Fin d)) (S:Finset (Fin d)) :
    Reused.ann t (Reused.cre t x) S=if t∈S then 0 else x S:=by
  rw [Reused.ann_apply]
  by_cases ht:t∈S
  · rw [if_pos ht,if_pos ht]
  · rw [if_neg ht,Reused.cre_apply,if_pos (Finset.mem_insert_self _ _),Finset.erase_insert ht,←mul_assoc,Reused.sg_mul_self,one_mul,if_neg ht]

theorem wickEuler_phys_cre_ann_coord (t:Fin d) (x:Reused.Fk (Fin d)) (S:Finset (Fin d)) :
    Reused.cre t (Reused.ann t x) S=if t∈S then x S else 0 := by
  rw [Reused.cre_apply]
  by_cases ht:t∈S
  · rw [if_pos ht,Reused.ann_apply,if_neg (Finset.notMem_erase t S),Finset.insert_erase ht,←mul_assoc,Reused.sg_mul_self,one_mul,if_pos ht]
  · rw [if_neg ht,if_neg ht]

theorem wickEuler_mass_coord (b:ℝ) (x:Reused.Fk (Fin d)) (S:Finset (Fin d)) :
    (∑ t:WickLabel d, (wickEulerR b t*star (wickEulerR b t)) x) S=
    ((((1-b)^2*(S.card:ℝ)+b^2*((d:ℝ)-S.card)):ℝ):ℂ)*x S := by
  rw [WithLp.ofLp_sum,Finset.sum_apply,Fin.sum_univ_add]
  have hl(i:Fin d):((wickEulerR b (Fin.castAdd d i)*star (wickEulerR b (Fin.castAdd d i))) x) S=
      ((1-b:ℂ)^2)*(if i∈S then x S else 0):=by
    have hstar:star (Reused.cre i)=Reused.ann i:=by rw [←Reused.star_ann,star_star]
    rw [wickEulerR,wickEulerWeight_left,wickLetter_left,star_smul,hstar]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.star_def,Complex.conj_ofReal,LinearMap.smul_apply,mul_apply_eq_comp,PiLp.smul_apply,smul_eq_mul]
    rw [wickEuler_phys_cre_ann_coord]; push_cast; ring
  have hr(i:Fin d):((wickEulerR b (Fin.natAdd d i)*star (wickEulerR b (Fin.natAdd d i))) x) S=
      (b:ℂ)^2*(if i∈S then 0 else x S):=by
    rw [wickEulerR,wickEulerWeight_right,wickLetter_right,star_smul,Reused.star_ann]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.star_def,Complex.conj_ofReal,LinearMap.smul_apply,mul_apply_eq_comp,PiLp.smul_apply,smul_eq_mul]
    rw [wickEuler_ann_cre_coord]; ring
  simp_rw [hl,hr,mul_ite,mul_zero]
  have flip (i:Fin d):(if i∈S then 0 else (b:ℂ)^2*x S)=(if i∉S then (b:ℂ)^2*x S else 0):=by split_ifs <;> simp_all
  simp_rw [flip,←Finset.sum_filter]
  have hS:Finset.univ.filter (fun i:Fin d=>i∈S)=S:=by ext i; simp
  rw [hS]
  have hC:(Finset.univ.filter (fun i:Fin d=>i∉S)).card=d-S.card:=by
    rw [show Finset.univ.filter (fun i:Fin d=>i∉S)=Sᶜ by ext i; simp,Finset.card_compl,Fintype.card_fin]
  rw [Finset.sum_const,Finset.sum_const,hC,nsmul_eq_mul,nsmul_eq_mul]
  have hs:S.card≤d:=by simpa using Finset.card_le_univ S
  push_cast [Nat.cast_sub hs]
  ring

theorem wickEuler_mass_exact (b:ℝ) (x:Reused.Fk (Fin d)) :
    wickEulerMass b x=
      ∑ S:Finset (Fin d),((1-b)^2*(S.card:ℝ)+b^2*((d:ℝ)-S.card))*‖x S‖^2 := by
  unfold wickEulerMass
  simp_rw [←wickExpectation_self_star x]
  rw [←Complex.re_sum,←map_sum]
  change (Inner.inner ℂ x ((∑ t:WickLabel d,wickEulerR b t*star (wickEulerR b t)) x)).re=_
  rw [LinearMap.sum_apply,EuclideanSpace.inner_eq_star_dotProduct, dotProduct,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [wickEuler_mass_coord]
  have h (c:ℝ) (z:ℂ):((c:ℂ)*z*star z).re=c*‖z‖^2:=by
    rw [show (c:ℂ)*z*star z=(c:ℂ)*(z*star z) by ring,Complex.star_def,Complex.mul_conj',Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
  exact h _ _

theorem wickEuler_mass_band (b S₀ W:ℝ) (hb:0≤b) (hb':b≤1)
    (hS:2*S₀=b*(1-b)*(d:ℝ)) (x:Reused.Fk (Fin d))
    (hx:∀ S:Finset (Fin d),x S≠0→|(S.card:ℝ)-b*(d:ℝ)|≤W) :
    wickEulerMass b x≤(2*S₀+W)*‖x‖^2 := by
  rw [wickEuler_mass_exact,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases hz:x S=0
  · simp [hz]
  · have h:=hx S hz
    have hc: |1-2*b|≤1:=by rw [abs_le]; constructor <;> linarith
    have hh:(1-2*b)*((S.card:ℝ)-b*(d:ℝ))≤W:=by
      calc
        _ ≤ |(1-2*b)*((S.card:ℝ)-b*(d:ℝ))|:=le_abs_self _
        _ = _:=abs_mul _ _
        _ ≤ 1*W:=mul_le_mul hc h (abs_nonneg _) (by norm_num)
        _ = _:=one_mul _
    have hnum:(1-b)^2*(S.card:ℝ)+b^2*((d:ℝ)-S.card)≤2*S₀+W:=by
      rw [hS]
      nlinarith only [hh]
    exact mul_le_mul_of_nonneg_right hnum (sq_nonneg _)

end
end YangEvenCuts
