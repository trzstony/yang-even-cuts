import YangEvenCuts.WickEulerIdentity

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

noncomputable def wickEulerEigen (b:ℝ) (S:Finset (WickLabel d)) : ℝ :=
  ∑ t∈S,wickEulerWeight b t

theorem wickEuler_cre_ann_coord (t:WickLabel d) (v:Reused.Fk (WickLabel d)) (S:Finset (WickLabel d)) :
    Reused.cre t (Reused.ann t v) S=if t∈S then v S else 0 := by
  rw [Reused.cre_apply]
  by_cases ht:t∈S
  · rw [if_pos ht,Reused.ann_apply,if_neg (Finset.notMem_erase t S),Finset.insert_erase ht,←mul_assoc,Reused.sg_mul_self,one_mul,if_pos ht]
  · rw [if_neg ht,if_neg ht]

theorem wickEulerSum_coord (b:ℝ) (v:Reused.Fk (WickLabel d)) (S:Finset (WickLabel d)) :
    wickEulerSum b v S=((wickEulerEigen b S:ℝ):ℂ)*v S := by
  unfold wickEulerSum wickEulerEigen
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,wickEuler_cre_ann_coord]
  simp_rw [mul_ite,mul_zero,←Finset.sum_filter]
  rw [show Finset.univ.filter (fun t:WickLabel d=>t∈S)=S by ext t; simp,Complex.ofReal_sum,Finset.sum_mul]

theorem wickEulerEigen_partner (b:ℝ) (S:Finset (WickLabel d)) :
    wickEulerEigen b (wickPartnerSet d S)=(S.card:ℝ)-wickEulerEigen b S := by
  unfold wickEulerEigen
  change (∑ t∈S.map (wickPartnerEquiv d).toEmbedding,wickEulerWeight b t)=_
  rw [Finset.sum_map]
  change (∑ t∈S,wickEulerWeight b (wickPartner d t))=_
  simp_rw [wickEulerWeight_partner]
  rw [Finset.sum_sub_distrib]
  simp

theorem wickEulerEigen_bounds {b:ℝ} (hb:0≤b) (hb':b≤1) (S:Finset (WickLabel d)) :
    0≤wickEulerEigen b S ∧ wickEulerEigen b S≤S.card := by
  constructor
  · exact Finset.sum_nonneg (fun t _=>(wickEulerWeight_bounds hb hb' t).1)
  · calc
      _ ≤ ∑ t∈S,(1:ℝ):=Finset.sum_le_sum (fun t _=>(wickEulerWeight_bounds hb hb' t).2)
      _ = _:=by simp

noncomputable def wickEulerForm (b:ℝ) {a:ℕ} (v:Form (d+d) a) : Form (d+d) a :=
  fun I=>((wickEulerEigen b I.val:ℝ):ℂ)*v I

theorem wickEulerForm_embed (b:ℝ) {a:ℕ} (v:Form (d+d) a) :
    gradeEmbed (wickEulerForm b v)=wickEulerSum b (gradeEmbed v) := by
  ext S
  rw [wickEulerSum_coord,gradeEmbed_at,gradeEmbed_at]
  split_ifs <;> simp [wickEulerForm]

theorem wickEulerForm_complement (b:ℝ) {a:ℕ} (v:Form (d+d) a) :
    wickEulerSum b (wickSharp (gradeEmbed v))=
      wickSharp ((a:ℂ) • gradeEmbed v-wickEulerSum b (gradeEmbed v)) := by
  ext T
  obtain ⟨S,rfl⟩:∃ S,wickPartnerSet d S=T := ⟨(wickPartnerSet d).symm T,(wickPartnerSet d).apply_symm_apply T⟩
  rw [wickEulerSum_coord,wickSharp_coord,wickEulerEigen_partner,wickSharp_coord]
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,wickEulerSum_coord,star_sub,star_mul,star_natCast,Complex.star_def,Complex.conj_ofReal]
  by_cases h:S.card=a
  · rw [h]; push_cast; ring
  · rw [gradeEmbed_support _ _ h]; simp

theorem wickEulerForm_complement_norm (b:ℝ) {a:ℕ} (v:Form (d+d) a) (hb:0≤b) (hb':b≤1) :
    ‖(a:ℂ) • gradeEmbed v-wickEulerSum b (gradeEmbed v)‖≤(a:ℝ)*‖gradeEmbed v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,mul_pow,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,wickEulerSum_coord,←sub_mul,norm_mul,mul_pow]
  by_cases h:S.card=a
  · have hh:=wickEulerEigen_bounds hb hb' S
    rw [h] at hh
    have hn:‖(a:ℂ)-((wickEulerEigen b S:ℝ):ℂ)‖≤(a:ℝ):=by
      rw [←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hh.2])]
      linarith [hh.1]
    gcongr
  · rw [gradeEmbed_support _ _ h,norm_zero]; simp

end
end YangEvenCuts
