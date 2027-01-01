import YangEvenCuts.WickSharpWords

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem wickAnn_unique_word (a:WickLabel d) (P R:List (WickLabel d)) (hp:a∉P) (hr:a∉R) :
    Reused.ann a (wickExteriorWord (P++a::R))=(-1:ℂ)^P.length • wickExteriorWord (P++R) := by
  induction P with
  | nil =>
    simp only [List.nil_append,List.length_nil,pow_zero,one_smul,wickExteriorWord_cons,aux_ann_cre_apply,if_pos rfl]
    rw [wickExterior_ann_missing a R hr,map_zero,sub_zero]
    simp
  | cons c P ih =>
    have hac:a≠c:=fun e=>hp (e ▸ List.mem_cons_self)
    have hP:a∉P:=fun h=>hp (List.mem_cons_of_mem _ h)
    simp only [List.cons_append,wickExteriorWord_cons,aux_ann_cre_apply,if_neg hac,zero_sub,ih hP,
      map_smul,List.length_cons,pow_succ,mul_neg,mul_one,neg_smul]

theorem wickSharpWord_mem (a:WickLabel d) (L:List (WickLabel d)) :
    wickPartner d a∈wickSharpWord L ↔ a∈L := by
  simp [wickSharpWord,List.mem_map]
  constructor
  · rintro ⟨t,ht,he⟩
    have hh:=congrArg (wickPartner d) he
    rw [wickPartner_involutive,wickPartner_involutive] at hh
    exact hh ▸ ht
  · intro h
    exact ⟨a,h,rfl⟩

theorem wickSharp_zero : wickSharp (0:Reused.Fk (WickLabel d))=0 := by simp [wickSharp]

theorem wickSharp_ann_word (a:WickLabel d) (L:List (WickLabel d)) (hn:L.Nodup) :
    Reused.ann (wickPartner d a) (wickSharp (wickExteriorWord L)) =
      (-1:ℂ)^(L.length-1) • wickSharp (Reused.ann a (wickExteriorWord L)) := by
  rw [wickSharp_exteriorWord L hn]
  by_cases ha:a∈L
  · obtain ⟨P,R,rfl⟩:=List.append_of_mem ha
    have hn':=List.nodup_append.mp hn
    have hr: a∉R := (List.nodup_cons.mp hn'.2.1).1
    have hp: a∉P := fun h=>hn'.2.2 a h a (List.mem_cons_self) rfl
    have hpr:(P++R).Nodup:=List.nodup_append.mpr ⟨hn'.1,(List.nodup_cons.mp hn'.2.1).2,
      fun x hx y hy=>hn'.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩
    rw [wickAnn_unique_word a P R hp hr,wickSharp_smul,wickSharp_exteriorWord _ hpr,
      wickSharpWord_append,wickSharpWord_cons,List.append_assoc,
      wickSharpWord_append]
    simp only [List.singleton_append]
    rw [wickAnn_unique_word (wickPartner d a) (wickSharpWord R) (wickSharpWord P)
      (fun h=>(hr ((wickSharpWord_mem a R).mp h))) (fun h=>(hp ((wickSharpWord_mem a P).mp h))),
      wickSharpWord_length,smul_smul,star_pow,show star (-1:ℂ)=-1 by simp]
    congr 1
    simp only [List.length_append,List.length_cons]
    rw [show P.length+(R.length+1)-1=P.length+R.length by omega,pow_add,mul_assoc,mul_comm ((-1:ℂ)^R.length),←mul_assoc,←mul_pow]
    norm_num
  · rw [wickExterior_ann_missing _ _ ha,wickSharp_zero,smul_zero,
      wickExterior_ann_missing _ _ (fun hh=>ha ((wickSharpWord_mem a L).mp hh))]

theorem wickSharp_ann_delta (a:WickLabel d) (S:Finset (WickLabel d)) :
    Reused.ann (wickPartner d a) (wickSharp (fockDelta S)) =
      (-1:ℂ)^(S.card-1) • wickSharp (Reused.ann a (fockDelta S)) := by
  have h:=wickSharp_ann_word a (S.sort (·≤·)) (Finset.sort_nodup _ _)
  simpa only [wickExteriorWord_sorted,Finset.length_sort] using h

theorem wickSharp_ann_grade (t:WickLabel d) {a:ℕ} (v:Form (d+d) a) :
    Reused.ann (wickPartner d t) (wickSharp (gradeEmbed v)) =
      (-1:ℂ)^(a-1) • wickSharp (Reused.ann t (gradeEmbed v)) := by
  have hh:=fockDelta_span (gradeEmbed v)
  conv_lhs => rw [←hh]
  conv_rhs => rw [←hh]
  simp only [wickSharp_sum,wickSharp_smul,map_sum,map_smul,Finset.smul_sum,wickSharp_ann_delta,smul_smul]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h:S.card=a
  · rw [h,mul_comm]
  · simp [gradeEmbed_support v S h]

theorem wickSharp_ann_odd (t:WickLabel d) {a:ℕ} (v:Form (d+d) a) (ha:Odd a) :
    Reused.ann (wickPartner d t) (wickSharp (gradeEmbed v)) =
      wickSharp (Reused.ann t (gradeEmbed v)) := by
  obtain ⟨k,hk⟩:=ha
  rw [wickSharp_ann_grade,show a-1=2*k by omega,pow_mul]
  norm_num

end
end YangEvenCuts
