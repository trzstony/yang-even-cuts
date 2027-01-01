import YangEvenCuts.TransportGradeShift
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {n b m:ℕ}

theorem transport_shift_grade (w:Form (2*n) 2) (R:ℝ) (l:ℤ) (hl:(m:ℤ)=b+l)
    (x:Form (2*n) (2*b)) :
    ∃ y:Form (2*n) (2*m), transportShift (transportP w R) l (gradeEmbed x)=gradeEmbed y := by
  unfold transportShift
  split_ifs with h
  · have he:2*b+2*l.toNat=2*m:=by omega
    obtain ⟨v,hv⟩:=transportPolar_raise_power w R l.toNat x
    exact ⟨regrade he v,by rw [hv,gradeEmbed_regrade]⟩
  · have he:2*b=2*m+2*(-l).toNat:=by omega
    let x':Form (2*n) (2*m+2*(-l).toNat):=regrade he x
    obtain ⟨v,hv⟩:=transportPolar_lower_power w R (-l).toNat x'
    refine ⟨v,?_⟩
    have hx':gradeEmbed x'=gradeEmbed x:=gradeEmbed_regrade _ _
    rw [←hx']
    exact hv

theorem transport_shift_grade_fixed (w:Form (2*n) 2) (R:ℝ) (l:ℤ) (hl:(m:ℤ)=b+l)
    (x:Form (2*n) (2*b)) :
    gradeProject (2*n) (2*m) (transportShift (transportP w R) l (gradeEmbed x))=
      transportShift (transportP w R) l (gradeEmbed x) := by
  obtain ⟨y,hy⟩:=transport_shift_grade w R l hl x
  rw [hy,gradeProject_fix]

end
end YangEvenCuts
