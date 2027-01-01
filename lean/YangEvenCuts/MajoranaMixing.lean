import YangEvenCuts.MajoranaPullback

namespace YangEvenCuts
open scoped BigOperators
section
variable {d:ℕ}

theorem majorana_half_angle (θ:ℝ) :
    ((Real.cos (θ/2):ℂ)^2-(Real.sin (θ/2):ℂ)^2=(Real.cos θ:ℂ)) ∧
    ((2:ℂ)*(Real.cos (θ/2):ℂ)*(Real.sin (θ/2):ℂ)=(Real.sin θ:ℂ)) := by
  constructor
  · exact_mod_cast (show Real.cos (θ/2)^2-Real.sin (θ/2)^2=Real.cos θ by
      have hh:=Real.cos_two_mul (θ/2)
      rw [show 2*(θ/2)=θ by ring] at hh
      nlinarith [Real.sin_sq_add_cos_sq (θ/2)])
  · exact_mod_cast (show 2*Real.cos (θ/2)*Real.sin (θ/2)=Real.sin θ by
      have hh:=Real.sin_two_mul (θ/2)
      rw [show 2*(θ/2)=θ by ring] at hh
      nlinarith)

theorem majoranaRotationFactor_left_pullback (θ:ℝ) (i:Fin (d+d)) :
    star (majoranaRotationFactor θ i)*majorana (d+d) (doubledLabelLeft i)*majoranaRotationFactor θ i =
       (Real.cos θ:ℂ) • majorana (d+d) (doubledLabelLeft i) +
       (Real.sin θ:ℂ) • majorana (d+d) (doubledLabelRight i) := by
  let x:ℂ:=Real.cos (θ/2)
  let y:ℂ:=Real.sin (θ/2)
  let A:=majoranaD i
  let L:=majorana (d+d) (doubledLabelLeft i)
  let R:=majorana (d+d) (doubledLabelRight i)
  have hx:star x=x:=Complex.conj_ofReal _
  have hy:star y=y:=Complex.conj_ofReal _
  change star (x • 1+y • A)*L*(x • 1+y • A)=_
  rw [star_add,star_smul,star_smul,star_one,hx,hy,show star A= -A from majoranaD_star i]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,neg_mul,
    show A*L= -R from majoranaD_left_same i,show L*A=R from left_majoranaD_same i,
    neg_neg,show R*A= -L from right_majoranaD_same i]
  calc
    _ = (x^2-y^2) • L+(2*x*y) • R := by module
    _ = _ := by rw [show x^2-y^2=(Real.cos θ:ℂ) from (majorana_half_angle θ).1,
                     show 2*x*y=(Real.sin θ:ℂ) from (majorana_half_angle θ).2]

theorem majoranaRotationFactor_right_pullback (θ:ℝ) (i:Fin (d+d)) :
    star (majoranaRotationFactor θ i)*majorana (d+d) (doubledLabelRight i)*majoranaRotationFactor θ i =
       (Real.cos θ:ℂ) • majorana (d+d) (doubledLabelRight i) -
       (Real.sin θ:ℂ) • majorana (d+d) (doubledLabelLeft i) := by
  let x:ℂ:=Real.cos (θ/2)
  let y:ℂ:=Real.sin (θ/2)
  let A:=majoranaD i
  let L:=majorana (d+d) (doubledLabelLeft i)
  let R:=majorana (d+d) (doubledLabelRight i)
  have hx:star x=x:=Complex.conj_ofReal _
  have hy:star y=y:=Complex.conj_ofReal _
  change star (x • 1+y • A)*R*(x • 1+y • A)=_
  rw [star_add,star_smul,star_smul,star_one,hx,hy,show star A= -A from majoranaD_star i]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,neg_mul,
    show A*R=L from majoranaD_right_same i,show R*A= -L from right_majoranaD_same i,
    show L*A=R from left_majoranaD_same i]
  calc
    _ = (x^2-y^2) • R-(2*x*y) • L := by module
    _ = _ := by rw [show x^2-y^2=(Real.cos θ:ℂ) from (majorana_half_angle θ).1,
                     show 2*x*y=(Real.sin θ:ℂ) from (majorana_half_angle θ).2]

theorem majoranaRotationFactor_commute_left (θ:ℝ) (i j:Fin (d+d)) (h:i≠j) :
    Commute (majoranaRotationFactor θ i) (majorana (d+d) (doubledLabelLeft j)) := by
  unfold majoranaRotationFactor
  exact ((Commute.one_left _).smul_left _).add_left ((majoranaD_left_distinct i j h).smul_left _)

theorem majoranaRotationFactor_commute_right (θ:ℝ) (i j:Fin (d+d)) (h:i≠j) :
    Commute (majoranaRotationFactor θ i) (majorana (d+d) (doubledLabelRight j)) := by
  unfold majoranaRotationFactor
  exact ((Commute.one_left _).smul_left _).add_left ((majoranaD_right_distinct i j h).smul_left _)

theorem majoranaRotationProduct_commute_left (θ:ℝ) (s:Finset (Fin (d+d))) (j:Fin (d+d)) (h:j∉s) :
    Commute (commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s)
      (majorana (d+d) (doubledLabelLeft j)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0:commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) (∅:Finset (Fin (d+d)))=1:=Finset.noncommProd_empty _ _
    rw [h0]; exact Commute.one_left _
  | insert i s hi ih =>
    rw [commutingProduct_insert _ _ _ _ hi]
    exact (majoranaRotationFactor_commute_left θ i j (fun e=>h (e ▸ Finset.mem_insert_self i s))).mul_left
      (ih (fun hj=>h (Finset.mem_insert_of_mem hj)))

theorem majoranaRotationProduct_commute_right (θ:ℝ) (s:Finset (Fin (d+d))) (j:Fin (d+d)) (h:j∉s) :
    Commute (commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s)
      (majorana (d+d) (doubledLabelRight j)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0:commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) (∅:Finset (Fin (d+d)))=1:=Finset.noncommProd_empty _ _
    rw [h0]; exact Commute.one_left _
  | insert i s hi ih =>
    rw [commutingProduct_insert _ _ _ _ hi]
    exact (majoranaRotationFactor_commute_right θ i j (fun e=>h (e ▸ Finset.mem_insert_self i s))).mul_left
      (ih (fun hj=>h (Finset.mem_insert_of_mem hj)))

noncomputable def majoranaRotation (d:ℕ) (θ:ℝ) : MajoranaOp (d+d) :=
  commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) Finset.univ

theorem majoranaRotation_left_pullback (θ:ℝ) (j:Fin (d+d)) :
    star (majoranaRotation d θ)*majorana (d+d) (doubledLabelLeft j)*majoranaRotation d θ =
       (Real.cos θ:ℂ) • majorana (d+d) (doubledLabelLeft j) +
       (Real.sin θ:ℂ) • majorana (d+d) (doubledLabelRight j) := by
  let s:Finset (Fin (d+d)):=Finset.univ.erase j
  have hs:j∉s:=Finset.notMem_erase _ _
  have hu:insert j s=Finset.univ:=Finset.insert_erase (Finset.mem_univ j)
  let B:=commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s
  let A:=majoranaRotationFactor θ j
  let L:=majorana (d+d) (doubledLabelLeft j)
  let R:=majorana (d+d) (doubledLabelRight j)
  have hb:star B*B=1:=majoranaRotationProduct_unitary θ s
  have hc:Commute B ((Real.cos θ:ℂ) • L+(Real.sin θ:ℂ) • R):=
    ((majoranaRotationProduct_commute_left θ s j hs).smul_right _).add_right
      ((majoranaRotationProduct_commute_right θ s j hs).smul_right _)
  unfold majoranaRotation
  rw [← hu,commutingProduct_insert _ _ _ _ hs,star_mul]
  change star B*star A*L*(A*B)=_
  calc
    _ = star B*(star A*L*A)*B:=by noncomm_ring
    _ = star B*((Real.cos θ:ℂ) • L+(Real.sin θ:ℂ) • R)*B:=by rw [show star A*L*A=_ from majoranaRotationFactor_left_pullback θ j]
    _ = (star B*B)*((Real.cos θ:ℂ) • L+(Real.sin θ:ℂ) • R):=by rw [mul_assoc,hc.symm.eq,← mul_assoc]
    _ = _:=by rw [hb,one_mul]

theorem majoranaRotationFactor_star (θ:ℝ) (i:Fin (d+d)) :
    star (majoranaRotationFactor θ i)=majoranaRotationFactor (-θ) i := by
  unfold majoranaRotationFactor
  rw [star_add,star_smul,star_smul,star_one,majoranaD_star,show star (Real.cos (θ/2):ℂ)=(Real.cos (θ/2):ℂ) from Complex.conj_ofReal _,show star (Real.sin (θ/2):ℂ)=(Real.sin (θ/2):ℂ) from Complex.conj_ofReal _,
    show (-θ)/2= -(θ/2) by ring,Real.cos_neg,Real.sin_neg]
  simp

theorem majoranaRotationFactor_unitary_right (θ:ℝ) (i:Fin (d+d)) :
    majoranaRotationFactor θ i*star (majoranaRotationFactor θ i)=1 := by
  have h:=majoranaRotationFactor_unitary (-θ) i
  rw [majoranaRotationFactor_star,neg_neg,← majoranaRotationFactor_star θ i] at h
  exact h

theorem majoranaRotationProduct_unitary_right (θ:ℝ) (s:Finset (Fin (d+d))) :
    commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s*
    star (commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s)=1 := by
  induction s using Finset.induction_on with
  | empty =>
    have h:commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) (∅:Finset (Fin (d+d)))=1:=Finset.noncommProd_empty _ _
    rw [h,star_one,mul_one]
  | insert j s hj ih =>
    rw [commutingProduct_insert _ _ _ _ hj,star_mul]
    let B:=commutingProduct (majoranaRotationFactor θ) (majoranaRotationFactor_commute θ) s
    let A:=majoranaRotationFactor θ j
    change A*B*(star B*star A)=1
    calc
      _ = A*(B*star B)*star A:=by noncomm_ring
      _ = _ := by rw [show B*star B=1 from ih,mul_one,majoranaRotationFactor_unitary_right]

noncomputable def majoranaLeftWord (L:List (Fin (d+d))) : MajoranaOp (d+d) :=
  majoranaWord (L.map doubledLabelLeft)

noncomputable def majoranaRightWord (L:List (Fin (d+d))) : MajoranaOp (d+d) :=
  majoranaWord (L.map doubledLabelRight)

noncomputable def majoranaMixedWord (a b:ℂ) (L:List (Fin (d+d))) : MajoranaOp (d+d) :=
  (L.map (fun j=>a • majorana (d+d) (doubledLabelLeft j)+b • majorana (d+d) (doubledLabelRight j))).prod

theorem majoranaRotation_word_pullback (θ:ℝ) (L:List (Fin (d+d))) :
    star (majoranaRotation d θ)*majoranaLeftWord L*majoranaRotation d θ =
      majoranaMixedWord (Real.cos θ:ℂ) (Real.sin θ:ℂ) L := by
  let A:=majoranaRotation d θ
  have hu:A*star A=1:=majoranaRotationProduct_unitary_right θ _
  induction L with
  | nil =>
    change star A*1*A=1
    rw [mul_one]; exact majoranaRotationProduct_unitary θ _
  | cons j L ih =>
    let C:=majorana (d+d) (doubledLabelLeft j)
    change star A*(C*majoranaLeftWord L)*A=_
    calc
      _ = (star A*C*A)*(star A*majoranaLeftWord L*A):=by
        symm
        calc
          _ = star A*C*(A*star A)*majoranaLeftWord L*A:=by noncomm_ring
          _ = _:=by rw [hu,mul_one]; noncomm_ring
      _ = _:=by
        rw [show star A*C*A=_ from majoranaRotation_left_pullback θ j,show star A*majoranaLeftWord L*A=_ from ih]
        rfl

end
end YangEvenCuts
