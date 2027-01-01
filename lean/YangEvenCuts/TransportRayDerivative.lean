import YangEvenCuts.TransportBilinearError
namespace YangEvenCuts
open Filter Set
open scoped Topology

noncomputable def transportBilinearCell (F:ℤ→ℤ→ℂ) (i j:ℤ) (x y:ℝ):ℂ:=
  ((1-(x-i):ℝ):ℂ)*(((1-(y-j):ℝ):ℂ)*F i j+((y-j:ℝ):ℂ)*F i (j+1))+
  ((x-i:ℝ):ℂ)*(((1-(y-j):ℝ):ℂ)*F (i+1) j+((y-j:ℝ):ℂ)*F (i+1) (j+1))

theorem transportInterp2_cell (m n:ℤ) (F:ℤ→ℤ→ℂ) (i j:ℤ) (x y:ℝ)
    (hm₁:-(m:ℝ)≤x) (hm₂:x≤m) (hn₁:-(n:ℝ)≤y) (hn₂:y≤n)
    (hi:(i:ℝ)≤x) (hi':x<(i:ℝ)+1) (hj:(j:ℝ)≤y) (hj':y<(j:ℝ)+1):
    transportInterp2 m n F x y=transportBilinearCell F i j x y:=by
  unfold transportInterp2 transportBilinearCell
  rw [transportInterp1_cell m _ i x hm₁ hm₂ hi hi',
    transportInterp1_cell n _ j y hn₁ hn₂ hj hj',
    transportInterp1_cell n _ j y hn₁ hn₂ hj hj']

theorem transportBilinearCell_partial_first (F:ℤ→ℤ→ℂ) (i j:ℤ) (x y:ℝ):
    HasDerivAt (fun u=>transportBilinearCell F i j u y)
      (((1-(y-j):ℝ):ℂ)*(F (i+1) j-F i j)+((y-j:ℝ):ℂ)*(F (i+1) (j+1)-F i (j+1))) x:=by
  let A:=((1-(y-j):ℝ):ℂ)*F i j+((y-j:ℝ):ℂ)*F i (j+1)
  let B:=((1-(y-j):ℝ):ℂ)*F (i+1) j+((y-j:ℝ):ℂ)*F (i+1) (j+1)
  have hr:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 x:=by
    change HasDerivAt (⇑Complex.ofRealCLM) 1 x
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using (Complex.ofRealCLM.hasFDerivAt (x:=x)).hasDerivAt
  have he:(fun u=>transportBilinearCell F i j u y)=
    (fun u:ℝ=>(u:ℂ)*(B-A)+ (A+(i:ℂ)*(A-B))) :=by
    funext u
    unfold transportBilinearCell A B
    push_cast
    ring
  rw [he]
  have H:=HasDerivAt.add_const (A+(i:ℂ)*(A-B)) (hr.mul_const (B-A))
  convert H using 1
  unfold A B
  ring

theorem transportBilinearCell_swap (F:ℤ→ℤ→ℂ) (i j:ℤ) (x y:ℝ):
    transportBilinearCell F i j x y=transportBilinearCell (fun j i=>F i j) j i y x:=by
  unfold transportBilinearCell
  ring

theorem transportBilinearCell_partial_second (F:ℤ→ℤ→ℂ) (i j:ℤ) (x y:ℝ):
    HasDerivAt (fun u=>transportBilinearCell F i j x u)
      (((1-(x-i):ℝ):ℂ)*(F i (j+1)-F i j)+((x-i:ℝ):ℂ)*(F (i+1) (j+1)-F (i+1) j)) y:=by
  have he:(fun u=>transportBilinearCell F i j x u)=(fun u=>transportBilinearCell (fun j i=>F i j) j i u x):=
    funext (fun _=>transportBilinearCell_swap _ _ _ _ _)
  rw [he]
  exact transportBilinearCell_partial_first _ _ _ _ _

theorem transportBilinearCell_ray (F:ℤ→ℤ→ℂ) (i j:ℤ) (X Y z:ℝ):
    HasDerivAt (fun u=>transportBilinearCell F i j (u*X) (u*Y))
      ((X:ℂ)*deriv (fun u=>transportBilinearCell F i j u (z*Y)) (z*X)+
       (Y:ℂ)*deriv (fun u=>transportBilinearCell F i j (z*X) u) (z*Y)) z:=by
  rw [(transportBilinearCell_partial_first F i j (z*X) (z*Y)).deriv,
      (transportBilinearCell_partial_second F i j (z*X) (z*Y)).deriv]
  have hr:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 z:=by
    change HasDerivAt (⇑Complex.ofRealCLM) 1 z
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using (Complex.ofRealCLM.hasFDerivAt (x:=z)).hasDerivAt
  have hX:=hr.mul_const (X:ℂ)
  have hY:=hr.mul_const (Y:ℂ)
  have hxi:=HasDerivAt.sub_const (i:ℂ) hX
  have hyj:=HasDerivAt.sub_const (j:ℂ) hY
  have hxi':HasDerivAt (fun u:ℝ=>1-((u:ℂ)*(X:ℂ)-(i:ℂ))) (-(1*(X:ℂ))) z:=by
    convert (hasDerivAt_const z (1:ℂ)).sub hxi using 1 <;> simp
  have hyj':HasDerivAt (fun u:ℝ=>1-((u:ℂ)*(Y:ℂ)-(j:ℂ))) (-(1*(Y:ℂ))) z:=by
    convert (hasDerivAt_const z (1:ℂ)).sub hyj using 1 <;> simp
  have H:HasDerivAt _ _ z:=(hxi'.mul ((hyj'.mul_const (F i j)).add (hyj.mul_const (F i (j+1))))).add
    (hxi.mul ((hyj'.mul_const (F (i+1) j)).add (hyj.mul_const (F (i+1) (j+1)))))
  convert H using 1
  · funext u
    unfold transportBilinearCell
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,Pi.pow_apply,id]
    push_cast
    ring
  · simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,Pi.neg_apply,id]
    push_cast
    ring
end YangEvenCuts
