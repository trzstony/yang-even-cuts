import YangEvenCuts.TransportCharacterBound
import YangEvenCuts.TransportLogWindow
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
noncomputable def transportRootSymbol (A:EndOp E) (R t:ℝ) (x:E):E :=
  transportSymbol A (fun a=>(Real.exp (t*(Real.log ((a-1)/R)/2)):ℂ)) x

theorem transportRootSymbol_comp (A:EndOp E) (R s t:ℝ) (x:E):
    transportRootSymbol A R s (transportRootSymbol A R t x)=transportRootSymbol A R (s+t) x:=by
  unfold transportRootSymbol
  rw [←mul_apply_eq_comp,transportSymbol_mul]
  congr 2
  funext a
  rw [add_mul,Real.exp_add,Complex.ofReal_mul]

theorem transportRootSymbol_zero (A:EndOp E) (R:ℝ) (x:E):
    transportRootSymbol A R 0 x=x:=by
  apply (gramBasis A).repr.injective
  ext i
  simp [transportRootSymbol,transportSymbol_repr]

theorem transportRootSymbol_inv_bound (A:EndOp E) (R eps:ℝ) (he:eps≤1/2) (x:E)
    (hx:pairCentralProj A R eps x=x):‖transportRootSymbol A R (-1) x‖≤2*‖x‖:=by
  unfold transportRootSymbol
  have hfun:(fun a:ℝ=>(Real.exp ((-1:ℝ)*(Real.log ((a-1)/R)/2)):ℂ)) =
    (fun a:ℝ=>(Real.exp (-Real.log ((a-1)/R)/2):ℂ)):=by
    funext a
    rw [show (-1:ℝ)*(Real.log ((a-1)/R)/2)= -Real.log ((a-1)/R)/2 by ring]
  rw [hfun]
  exact transportSymbol_inv_root_bound A R eps he x hx

theorem transportRootSymbol_fixed (A Q:EndOp E) (R t:ℝ) (x:E)
    (h:Q*(alN A+1)=(alN A+1)*Q) (hx:Q x=x):
    Q (transportRootSymbol A R t x)=transportRootSymbol A R t x :=
  transportSymbol_fixed A Q _ x h hx

theorem transportRootSymbol_central (A:EndOp E) (R eps t:ℝ) (x:E)
    (hx:pairCentralProj A R eps x=x):
    pairCentralProj A R eps (transportRootSymbol A R t x)=transportRootSymbol A R t x :=
  transportSymbol_central A R eps _ x hx

theorem transportRootSymbol_phase (A:EndOp E) (R t u:ℝ) (x:E):
    transportRootSymbol A R t (transportPhase A R u x)=
      transportSymbol A (fun a=>(Real.exp (t*(Real.log ((a-1)/R)/2)):ℂ)*
        Complex.exp (Complex.I*(u*(Real.log ((a-1)/R)/2):ℝ))) x:=by
  unfold transportRootSymbol transportPhase
  rw [←mul_apply_eq_comp,transportSymbol_mul]
end

section
variable {d:ℕ}
local notation "H" => Reused.Fk (Fin d)

theorem transport_volume_tilt_expansion (A B C V U Z:EndOp H) (x y z:H)
    (R S T D:ℝ) (u v a b:ℝ):
    transportVolumeSymbol A B C V U Z x y z R S T D
      (fun p=>(Real.exp (a*p.1+b*p.2):ℂ)*transportCharacter (u,v) p)=
      fullVolume
       (V (transportRootSymbol A R a (transportPhase A R u x)))
       (U (transportRootSymbol B S b (transportPhase B S v y)))
       (Z (transportRootSymbol C T (-a-b) (transportPhase C T (-u-v) z)))/(D:ℂ):=by
  classical
  rw [transportRootSymbol_phase,transportRootSymbol_phase,transportRootSymbol_phase,
    transportSymbol_sum,transportSymbol_sum,transportSymbol_sum]
  simp only [map_sum,map_smul,transport_fullVolume_wedge]
  simp only [wedgeFock_sum_left,wedgeFock_sum_right,WithLp.ofLp_sum,Finset.sum_apply]
  simp only [wedgeFock_smul_left,wedgeFock_smul_right,PiLp.smul_apply,smul_eq_mul,Finset.sum_div]
  unfold transportVolumeSymbol
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  simp only [transport_fullVolume_wedge,add_sub_cancel_right,transportCharacter,Prod.fst,Prod.snd]
  rw [show a*(Real.log (gramEigenvalues A i/R)/2-Real.log (gramEigenvalues C k/T)/2)+
      b*(Real.log (gramEigenvalues B j/S)/2-Real.log (gramEigenvalues C k/T)/2)=
      a*(Real.log (gramEigenvalues A i/R)/2)+b*(Real.log (gramEigenvalues B j/S)/2)+
      (-a-b)*(Real.log (gramEigenvalues C k/T)/2) by ring,
      Real.exp_add,Real.exp_add,Complex.ofReal_mul,Complex.ofReal_mul]
  rw [show Complex.I * (↑(u * (Real.log (gramEigenvalues A i / R) / 2 - Real.log (gramEigenvalues C k / T) / 2) +
      v * (Real.log (gramEigenvalues B j / S) / 2 - Real.log (gramEigenvalues C k / T) / 2)):ℂ)=
    Complex.I * (↑(u * (Real.log (gramEigenvalues A i / R) / 2)):ℂ)+
    Complex.I * (↑(v * (Real.log (gramEigenvalues B j / S) / 2)):ℂ)+
    Complex.I * (↑((-u-v) * (Real.log (gramEigenvalues C k / T) / 2)):ℂ) by push_cast; ring,
    Complex.exp_add,Complex.exp_add]
  ring
end
end YangEvenCuts
