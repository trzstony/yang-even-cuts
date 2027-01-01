import YangEvenCuts.InverseM1
import YangEvenCuts.PhysicalAnnMass
import YangEvenCuts.TransportNormalize
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 450000
variable {d:ℕ}

noncomputable def inverseDegreeMean (x:Reused.Fk (Fin d)):ℝ:=∑ S:Finset (Fin d),(S.card:ℝ)*‖x S‖^2

theorem inverseDegreeMean_eq (x:Reused.Fk (Fin d)):inverseDegreeMean x=transportOrdinaryDegreeMean x:=rfl

theorem inverse_ann_mass (i:Fin d) (f:Reused.Fk (Fin d)):
    ‖Reused.ann i f‖^2=∑ S:Finset (Fin d),if i∈S then ‖f S‖^2 else 0:=by
  have hh:=physicalAnn_mass ({i}:Finset (Fin d)) f
  simpa [Finset.sort_singleton,physicalOrderedAnn,Finset.singleton_subset_iff] using hh

theorem inverse_degree_mean_ann (f:Reused.Fk (Fin d)):
    ∑ i:Fin d,‖Reused.ann i f‖^2=inverseDegreeMean f:=by
  classical
  simp only [inverse_ann_mass,inverseDegreeMean]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  rw [←Finset.sum_filter]
  simp [Finset.sum_const,nsmul_eq_mul]

theorem inverseM1_bound (f:Reused.Fk (Fin d))
    (hp:∀ I:Finset (Fin d),I.card=2→⟪physicalOrderedAnn I.sort f,f⟫_ℂ=0)
    (hg:∀ i j:Fin d,i≠j→⟪Reused.ann i f,Reused.ann j f⟫_ℂ=0)
    (hocc:∀ i:Fin d,‖Reused.ann i f‖^2≤‖f‖^2/2):
    ‖inverseM 1 f‖^2≤‖f‖^2*inverseDegreeMean f/2:=by
  rw [inverseM1_diagonal_norm f hp hg,←inverse_degree_mean_ann]
  rw [show ‖f‖^2*(∑ i:Fin d,‖Reused.ann i f‖^2)/2=(‖f‖^2/2)*(∑ i:Fin d,‖Reused.ann i f‖^2) by ring,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [show (4:ℕ)=2+2 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right (hocc i) (sq_nonneg _)

noncomputable def inverseDamp (z:ℝ) (f:Reused.Fk (Fin d)):Reused.Fk (Fin d):=fockD (fun _=>Real.exp (-z/2)) f

theorem inverseDamp_apply (z:ℝ) (f:Reused.Fk (Fin d)) (S:Finset (Fin d)):
    inverseDamp z f S=(Real.exp (-z*(S.card:ℝ)/2):ℂ)*f S:=by
  rw [inverseDamp,fockD_apply,fockWeight_const,←Complex.ofReal_pow,←Real.exp_nat_mul]
  congr 2
  ring

theorem inverseDamp_norm_sq (z:ℝ) (f:Reused.Fk (Fin d)):
    ‖inverseDamp z f‖^2=∑ S:Finset (Fin d),Real.exp (-z*(S.card:ℝ))*‖f S‖^2:=by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro S hS
  rw [inverseDamp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,←Real.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem inverseDamp_degree_mean (z:ℝ) (f:Reused.Fk (Fin d)):
    inverseDegreeMean (inverseDamp z f)=∑ S:Finset (Fin d),(S.card:ℝ)*Real.exp (-z*(S.card:ℝ))*‖f S‖^2:=by
  unfold inverseDegreeMean
  apply Finset.sum_congr rfl
  intro S hS
  rw [inverseDamp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow,←Real.exp_nat_mul]
  push_cast
  rw [show (2:ℝ)*(-z*(S.card:ℝ)/2)= -z*(S.card:ℝ) by ring]
  ring

end YangEvenCuts
