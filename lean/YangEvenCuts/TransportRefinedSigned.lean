import YangEvenCuts.TransportRefinedShift
namespace YangEvenCuts
open scoped InnerProductSpace
section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
theorem transport_refined_signed (P:EndOp E) (c M W:ℝ) (hM:0≤M) (l:ℤ) (hl:|(l:ℝ)|≤W) (x:E)
    (hbound:∀ j:ℤ,|(j:ℝ)|≤W→‖(star P*P-P*star P-(c:ℂ) • 1) (transportShift P j x)‖≤M*‖x‖):
    let V:=transportShift P l
    ‖(P*star P*V-V*(P*star P)-((l:ℝ)*c:ℂ) • V) x‖≤(l.natAbs:ℝ)*M*‖x‖ := by
  dsimp only
  by_cases h:0≤l
  · let k:=l.toNat
    have hk:(k:ℤ)=l:=Int.toNat_of_nonneg h
    have hkl:(k:ℝ)=(l:ℝ):=by exact_mod_cast hk
    have habs:l.natAbs=k:=by omega
    have hh:=transport_refined_positive P c M hM k x (fun j hj=>by
      have hWj:|((j:ℤ):ℝ)|≤W:=by
        rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
        have hjr:(j:ℝ)≤k:=by exact_mod_cast hj.le
        rw [abs_of_nonneg (by exact_mod_cast h)] at hl
        linarith
      have ht:=hbound (j:ℤ) hWj
      simpa only [transportShift,Int.natCast_nonneg,if_true,Int.toNat_natCast] using ht)
    unfold shiftedResidual at hh
    unfold transportShift
    rw [if_pos h,habs]
    change ‖(P*star P*transportPolar P^k-transportPolar P^k*(P*star P)-((l:ℝ)*c:ℂ) • transportPolar P^k) x‖≤_
    rw [←hkl]
    simpa only [Complex.ofReal_mul] using hh
  · let k:=(-l).toNat
    have hk:(k:ℤ)=-l:=Int.toNat_of_nonneg (by omega)
    have hkl:(k:ℝ)=-(l:ℝ):=by exact_mod_cast hk
    have habs:l.natAbs=k:=by omega
    have hh:=transport_refined_negative P c M hM k x (fun j hj hjk=>by
      have hWj:|(-(j:ℤ):ℝ)|≤W:=by
        change |-(j:ℝ)|≤W
        rw [abs_neg,abs_of_nonneg (by positivity)]
        have hjr:(j:ℝ)≤k:=by exact_mod_cast hjk
        have hl0:l≤0:=by omega
        rw [abs_of_nonpos (by exact_mod_cast hl0)] at hl
        linarith
      have ht:=hbound (-(j:ℤ)) hWj
      have hn:¬0≤-(j:ℤ):=by omega
      simpa only [transportShift,if_neg hn,neg_neg,Int.toNat_natCast] using ht)
    unfold shiftedResidual at hh
    unfold transportShift
    rw [if_neg h,habs]
    change ‖(P*star P*(star (transportPolar P))^k-(star (transportPolar P))^k*(P*star P)-((l:ℝ)*c:ℂ) • (star (transportPolar P))^k) x‖≤_
    have he:(l:ℝ)*c=(k:ℝ)*(-c):=by rw [hkl]; ring
    rw [←Complex.ofReal_mul,he]
    simpa only [Complex.ofReal_mul] using hh
end
end YangEvenCuts
