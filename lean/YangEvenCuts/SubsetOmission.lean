import YangEvenCuts.SubsetOmissionNumeric
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem subset_omit_choose_ratio (n j:ℕ) (hn:2≤n) (hj:j≤n-2):
    ((n-2).choose j:ℝ)/(n.choose j:ℝ)=((n:ℝ)-j)*((n:ℝ)-j-1)/((n:ℝ)*((n:ℝ)-1)):=by
  have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hn1:0<(n:ℝ)-1:=by linarith [show 2≤(n:ℝ) by exact_mod_cast hn]
  have hjn:j≤n:=by omega
  have he0:0<(n.choose j:ℝ):=by exact_mod_cast Nat.choose_pos hjn
  have htwo (k:ℕ):2*(k.choose 2)=k*(k-1):=by
    have H:=Nat.choose_succ_right_eq k 1
    simpa [Nat.mul_comm] using H
  have H:=Nat.choose_mul (n:=n) (k:=n-j) (s:=2) (by omega)
  rw [Nat.choose_symm hjn,show n-j-2=n-2-j by omega,Nat.choose_symm hj] at H
  have hchoose:n.choose j*((n-j)*(n-j-1))=(n*(n-1))*((n-2).choose j):=by
    rw [←htwo (n-j),←htwo n]
    calc
      _=2*(n.choose j*(n-j).choose 2):=by ring
      _=2*(n.choose 2*(n-2).choose j):=by rw [H]
      _=_:=by ring
  have hreal:=congrArg (fun k:ℕ=>(k:ℝ)) hchoose
  push_cast [Nat.cast_sub hjn,Nat.cast_sub (show 1≤n-j by omega),Nat.cast_sub (show 1≤n by omega)] at hreal
  field_simp
  nlinarith only [hreal]

theorem subset_omission_ratio (s:Finset ι) (t:ι→ℝ) (i h:ι) (hi:i∈s) (hh:h∈s) (hne:i≠h)
    (hs:6≤s.card) (hsum:∑ k∈s,t k=1) (ht:∀ k∈s,0≤t k) (j:ℕ) (hj:j≤s.card-2)
    (hd:Real.sqrt (subsetDeviation s (1/(s.card:ℝ)) t)≤1/8)
    (hjδ:4*(j:ℝ)*Real.sqrt (subsetDeviation s (1/(s.card:ℝ)) t)≤1)
    (hsmall:2*Real.exp 2*(j:ℝ)^2*subsetDeviation s (1/(s.card:ℝ)) t≤1/2):
    let n:=s.card
    let d:=Real.sqrt (subsetDeviation s (1/(n:ℝ)) t)
    let c:=((n:ℝ)-j)*((n:ℝ)-j-1)/((n:ℝ)*((n:ℝ)-1))
    |subsetElem ((s.erase i).erase h) t j/subsetElem s t j-c|≤
      c*(8*Real.exp 1*(j:ℝ)*d+68*Real.exp 2*(j:ℝ)^2*d^2):=by
  let n:=s.card
  let d:=Real.sqrt (subsetDeviation s (1/(n:ℝ)) t)
  let c:=((n:ℝ)-j)*((n:ℝ)-j-1)/((n:ℝ)*((n:ℝ)-1))
  let R:=(s.erase i).erase h
  let m:=∑ k∈R,t k
  let E:=subsetElem s t j
  let e:ℝ:=(n.choose j:ℝ)*(1/(n:ℝ))^j
  let f:ℝ:=(R.card.choose j:ℝ)*(m/(R.card:ℝ))^j
  let a:=subsetElem R t j/f
  let b:=E/e
  let q:ℝ:=(m/(1-2/(n:ℝ)))^j
  have hn6:6≤(n:ℝ):=by exact_mod_cast hs
  have hn0:0<(n:ℝ):=by linarith
  have hn2:0<((n:ℝ)-2):=by linarith
  have hn1:0<1-2/(n:ℝ):=by have H:2/(n:ℝ)≤1/2:=(div_le_iff₀ hn0).2 (by linarith); linarith
  have hR:R.card=n-2:=by unfold R n; rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne,hh⟩),Finset.card_erase_of_mem hi]; omega
  have hR4:4≤R.card:=by omega
  have hjR:j≤R.card:=by omega
  have hRs:R⊆s:=Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hδ2:d^2=subsetDeviation s (1/(n:ℝ)) t:=Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  have hd0:0≤d:=Real.sqrt_nonneg _
  obtain ⟨hmd,hdev⟩:=subset_remaining_center s t i h hi hh hne hs hsum
  change |m-(1-2/(n:ℝ))|≤2*d at hmd
  change subsetDeviation R (m/(R.card:ℝ)) t≤d^2 at hdev
  have hm4:1/4≤m:=by
    have H:2/(n:ℝ)≤1/2:=(div_le_iff₀ hn0).2 (by linarith)
    have hd':d≤1/8:=hd
    linarith only [H,hd',(abs_le.mp hmd).1]
  have hm0:0<m:=by linarith
  have he0:0<e:=mul_pos (by exact_mod_cast Nat.choose_pos (by omega:j≤n)) (by positivity)
  have hf0:0<f:=mul_pos (by exact_mod_cast Nat.choose_pos hjR) (by positivity)
  obtain ⟨hb1,hbdef⟩:=subsetElem_relative s (by omega) t ht hsum j (by omega)
  change 0≤1-b at hb1
  rw [←hδ2] at hbdef
  change 1-b≤2*Real.exp 2*(j:ℝ)^2*d^2 at hbdef
  have hbhalf:1/2≤b:=by rw [←hδ2] at hsmall; linarith
  have hb0:0<b:=by linarith
  obtain ⟨ha1,hadef⟩:=subsetElem_renormalize R t hR4 (fun k hk=>ht k (hRs hk)) m hm0 rfl j hjR
  change 0≤1-a at ha1
  change 1-a≤2*Real.exp 2*(j:ℝ)^2*subsetDeviation R (m/(R.card:ℝ)) t/m^2 at hadef
  have ha0:0≤a:=div_nonneg (subsetElem_nonneg _ _ (fun k hk=>ht k (hRs hk)) _) hf0.le
  have hm2:1/16≤m^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hm4) (show 0≤m+1/4 by linarith)]
  have haerr:1-a≤32*Real.exp 2*(j:ℝ)^2*d^2:=by
    have H1:=mul_le_mul_of_nonneg_left hdev (show 0≤2*Real.exp 2*(j:ℝ)^2 by positivity)
    have H2:=div_le_div_of_nonneg_right H1 (sq_nonneg m)
    have H3:=div_le_div_of_nonneg_left (show 0≤2*Real.exp 2*(j:ℝ)^2*d^2 by positivity) (by norm_num:0<(1:ℝ)/16) hm2
    have HH:=hadef.trans (H2.trans H3)
    linarith only [HH]
  have huerr:|m/(1-2/(n:ℝ))-1|≤4*d:=by
    rw [show m/(1-2/(n:ℝ))-1=(m-(1-2/(n:ℝ)))/(1-2/(n:ℝ)) by field_simp,
      abs_div,abs_of_pos hn1]
    apply (div_le_iff₀ hn1).2
    have H:1/2≤1-2/(n:ℝ):=by have H':2/(n:ℝ)≤1/2:=(div_le_iff₀ hn0).2 (by linarith); linarith
    have HH:=mul_le_mul_of_nonneg_left H (show 0≤4*d by positivity)
    linarith
  have hqerr:|q-1|≤4*Real.exp 1*(j:ℝ)*d:=by
    have H:=subset_mass_power (m/(1-2/(n:ℝ))) (4*d) (by positivity) (by positivity) huerr j
    change |q-1|≤_ at H
    have hJ:(j:ℝ)*(4*d)≤1:=by nlinarith only [hjδ]
    have HH:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hJ) (show 0≤4*d*(j:ℝ) by positivity)
    linarith only [H,HH]
  have hc:((n-2).choose j:ℝ)/(n.choose j:ℝ)=c:=subset_omit_choose_ratio n j (by omega) hj
  have hc0:0≤c:=by rw [←hc]; positivity
  have hfe:f/e=c*q:=by
    unfold f e q
    rw [hR,show ((n-2:ℕ):ℝ)=(n:ℝ)-2 from Nat.cast_sub (by omega :2≤n),←hc]
    have H:m/((n:ℝ)-2)=m/(1-2/(n:ℝ))*(1/(n:ℝ)):=by field_simp <;> ring
    rw [H,mul_pow]
    field_simp
  have hE:E≠0:=by
    intro hzero
    have H:b=0:=by unfold b; rw [hzero,zero_div]
    linarith
  have hactual:subsetElem R t j/E=c*(q*a/b):=by
    rw [show c*(q*a/b)=(c*q)*a/b by ring,←hfe]
    unfold a b
    field_simp [hf0.ne',he0.ne',hE]
  change |subsetElem R t j/E-c|≤_
  rw [hactual,show c*(q*a/b)-c=c*((q*a-b)/b) by field_simp,abs_mul,abs_of_nonneg hc0,abs_div,abs_of_pos hb0]
  apply mul_le_mul_of_nonneg_left _ hc0
  apply (div_le_iff₀ hb0).2
  have H1:|q*a-b|≤|q-1| * a+(1-a)+(1-b):=by
    rw [show q*a-b=(q-1)*a+(a-1)+(1-b) by ring]
    have H:|((q-1)*a+(a-1))+(1-b)|≤|(q-1)*a+(a-1)|+|1-b|:=abs_add_le _ _
    have HH:=abs_add_le ((q-1)*a) (a-1)
    rw [abs_mul,abs_of_nonneg ha0,abs_of_nonpos (by linarith : a-1≤0)] at HH
    rw [abs_of_nonneg hb1] at H
    linarith only [H,HH]
  have H2:|q-1| * a≤|q-1|:=mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have H3:=mul_le_mul_of_nonneg_left hbhalf (show 0≤8*Real.exp 1*(j:ℝ)*d+68*Real.exp 2*(j:ℝ)^2*d^2 by positivity)
  nlinarith only [H1,H2,hqerr,haerr,hbdef,H3]

end YangEvenCuts
