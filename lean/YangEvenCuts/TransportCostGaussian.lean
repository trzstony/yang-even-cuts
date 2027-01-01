import YangEvenCuts.TransportFourierCost
import YangEvenCuts.TransportGaussianCharacter
namespace YangEvenCuts
open MeasureTheory
theorem transportCost_gaussian (S:Set (ℝ × ℝ)) (a b c:ℝ):
    TransportFourierCost S
      (fun p=>(Real.exp (-((a*p.1+b*p.2)^2+(c*p.2)^2)/2):ℂ)) 1:=by
  let μ:=transportGaussianMeasure a b c
  have hg:Integrable (fun _ : ℝ × ℝ=>(1:ℂ)) μ:=integrable_const _
  have h:=transportCost_param μ (fun _=>1) id measurable_id hg S
    (fun p=>(Real.exp (-((a*p.1+b*p.2)^2+(c*p.2)^2)/2):ℂ)) (fun p hp=>by
      simp only [id,one_mul]
      exact (transportGaussian_character a b c p).symm)
  simpa [μ] using h
end YangEvenCuts
