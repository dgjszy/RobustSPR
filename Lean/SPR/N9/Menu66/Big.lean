import SPR.N9.Menu66.Chart

/-!
# The upper chart uses the actual price without inflation
-/
namespace SPR.N9.Menu66
noncomputable section

open Twin66 Twin66.Gaps Low66 Late66 Middle66 Set
open Cross.Cone (N)
variable {G : Gaps}
variable (S : Model G) (hn : gamma G S.a₀ ≤ 0)

theorem big_eq :
    Neg66.q₀ G.q G.ω G.i G.V = price true G.q (G.ω/G.q) (coord G) G.V := by
  have hq := G.qp
  have hq' := sub_pos.mpr G.q1
  have ho := sub_pos.mpr G.op
  have hv := G.vp
  have he := Data.coefficient (G := G)
  simp only [Neg66.q₀,Late66.r,price,chart,N,if_true,Nat.cast_one,Nat.cast_ofNat,
    mul_div_cancel₀ _ hq.ne']
  field_simp
  linarith only [congrArg (fun x => 2*x*(1-G.ω)*(1+G.V)) he]

include S hn

theorem interval : coord G ∈ Icc (0:ℝ) 1 := Low66.input S (branch S hn)

theorem big (h : 1 ≤ 2*G.q) : Nonempty (Data G) := by
  have hv := G.vp
  have hp := G.qp
  refine ⟨⟨true,G.ω/G.q,G.V,h,⟨(div_pos G.op₀ hp).le,((div_lt_one hp).mpr
    (Low66.omega S hn)).le⟩,⟨hv.le,(Neg66.smallV S hn).le⟩,interval S hn,
    ?_,?_,?_,?_,?_,big_eq.le⟩⟩
  all_goals simp only [chart,Point.o,Point.v,if_true,N,Nat.cast_one,Nat.cast_ofNat,
    mul_div_cancel₀ _ hp.ne',div_one]
  all_goals positivity

end
end SPR.N9.Menu66
