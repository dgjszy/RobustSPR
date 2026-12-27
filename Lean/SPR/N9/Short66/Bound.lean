import SPR.N9.Short66.Zero

/-!
# Charging the quartic once and retaining the actual gain
-/
namespace SPR.N9.Short66
noncomputable section

open Twin66 Twin66.Gaps
variable {G : Gaps} (S : Source G)

theorem endpoint_scale {x : ℝ} (hx : G.low ≤ x) :
    G.constant ≤ G.σ*(x/(1+G.V)^2)^2 := by
  have hv := G.vp
  have hm := G.mp₀
  have hh : G.M/(G.V+G.M) ≤ 1/(G.V+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_lt_of_lt_one_right hv G.mp]
  have hl := G.lp₀
  have hr := G.ratio_pos
  rw [constant]
  apply mul_le_mul_of_nonneg_left _ G.sp.le
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ G.M/(G.V+G.M)/(G.V+1)*G.low := mul_le_of_le_one_right (by positivity) G.ratio_lt.le
    _ ≤ (1/(G.V+1))/(G.V+1)*x :=
      mul_le_mul (div_le_div_of_nonneg_right hh (by positivity)) hx hl.le (by positivity)
    _ = _ := by field_simp; ring

theorem fixed_end :
    G.constant ≤ G.σ*(tail G.a (budget S) G.V)^2 := by
  refine (endpoint_scale (low_bound S)).trans_eq ?_
  simp only [tail, div_pow, mul_div_assoc]

theorem leading_pos (G : Gaps) : 0 < G.leading := by
  have := G.zp
  have := G.wp
  have := G.ratio_pos
  have := sub_pos.mpr G.s1
  unfold leading
  positivity

theorem cut_top (G : Gaps) :
    G.M^2*G.leading ≤ (1-G.σ)*G.w^2 + G.B*G.unitFee := by
  refine (mul_le_of_le_one_left (leading_pos G).le (pow_le_one₀ G.mp₀.le G.mp.le)).trans ?_
  rw [G.splitFee]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_pos G.wp G.ratio_pos).le (mul_le_of_le_one_right G.wp.le G.ratio_lt.le) 2)
    (sub_nonneg.mpr G.s1.le)) _

theorem head_upper :
    G.M^2*G.leading ≤ (1-G.σ)*front G.a (charge G) (free S) +
      G.a^2*charge G*G.ℓ*(1+G.V*S.c) := by
  have hc := cp S
  have hv := G.vp
  have he : G.unitFee ≤ 2*(1-G.σ)*G.w + G.a*G.ℓ*(1+G.V*S.c) :=
    S.fee.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left S.kl.le G.ap.le) (by positivity)) _)
  have hh := mul_pos (sub_pos.mpr G.s1) (add_pos (free_pos S) (add_pos G.wp G.wp))
  have hj := mul_nonneg (sub_nonneg.mpr G.s1.le) G.Bp
  refine (cut_top G).trans ?_
  rw [front,show G.a^2*charge G = G.a*(G.a*charge G) by ring,scale]
  linarith only [mul_le_mul_of_nonneg_left he G.Bp,
    mul_pos hh (sub_pos.mpr (wfree S)),mul_nonneg hj (sub_nonneg.mpr (wfree S).le)]

theorem upper (h : 5 ≤ 7*G.H) :
    G.cost < variableCost G.ℓ (budget S) (charge G) G.V G.a S.c G.σ :=
  (S.short h).trans_le (add_le_add (head_upper S) (fixed_end S))

end
end SPR.N9.Short66
