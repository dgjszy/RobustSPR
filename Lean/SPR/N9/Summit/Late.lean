import SPR.N9.Summit.Costs

/-!
# Keep the actual secant cost with a single final factor
-/
namespace SPR.N9.Bend.Fan
noncomputable section
open Normal SplitGain Ratio Polynomial RatioCost
variable (L : Fan)

theorem read_v :
    (L.V + L.beta) * (L.S₀ - L.V) * (L.V - L.H₀) * (L.V - L.B₀) *
        L.V * (1 - L.V * (L.bill.b - L.bill.e)) * L.H.eval L.a <
      (L.V + L.offset) * (L.C₀ - L.V) * (L.V - L.D₀) * L.V * (L.V - L.tip) *
        (L.X₀ - L.V) * L.bill.m * L.H₁.eval L.a := by
  have h := L.v_cost
  rw [L.pastV L.ra,L.lowerV (L.ab.trans L.bs) L.sv,L.upperV L.vh,L.upperV L.vB,
    L.pastV L.ap,L.lowerV L.ac L.cv,L.upperV L.vd,L.upperV L.vW,L.lowerV L.aξ (L.ξA.trans L.Av),
    L.lowerV L.aA L.Av,L.unit] at h
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr L.V1).le
  rw [beta,offset,← sub_eq_add_neg,← sub_eq_add_neg]
  have hu := congrArg (fun t => (L.V - L.Y L.r) * (L.S₀ - L.V) * (L.V - L.H₀) *
    (L.V - L.B₀) * t * L.H.eval L.a) L.due_eq
  linarith only [h,hu]

theorem move_v :
    (L.σ - L.V) * L.lowerBill.cost L.V * (L.V + L.beta) * (L.V - L.H₀) * (L.V - L.B₀) *
      L.V * L.H.eval L.a <
    (L.V + L.offset) * (L.C₀ - L.V) * (L.V - L.D₀) * L.V * (L.V - L.tip) *
      (L.X₀ - L.V) * L.H₁.eval L.a := by
  have hr := add_pos L.yv (L.offset_pos.trans L.beta_gt)
  have hh := sub_pos.mpr (L.descending L.av L.vh)
  have hb := sub_pos.mpr (L.descending L.av L.vB)
  have h := mul_le_mul_of_nonneg_right L.price_move
    (mul_pos (mul_pos (mul_pos (mul_pos hr hh) hb) L.yv) L.H₀p).le
  apply lt_of_mul_lt_mul_right _ L.bill.pos.le
  have he : L.bill.cost L.V * L.bill.m = 1 - L.V * (L.bill.b - L.bill.e) :=
    div_mul_cancel₀ _ L.bill.pos.ne'
  have ht := mul_le_mul_of_nonneg_right h L.bill.pos.le
  have hu := congrArg (fun v => (L.S₀ - L.V) * v * (L.V + L.beta) * (L.V - L.H₀) *
    (L.V - L.B₀) * L.V * L.H.eval L.a) he
  linarith only [ht,hu,L.read_v]

theorem paid_v :
    (L.σ - L.V) * L.feeV * (L.V + L.beta) * (L.V - L.H₀) * (L.V - L.B₀) *
      L.V * L.H.eval L.a <
    (L.V + L.offset) * (L.C₀ - L.V) * (L.V - L.D₀) * L.V * (L.V - L.tip) *
      (L.X₀ - L.V) * L.H₁.eval L.a := by
  have hv : 0 < L.σ - L.V := sub_pos.mpr L.spread.lower
  have hr := add_pos L.yv (L.offset_pos.trans L.beta_gt)
  have hh := sub_pos.mpr (L.descending L.av L.vh)
  have hb := sub_pos.mpr (L.descending L.av L.vB)
  refine lt_of_le_of_lt ?_ L.move_v
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left L.cost_reduction.2 hv.le)
      hr.le) hh.le) hb.le) L.yv.le) L.H₀p.le

theorem at_v :
    L.leftV * (L.V + L.beta) * (L.V - L.H₀) * (L.V - L.B₀) * L.V <
    L.rightV * (L.V + L.offset) * (L.V - L.D₀) * L.V * (L.V - L.tip) := by
  have hr := add_pos L.yv (L.offset_pos.trans L.beta_gt)
  have hh := sub_pos.mpr (L.descending L.av L.vh)
  have hb := sub_pos.mpr (L.descending L.av L.vB)
  have ht := mul_lt_mul_of_pos_left L.tariff_lt (mul_pos
    (mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr L.sV) L.cost_reduction.1) hr) hh) hb) L.yv)
  apply lt_of_mul_lt_mul_right _ L.H₁p.le
  unfold leftV rightV
  linarith only [L.paid_v,ht]
end
end SPR.N9.Bend.Fan
