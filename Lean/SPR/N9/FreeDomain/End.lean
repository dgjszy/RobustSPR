import SPR.N9.FreeDomain.Mass

/-!
# Excluding the low branch on all four far regions

The pole intersection is formed after the admissible slope reduction.
The same T and the same Ω enter both the pole model and the checked inequality.
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open FreeTable FreeDomain SPR.N8.Intersection

variable {V : View} (H : V.Choice) (h : H.model.Conclusion)

def Choice.data (h : H.model.Conclusion) : FreeGap.Data where
  n := V.n
  D := H.model.D
  L := H.model.L
  g := H.model.g
  E := H.model.E
  ν := H.model.ν
  R := H.model.R
  S := H.model.S
  j := H.model.C / H.model.D
  np := V.n_pos
  dp := H.model.dp
  dl := H.model.dq.trans H.model.ql
  gp := H.model.gp
  rp := h.2.2.1
  sp := h.2.2.2.1
  jp := div_pos H.model.cp H.model.dp
  sr := by
    have he := H.model.balance H.model.gp
    rw [H.model.massRight H.model.gp,H.model.massLeft H.model.gp] at he
    rw [div_mul_cancel₀ _ H.model.dp.ne']
    exact he
  right := div_mul_cancel₀ _ (add_pos H.model.lp H.model.gp).ne'

theorem Choice.strict (h : H.model.Conclusion) {s : Tier} (t : Stage V.τ V.m s) :
    (H.data h).Strict (V.time s) := by
  apply FreeGap.Data.mono _ (t.charge V.n_pos V.τp)
  change (H.data h).Strict (1 / H.model.U)
  simp only [FreeGap.Data.Strict,FreeGap.Data.left,FreeGap.Data.rightCost,
    FreeGap.Data.tax,Choice.data]
  rw [one_div,← div_eq_inv_mul,← div_eq_inv_mul,mul_comm (H.model.L + H.model.g)]
  exact h.2.2.2.2

variable (V : View)

set_option maxHeartbeats 1800000 in
/-- Excludes a low reading at the last contact on the union of the far regions. -/
theorem far_exit (L : V.Low) (sp : V.Split) : False := by
  obtain ⟨q,h⟩ := V.regions sp
  obtain ⟨s,t⟩ := stage_exists V.τp V.m1
  obtain ⟨A,he,hr⟩ := V.slope_exists h t
  have hc := A.transfer L
  let T := (s.real V.m).T
  have hh : 0 < V.height q T := add_pos
    ((mul_pos V.bp V.ap).trans (V.crosses h t.low))
    (mul_pos (V.intensity_pos (V.mp.le.trans t.low)) V.lambda_pos)
  have hn := add_pos_of_nonneg_of_pos (mul_nonneg V.n_pos.le t.kn) t.jp
  let F : FreeGap.Map := {
    B := A.data hc
    C := V.width
    b := V.b
    z := V.z
    m := V.m
    a := V.a
    y := V.discountY T
    H := V.height q T
    r := q.r (V.price q T) V.b V.a
    μ := V.intensity T
    κ := V.time s
    cp := V.width_pos
    bp := V.bp
    b1 := V.b1
    ap := V.ap
    a1 := V.a1
    hp := hh
    kp := div_nonneg t.kn hn.le
    ep := A.model.ep
    zp := V.z_pos
    bz := V.bz
    ed := by change V.n - V.v = V.n - 1 + (1 - V.v); ring
    dd := by change V.δ - V.n = V.δ - 1 - (V.n - 1); ring
    ld := V.az
    price := by have h' := A.charge; rw [he] at h'; exact h'
    root := A.position (by rw [he]; exact hr)
    nu := A.nu_eq.trans (congrArg V.intensity he)
  }
  refine F.exclude (x := V.price q T) (q := q) (A.strict hc t) rfl rfl
    (V.full_price h t.low) ?_
  rw [F.ed]
  exact V.table t h.band

end SPR.N9.FreeRate.View
end
