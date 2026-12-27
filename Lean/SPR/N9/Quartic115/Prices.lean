import SPR.N9.Quartic115.Keep

/-!
# The two initial weak zeros for a genuine quartic width
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)
open Five
variable (L : SPR.N8.Twin.Pair)

theorem upper_last : (M.moved L).high (M.moved L).m < 0 := by
  let D := M.moved L
  have hg : D.γ < D.m := sub_lt_sub_right (M.γn.trans M.ny) _
  have hp := D.πx.trans (D.xz.trans D.zm)
  have hr := D.ρη.trans (D.ηb.trans (D.bx.trans (D.xz.trans D.zm)))
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hp))
    (sub_pos.mpr hg)) (sub_neg.mpr (D.mj.trans D.jδ))

theorem prices (hv : (M.moved L).Live) :
    let D := M.moved L
    2*(D.r-D.τ) < D.a-D.τ ∧
    (D.a-D.τ)*(D.b-D.τ) < 2*((D.a-D.r)*(D.b-D.r)) ∧
    (D.a-D.τ)*(D.b-D.τ) < 2*((D.a-D.s)*(D.b-D.s)) ∧
    (D.a-D.τ)*(D.b-D.τ)*(D.δ-D.τ)^2 < 2*((D.a-D.r)*(D.b-D.r))*(D.δ-D.r)^2 ∧
    (D.a-D.τ)*(D.b-D.τ)*(D.δ-D.τ)^2 < 2*((D.a-D.s)*(D.b-D.s))*(D.δ-D.s)^2 := by
  let D := M.moved L
  obtain ⟨W,hc,hn,hl,hw⟩ := M.lower_divide L hv
  have hp := (D.αp.trans D.ατ).le
  have ha : D.high D.τ ≤ M.even D.τ := by
    rw [M.split_even L]
    exact (lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _
      (mul_neg_of_pos_of_neg M.factor_pos D.low_τ))).le
  have hx : M.even D.x < D.high D.x := by
    rw [M.split_even L]
    exact sub_lt_self _ (mul_pos M.factor_pos D.low_x)
  have hE (t : ℝ) : ((t-D.a)*(t-D.b)*(t-D.m))^2*L.val t-D.weak t*M.even t =
      ((t-D.τ)*(t-D.x))^2*W t := by
    rw [← show M.lowerCost L t = ((t-D.τ)*(t-D.x))^2*W t from hw t,M.lower_exact L hv]
    congr 1
    change _ = L.val t*(t-D.a)^2*(t-D.b)^2*(t-D.m)^2
    simp only [mul_pow,mul_comm,mul_assoc]
  let G : Bridge115.Data :=
    ⟨D.τ,D.a,D.b,D.x,D.m,hp,D.τa,D.aρ.trans (D.ρη.trans D.ηb),D.bx,D.xz.trans D.zm,
      L.val,D.weak,M.even,D.high,W,pair_form L,M.weak_form L,1-M.factor,
      sub_nonneg.mpr M.factor_le,sub_lt_self _ M.factor_pos,M.width_form L,
      M.high_form L,fun _ ht => L.nn ht.le,fun _ ht => M.even_pos (hp.trans ht),
      hc,hn,hl,ha,D.high_a,D.high_b,hx,M.upper_last L,hE⟩
  have hr : G.X D.r = 0 := by change D.weak _ = 0; simp [Twelve.Frame.weak]
  have hs : G.X D.s = 0 := by change D.weak _ = 0; simp [Twelve.Frame.weak]
  have ht := D.τb.trans (D.bc.trans D.cs)
  have he : G.F D.δ = 0 := by change D.high D.δ = 0; simp [Twelve.Frame.high]
  have hd := D.mj.trans D.jδ
  exact ⟨G.half D.τr D.ra hr (M.even_mono hp D.τr.le),
    G.distances D.τr (D.ra.trans D.ax) hr (M.even_mono hp D.τr.le),
    G.distances ht (D.sd.trans D.dx) hs (M.even_mono hp ht.le),
    Quartic115.stronger G hd he D.τr (D.ra.trans D.ax) hr (M.even_mono hp D.τr.le),
    Quartic115.stronger G hd he ht (D.sd.trans D.dx) hs (M.even_mono hp ht.le)⟩

end
end SPR.N9.FreePin.Layout
