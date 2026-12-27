import SPR.N9.LongPair.Prior

/-!
# Ordering the logarithmic derivatives on each side
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth

theorem Zlt {x y : ℝ} (h : x < y) (hy : y < C.q) : C.Z x < C.Z y :=
  (inv_lt_inv₀ (sub_pos.mpr (h.trans hy)) (sub_pos.mpr hy)).mpr (sub_lt_sub_left h _)

theorem lower_price (i : Fin 13) : C.Z (C.lowEnd i.castSucc.castSucc.castSucc) ≤ C.Z (C.earlyRoots i) :=
  (C.Zlt (C.lower i.castSucc.castSucc.castSucc) ((C.early i).trans C.pq)).le

theorem right_lt {x y : ℝ} (h : x < y) (hx : C.q < x) : C.Z x < C.Z y := by
  unfold Z
  rw [← neg_sub x,← neg_sub y,inv_neg,inv_neg,neg_lt_neg_iff]
  exact (inv_lt_inv₀ (sub_pos.mpr (hx.trans h)) (sub_pos.mpr hx)).mpr
    (sub_lt_sub_right h _)

theorem γp : C.γ < C.p :=
  C.γL.trans (C.Lw.trans (C.wj.trans C.jp))
theorem KY : C.K < C.Y :=
  C.Kf.trans (C.fd.trans (C.dg.trans (C.gB.trans C.BY)))
theorem αi : C.α < C.i :=
  root_order C.R.ref.stable false false (by decide : (0 : Fin 4) < 1)
theorem ξK : C.ξ < C.K :=
  C.ξπ.trans (C.πu.trans (C.us.trans (C.sv.trans (C.vi.trans C.iK))))
theorem ρK : C.ρ < C.K :=
  C.ρη.trans (C.ηξ.trans C.ξK)
theorem πK : C.π < C.K :=
  C.πu.trans (C.us.trans (C.sv.trans (C.vi.trans C.iK)))
theorem Kp : C.K < C.p :=
  C.KY.trans (C.Yγ.trans C.γp)
theorem γq : C.γ < C.q :=
  C.γp.trans C.pq
theorem Kq : C.K < C.q :=
  C.Kp.trans C.pq
theorem dq : C.d < C.q :=
  C.dg.trans (C.gB.trans (C.BY.trans (C.Yγ.trans C.γq)))
theorem vq : C.v < C.q :=
  C.vi.trans (C.iK.trans C.Kq)
theorem uq : C.u < C.q :=
  C.us.trans (C.sv.trans C.vq)
theorem sq : C.s < C.q :=
  C.sv.trans C.vq
theorem rq : C.r < C.q :=
  C.gate.ra.trans (C.gate.right.trans (C.gate.ex.trans (C.ξK.trans C.Kq)))
theorem ρq : C.ρ < C.q :=
  C.ρK.trans C.Kq
theorem Yq : C.Y < C.q :=
  C.Yγ.trans C.γq
theorem Lq : C.L < C.q :=
  C.Lw.trans (C.wj.trans (C.jp.trans C.pq))
theorem wq : C.w < C.q :=
  C.wj.trans (C.jp.trans C.pq)
theorem gq : C.g < C.q :=
  C.gB.trans (C.BY.trans C.Yq)
theorem fq : C.f < C.q :=
  C.fd.trans C.dq
theorem bq : C.b < C.q :=
  C.gate.right.trans (C.gate.ex.trans (C.ξK.trans C.Kq))
theorem αq : C.α < C.q :=
  C.αi.trans (C.iK.trans C.Kq)
theorem iq : C.i < C.q :=
  C.iK.trans C.Kq
theorem πq : C.π < C.q :=
  C.πK.trans C.Kq
theorem ηq : C.η < C.q :=
  C.ηξ.trans (C.ξK.trans C.Kq)
theorem aq : C.a < C.q :=
  C.gate.za.trans C.bq
theorem hq : C.h < C.q :=
  C.hL.trans C.Lq
theorem ξq : C.ξ < C.q :=
  C.ξK.trans C.Kq
theorem cq : C.c < C.q :=
  C.cπ.trans C.πq
theorem jq : C.j < C.q :=
  C.jp.trans C.pq

def floor :=
  C.Z C.α+(C.Z C.a+(C.Z C.b+(C.Z C.t₀+(C.Z C.π+(C.Z C.u+(C.Z C.v+
  (C.Z C.K+(C.Z C.f+(C.Z C.g+(C.Z C.Y+(C.Z C.L+(C.Z C.w))))))))))))

theorem floor_le : C.floor ≤ C.total := by
  exact add_le_add (C.lower_price 0) (
    add_le_add (C.lower_price 1) (
    add_le_add (C.lower_price 2) (
    add_le_add (C.lower_price 3) (
    add_le_add (C.lower_price 4) (
    add_le_add (C.lower_price 5) (
    add_le_add (C.lower_price 6) (
    add_le_add (C.lower_price 7) (
    add_le_add (C.lower_price 8) (
    add_le_add (C.lower_price 9) (
    add_le_add (C.lower_price 10) (
    add_le_add (C.lower_price 11) (
    (C.lower_price 12)))))))))))))

end Chart

end
end SPR.N9.LongPair
