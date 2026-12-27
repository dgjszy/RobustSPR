import SPR.N9.FifthTail.Roots
import SPR.N9.RootMean.Read
import SPR.N9.RootMean.Radius

/-!
# The two readings share one physical leading coefficient
-/
namespace SPR.N9
noncomputable section
open SPR.N8 Real

namespace Twelve.Frame

theorem Matches.cap {D : Frame} {A : Width115.Axis} {o : ℝ} (h : D.Matches A o) :
    D.shiftedLead ≤ 1 := by
  apply le_of_mul_le_mul_left _ A.gp
  rw [h.amp,mul_one]
  exact A.gain_le

theorem strict_cash (D : Frame) {r a b : ℝ} (hr : r < a) (ha : a < b) (hb : b < D.d) :
    D.cash a < D.cash r := by
  have hd := D.dx.trans D.xβ
  have hh := hd.trans D.βh
  have h₁ := RentDrop.step hr ha hb le_rfl hh
  have h₂ := RentDrop.step hr ha hb (hh.trans (D.hm.trans D.mj)).le (D.jδ.trans D.δl)
  have h₃ := RentDrop.step hr ha hb hd.le (D.βk.trans D.kγ)
  have h₄ := RentDrop.step hr ha hb (hh.trans D.hν).le D.νδ
  exact ((((h₁.mul h₂).mul h₃).mul h₄).scale D.pp).left

end Twelve.Frame

namespace Pole44.Chart
variable (C : Chart)

def price4 (t gain g : ℝ) := √(gain * C.earlyWeight t) * g ^ 2 / C.span t

theorem first_weight : 0 < C.earlyWeight C.r :=
  div_pos (mul_pos (mul_pos C.rp (sub_pos.mpr C.rc))
    (sub_pos.mpr (C.ra.trans (C.aρ.trans C.ρη)))) (pow_pos (sub_pos.mpr C.τr) _)

theorem next_weight : 0 < C.earlyWeight C.s := by
  have hc := C.cw.trans C.ws
  have he := (C.ηb.trans C.bc).trans hc
  unfold earlyWeight
  rw [mul_assoc]
  exact div_pos (mul_pos (C.rp.trans C.weak_order)
    (mul_pos_of_neg_of_neg (sub_neg.mpr hc) (sub_neg.mpr he)))
    (pow_pos (sub_pos.mpr (C.τr.trans C.weak_order)) _)

theorem paid4 (hs : C.row = 6) (L : Twin.Pair) {N : Twin.Pair} (hn : C.Fact N)
    {t : ℝ} (ht : C.τ < t) (hd : t < C.d) (hz : C.fiveLayout.X t = 0)
    (hw : 0 < C.earlyWeight t) (hp : 0 < N.val t) :
    √((C.capture hs L).shiftedLead * N.val t) =
      C.price4 t ((C.capture hs L).cash t) (C.mean4 t) :=
  RootMean.amplitude (mul_pos (div_pos (C.gp true) (C.gp false)) hp).le
    (mul_pos ((C.capture hs L).cash_pos hd) hw).le (C.span_pos hd) (C.read_mean hs L hn ht hd hz)

/-- Both prices come from the same pair, without independently scaling the roots. -/
theorem fee_gap (hs : C.row = 6) (L : Twin.Pair) :
    let D := C.capture hs L
    C.price4 C.r (D.cash C.r) (C.mean4 C.r) ≤
      C.price4 C.s (D.cash C.s) (C.mean4 C.s) + (C.s - C.r) := by
  obtain ⟨N,hn⟩ := C.lowerFactor
  have hr : C.fiveLayout.X C.r = 0 := by
    change (C.r-C.r)*(C.s-C.r)*(C.h-C.r)*(C.l-C.r) = 0
    simp
  have ht : C.fiveLayout.X C.s = 0 := by
    change (C.r-C.s)*(C.s-C.s)*(C.h-C.s)*(C.l-C.s) = 0
    simp
  dsimp only
  rw [← C.paid4 hs L hn C.τr (C.weak_order.trans C.sd) hr C.first_weight (C.initial_pos hn),
    ← C.paid4 hs L hn (C.τr.trans C.weak_order) C.sd ht C.next_weight (C.Lpos hn)]
  exact RootMean.radius (C.initial_pos hn) (C.Lpos hn) (Single.contact C hn).mean_pos.le
    C.weak_order.le (div_pos (C.gp true) (C.gp false)) (C.single_matches hs L).cap

end Pole44.Chart
end
end SPR.N9
