import SPR.N9.ThirdCost.Joint

/-!
# The retained lower third root on the actual charts

Only the final squared bound needs k < h. The two charges themselves
require neither the relative order of k and h nor a simple outer pole.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open SPR.N8

variable (D : Frame)

def lowerPrice := D.due D.leastFifth / D.mass

theorem Live.due_at {D : Frame} (h : D.Live) {z : ℝ} (hb : D.b < z) (hd : z ≤ D.d) :
    D.due z ≤ D.cash D.τ := by
  have he := (D.bridge hb hd).cost
  rw [due,← h.pay_a,entry,← h.pay_b]
  linarith only [he]

theorem Live.lowerPrice_le {D : Frame} (h : D.Live) {v : ℝ} (hv : D.leastFifth < v)
    (hd : v < D.d) :
    D.lowerPrice * D.mass ≤ D.cash D.τ := by
  have hb : D.b < D.leastFifth := by
    unfold leastFifth
    linarith only [D.bc,D.cπ,D.τa,D.aρ,show 0 ≤ D.shortDistance from le_max_left ..]
  rw [lowerPrice,div_mul_cancel₀ _ D.mass_pos.ne']
  exact h.due_at hb (hv.trans hd).le

structure Retained (F : D.Fifth) : Prop where
  pole : F.headFloor * F.fraction D.h * F.fraction D.k < D.mass * F.fraction D.d
  early : D.lowerPrice < D.i - D.τ
  product : D.lowProduct < D.pairGap * (D.k - D.τ - D.earlySum)
  price : D.lowerPrice * ((D.k - D.τ) + (D.i - D.τ - D.earlySum)) <
    (D.i - D.τ) * (D.k - D.τ)

theorem Live.retained {D : Frame} (h : D.Live) {A : Width115.Axis} {o : ℝ}
    (hm : D.Matches A o) (F : D.Fifth) (b : F.Budget) (hv : D.leastFifth < F.v) :
    D.Retained F := by
  obtain ⟨hp,hu⟩ := hm.priced h (h.lowerPrice_le hv F.vd)
  exact ⟨F.retain h b,hp,hm.lower_product,hu⟩

end
end SPR.N9.Twelve.Frame

namespace SPR.N9
noncomputable section
open SPR.N8

theorem FreePin.Layout.retained (M : FreePin.Layout) {L : Twin.Pair}
    (hv : (M.moved L).Live) :
    (M.moved L).Retained (M.realFifth L) :=
  hv.retained (M.free_matches L) (M.realFifth L) (Room115.odd_free M L).first_budget
    (M.fifth_range hv).1

theorem Pole44.Chart.retained (C : Pole44.Chart) (hs : C.row = 6) {L : Twin.Pair}
    (hv : (C.capture hs L).Live) :
    (C.capture hs L).Retained (C.realFifth hs L) :=
  hv.retained (C.single_matches hs L) (C.realFifth hs L)
    (Room115.odd_single C hs L).first_budget (C.fifth_range hs hv).1

/-- Cut using the measured pole bound with no choice of v, d, k, β or h. -/
theorem Pole44.Chart.early_cut (C : Pole44.Chart) (hs : C.row = 6) {L : Twin.Pair}
    (hv : (C.capture hs L).Live) :
    let D := C.capture hs L
    let P := D.lowerPrice
    let K := D.earlyHead C.w D.leastFifth
    let U := D.poleMax - D.τ
    C.s < D.leastFifth → D.earlySum < P →
      (U - D.earlySum) * (P * (1 - D.mass * P / (4 * K * U))) < U * (U - P) := by
  intro D P K U hz hp
  let F := C.realFifth hs L
  obtain ⟨hl,hu⟩ := C.fifth_range hs hv
  obtain ⟨hk,he⟩ := F.first_slide C.ws C.wξ hz hl hu
  exact F.price_bound (C.single_matches hs L) hv (Room115.odd_single C hs L).first_budget
    (C.ky.trans C.yh) hp (hv.lowerPrice_le hl F.vd) hk he.le hv.bound_pole.1

end
end SPR.N9
