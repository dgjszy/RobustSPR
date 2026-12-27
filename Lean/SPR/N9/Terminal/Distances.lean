import SPR.N9.Terminal.Prior
import SPR.N9.Terminal.Forms

/-!
# Prices of the retained roots in their original intervals
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

open SecPair PairWidth Frame

theorem pFirstLast : C.first < C.q :=
  C.firstN.trans (C.Nδ.trans C.δq)

theorem exact_L : Exact C.full (C.total+C.Z C.first+C.Z C.last) := by
  have h : Exact (const C.leadL) 0 := by simp [Exact]
  rw [C.by_roots]
  simpa only [zero_add] using h.mul ((C.exact_prior.mul (C.shift_rate C.first C.pFirstLast)).mul
    (C.shift_rate C.last C.lastQ))

theorem Zlt {x y : ℝ} (h : x < y) (hy : y < C.q) : C.Z x < C.Z y :=
  (inv_lt_inv₀ (sub_pos.mpr (h.trans hy)) (sub_pos.mpr hy)).mpr (sub_lt_sub_left h _)

theorem lower_price (i : Fin 14) : C.Z (C.lowEnd i.castSucc.castSucc) ≤ C.Z (C.earlyRoots i) :=
  (C.Zlt (C.lower i.castSucc.castSucc) ((C.early i).trans C.pq)).le

theorem yq : C.y < C.q := C.yj.trans (C.jp.trans C.pq)
theorem γq : C.γ < C.q := C.γn.trans (C.ny.trans C.yq)
theorem xq : C.x < C.q := C.xk.trans (C.kY.trans (C.Yγ.trans C.γq))
theorem Kq : C.K < C.q := C.Kv.trans (C.vd.trans (C.dx.trans C.xq))
theorem bq : C.b < C.q := C.bu.trans (C.above.trans C.Kq)
theorem ρq : C.ρ < C.q := C.ρη.trans (C.ηξ.trans (C.ξπ.trans (C.πb.trans C.bq)))
theorem rq : C.r < C.q := (le_max_left _ _).trans_lt (C.gate.re.trans (C.gate.ex.trans
  (C.ξπ.trans (C.πb.trans C.bq))))
theorem posq : 0 < C.q := C.zp.trans C.pq

def floor :=
  C.Z 0+(C.Z C.α+(C.Z C.z+(C.Z C.a+(C.Z C.e+(C.Z C.π+(C.Z C.b+(C.Z C.stop+ 
  (C.Z C.K+(C.Z C.v+(C.Z C.x+(C.Z C.Y+(C.Z C.γ+(C.Z C.y)))))))))))))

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
    add_le_add (C.lower_price 12) (
    (C.lower_price 13))))))))))))))

end Chart

end
end SPR.N9.Terminal
