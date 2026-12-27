import SPR.N9.SingleEnclosure.Surcharge

/-!
# Split the derivative inequality into two allowances

One bounds the full fourth charge, the other bounds the κ fraction.
They use the same positive N and η.
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof
variable {v : State} {t : Layout} {f : Early}

def part (v : State) (f : Early) := divD (mulD v.d f.n) (scale - f.n)

theorem part_N (a : Fits v t) (h : First f t) :
    val (part v f) ≤ (1 - t.η) * (t.N / (1 - t.N)) := by
  rw [← mul_div_assoc]
  exact ratio_lower (prod_lower (d_le a) h.n) (diff_upper unit.ge h.n)
    (sub_pos.mpr (N1 t))

theorem part_k (a : Fits v t) (h : First f t) :
    val (part v f) ≤ (1 - t.η) * (t.κ / (1 - t.κ)) := by
  have hk := h.n.trans t.nk.le
  rw [← mul_div_assoc]
  exact ratio_lower (prod_lower (d_le a) hk) (diff_upper unit.ge hk)
    (sub_pos.mpr (κ1 t))

theorem rem (u : Laws t) (a : Fits v t) (h : First f t) :
    t.fee < val (fourth v f).rem := by
  have hh := diff_upper (show (2:ℝ) ≤ val (2 * scale) by rw [twice,unit,mul_one]) a.e
  have hg : val (2 * part v f) ≤ (1 - t.η) * (t.κ / (1 - t.κ) + t.N / (1 - t.N)) := by
    rw [twice]
    linarith only [part_k a h,part_N a h]
  exact (lt_sub_iff_add_lt.mpr u.slope).trans_le (diff_upper hh hg)

theorem tau (u : Laws t) (a : Fits v t) (h : First f t) :
    (1 - t.η) * (t.κ / (1 - t.κ)) < val (fourth v f).tau := by
  have hh := diff_upper (show (2:ℝ) ≤ val (2 * scale) by rw [twice,unit,mul_one]) a.e
  refine lt_of_lt_of_le ?_ (diff_upper hh (addL (bill_le a h) (part_N a h)))
  linarith only [u.slope]

theorem tau_pos (u : Laws t) (a : Fits v t) (h : First f t) :
    0 < val (fourth v f).tau :=
  (mul_pos (sub_pos.mpr t.ew) (div_pos t.kp (sub_pos.mpr (κ1 t)))).trans (tau u a h)

end SPR.N9.SingleEnclosure
end
