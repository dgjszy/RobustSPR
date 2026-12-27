import SPR.N9.FreeCalc.Gaps
import SPR.N9.FreeBounds.Ratio

/-!
# Upper enclosure for the normalized even gap from the two room inequalities
-/

noncomputable section
namespace SPR.N9.FreeBounds
open Dyadic FreeCalc FreeUnit WindowProof
open SingleCalc (pre post sqD sqU rootD rootU)
open SingleEnclosure (left right hi_left hi_right strict strict' below_one nonempty subp positive_one sqL sqH)
open WindowCalc (cap)

variable {v : State} {t : FreeUnit.Chart} {f : FreeCalc.Range}

theorem room1 (h : Fits v t) (r : First f t) :
    t.b * val (divD (mulD f.t f.n) (mulU (scale - f.w) (scale + v.Q + f.e))) ≤
      1 - t.m - t.b := by
  refine (mul_le_mul_of_nonneg_left (br_left h r) t.bp.le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀
    (mul_pos (sub_pos.mpr t.wo) (add_pos t.qp t.Ep))]
  linarith only [t.gap_unit_t]

theorem room2 (h : Fits v t) (r : First f t) :
    t.b * val (divD (mulD (f.e + f.a) f.n)
      (mulU (mulU (scale - f.w) v.Q) (scale + v.Q + f.e + f.a))) ≤ 1 - t.m - t.b := by
  refine (mul_le_mul_of_nonneg_left (br_right h r) t.bp.le).trans ?_
  rw [← mul_div_assoc,div_le_iff₀
    (mul_pos (mul_pos (sub_pos.mpr t.wo) t.Qp) (add_pos (add_pos t.qp t.Ep) t.ap))]
  linarith only [t.gap_unit]

theorem room_pair {a b m : ℕ} (hm : val m ≤ t.m)
    (ha : t.b * val a ≤ 1 - t.m - t.b) (hb : t.b * val b ≤ 1 - t.m - t.b) :
    t.b ≤ val (divU (scale - m) (scale + hi a b)) := by
  have hp : 0 < val (scale + hi a b) := by
    rw [sum,unit]
    exact add_pos_of_pos_of_nonneg one_pos (nn _)
  apply le_trans _ (div_upper _ hp)
  rw [le_div_iff₀ hp,sum,unit,large,mul_add,mul_one,mul_max_of_nonneg _ _ t.bp.le]
  exact (le_trans (add_le_add_right (max_le ha hb) t.b)
    (by linarith : t.b + (1 - t.m - t.b) ≤ 1 - t.m)).trans (diff_upper unit.ge hm)

theorem upper_b (h : Fits v t) (r : First f t) :
    t.b ≤ val (gaps v f).B := by
  refine upper_lo (upper_lo h.B (room_pair r.m (room1 h r) (room2 h r))) ?_
  have h1 : t.b ≤ 1 := by linarith only [t.mb,t.Co,t.mp]
  apply bounded h1 t.bp.le _ r.e
  rw [t.bE]
  exact (le_sub_iff_add_le'.mpr t.βξ.le).trans (diff_upper r.I h.x)


end SPR.N9.FreeBounds
end
