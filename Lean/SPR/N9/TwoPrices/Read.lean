import SPR.N9.Interval.End

/-!
# Differentiate one fourfold square against the same ordinary quartic at two pins
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

def left (z t : ℝ) := 1/(t-z)
def right (z t : ℝ) := 1/(z-t)

def balance (A : Vertical.Layout) (E : ℝ[X]) (t : ℝ) : Prop :=
  left A.c t = 2*left A.a t-left A.r t+2*left A.b t+
    right A.d t-2*right A.w t+right A.j t-2*right A.y t-slope E t

namespace Pair
variable (B : Source)

theorem pin {t : ℝ} (hc : B.layout.c < t) (hd : t < B.layout.d)
    (hz : B.small.eval t = 0) : balance B.layout B.width t := by
  have ht := B.layout.cp.trans hc
  have hr := B.layout.rc.trans hc
  have ha := B.layout.ac.trans hc
  have hb := B.layout.bc.trans hc
  have hw := hd.trans B.layout.dw
  have hy := hw.trans B.layout.wy
  have hj := hy.trans B.layout.yj
  have hq : Rate t (fun z => B.big.eval z)
      (0+2*(1/(t-B.layout.a)+1/(t-B.layout.b)+1/(t-B.layout.w)+1/(t-B.layout.y))) := by
    simp_rw [B.square]
    exact (Rate.constant _).mul ((((Rate.linear ha.ne').mul (Rate.linear hb.ne')).mul
      (Rate.linear hw.ne)).mul (Rate.linear hy.ne)).square
  have he : Rate t (fun z => B.width.eval z) (slope B.width t) := by
    unfold Rate Middle.slope
    rw [mul_div_cancel₀ _ (B.good.pos _ ht).ne']
    exact B.width.hasDerivAt _
  have hx := ((Rate.constant (-B.P.coeff 4)).mul ((((Rate.linear hr.ne').mul
    (Rate.linear hc.ne')).mul (Rate.linear hd.ne)).mul (Rate.linear hj.ne))).mul he
  have eq (z : ℝ) : B.big.eval z + -B.P.coeff 4 * Vertical.four B.layout z *
      B.width.eval z = B.small.eval z := by rw [B.gap]; ring
  have hm : IsLocalMin (fun z => B.big.eval z + -B.P.coeff 4 * Vertical.four B.layout z *
      B.width.eval z) t := by
    filter_upwards [lt_mem_nhds ht] with z h
    simp only [eq,hz]
    exact (B.ray false).2 z h.le
  have hp : 0 < B.big.eval t := by
    rw [B.gap,hz,zero_add]
    exact mul_pos (mul_pos B.valid.lead (mul_pos (mul_pos (mul_pos_of_neg_of_neg
      (sub_neg.mpr hr) (sub_neg.mpr hc)) (sub_pos.mpr hd)) (sub_pos.mpr hj)))
      (B.good.pos _ ht)
  have h := hq.equal hx hm ((eq t).trans hz) hp
  unfold balance left right
  rw [← neg_sub t B.layout.d,← neg_sub t B.layout.w,← neg_sub t B.layout.j,
    ← neg_sub t B.layout.y]
  simp only [div_neg]
  linear_combination -h

end Pair

end
end SPR.N9.TwoPrices
