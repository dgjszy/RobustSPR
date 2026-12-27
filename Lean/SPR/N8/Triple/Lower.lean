import SPR.N8.Triple.Slope
import SPR.N8.Triple.Cost

/-!
# Monotone replacements in the first price
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

namespace Window

variable (W : Window)

def d := W.z*(1-W.R)

theorem dp : 0 < W.d := mul_pos W.zp (sub_pos.mpr W.r1)
theorem d1 : W.d ≤ 1 := by
  unfold d
  linarith only [W.z1,mul_pos W.zp W.rp]

theorem sum : W.P + W.Z ≤ W.Y + W.O := by
  apply le_of_mul_le_mul_right _ W.po
  linarith only [W.product,mul_nonneg (sub_nonneg.mpr W.op)
    (sub_nonneg.mpr (W.om.trans W.mz).le)]

theorem cost {h : ℝ} (hh : h ≤ W.M - W.O) :
    cut W.a W.J W.M W.T W.z W.d h ≤ base W.a W.J W.M W.T W.z W.P W.Z W.R := by
  have h₁ : W.P+W.Z ≤ W.z*W.T+65/64+W.a+W.M-h := by linarith only [W.sum,W.bound,hh]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr W.d1)
  unfold cut base d at *
  linarith only [h₂]

theorem lower {j m t h : ℝ} (hj : j ≤ W.J) (hm : m ≤ W.M) (hp : 0 < m)
    (ht : t ≤ W.T) (ht' : 0 ≤ t) (ha : 2 * W.a ≤ W.M + t)
    (hh : h ≤ W.M - W.O) (hb : h ≤ 1 / 2)
    (hc : 0 < cert W.a j m t W.z W.f h) :
    0 < base W.a W.J W.M W.T W.z W.P W.Z W.R := by
  let d₀ := W.z*(1-1/(W.f*(1+m)))
  have hf := zero_lt_one.trans_le W.pf
  have h₀ := mul_pos hf (add_pos zero_lt_one hp)
  have hi : d₀ ≤ W.d := by
    unfold d₀ d R
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (one_div_le_one_div_of_le h₀ (mul_le_mul_of_nonneg_left
        (add_le_add_right hm 1) hf.le)) _) W.zp.le
  have hd : 0 < d₀ := mul_pos W.zp (sub_pos.mpr ((div_lt_one h₀).mpr
    (one_lt_mul_of_le_of_lt W.pf (lt_add_of_pos_right _ hp))))
  have hk : 0 < cut W.a j m t W.z d₀ h := by
    have he : W.f*(1+m)*cut W.a j m t W.z d₀ h = cert W.a j m t W.z W.f h := by
      unfold cert d₀ cut
      field_simp
      ring
    exact pos_of_mul_pos_right (he.trans_gt hc) h₀.le
  have hl : 0 < (1+W.z)*t+W.M-2*W.a+1+65/64+W.a-h := by
    linarith only [ha,hb,W.ap,mul_nonneg W.zp.le ht']
  have hn : 0 < W.d*(1+W.z)-W.z := by
    have hw := mul_pos W.zp W.slope
    unfold d s at *
    linarith only [hw]
  refine lt_of_lt_of_le ?_ (W.cost hh)
  unfold cut at *
  linarith only [hj,hk,mul_le_mul_of_nonneg_right hm (add_pos zero_lt_one hd).le,
    mul_le_mul_of_nonneg_left ht hn.le,mul_le_mul_of_nonneg_right hi hl.le]

end Window

end
end SPR.N8.Triple
