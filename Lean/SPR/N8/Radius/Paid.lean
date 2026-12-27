import SPR.N8.Radius.Split
import SPR.N8.Radius.Shift

/-!
# Transferring the pointwise estimates to the earlier reading
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open TailPeak TailPeak.Point Slope.Test

variable (P : Point)

def floor (P : Point) (d : ℝ) := d*2*P.A^2

theorem testBound {i : Fin 5} {d : ℝ} (h : Bound P i d) :
    5 * (shrink (probe P) P.A) ^ 2 * zed (probe P) ^ 4 * P.V (4 - i.val) ≤
    floor P d * shrink (probe P) P.p₀ * ((probe P + P.ℓ) / probe P) * zed (probe P) ^ i.val := by
  have hp := zero_lt_one.trans (P.p₀p.trans (later P))
  have h₀ : probe P-P.A = 2*P.e := by unfold probe; ring
  have h₁ : probe P-P.p₀ = P.e := by unfold probe e; ring
  rw [shrink,shrink,h₀,h₁,floor]
  unfold Bound at h
  generalize zed (probe P) = z at h ⊢
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h P.ep.le,h]

def before := P.earlier (probe P)

theorem nonneg (i : Fin 5) : 0 ≤ P.even i (before P) := by
  have ht := (P.range' (later P)).1
  have := P.dp
  have := P.ew.coeff i
  have := sub_pos.mpr ((P.ra.trans P.ax).trans (P.xy.trans (P.yh.trans ht)))
  have := sub_pos.mpr (P.sv.trans (P.vh.trans ht))
  have := sub_pos.mpr ht
  have := sub_pos.mpr ((P.range' (later P)).2.trans P.tl)
  have := P.hpos.trans ht
  unfold before Frame.even
  positivity

def Paid (d : ℝ) (i : Fin 5) :=
  5 * P.S P.L (before P) * (P.even i P.t * P.bend (4 - i.val)) ≤
    floor P d * P.S P.L P.t * P.even i (before P)

theorem sent {d : ℝ} (h : Small P.toFrame) (hd : 0 ≤ d) (i : Fin 5)
    (hi : 0 < P.bend (4 - i.val) → Bound P i d) : Paid P d i := by
  have he := P.even_nn i
  have hs := P.spos'
  have hr := P.sp (P.range' (later P)).1 ((P.range' (later P)).2.trans P.tl)
  have ha : 0 ≤ floor P d := by unfold floor; positivity
  rcases lt_or_ge 0 (P.bend (4-i.val)) with hb|hb
  · have hf := (shift P h (later P))
    have hm := mul_le_mul hf (boundBend P (P.cap_pos hb (index i))) hb.le
      (hr.le.trans hf)
    have hp := zero_lt_one.trans (P.p₀p.trans (later P))
    have h₀ := P.HI.trans (P.IB.trans (P.BA.trans (P.Ap₀.trans (later P))))
    have h₁ := P.RC.trans (P.CH.trans h₀)
    have hh : 0 ≤ loss P (probe P) := by
      exact mul_nonneg (div_nonneg (sub_pos.mpr h₁).le hp.le)
        (div_nonneg (sub_pos.mpr h₀).le hp.le)
    have hk := mul_le_mul_of_nonneg_left (testBound P (hi hb))
      (mul_nonneg (mul_nonneg he hs.le) hh)
    unfold Paid before
    rw [P.evenShift _ (later P)]
    unfold loss shrink at hk hm
    linarith only [hk,mul_le_mul_of_nonneg_left hm he]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 5*P.S P.L (P.earlier (probe P)))
      (mul_nonpos_of_nonneg_of_nonpos he hb)).trans
        (mul_nonneg (mul_nonneg ha hs.le) (nonneg P i))

end
end SPR.N8.Radius
