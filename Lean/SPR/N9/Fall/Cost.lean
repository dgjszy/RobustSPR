import SPR.N9.Fall.Order
import SPR.N9.Normal.Products

/-!
# A single gain at the later contact of cell three
-/

namespace SPR.N9.Fall

noncomputable section


open Polynomial Bands Normal Ratio

namespace Frame

variable (F : Frame)


def X := F.D.P false
def C := F.D.P true
def E := F.D.A false false
def E' := F.D.A false true
def H := F.D.A true false
def H' := F.D.A true true

def amp := (F.C.coeff 4 * F.H'.coeff 4) / (F.X.coeff 4 * F.E.coeff 4)

theorem amp_pos : 0 < F.amp :=
  div_pos (mul_pos (F.valid.lead _) (F.valid.top _ _))
    (mul_pos (F.valid.lead _) (F.valid.top _ _))

def J (t : ℝ) := (F.h-t)*(F.k-t)/(F.d-t)
def price (t : ℝ) := (F.j-t)/(F.l-t) * ((F.N-t)/(F.n-t)) * (F.z-t) * (F.W-t)
def gain := F.amp * F.price F.v

theorem dk : F.d < F.k := F.df.trans F.fk
theorem vh : F.v < F.h := F.vd.trans (F.dk.trans F.kh)
theorem jp {t : ℝ} (h : t < F.d) : 0 < F.J t :=
  div_pos (mul_pos (sub_pos.mpr (h.trans (F.dk.trans F.kh))) (sub_pos.mpr (h.trans F.dk)))
    (sub_pos.mpr h)

theorem price_pos {t : ℝ} (h : t ≤ F.v) : 0 < F.price t := by
  have hj := h.trans_lt (F.vh.trans F.hj)
  have hN := h.trans_lt (F.vh.trans F.hN)
  exact mul_pos (mul_pos (mul_pos
    (div_pos (sub_pos.mpr hj) (sub_pos.mpr (hj.trans F.jl)))
    (div_pos (sub_pos.mpr hN) (sub_pos.mpr (hN.trans F.Nn))))
    (sub_pos.mpr (hj.trans (F.jl.trans F.lz))))
    (sub_pos.mpr (hN.trans (F.Nn.trans F.nW)))

theorem gain_pos : 0 < F.gain := mul_pos F.amp_pos (F.price_pos le_rfl)

theorem price_gt {t : ℝ} (h : t < F.v) : F.gain < F.amp * F.price t := by
  have hj := F.vh.trans F.hj
  have hN := F.vh.trans F.hN
  have hh {x y : ℝ} (hx : F.v < x) (hy : x < y) :
      (x-F.v)/(y-F.v) < (x-t)/(y-t) := by
    apply (div_lt_div_iff₀ (sub_pos.mpr (hx.trans hy))
      (sub_pos.mpr (h.trans (hx.trans hy)))).mpr
    linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hy)]
  have h₁ := div_pos (sub_pos.mpr hj) (sub_pos.mpr (hj.trans F.jl))
  have h₂ := div_pos (sub_pos.mpr hN) (sub_pos.mpr (hN.trans F.Nn))
  have h₃ := sub_pos.mpr (hj.trans (F.jl.trans F.lz))
  have h₄ := sub_pos.mpr (hN.trans (F.Nn.trans F.nW))
  have aux {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hab : a < b) (hcd : c < d) :
      a*c < b*d := mul_lt_mul hab hcd.le hc (ha.trans hab).le
  apply mul_lt_mul_of_pos_left _ F.amp_pos
  exact aux (mul_pos (mul_pos h₁ h₂) h₃) h₄
    (aux (mul_pos h₁ h₂) h₃ (aux h₁ h₂ (hh hj F.jl) (hh hN F.Nn))
      (sub_lt_sub_left h _)) (sub_lt_sub_left h _)

end Frame

end
end SPR.N9.Fall

