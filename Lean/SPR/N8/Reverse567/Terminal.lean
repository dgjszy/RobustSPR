import SPR.N8.Reverse567.AtS
import SPR.N8.Reverse567.AtU

/-!
# Read the last two contacts without shifting the physical origin
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def line (B : Frame) (w t : ℝ) :=
  (B.h - w) * (B.l - w) * (B.d - t) * (B.j - t) / ((B.d - w) * (B.j - w) * (B.h - t) * (B.l - t))

def ordinate (B : Frame) (w t : ℝ) := -B.line w t*(B.γ-w)/(t-B.γ)

def adjusted (B : Frame) (w t : ℝ) := t * B.ordinate w t / (t-w)

def drift (B : Frame) (w t : ℝ) :=
  (B.δ - t) * (B.N - w) / ((B.N - t) * (B.δ - w))

def coeff (B : Frame) (w : ℝ) :=
  B.W w * (B.f * (B.γ - w) * (B.δ - w) / ((B.Y - w) * (B.O - w)))

variable {w : ℝ} (P : B.Pivot w)

theorem Pivot.driftP (P : B.Pivot w) : 1 < B.drift w B.p := by
  have hd := sub_pos.mpr (P.wi.trans B.iδ)
  rw [drift,one_lt_div (mul_pos (sub_pos.mpr B.pN) hd)]
  linarith only [mul_pos (sub_pos.mpr (wp P)) (sub_pos.mpr B.Nδ)]

theorem Pivot.driftQ (P : B.Pivot w) : B.drift w B.q < 1 := by
  have hd := sub_pos.mpr (P.wi.trans B.iδ)
  rw [drift,div_lt_iff_of_neg (mul_neg_of_neg_of_pos
    (sub_neg.mpr (B.Nδ.trans B.δq)) hd)]
  linarith only [mul_pos (sub_pos.mpr (wq P)) (sub_pos.mpr B.Nδ)]

theorem Pivot.coeffGt (P : B.Pivot w) (hc : B.Curved) :
    B.W w < B.coeff w :=
  lt_mul_of_one_lt_right P.ws (hc.tail P.pπ (P.wi.trans B.iY))

include P

set_option maxHeartbeats 1600000 in
-- Cancel the full eighth-degree spectrum against two normalized tail ratios.
/-- Cancel only factors nonzero at the actual contact. -/
theorem terminal {t : ℝ} (hj : B.j < t) (hl : t < B.l) (hn : B.N ≠ t)
    (hr : B.corner true true t = 0) :
    B.G * B.adjusted w t = B.coeff w * B.full w t * B.drift w t := by
  have ht := B.γn.trans (B.ny.trans (B.yj.trans hj))
  have hA := B.Av.trans (B.vd.trans (B.dx.trans (B.xk.trans (B.kγ.trans ht))))
  have hc := sub_pos.mpr (B.cA.trans hA)
  have hξ := sub_pos.mpr (B.ξA.trans hA)
  have ha := sub_pos.mpr hA
  have hx := sub_pos.mpr (P.wi.trans (B.iA.trans hA))
  have hg := sub_pos.mpr ht
  have hh := sub_neg.mpr (B.hj.trans hj)
  have hh' := hh.ne
  have ht' := sub_pos.mpr hl
  have hn' := sub_ne_zero.mpr hn
  have hd := sub_pos.mpr (P.bounds.2.trans_lt B.ud)
  have hj' := sub_pos.mpr (P.bounds.2.trans_lt B.uj)
  have hY := sub_pos.mpr (P.wi.trans B.iY)
  have hO := sub_pos.mpr (P.wi.trans B.iO)
  have hδ := sub_pos.mpr (P.wi.trans B.iδ)
  have hN := sub_pos.mpr (P.wi.trans B.iN)
  have hu := sub_pos.mpr (P.bounds.2.trans_lt B.uh)
  have hv := sub_pos.mpr (P.bounds.2.trans_lt B.ul)
  have hγ := sub_pos.mpr (P.wi.trans B.iγ)
  simp only [corner,even,odd,Layout.X,Layout.T,Layout.highE,Layout.highH,↓reduceIte] at hr
  unfold adjusted ordinate line coeff W full drift
  field_simp
  linarith only [hr]

include H

theorem Data.steep : B.Steep w := by
  rcases P with ⟨rfl,hu⟩|⟨rfl,hu⟩
  · exact H.atU hu
  · exact H.steepS hu

/-- Strict finite difference of the unshifted ordinates. -/
theorem Data.fall (hc : B.Curved) :
    w * B.diff w < B.adjusted w B.p - B.adjusted w B.q := by
  have hc' := P.coeffGt hc
  have hp := P.ws.trans hc'
  have hr := terminal P B.jp (B.pq.trans B.ql) B.pN.ne' H.rowP
  have hs := terminal P (B.jp.trans B.pq) B.ql (B.Nδ.trans B.δq).ne H.rowQ
  have hz := H.steep P
  unfold Steep at hz
  have hd := pos_of_mul_pos_right
    ((mul_pos (mul_pos B.Gp P.pw) (dpos (wp P))).trans hz) P.ws.le
  apply lt_of_mul_lt_mul_left _ B.Gp.le
  rw [mul_sub B.G,hr,hs]
  have hf := lt_mul_of_one_lt_right (mul_pos hp (fullPos P B.Ap')) P.driftP
  have hg := mul_lt_of_lt_one_right (mul_pos hp
    (fullPos P (B.Ap'.trans B.pq))) P.driftQ
  linarith only [hf,hg,hz,mul_lt_mul_of_pos_right hc' hd]

end Frame

end
end SPR.N8.Reverse567
