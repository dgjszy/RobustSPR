import SPR.N8.Bounds566.DistancePass
import SPR.N8.Bounds566.Charge
import SPR.N8.Projection566.Amplify

/-!
# Amplification of the two prices at x
-/

namespace SPR.N8.Bounds566

noncomputable section

open Dyadic Projection566

variable {A : Profile} {b : Cell}

namespace Fits

theorem factor (h : Fits A b) : Lo b.factor A.liftX := by
  have hh := ((h.P.comp A.p1.le).mul h.ex).div (h.ex.comp (sub_nonneg.mp A.eX.le)) A.eX
  have he := ((h.C.comp A.c1.le).mul h.x).div (h.x.comp A.X1.le) (sub_pos.mpr A.X1)
  rw [A.lift_eq]
  exact (Lo.one.add hh).mul (Lo.one.add he)

theorem scale (h : Fits A b) {d : ℕ} {R : ℝ} (hd : Hi d R)
    (hr : A.X < R) (hi : R ≤ A.I) : Lo (b.scale d) (A.scale R) := by
  rw [A.scale_eq hr]
  exact Lo.one.add ((h.i.sub hd hi).div (hd.sub h.x hr.le) (sub_pos.mpr hr))

theorem scaleD (h : Fits A b) : Lo (b.scale b.D) (A.scale A.D) :=
  h.scale h.D A.XD (A.DV.trans A.VI).le

theorem boost (h : Fits A b) : Fits A b.boost := by
  have hb := h.factor.mul h.scaleD
  have hp := (h.m.square.mul hb).div h.C A.cp
  have hm := (h.P.mul h.C).ratio hb (sq_nonneg A.M)
    (by nlinarith only [A.M1, A.Mp])
    ((le_div_iff₀ (mul_pos A.lift_pos (A.scale_pos A.XD))).mpr
      ((div_lt_iff₀ A.cp).mp A.boost_p).le)
  have hh := hm.sqrt
  rw [Real.sqrt_sq A.Mp.le] at hh
  exact { h with M := h.M.best hh, p := h.p.best (hp.to A.boost_p.le) }

end Fits

end
end SPR.N8.Bounds566
