import SPR.N8.Vertical.Bounds
import SPR.N8.Vertical.CircleEstimate
import SPR.N8.Vertical.CircleScale

/-!
# The last terminal tag estimates the imaginary reading at b = w/6
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

open Horizontal.Test
open Horizontal (cap mix loc location)

namespace Inside

variable {F : Full} {b : Cell} (h : Inside F b)

include h

theorem imag_ok : imag b = false := by
  have h₆ : Hi 6 6 := by simpa using Hi.nat 6
  have h₃₆ : Lo 36 36 := by simpa using Lo.nat 36
  have hq := h.kh.div h.wl F.wp
  have hb := F.wp
  have hp := F.zp
  have hv := F.qp
  have ho := F.θp
  have ha : Hi ((1+(6*((b 2).hi/(b 3).lo))^2)*(1+(6*oh b*((b 2).hi/(b 3).lo))^2)) F.A₀ :=
    (h1.add ((h₆.mul hq).pow 2)).mul (h1.add (((h₆.mul h.top).mul hq).pow 2))
  have hc := (h₆.add (h2.mul h.zhi)).add ((h2.mul hq).mul (h1.add h.top))
  have hz := (h₆.mul h.zhi).pow 2
  have hx := ((h1.div h₃₆ (by norm_num)).add (h.zhi.pow 2)).mul
    (ha.add ((hc.mul (h1.add hz)).mul (h1.add (hz.div l2 (by norm_num)))))
  apply hx.reject l1
  change 1 < (1/36+F.z^2)*(F.A₀+F.C₀*(1+(6*F.z)^2)*(1+(6*F.z)^2/2))
  exact circle_estimate (by positivity : 0 < F.w/6) F.hp F.wp F.wf (sq_nonneg _)
    (by unfold Full.A₀; positivity) (by unfold Full.C₀; positivity)
    (by rw [F.sw]; ring) (by rw [F.sw]; ring) F.wf' F.roots F.extent_bound F.circle

end Inside

end Test

end
end SPR.N8.Vertical
