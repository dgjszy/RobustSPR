import SPR.N8.Vertical.Points
import SPR.N8.Vertical.Cap
import SPR.N8.Horizontal.Peak

/-!
# All four extreme values from one cell
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Certificate.Grid

open Horizontal.Test
open Horizontal (loc cap corners)

namespace Test

namespace Inside

variable {F : Full} {b : Cell} (h : Inside F b)

include h

theorem loc_low (i : Bool) : Lo (point i (b 0).lo) (loc i F.a) := by
  have hp := F.at'
  cases i
  · exact l1.div (h2.sub h.al (by linarith)) (by linarith)
  · exact l1.div (h3.sub (l2.mul h.al) (by linarith)) (by linarith)

theorem loc_high (i : Bool) : Hi (point i (b 0).hi) (loc i F.a) := by
  have hp := F.at'
  cases i
  · exact h1.div (l2.sub h.ah (by linarith)) (by linarith)
  · exact h1.div (l3.sub (h2.mul h.ah) (by linarith)) (by linarith)

theorem peak_bound {l u : Fr} {x : ℝ} (hl : Lo l x) (hu : Hi u x) (ht : x ≤ 1)
    (pl : 0 < l.d) (pu : 0 < u.d) :
    Hi (highest (b 2).hi ((b 3).lo ^ 2) (b 3).hi l u) (cap F.k F.h x) := by
  have hk := Known.read (b 2).hi (h.pos 2 (by decide))
  have he := above h.kh hk.pos
  have hp := F.kp.trans_le he
  have ha := (Known.read (b 3).lo (h.pos 3 (by decide))).sq
  have hb := Known.read (b 3).hi (h.pos 3 (by decide))
  have hc := Known.read l pl
  have hd := Known.read u pu
  have h₁ := hk.edge_cap ha hc hp
  have h₂ := hk.edge_cap hb hc hp
  have h₃ := hk.edge_cap ha hd hp
  have h₄ := hk.edge_cap hb hd hp
  have hh := (h₁.peak h₂).peak (h₃.peak h₄)
  refine hh.toHi.weaken (by unfold cap; have := F.kp; have := F.hp; have := hl.nn; positivity) ?_
  refine corners F.kp he ha.toLo.nn
    ((pow_le_pow_left₀ (exact_val _ (h.pos 3 (by decide) : 0 < (b 3).lo.d)).1.nn
      (below h.wl (h.pos 3 (by decide))) 2).trans F.h_min.le)
    (F.hw.le.trans (above h.wh hb.pos)) F.ht.le hc.toLo.nn (below hl pl) (above hu pu) ht
    ?_ ?_ ?_ ?_
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end Inside

end Test

end
end SPR.N8.Vertical

