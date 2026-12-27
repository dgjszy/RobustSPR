import SPR.N8.Fourth.Cells
import SPR.N8.Fourth.Secant
import SPR.N8.Fourth.Cutoff

/-!
# Each terminal label contradicts a proved window inequality
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

namespace Inside

variable {F : Window} {b : Cell} (h : Inside F b)

include h

theorem growth : ok 7 b = false := by
  have h₁ := (h.klo.clip h.Rhi).mul h.dlo
  have h₂ := h.rl.clip ((h2.mul h.th).div h.klo F.kp)
  exact (h.Rhi.mul h.rh).reject (h.tl.add (h₁.mul h₂)) F.growth_test

theorem secant : ok 8 b = false := by
  have h₁ := h.share_hi.div (l1.add h.alo) (add_pos one_pos F.a_pos)
  have h₂ := (h2.mul (inc_hi h.rh F.rp)).div (l1.add h.tl) (add_pos one_pos F.tp)
  have h₃ := (h4.mul (gap_hi h.uhi F.ut)).mul (gap_hi h.vhi F.vt)
  have h₄ := (gap_lo h.zlo F.zt).mul (gap_lo h.yl F.yt)
  exact ((h₁.add h₂).add h₃).reject (l1.add h₄) F.C_test

theorem early : ok 9 b = false :=
  ((h.share_hi.add (h2.mul (inc_hi h.rh F.rp))).add (gap_hi h.zhi F.zt)).reject
    (l1.add (l2.mul (gap_lo h.ulo F.ut))) F.H

theorem late : ok 10 b = false := by
  have hh := inc_hi ((h1.sub h.fee_lo F.low.le).div h.mlo F.mp) (div_pos F.gp F.mp)
  have he := F.V_test
  rw [show 4*F.G/(F.G+F.m) = 4*plus (F.G/F.m) by
    have := F.mp
    have := F.gp
    unfold plus
    field_simp
    ring] at he
  exact (((h4.mul hh).add (h2.mul (inc_hi h.th F.tp))).add (h4.mul (gap_hi h.vhi F.vt))).reject
    (l1.add (gap_lo h.yl F.yt)) he

theorem rejected (i : ℕ) : ok i b = false := by
  match i with
  | 4 =>
    have hd : Hi ((999:Fr)/1000) ((999:ℝ)/1000) := by
      apply Hi.div _ _ (by norm_num)
      · simpa using Hi.nat 999
      · simpa using Lo.nat 1000
    exact hd.reject h.vlo F.cutoff
  | 5 => exact h1.reject ((h.ulo.add h.vlo).add h.blo) F.tri
  | 6 => exact h1.reject h.fee_lo F.low
  | 7 => exact h.growth
  | 8 => exact h.secant
  | 9 => exact h.early
  | 10 => exact h.late
  | 11 => exact h1.reject h.xlo F.xt
  | 0 | 1 | 2 | 3 | _+12 => rfl

end Inside

end Test

end
end SPR.N8.Fourth
