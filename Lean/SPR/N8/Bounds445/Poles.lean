import SPR.N8.Bounds445.Orders

/-!
# Two late factors and the spacing from their common margin
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

open Early445 Chord445

theorem atPole {w x : ℕ} {u v : ℝ} (hw : Hi w u) (hx : Hi x (1 / (1 + v)))
    (hw' : u ≤ 1) (hu : 0 < u) (hv : 0 < v) :
    Lo (Cell.atPole w x) (rate u v) := by
  have h₁ : 1 / (1 + v) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine lower (hx.comp h₁) (mixHi hw hx hw' h₁) (rp hu hv).le ?_
  unfold rate
  apply le_of_eq
  field_simp
  ring

theorem dg₀ (P : Profile) : 2 * P.G.i - 3 * P.G.w ≤ P.M / (1 - P.M) := by
  have he := Early445.positive P.early
  unfold Early445.alpha at he
  have hh := mul_le_mul_of_nonneg_left
    (Early445.rate_mono P.G.wp P.G.lp (P.G.lj.trans (P.G.jh.trans P.G.hy)).le)
    (sub_nonneg.mpr P.G.wi.le)
  have ht : 2 * (P.G.i - P.G.w) * rate P.G.w P.G.l ≤ 1 := by linarith only [he, hh]
  have hw := P.G.wp
  have hl := P.G.lp
  unfold rate at ht
  field_simp at ht
  rw [le_div_iff₀ (sub_pos.mpr P.M1), Profile.M]
  field_simp
  linarith only [ht]

include h

theorem angle : Lo b.angle ((P.G.i - P.G.w) * (rate P.G.w P.G.y + rate P.G.w P.G.l)) :=
  (h.i.sub h.w P.G.wi.le).mul ((atPole h.w h.J P.G.w1.le P.G.wp P.G.yp).add
    (atPole h.w h.M P.G.w1.le P.G.wp P.G.lp))

theorem alpha : Hi b.alpha (Early445.alpha P.G) :=
  cutHi Hi.one h.angle (Early445.positive P.early).le le_rfl

theorem dg : Lo b.dg (P.M / (1 - P.M)) := by
  apply cutLo (h.i.times 2) (h.w.times 3) (div_pos P.Mp (sub_pos.mpr P.M1)).le
  simpa using dg₀ P

theorem floorM : Lo (quot b.dg (unit + b.dg)) P.M := by
  have hh := (le_div_iff₀ (sub_pos.mpr P.M1)).mp h.dg.le
  exact lower (Lo.self b.dg) (Hi.one.add (Hi.self b.dg)) P.Mp.le (by linarith only [hh])

end Fits

end
end SPR.N8.Bounds445
