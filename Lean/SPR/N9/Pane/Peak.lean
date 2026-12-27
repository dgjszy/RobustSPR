import SPR.N9.Pane.Window
import SPR.N9.Pane.Split

/-!
# Four interior readings of the same real slope
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem sample (a : ℕ) (hp : 0 < a) (hu : a < unit) :
    Hi (r.sample a) (G.P σ) := by
  have hv : val a*G.v < 1 :=
    (mul_lt_of_lt_one_left G.vp (val_lt hu)).trans (G.vk.trans G.kl)
  have hh : val a*G.v < 2 := by linarith only [hv]
  have h₁ := Lo.one.times 2
  have h₂ := Hi.one.times 2
  norm_num only [Nat.cast_ofNat, mul_one] at h₁ h₂
  have H := h.rootBound a (val_pos hp) (val_lt hu)
  have lo := h₁.sub ((Hi.self a).mul h.V) hh.le
  have hi := h₂.sub ((Lo.self a).mul h.v) hh.le
  have he := denom_pos hu (show r.V ≤ unit from min_le_left _ _)
  have ht := credit lo hi (sub_pos.mpr hh) he
    (mul_pos (val_pos hp) (G.kp.trans h.kP)).le H.le
  apply (ht.div (Lo.self a) hp).to (G.kp.trans h.kP).le
  rw [mul_div_cancel_left₀ _ (val_pos hp).ne']

theorem peak : Hi r.peak (G.P σ) := by
  apply (h.P.best ((Hi.one.add h.V).to (G.kp.trans h.kP).le h.Pbound)).best
  exact ((h.sample (unit/4) (by decide) (by decide)).best (h.sample half (by decide) (by decide))).best
    ((h.sample (11*unit/16) (by decide) (by decide)).best (h.sample (13*unit/16) (by decide) (by decide)))

end Fits
end
end SPR.N9.Pane
