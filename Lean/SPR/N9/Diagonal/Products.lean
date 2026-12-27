import SPR.N9.Diagonal.Origin

/-!
# Four ordered factors read both at zero and opposite to the frequency ray
-/

namespace SPR.N9.Diagonal.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout)


theorem four_lt {a b c d e f g h : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a < e) (hf : b < f) (hg : c < g) (hh : d < h) :
    a*b*c*d < e*f*g*h := by
  exact strict_prod (strict_prod (strict_prod he hf ha hb) hg (mul_pos ha hb) hc) hh
    (mul_pos (mul_pos ha hb) hc) hd

theorem opposite {x a b c d e f g h : ℝ}
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a < e) (hf : b < f) (hg : c < g) (hh : d < h) :
    (a*b*c*d)*((x+e)*(x+f)*(x+g)*(x+h)) < (e*f*g*h)*((x+a)*(x+b)*(x+c)*(x+d)) := by
  have aux {a e : ℝ} (h : a < e) : a*(x+e) < e*(x+a) := by
    linarith only [mul_lt_mul_of_pos_left h hx]
  have j := four_lt (mul_pos ha (add_pos hx (ha.trans he)))
    (mul_pos hb (add_pos hx (hb.trans hf))) (mul_pos hc (add_pos hx (hc.trans hg)))
    (mul_pos hd (add_pos hx (hd.trans hh))) (aux he) (aux hf) (aux hg) (aux hh)
  convert j using 1 <;> ring

theorem ru : L.r < L.u := L.ra.trans (L.ab.trans L.bu)
theorem α₀u : L.α₀ < L.u := L.α₀α.trans (L.αb.trans L.bu)
theorem sv : L.s < L.v := L.su.trans L.uv
theorem hy : L.h < L.y := L.hw.trans L.wy
theorem lq : L.l < L.q := L.lp.trans L.pq
theorem γ₀y : L.γ₀ < L.y := L.γ₀γ.trans L.γy

theorem small : L.m * L.p^2 < L.K false * L.y^2 := by
  have hs := L.valid.wpos 3 (by decide) (by decide)
  have hh := L.valid.wpos 5 (by decide) (by decide)
  have hl := L.valid.wpos 7 (by decide) (by decide)
  have ht := four_lt L.rp hs hh hl L.ru L.sv L.hy L.lq
  have hu := four_lt (L.valid.zpos _ _ _) (L.valid.zpos _ _ _) (L.valid.zpos _ _ _)
    (L.valid.zpos _ _ _) L.α₀u L.β₀v L.γ₀y L.ζ₀q
  have h₁ := strict_prod ht hu (mul_pos (mul_pos (mul_pos L.rp hs) hh) hl)
    (mul_pos (mul_pos (mul_pos (L.valid.zpos _ _ _) (L.valid.zpos _ _ _)) (L.valid.zpos _ _ _))
      (L.valid.zpos _ _ _))
  have h₂ := mul_lt_mul_of_pos_left h₁ (L.Kp false)
  rw [← L.origin] at h₂
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (L.u*L.v*L.q))
  unfold M at h₂
  convert h₂ using 1 <;> ring

end
end SPR.N9.Diagonal.Layout

