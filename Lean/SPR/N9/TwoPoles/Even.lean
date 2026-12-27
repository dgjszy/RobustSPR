import SPR.N9.TwoPoles.Tilt

/-!
# The other two late roots read the same quotient
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N8.Lower44
variable (C : Chart)

def blade (t : ℝ) :=
  ((t-C.x)*(t-C.y))^2*((t-C.τ)^2*(t-C.r)^2)

def evenProduct (t : ℝ) :=
  (C.r-t)*(C.s-t)*(C.h-t)*(C.l-t) * quartic C.α C.i C.k C.n t

def evenQuote (t : ℝ) := C.evenProduct t / C.blade t

def outside (t : ℝ) : Prop := C.h < t ∧ t < C.δ

theorem blade_pos {t : ℝ} (ht : C.h < t) : 0 < C.blade t := by
  have hx := sub_pos.mpr (C.xh.trans ht)
  have hy := sub_pos.mpr (C.yh.trans ht)
  have hτ := sub_pos.mpr (C.τh.trans ht)
  have hp := sub_pos.mpr (C.ry.trans (C.yh.trans ht))
  unfold blade
  positivity

theorem even_pos {t : ℝ} (ht : C.outside t) : 0 < C.evenProduct t := by
  have hr := C.rc.trans (C.cd.trans (C.dh.trans ht.1))
  have hs := C.sd.trans (C.dh.trans ht.1)
  have hn := ht.2.trans C.δn
  have hl := ht.2.trans (C.δp.trans C.pl)
  have hk := C.ky.trans (C.yh.trans ht.1)
  have hi := C.iu.trans (C.uv.trans (C.vd.trans (C.dh.trans ht.1)))
  have hα := C.ατ.trans (C.τr.trans hr)
  exact mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr hr) (sub_neg.mpr hs)) (sub_neg.mpr ht.1))
        (sub_pos.mpr hl))
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr hα) (sub_neg.mpr hi)) (sub_neg.mpr hk))
        (sub_pos.mpr hn))

def surplus (t : ℝ) :=
  t*((C.c-t)*(C.d-t)*(C.j-t)) * (C.gain false * cubic C.η C.β C.ν t)

theorem odd_change {L : Twin.Pair} (h : C.Fact L) (t : ℝ) :
    C.evenProduct t + C.surplus t =
      ((t-C.x)*(t-C.y))^2*((t-C.τ)^2*L.val t) := (C.actual h t).symm

theorem even_quote {L : Twin.Pair} (h : C.Fact L)
    {t : ℝ} (ht : C.h < t) (he : t = C.j ∨ t = C.ν) :
    C.evenQuote t = C.tiltPrice L t := by
  have hp := sub_pos.mpr (C.ry.trans (C.yh.trans ht))
  have hz : C.surplus t = 0 := by rcases he with rfl|rfl <;> simp [surplus,cubic]
  have e := C.odd_change h t
  rw [hz,add_zero] at e
  rw [evenQuote,tiltPrice,div_eq_div_iff (C.blade_pos ht).ne' (sq_pos_of_pos hp).ne',e,blade]
  ring

end
end SPR.N9.Pole44.Chart
