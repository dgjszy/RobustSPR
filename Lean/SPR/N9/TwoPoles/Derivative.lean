import SPR.N9.TwoPoles.Even

/-!
# Relative derivative of the normalized even product
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N8.Lower44
variable (C : Chart)

open Fourth

def bill (t : ℝ) :=
  (1/(t-C.r)+1/(t-C.s)+1/(t-C.h)+1/(t-C.l)) +
  (1/(t-C.α)+1/(t-C.i)+1/(t-C.k)+1/(t-C.n))

def discount (t : ℝ) :=
  2*(1/(t-C.x)+1/(t-C.y)) + (2*(1/(t-C.τ))+2*(1/(t-C.r)))

theorem even_rate {t : ℝ} (ht : C.outside t) :
    Rate t C.evenProduct (C.bill t) := by
  have hr := C.rc.trans (C.cd.trans (C.dh.trans ht.1))
  have hs := C.sd.trans (C.dh.trans ht.1)
  have hn := ht.2.trans C.δn
  have hl := ht.2.trans (C.δp.trans C.pl)
  have hk := C.ky.trans (C.yh.trans ht.1)
  have hi := C.iu.trans (C.uv.trans (C.vd.trans (C.dh.trans ht.1)))
  have hα := C.ατ.trans (C.τr.trans hr)
  exact ((((Rate.linear hr.ne').mul (Rate.linear hs.ne')).mul
      (Rate.linear ht.1.ne')).mul (Rate.linear hl.ne)).mul
    ((((Rate.linear hα.ne').mul (Rate.linear hi.ne')).mul
      (Rate.linear hk.ne')).mul (Rate.linear hn.ne))

private theorem linear {a t : ℝ} (h : a < t) :
    Rate t (fun u => u-a) (1/(t-a)) := by
  unfold Rate
  rw [mul_one_div,div_self (sub_pos.mpr h).ne']
  exact (hasDerivAt_id' t).sub_const a

theorem blade_rate {t : ℝ} (ht : C.h < t) :
    Rate t C.blade (C.discount t) := by
  have hr := linear (C.ry.trans (C.yh.trans ht))
  exact ((linear (C.xh.trans ht)).mul (linear (C.yh.trans ht))).square.mul
    ((linear (C.τh.trans ht)).square.mul hr.square)

def changeRate (t : ℝ) := C.evenQuote t*(C.bill t-C.discount t)

theorem change_rate {t : ℝ} (ht : C.outside t) :
    HasDerivAt C.evenQuote (C.changeRate t) t := by
  have hb := C.blade_pos ht.1
  have hr := C.even_rate ht
  have hd := C.blade_rate ht.1
  unfold Rate at hr hd
  convert! hr.div hd hb.ne' using 1
  unfold changeRate evenQuote
  field_simp

end
end SPR.N9.Pole44.Chart
