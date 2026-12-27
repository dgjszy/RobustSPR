import SPR.N9.SingleEnclosure.Harmonic
import SPR.N9.SingleEnclosure.Rules

/-!
# Outward rounding of the common root c
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleCalc SingleScale Dyadic WindowProof
variable {t : Layout} {v : State} {a A : ℕ}

theorem small_span (f : Fits v t) : val (mulD v.s v.d) ≤ span t :=
  prod_lower f.s (diff_lower unit.le f.E t.ew.le)

theorem small_c (f : Fits v t) (ha : val a ≤ t.a) :
    val (inc (mulU (scale - a) (mulU v.S (scale - v.e)))
      (mulD (scale - a) (scale + v.u) + mulD v.S (scale - v.e))) ≤ t.c := by
  apply SingleBill.inc_le t.cp.le
  have hx := diff_upper unit.ge ha
  have he := diff_upper unit.ge f.e
  have hy := prod_upper f.S he (sub_pos.mpr t.ew).le
  have hz := addL unit.le f.u
  have hh := larger t hx hy hz
  have hc := addL (mul_lower (scale - a) (scale + v.u)) ((mul_lower _ _).trans
    (mul_upper v.S (scale - v.e)))
  exact (mul_le_mul_of_nonneg_left hc (sub_pos.mpr t.cw).le).trans
    (hh.trans (mul_upper _ _))

theorem big_c (f : Fits v t) (ha : t.a ≤ val A) :
    t.c ≤ val (scale - divD (mulD (scale - A) (mulD v.s v.d))
      (mulU (scale - A) (scale + v.U) + mulU v.s v.d)) := by
  have hx := diff_lower unit.le ha t.aw.le
  have hy := small_span f
  have hz := addU unit.ge f.U
  have hc := addU (mul_upper (scale - A) (scale + v.U))
    ((mul_lower _ _).trans (mul_upper v.s v.d))
  have hh := smaller t (nn _) (nn _) hx hy hz
  have hd := down (sub_pos.mpr t.cw).le
    ((mul_lower _ _).trans (hh.trans (mul_le_mul_of_nonneg_left hc (sub_pos.mpr t.cw).le)))
  have hf := diff_upper unit.ge hd
  rwa [sub_sub_cancel] at hf

end SPR.N9.SingleEnclosure
end
