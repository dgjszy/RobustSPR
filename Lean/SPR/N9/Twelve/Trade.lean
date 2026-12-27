import SPR.N9.Twelve.Ray

/-!
# Eight paid factors at a single last root
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound
variable (D : Frame)

def paid (t : ℝ) :=
  ((t-D.c)*(t-D.π))*((t-D.d)*(t-D.γ))*((t-D.j)*(t-D.δ))*((t-D.ρ)*(t-D.η))

def bill (t : ℝ) :=
  ((t-D.b)*(t-D.b))*((t-D.i)*(t-D.k))*((t-D.m)*(t-D.m))*((t-D.a)*(t-D.a))

theorem cheaper {t : ℝ} (ht : D.δ < t) : 0 < D.paid t ∧ D.paid t < D.bill t := by
  have hm := D.mj.trans (D.jδ.trans ht)
  have hη := D.ρη.trans (D.ηb.trans (D.bc.trans (D.cπ.trans (D.πi.trans (D.id'.trans
    (D.dx.trans (D.xβ.trans (D.βk.trans (D.kz.trans (D.zm.trans hm))))))))))
  have hg := D.γν.trans (D.νδ.trans ht)
  have hc := D.cπ.trans (D.πi.trans (D.id'.trans
    (D.dx.trans (D.xβ.trans (D.βk.trans (D.kγ.trans hg))))))
  have hπ := D.πi.trans (D.id'.trans (D.dx.trans (D.xβ.trans
    (D.βk.trans (D.kγ.trans hg)))))
  have hd := D.dx.trans (D.xβ.trans (D.βk.trans (D.kγ.trans hg)))
  have both {x y z w : ℝ} (h : x < y) (k : z < w) (hx : 0 < x) (hz : 0 < z) :
      x*z < y*w := (mul_lt_mul_of_pos_right h hz).trans
        (mul_lt_mul_of_pos_left k (hx.trans h))
  have hh {a b c d : ℝ} (ha : a < c) (hb : b < d) (hc : c < t) (hd : d < t) :
      0 < (t-c)*(t-d) ∧ (t-c)*(t-d) < (t-a)*(t-b) :=
    ⟨mul_pos (sub_pos.mpr hc) (sub_pos.mpr hd),
      both (sub_lt_sub_left ha t) (sub_lt_sub_left hb t)
        (sub_pos.mpr hc) (sub_pos.mpr hd)⟩
  have h := hh D.bc (D.bc.trans D.cπ) hc hπ
  have i := hh D.id' D.kγ hd hg
  have j := hh D.mj (D.mj.trans D.jδ) (D.jδ.trans ht) ht
  have a := hh D.aρ (D.aρ.trans D.ρη) hη (D.ηb.trans (D.bc.trans hc))
  have join {x y z w : ℝ} (h : 0 < x ∧ x < y) (k : 0 < z ∧ z < w) :
      0 < x*z ∧ x*z < y*w :=
    ⟨mul_pos h.1 k.1,both h.2 k.2 h.1 k.1⟩
  exact join (join (join h i) j) a

end
end SPR.N9.Twelve.Frame
