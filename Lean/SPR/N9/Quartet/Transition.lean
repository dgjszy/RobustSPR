import SPR.N9.Quartet.Readings

/-!
# Derivative gained by changing corners at the first of two sixth-band pins
-/
namespace SPR.N9.Quartet
noncomputable section

open Polynomial Bands Ratio Normal Filter Topology
open SPR.N8.Fourth (Rate)

namespace Frame

variable (L : Frame) [L.Active]

/-- The correction S − Q after division by the density. -/
def extra (t : ℝ) := -(L.T t * L.W.eval t) / L.density t

def boost := (1 / L.m + 1 / (L.m - L.c) + 1 / (L.m - L.d) +
    1 / (L.m - L.j) - 1 / (L.z - L.m) + L.degreeMean / L.m) - Plot.divRate L

theorem extra_rate (hj : L.j < L.m) : Rate L.m L.extra L.boost := by
  have hz := (L.mp.trans L.pl).trans L.lz
  have hd : Rate L.m L.density (Plot.divRate L) :=
    (((rise (L.rv.trans L.vm)).mul (rise (L.sv.trans L.vm))).mul (third (unit L.mpos))).mul
      (down (L.mp.trans L.pl))
  have ht := ((((unit L.mpos).mul (rise (L.cv.trans L.vm))).mul
    (rise (L.dj.trans hj))).mul (rise hj)).mul (down hz)
  have h := divide (ht.mul (L.price L.mpos)) hd (L.density_pos L.vm (L.mp.trans L.pl))
  have he : L.extra = fun t =>
      t * (t - L.c) * (t - L.d) * (t - L.j) * (L.z - t) * L.W.eval t / L.density t := by
    funext t
    unfold extra T
    ring
  rw [he,boost,sub_eq_add_neg _ (1 / (L.z - L.m))]
  exact h

theorem boost_low (hj : L.j < L.m) :
    L.height L.m - L.K / L.m < L.boost := by
  have h₁ := one_div_lt_one_div_of_lt (sub_pos.mpr (L.cv.trans L.vm))
    (sub_lt_sub_left L.rc L.m)
  have h₂ := one_div_lt_one_div_of_lt (sub_pos.mpr (L.dj.trans hj))
    (sub_lt_sub_left (L.sv.trans L.vd) L.m)
  have h₃ := one_div_lt_one_div_of_lt (sub_pos.mpr hj) (sub_lt_sub_left L.hj L.m)
  have h₄ := one_div_lt_one_div_of_lt (sub_pos.mpr (L.mp.trans L.pl))
    (sub_lt_sub_right L.lz L.m)
  rw [K,sub_div]
  unfold boost Plot.divRate height
  linarith only [h₁,h₂,h₃,h₄,show 2 / L.m = 2 * (1 / L.m) by ring]

theorem difference_rate {g : ℝ → ℝ} {a : ℝ}
    (he : ∀ z, L.v < z → z < L.l → L.density z * g z = L.S.eval z)
    (hf : HasDerivAt g a L.m) (hj : L.j < L.m) (hz : (L.D.Q true true).eval L.m = 0) :
    a = L.f L.m * L.rate L.m + (g L.m - L.f L.m) * L.boost := by
  have ht := L.extra_rate hj
  unfold Rate at ht
  have h (z : ℝ) (hv : L.v < z) (hl : z < L.l) :
      L.density z * (g z - L.extra z) = (L.D.Q false true).eval z := by
    rw [mul_sub,he z hv hl,extra,mul_div_cancel₀ _ (L.density_pos hv hl).ne',sub_neg_eq_add]
    exact (L.gap z).symm
  obtain ⟨hv,hd⟩ := L.equal L.vm (L.mp.trans L.pl) hz h (hf.sub ht) (L.f_rate L.hm)
  change g L.m - L.extra L.m = L.f L.m at hv
  change a - L.extra L.m * L.boost = L.f L.m * L.rate L.m at hd
  rw [show g L.m - L.f L.m = L.extra L.m by linarith only [hv]]
  exact eq_add_of_sub_eq hd

end Frame

end
end SPR.N9.Quartet
