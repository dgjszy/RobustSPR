import SPR.N8.TailPeak.Probe
import SPR.N8.TailPeak.Monomials

/-!
# Replacing each linear factor by its shifted value
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

def zed (Z : ℝ) := (Z-1)/Z

theorem evenShift (Z : ℝ) (hz : P.p₀ < Z) (i : Fin 5) :
    P.even i (P.earlier Z) = P.even i P.t*
      (((Z - P.R) / Z) * ((Z - P.H) / Z) * ((Z - P.p₀) / Z) * ((Z + P.ℓ) / Z) * zed Z ^ i.val) := by
  unfold Frame.even
  rw [P.shifted Z hz P.rt.ne,P.shifted Z hz P.st.ne,P.shifted Z hz P.ht.ne,
    P.late Z hz,P.center Z hz,mul_pow]
  unfold R H p₀ zed
  ring

theorem mainShift (Z : ℝ) (hz : P.p₀ < Z) :
    P.S P.L (P.earlier Z) = P.S P.L P.t*
      (((Z - P.B) / Z) ^ 2 * ((Z - P.A) / Z) ^ 2 * ((Z - P.J) / Z) ^ 2 *
        (P.L.val (P.earlier Z) / P.L.val P.t)) := by
  have := P.lp
  unfold Layout.S Layout.V Layout.R
  rw [P.shifted Z hz P.xt.ne,P.shifted Z hz P.yt.ne,P.shifted Z hz P.τt.ne]
  unfold B A J
  field_simp

end Point

end
end SPR.N8.TailPeak
