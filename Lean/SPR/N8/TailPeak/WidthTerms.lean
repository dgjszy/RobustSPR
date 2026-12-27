import SPR.N8.TailPeak.Coordinates
import SPR.N8.TailPeak.Monomials

/-!
# Relative derivatives of individual width terms
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

def pace (m : ℝ) := P.p₀-m-P.gap-P.ℓ
def bend (m : ℝ) := (P.pace m)^2-(P.R^2+P.H^2+P.p₀^2+P.ℓ^2-P.C^2-P.I^2-m)

theorem finalLine : Log P.t (fun x => P.l - x) (-P.ℓ) (P.ℓ ^ 2) := by
  have h := (Log.line P.tl.ne').times (-1)
  rw [show (fun x => -1*(x-P.l)) = (fun x => P.l-x) by funext; ring,
    ← neg_sub P.l P.t, div_neg,neg_sq] at h
  exact h

theorem evenInfo (i : Fin 5) :
    Relative P.t P.first P.second (P.even i)
      (P.even i P.t * P.pace (4 - i.val)) (P.even i P.t * P.bend (4 - i.val)) := by
  have h := ((((Log.line P.rt.ne).mul (Log.line P.st.ne)).mul (Log.line P.ht.ne)).mul
    P.finalLine).mul (Log.power P.pos i)
  apply Relative.of_log (h.times (P.δ*P.E.coeff i))
  · unfold first pace p₀ gap I C R H
    ring
  · unfold bend second R H p₀ C I
    ring

theorem oddInfo (i : Fin 5) :
    Relative P.t P.first P.second (P.odd i)
      (P.odd i P.t * (P.G - (4 - i.val)))
      (P.odd i P.t * ((4 - i.val) * (5 - i.val - 2 * P.G))) := by
  have h := (((Log.line P.ct.ne).mul (Log.line P.dt.ne)).mul
    (Log.line P.jt.ne)).mul (Log.power P.pos i)
  apply Relative.of_log (h.times (P.γ*P.D.coeff i))
  · unfold first C I G
    ring
  · unfold second C I G
    ring

end Point

end
end SPR.N8.TailPeak
