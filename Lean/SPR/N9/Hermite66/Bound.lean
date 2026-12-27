import SPR.N9.Hermite66.Contact

/-!
# Two common-width bounds for the actual quintic quotient
-/
namespace SPR.N9.Hermite66
noncomputable section

open Polynomial
open SPR.N8.Middle (Width)
namespace Window
variable (L : Window)

/-- Both consequences of the two genuine double zeros. In particular, the
sign test uses the exact constant term of q and allows it to vanish. -/
theorem bound {q E : ℝ[X]} {r s l : ℝ}
    (hr : r ≤ L.u) (hs : s ≤ L.v) (hl : L.p ≤ l)
    (hE : Width E) (hd : q.natDegree ≤ 5)
    (ht : let K := L.upperSheet q (E*(X-C r)*(X-C s)) l
          K.eval L.m = 0 ∧ K.derivative.eval L.m = 0 ∧
          K.eval L.p = 0 ∧ K.derivative.eval L.p = 0) :
    L.bar q ≤ (l-L.v) * (L.p-L.h) / (L.p-L.v) *
      ((L.h-r)*(L.h-s)*E.eval L.h / (L.h*(L.h-L.u)^2*(L.h-L.v))) ∧
    (0 ≤ L.bar q → 7*(L.h-L.v) < 5*(L.p-L.v)) := by
  obtain ⟨hm,hm',hp,hp'⟩ := ht
  have fit := L.fits hd hm hm' hp hp'
  rw [L.bar_eq]
  exact ⟨L.upper hr hs hl hE fit,fun h => lt_of_not_ge fun hn =>
    h.not_gt (L.negative hr hs hl hE fit hn)⟩

end Window

end
end SPR.N9.Hermite66
