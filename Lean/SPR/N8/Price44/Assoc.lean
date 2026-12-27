import SPR.N8.Price44.Joint

/-!
# Reassociation of unsigned cell arithmetic
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

theorem assoc (a b c : Fr) : a * b / c = a * (b / c) := by
  change Fr.mk (a.n*b.n*c.d) (a.d*b.d*c.n) = Fr.mk (a.n*(b.n*c.d)) (a.d*(b.d*c.n))
  rw [mul_assoc,mul_assoc]

theorem geom (a b : Fr) : 1 + a * b = 1 + b * a := by
  have he : a*b = b*a := by
    change Fr.mk (a.n*b.n) (a.d*b.d) = Fr.mk (b.n*a.n) (b.d*a.d)
    rw [mul_comm a.n,mul_comm a.d]
  rw [he]

theorem tight {a b : Fr} {x y : ℝ} (hh : Hi a x) (hk : Lo b y) :
    Hi (a / (1 + b * a)) (x / (1 + y * x)) := rise hh l1 hk
      (by have := hh.nn; have := hk.nn; positivity)

end Test

end
end SPR.N8.Price44
