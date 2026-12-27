import SPR.N8.Bounds445.Dual

/-!
# Preserving all bounds derived from an individual cubic sample
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

variable {S : Window445.Sample P} {p : ℕ} (hp : val p = S.β)

include h

theorem massUnit : Lo b.massUnit ((1+P.r)*P.G.t^2*P.G.J) :=
  ((Lo.one.add h.r).mul h.t.square).mul h.j

theorem pay : Hi b.pay (P.G.i*P.M) := h.I.mul h.M

include hp

theorem divisor : Lo (b.divisor p) (volume S) :=
  (((ptLo hp).square).mul (ptLo hp)).mul h.massUnit

theorem xUpper (V : Conditions P) : Hi (b.xUpper p) P.xp := by
  let c := val (cube (b.floor p))
  have hh := cubic₀ S V (nn _) (cube_one _) ((cube_le _).trans (h.floor hp).le)
  let x := max (2*P.xp-S.β*P.G.v) 0
  have hx : Hi (2*unit) x := by
    have he := mul_pos S.bp P.G.vp
    refine (Hi.one.times 2).to (le_max_right _ _) (max_le ?_ ?_)
    · push_cast
      linarith only [P.xp1,he]
    · positivity
  have he : x * volume S ≤ P.lam₀*P.G.U*(P.G.i*P.M)*(1-c)^3 := by
    unfold x
    rw [show P.lam₀*P.G.U*(P.G.i*P.M)*(1-c)^3 = P.lam₀*terms P c by unfold terms; ring,
      max_mul_of_nonneg _ _ (volumeP S).le,zero_mul]
    exact max_le hh (mul_nonneg P.lamp.le (termsN P c (cube_one _)))
  have ht := upper (((h.L.mul h.wide).mul h.pay).mul (deficit_hi (b.floor p)))
    (h.divisor hp) hx he
  exact (halfHi (((ptHi hp).mul h.speed).add ht)).to P.xnn
    (by linarith only [show 2*P.xp-S.β*P.G.v ≤ x from le_max_left _ _])

theorem lLower (V : Conditions P) : Lo (b.lLower p) P.lam₀ := by
  let a := down (sqL b.m) (unit-high p b.rel)
  let d := b.divisor p
  let c := val (cube (b.debit p))
  have hy : Hi (high p b.rel) S.Y := by
    rw [Window445.Sample.Y,Window445.Sample.R,mul_div_assoc]
    exact (ptHi hp).mul h.rel
  have ha : Lo a (val b.m^2*(1-S.Y)) :=
    (Lo.self b.m).square.mul (hy.comp S.Y1.le)
  have he := adjust₀ S h.m.le (nn _) ha.le
  have hh := dual₁ S V (nn _) (cube_one _) ((cube_le _).trans (h.debit hp).le)
    (nn a) (nn d) (h.divisor hp).le he
  have ht := ((h.late V).mul ((Hi.self b.m).add h.wide)).mul (Hi.self d)
  have hw := (((Hi.self a).mul h.wide).mul h.pay).mul (deficit_hi (b.debit p))
  exact lower ((Lo.self a).mul (Lo.self d)) (ht.add hw) P.lamp.le
    (hh.trans_eq (by change _ = P.lam₀*(_+val a*P.G.U*(P.G.i*P.M)*(1-c)^3)
                     unfold terms
                     ring))

end Fits

end
end SPR.N8.Bounds445
