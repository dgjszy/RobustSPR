import SPR.N9.SingleLate.Charges

/-!
# All components of the same joint price

The floors A and B refer to different multiples of the same paid
quantity. Only A can use cancellation against V−X.
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
structure Priced (q : Quote) (t : Layout) : Prop where
  first : val q.first ≤ t.fifthPrice
  second : val q.second * (1 - t.Z) ≤ t.fifthPrice
  a : val q.a ≤ t.xFee
  b : val q.b ≤ t.baseFee
  z : val q.z ≤ t.Z
  extra : val q.extra ≤ t.D - t.X
  prod : val q.prod ≤ SingleRatio.unitCost t
  room : t.roomRate ≤ val q.room
  room1 : val q.room ≤ 1

variable {v : State} {f : Early} {w : Fourth} {l : Ceiling} {p : Volume} {y : Charges}
variable {t : Layout} {i : ℕ}

theorem priced (u : Laws t) (a : Fits v t) (h : First f t) (e : Second w t)
    (c : Third l t) (b : Late p t) (k : Fees y t) (hi : val i ≤ t.I) :
    Priced (quote v f w l p y i) t := by
  have hf := SingleRatio.cross_le a.x h.G e.R h.c c.T c.rat
  have hw := SingleRatio.weight_le a.x h.X h.G e.R h.c a.e
  have hp := prod_lower k.premium hw
  have ha := SingleRatio.first_late hp a.x hi c.T
  have hh := SingleRatio.late_again k.premium hi h.X h.g e.R h.c a.e a.x
  have hb := SingleRatio.base_late hp hi h.X
  have hr := prod_upper (diff_upper unit.ge k.h)
    (diff_upper unit.ge b.K) (sub_pos.mpr (K1 t)).le
  refine ⟨SingleRatio.first_bid hf a.i c.T (d_le a) c.den,
    SingleRatio.last_bid hf a.i c.k b.m c.den,lower_hi ha hh,hb,?_,
    SingleRatio.extra_le u.budget hp b.z hi h.X e.mass,hp,
    upper_lo (t.room_le.trans unit.ge) hr,?_⟩
  · exact lower_hi b.z (SingleRatio.reserve_le u.budget u.outer e.mass hb)
  exact (left _ _).trans unit.le

theorem price_strict {q : Quote} (u : Laws t) (p : Priced q t) :
    val (strike q) < t.μ :=
  u.budget.strike q p.a p.b p.room1 p.room p.z p.first p.second

end SPR.N9.SingleLate
end
