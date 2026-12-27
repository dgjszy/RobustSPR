import SPR.N9.SingleLate.Rise

/-!
# Use both early charges in the update for I
-/

noncomputable section
namespace SPR.N9.SingleLate
open SingleScale (Layout)
open SingleCalc Dyadic WindowProof SingleEnclosure
variable {t : Layout} {v : State} {f : Early} {p : Volume} {w : Fourth}

def secondCost (v : State) (f : Early) (w : Fourth) (p : Volume) :=
  mulD (pre f.c v.e (f.b - w.R)) (riseD v f p)

def secondLimit (f : Early) (w : Fourth) :=
  2 * mulU (post w.Q f.G (f.G - f.a)) (compU f.g f.n)

theorem second_I (u : Laws t) (a : Fits v t) (h : First f t) (e : Second w t)
    (b : Late p t) :
    t.I ≤ val (WindowCalc.cap (secondLimit f w) (secondCost v f w p)) := by
  apply guarded t.I1.le
  have hc : val (secondCost v f w p) ≤ t.c * t.η * (t.b - t.r) * t.rise :=
    prod_lower (prod_lower (prod_lower h.c a.e) (diff_lower h.b e.R t.rb.le)) (rise_le a h b)
  have hx : t.s * t.N < 1 := by
    rw [Layout.N,mul_one_div]
    exact (div_lt_one t.np).mpr (t.sx.trans t.xn)
  have hf := sub_pos.mpr (t.ab.trans t.bs)
  have hh := prod_upper (prod_upper e.Q h.G t.sp.le) (diff_upper h.G h.a) hf.le
  have ht := prod_upper hh (diff_upper unit.ge (prod_lower h.g h.n)) (sub_pos.mpr hx).le
  refine (mul_le_mul_of_nonneg_left hc t.Ip.le).trans ?_
  rw [secondLimit,twice,post,compU]
  linarith only [u.outer.second_charge,ht]

structure Fees (y : Charges) (t : Layout) : Prop where
  I : t.I ≤ val y.I
  Iu : val y.I ≤ 1
  h : val y.h ≤ t.H
  premium : val y.premium ≤ t.premium

theorem fees (u : Laws t) (a : Fits v t) (h : First f t) (e : Second w t)
    (b : Late p t) : Fees (charges v f w p) t := by
  have h₁ := guarded t.I1.le ((price_I u a h e b).le.trans e.mass)
  have h₂ := second_I u a h e b
  refine ⟨upper_lo (upper_lo h.I h₁) h₂,?_,charges_H u a h b w,charges_premium u a h b w⟩
  exact (left _ _).trans ((left _ _).trans h.Iu)

theorem pass_charges (u : Laws t) (a : Fits v t) (h : First f t) (e : Second w t)
    (b : Late p t) : passCharges v w (charges v f w p) = true := by
  rw [passCharges,Bool.and_eq_true]
  exact ⟨strict ((prod_lower a.i le_rfl).trans_lt (price_I u a h e b)) e.mass,
    fit a.i (fees u a h e b).I⟩

end SPR.N9.SingleLate
end
