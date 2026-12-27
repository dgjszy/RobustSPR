import SPR.N9.Bend.Floor

/-!
# Both simultaneous root comparisons and all five scalar costs
-/

namespace SPR.N9.Bend

noncomputable section


/-- A scalar problem on the physical descending coordinates, (1639) and (1640).
The cut orders Z,H,G,B,F,D,1,X,C,E. The two marks U,b are recorded separately. -/
structure Five (T : Cut) (b U : ℝ) : Prop where
  pos : 0 < T.Z
  XU : T.X < U
  UC : U < T.C
  Cb : T.C < b
  bE : b < T.E
  third : U * (U - T.H) ^ 2 * (T.E - U) * (T.X + 1 - T.X / T.E) <
    (T.C - U) * (U - T.D) * (U - T.Z) ^ 2 * T.E
  second : (b - 1) * (b - T.X) * b * (b - T.H) ^ 2 <
    (b - T.C) * (b - T.D) * (b - T.Z) ^ 2 * (b - T.B)
  inverse : 1 / T.X - 1 / T.E < 1 / T.B - 1
  first : (1 - T.D) * (1 - T.Z) < (1 - T.B) * (1 - T.H)
  last : (T.H - T.Z) * (1 / (T.E - T.B) + (T.C - T.X) / ((T.X - T.B) * (T.C - T.H))) < 1

namespace Fan

variable (L : Fan)

theorem to_five (hs : L.short) (ha : 0 < L.A₂) : Five L.cut L.b₀ L.U := by
  have ht := L.compare_prices ha
  exact ⟨L.rising_Y (L.ab.trans L.bZ),L.XU,L.Uc,L.descending L.ab L.bc,
    L.descending L.aη L.ηb,L.first_floor hs,L.second_floor hs,L.inverse_cost,ht.1,ht.2⟩

open Ratio Polynomial

/-- The root product must be large or the five scalar comparisons must all hold. -/
theorem alternative {R : ℝ[X]} (hR : Peel L.P R L.a L.b L.w) (hn : ¬ L.exceeds R) :
    (1 - L.D₀) * (L.X₀ - L.D₀) < (L.S₀ - L.D₀) * (L.P₀ - L.D₀) ∨ Five L.cut L.b₀ L.U := by
  by_cases h : L.short
  · exact .inr (L.to_five h (L.rising hR (le_of_not_gt ((L.strict_test hR).not.mpr hn))).2.1)
  exact .inl (lt_of_not_ge h)

end Fan

end
end SPR.N9.Bend

