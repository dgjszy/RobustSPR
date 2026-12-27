import SPR.N9.Bend.Five
import SPR.N9.Bend.Classify

/-!
# Necessary conditions from the same box after the negative direction has been fixed
-/

namespace SPR.N9.Bend

noncomputable section


open Normal Ratio Polynomial SPR.General

/-- A single cubic residual, its two positive readings and the simultaneous bounds.
The fourth contact is only required on the four non-palindromic negative words. -/
structure Result (L : Fan) (p : Bool) (R : ℝ[X]) : Prop where
  peel : Peel L.P R L.a L.b L.w
  left : 0 < R.eval L.f
  right : 0 < R.eval L.g
  first : L.firstTest
  third : (L.U - L.S₀) * (L.U - L.P₀) * L.priceU * L.H.eval L.a <
    L.offerU * (L.U - L.X₀) * (L.U - 1) * L.H₁.eval L.a
  root : (L.cut.C - L.cut.X) * L.cut.E < L.Y L.s * (L.cut.E - L.cut.X)
  odd : L.core L.A * (L.h - L.A) ^ 2 * L.ξ ^ 4 < L.core L.ξ * (L.h - L.ξ) ^ 2 * L.A ^ 4
  earlier : L.charge * L.H₁.eval L.a < L.E₀ * L.H.eval L.a
  inverse : 1 / L.cut.X - 1 / L.cut.E < 1 / L.cut.B - 1
  fourth : p → Nonempty (Pin L.D 5 true) ∧ L.jump R < 0 ∧ ¬ L.exceeds R
  costs : ¬ L.exceeds R → 0 < L.A₁ ∧ 0 < L.A₂ ∧ 0 < L.A₃ ∧ L.prices ∧
    (L.short → Five L.cut L.b₀ L.U)

theorem Fan.result (L : Fan) {p : Bool} (h : p → Nonempty (Pin L.D 5 true)) :
    ∃ R, Result L p R := by
  obtain ⟨R,hR⟩ := L.peel
  refine ⟨R,hR,hR.pos L.Pf,hR.pos L.Pg,L.full_cost,L.reading,L.first_root,L.true_root,
    L.charge_lt,L.inverse_cost,?_,?_⟩
  · intro hp
    obtain ⟨y⟩ := h hp
    have hy := L.falling hR y
    exact ⟨⟨y⟩,hy,fun hc => hy.not_ge ((L.strict_test hR).mpr hc).le⟩
  intro hn
  obtain ⟨h₁,h₂,h₃⟩ := L.rising hR (le_of_not_gt ((L.strict_test hR).not.mpr hn))
  exact ⟨h₁,h₂,h₃,L.compare_prices h₂,fun hs => L.to_five hs h₂⟩

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

/-- The generating box and the weak numerator are the ones in the realization. -/
def Evidence (R : Realization K b d) : Prop :=
  d.chart = .negative → ∃ (L : Fan) (q : ℝ[X]),
    (L.D = raw R ∨ L.D = (raw R).flip) ∧ Result L (four d) q

theorem extract (R : Realization K b d) : Evidence R := by
  intro hc
  obtain ⟨L,he,hp⟩ := orientation R hc
  obtain ⟨q,hq⟩ := L.result hp
  exact ⟨L,q,he,hq⟩

/-- The only additional statement needed here to remove the four non-palindromic
negative patterns is the strict cubic comparison (1689). -/
theorem reduction (R : Realization K b d) (hc : d.chart = .negative) (hd : four d) :
    ∃ (L : Fan) (q : ℝ[X]), (L.D = raw R ∨ L.D = (raw R).flip) ∧
      Result L (four d) q ∧ L.jump q < 0 ∧ 0 < L.A₂ ∧
      ((1 - L.D₀) * (L.X₀ - L.D₀) < (L.S₀ - L.D₀) * (L.P₀ - L.D₀) ∨ Five L.cut L.b₀ L.U) := by
  obtain ⟨L,q,he,hq⟩ := extract R hc
  obtain ⟨_,hj,hn⟩ := hq.fourth hd
  exact ⟨L,q,he,hq,hj,(hq.costs hn).2.1,L.alternative hq.peel hn⟩

theorem criterion :
    ¬ SPR.General.P 9 ↔ ∃ J : Box 9, (∀ j, J.lower j < J.upper j) ∧
      ∃ (f : ℝ[X]) (p : Pattern), p ∈ Beam.exclusion.remaining ∧
        ∃ R : Realization J f p, Evidence R := by
  rw [Beam.exclusion.global_iff]
  constructor
  · rintro ⟨J,hw,f,p,hp,⟨R⟩⟩
    exact ⟨J,hw,f,p,hp,R,extract R⟩
  rintro ⟨J,hw,f,p,hp,R,_⟩
  exact ⟨J,hw,f,p,hp,⟨R⟩⟩

end
end SPR.N9.Bend

