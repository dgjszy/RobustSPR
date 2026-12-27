import SPR.N8.Lower44.Sharp
import SPR.N8.Chord44.Excess
import SPR.N8.Bridge112.Data

/-!
# The two genuine projections of the same nine rows
-/

namespace SPR.N8.Bridge112

open Polynomial

noncomputable section

open General General.RadiusBound View Lower44

/-- The same nine positions, with a common column selection in both projections. -/
def Pattern (k : PhaseChart) (i j : ℕ) (e : Bool) (t a b u v x y m p : Fin k.rows) :=
  Chord44.Pattern k i j false t a b x y ∧
  Lower44.Pattern k i j false e t a u v x y m p

instance (k : PhaseChart) (i j : ℕ) (e : Bool) (t a b u v x y m p : Fin k.rows) :
    Decidable (Pattern k i j e t a b u v x y m p) := by
  unfold Pattern
  infer_instance

variable {K : Box 8} {W : Witness K} {e : Bool}
    {t a b u v x y m p : Fin W.chart.rows}
    (R : W.Regular) (h : Pattern W.chart W.left W.right e t a b u v x y m p)
    (N : Normal W false (place R h.2))

def pos : Positions := by
  let L := Chord44.placement W R h.1
  have hu := W.band_cmp false u 2
  have cu := h.2.2.2.2.2.2.2.2.1
  have su := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [cu,su] at hu
  refine ⟨L,W.atNode false u,(R.compare false u 1).1.mpr ?_,
    (R.compare false u 2).2.mpr ?_,hu.2.mpr (by decide),
    N.γ * -(H K false false).coeff 3,
    mul_pos N.gp (neg_pos.mpr (H_top K false W.stable false))⟩
  all_goals rw [cu]; decide

theorem direct_top (W : Witness K) :
    (E K false true).leadingCoeff = (E K false false).leadingCoeff := by
  have hd (e : Bool) := ((W.even_four false e).top (E_zero W.stable _ _)
    (W.band_pos _ _ _)).2
  have hg := congrArg (fun P : ℝ[X] => P.coeff 4) (even_gap K false)
  dsimp only at hg
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (show (ev false (evenWidth K)).natDegree < 4
    from Nat.lt_succ_of_le (evenWidth_degree K))] at hg
  rw [← hd,← hd]
  exact sub_eq_zero.mp hg

theorem lead : N.δ * (E K false true).leadingCoeff = 1 := by
  rw [direct_top W]
  apply mul_left_cancel₀ N.sp.ne'
  rw [← mul_assoc,N.lead,mul_one,Five.scale]

theorem read_e (z : ℝ) :
    (pos R h N).E z = (place R h.2).X z * trueE W false true z := by
  let L := pos R h N
  change L.E z = ((L.r-z)*(L.s-z)*(L.h-z)*(L.l-z))*quartic L.ρ L.f L.γ L.δ z
  unfold Positions.E Positions.A quartic
  ring

theorem read_h (z : ℝ) :
    (pos R h N).H z = N.γ * (H K false false).eval z := by
  rw [W.odd_factor]
  let L := pos R h N
  change L.g*(L.β-z)*(L.N-z)*(L.η-z) =
    N.γ*(-(H K false false).coeff 3*((L.η-z)*(L.β-z)*(L.N-z)))
  have hg : L.g = N.γ * -(H K false false).coeff 3 := rfl
  rw [hg]
  ring

theorem read_t (z : ℝ) : (pos R h N).T z = -(place R h.2).T z := by
  let L := pos R h N
  change L.T z = -(z*((L.c-z)*(L.d-z)*(L.j-z)))
  unfold Positions.T Positions.B
  ring

end
end SPR.N8.Bridge112
