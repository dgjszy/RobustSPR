import SPR.N9.Bands.Double

/-!
# The five degree bounds in terms of band crossings alone

For the even-axis comparison we join each band to the following gap,
and for the odd-axis comparison to the preceding gap. For the joint
comparison we join each even band to the next odd band. In all three
proofs the result is four strictly ordered interiors.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss Bands

namespace Pattern

/-- Four indices, without a natural-number division at evaluation time. -/
def sumFour (g : Fin 4 → ℕ) : ℕ := g 0 + g 1 + g 2 + g 3

variable (d : Pattern)

def sideCount (odd v : Bool) : ℕ :=
  sumFour fun k ↦ (d.extraBand odd v k).toNat + (d.extraGap odd v k).toNat

def jointCount : ℕ :=
  sumFour fun k ↦ (d.reversal false k).toNat + (d.reversal true k).toNat

/-- The right side is four except in the double-end chart. -/
def limit : ℕ := if d.chart = .both then 3 else 4

def passes : Prop :=
  d.sideCount false false ≤ d.limit ∧ d.sideCount false true ≤ d.limit ∧
    d.sideCount true false ≤ d.limit ∧ d.sideCount true true ≤ d.limit ∧
      d.jointCount ≤ d.limit

instance : Decidable d.passes := by unfold passes; infer_instance

theorem limit_of_degree {u : ℕ} (h : 2 * u + d.chart.zero.toNat + d.chart.top.toNat ≤ 9) :
    u ≤ d.limit := by
  unfold limit
  split
  · next he =>
      rw [he] at h
      change 2 * u + 1 + 1 ≤ 9 at h
      omega
  · omega

end Pattern

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Realization

variable (R : Realization K b d)

include R

theorem even_limit (v : Bool) : d.sideCount false v ≤ d.limit := by
  obtain ⟨F⟩ := fence R
  have hc (i : Fin 4) := (R.side_band false v i).join (R.even_gap_count F v i)
    (lt_hi R.ref false i).le (right_gt F i).le
  have hw := Count.budget (side_ne R.ref false v)
    (fun i ↦ (lo_pos R.ref.stable false i).le)
    (fun _ _ h ↦ right_before R.ref.stable F.y h) hc
    d.chart.zero (fun h ↦ side_zero K (R.missing_zero.mp h) _ _)
  have hd := side_degree R.ref false v R.missing_top.mp
  rw [Fin.sum_univ_four] at hw
  apply d.limit_of_degree
  dsimp only [Pattern.sideCount,Pattern.sumFour]
  omega

theorem odd_limit (v : Bool) : d.sideCount true v ≤ d.limit := by
  have hc (i : Fin 4) := (R.odd_gap_count v i).join (R.side_band true v i)
    (left_lt R.ref.stable i).le (lt_hi R.ref true i).le
  have hw := Count.budget (side_ne R.ref true v)
    (left_nonneg R.ref.stable) (fun _ _ h ↦ left_after R.ref.stable h) hc
    d.chart.zero (fun h ↦ side_zero K (R.missing_zero.mp h) _ _)
  have hd := side_degree R.ref true v R.missing_top.mp
  rw [Fin.sum_univ_four] at hw
  apply d.limit_of_degree
  dsimp only [Pattern.sideCount,Pattern.sumFour]
  omega

theorem joint_limit : d.jointCount ≤ d.limit := by
  have hc (i : Fin 4) :
      Count (joint K b) (lo R.ref.stable false i) (hi R.ref.stable true i)
        (1 + 2 * (d.reversal false i).toNat + (1 + 2 * (d.reversal true i).toNat)) := by
    have hmid : hi R.ref.stable false i < lo R.ref.stable true i :=
      before_odd R.ref.stable _ _ (le_refl i)
    have h₀ := lt_hi R.ref false i
    have h₁ := lt_hi R.ref true i
    have ht := (R.joint_band false i).join Count.zero h₀.le hmid.le
    exact ht.join (R.joint_band true i) (h₀.trans hmid).le h₁.le
  have hw := Count.budget (joint_ne R.ref)
    (fun i ↦ (lo_pos R.ref.stable false i).le)
    (fun _ _ h ↦ (before_even R.ref.stable _ _ h).le) hc
    d.chart.zero (fun h ↦ joint_zero K (R.missing_zero.mp h))
  have hd := joint_degree R.ref R.missing_top.mp
  rw [Fin.sum_univ_four] at hw
  apply d.limit_of_degree
  dsimp only [Pattern.jointCount,Pattern.sumFour]
  omega

/-- All five inequalities on the same ordered rows, with no root-layout test. -/
theorem passes : d.passes :=
  ⟨R.even_limit false,R.even_limit true,R.odd_limit false,R.odd_limit true,R.joint_limit⟩

end Realization
end SPR.N9

