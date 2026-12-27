import SPR.N9.Angle115.Six

/-!
# Keeping the first true even root inside a secant

The polynomial part of (t - ρ) times the rational function has quadratic
coefficient -1. Its secant defect can be read using just the two residues.
-/
namespace SPR.N9.TwoSides
noncomputable section

def defect (a b t x y z : ℝ) := (b - a) * z - (b - t) * x - (t - a) * y

private theorem poly (a b t ρ C : ℝ) :
    defect a b t ((a - ρ) * (C - a)) ((b - ρ) * (C - b)) ((t - ρ) * (C - t)) =
      (b - a) * (t - a) * (b - t) := by
  unfold defect
  ring

private theorem early {o a b t : ℝ} (ha : o < a) (hb : o < b) (ht : o < t)
    (ρ R : ℝ) :
    defect a b t ((a - ρ) * (R / (a - o))) ((b - ρ) * (R / (b - o))) ((t - ρ) * (R / (t - o))) =
      (b - a) * (t - a) * (b - t) * (R / ((a - o) * (b - o)) * ((ρ - o) / (t - o))) := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hb
  have h₃ := sub_pos.mpr ht
  unfold defect
  field_simp
  ring

private theorem late {c a b t : ℝ} (ha : a < c) (hb : b < c) (ht : t < c)
    (ρ R : ℝ) :
    defect a b t ((a - ρ) * (R / (c - a))) ((b - ρ) * (R / (c - b))) ((t - ρ) * (R / (c - t))) =
      -(b - a) * (t - a) * (b - t) * (R / ((c - a) * (c - b)) * ((c - ρ) / (c - t))) := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hb
  have h₃ := sub_pos.mpr ht
  unfold defect
  field_simp
  ring

def head (ρ C o c R H t : ℝ) := (t - ρ) * (C - t - R / (t - o) + H / (c - t))

theorem split {o a b t c : ℝ} (ha : o < a) (hl : a < t) (hr : t < b) (hb : b < c)
    (ρ C R H : ℝ) :
    let B := head ρ C o c R H
    defect a b t (B a) (B b) (B t) = (b - a) * (t - a) * (b - t) *
      (1 - R / ((a - o) * (b - o)) * ((ρ - o) / (t - o)) -
        H / ((c - a) * (c - b)) * ((c - ρ) / (c - t))) := by
  dsimp only [head]
  have e := early ha (ha.trans (hl.trans hr)) (ha.trans hl) ρ R
  have f := late ((hl.trans hr).trans hb) hb (hr.trans hb) ρ H
  have g := poly a b t ρ C
  unfold defect at *
  linear_combination g - e + f

end
end SPR.N9.TwoSides
