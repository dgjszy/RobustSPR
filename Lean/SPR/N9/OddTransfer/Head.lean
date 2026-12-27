import SPR.N9.SixthQuote.Physical

/-!
# The unshortened odd pair at the fifth mark

The true upper and lower odd quartics are used with their own gains.
An elementary product comparison keeps u in the fifth charge.
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

variable {D : Frame} (F : D.Fifth)

/-- Price after replacing the first two lower odd factors by the upper pair. -/
def directHead := (F.v - D.r) * (F.v - D.s) / ((F.v - D.c) * (F.v - D.η))

def oddDistance := F.u + F.lost - D.τ

def oddScale := F.directHead * ((F.v - D.i) / (F.v - F.u)) * F.oddDistance

theorem direct_pos : 0 < F.directHead :=
  div_pos (mul_pos (sub_pos.mpr (D.rs'.trans F.sv)) (sub_pos.mpr F.sv))
    (mul_pos (sub_pos.mpr F.cv) (sub_pos.mpr F.ev))

theorem distance_pos (b : F.Budget) : 0 < F.oddDistance := by
  unfold oddDistance
  linarith only [D.τi,F.iu,b.gain]

theorem early_pair (b : F.Budget) :
    (F.v - F.ε) * (F.v - F.ξ) < F.v * (F.v - D.η) := by
  have ht := D.αp.trans (D.ατ.trans (D.τη.trans F.ex))
  have he := mul_pos F.vp b.gain
  unfold lost at he
  linarith only [he,mul_neg_of_neg_of_pos F.e0 ht]

theorem discount (b : F.Budget) :
    F.directHead * ((D.τ - D.α) / D.τ) < F.head := by
  refine (mul_lt_mul_of_pos_left F.start_step F.direct_pos).trans ?_
  have h₀ := sub_pos.mpr (D.rs'.trans F.sv)
  have h₁ := sub_pos.mpr F.sv
  have h₂ := sub_pos.mpr F.av
  have h₃ := sub_pos.mpr F.cv
  have h₄ := sub_pos.mpr F.ev
  have h₅ := sub_pos.mpr (F.e0.trans F.vp)
  have h₆ := sub_pos.mpr F.ξv
  have h₇ := F.vp
  unfold directHead head
  field_simp
  exact F.early_pair b

theorem high_price (b : F.Budget) :
    F.oddScale * ((D.τ - D.α) / D.τ) < F.fifthCost := by
  have hx := div_pos (sub_pos.mpr (F.iu.trans F.uv)) (sub_pos.mpr F.uv)
  have hu := mul_lt_mul_of_pos_right (F.discount b) (mul_pos hx (F.distance_pos b))
  unfold oddScale fifthCost oddDistance at *
  convert hu using 1 <;> ring

theorem odd_paid (b : F.Budget) :
    F.oddScale * (D.h - F.v) * D.feeUnit < F.fifth := by
  have he := mul_lt_mul_of_pos_right (F.high_price b) (sub_pos.mpr F.vh)
  rw [show F.fifthCost * (D.h - F.v) = F.plain by unfold fifthCost plain; ring] at he
  refine lt_of_eq_of_lt ?_ ((mul_lt_mul_of_pos_right he D.bundle_pos).trans (F.plain_price b))
  unfold feeUnit
  ring

end
end SPR.N9.Twelve.Frame.Fifth
