import SPR.N9.Angle115.Equal

/-!
# Two positive partial fractions and an arbitrary choice of origin
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

def shortFrom (o t : ℝ) := (t-D.r)*(D.s-t)*(D.π-t)/((t-o)*(D.c-t))

def zeroShare (o : ℝ) :=
  (D.r-o)*(D.s-o)*(D.π-o)/((D.c-o)*(D.a-o)*(D.b-o))

def poleShare (o : ℝ) :=
  (D.c-D.r)*(D.s-D.c)*(D.π-D.c)/((D.c-o)*(D.c-D.a)*(D.c-D.b))

theorem short_split {o t : ℝ} (ho : o < t) (ht : t < D.c) :
    D.shortFrom o t = D.r+D.s+D.π-D.c-o-t -
      (D.r-o)*(D.s-o)*(D.π-o)/((D.c-o)*(t-o)) +
      (D.c-D.r)*(D.s-D.c)*(D.π-D.c)/((D.c-o)*(D.c-t)) := by
  have h₁ := sub_pos.mpr ho
  have h₂ := sub_pos.mpr ht
  have h₃ := sub_pos.mpr (ho.trans ht)
  unfold shortFrom
  field_simp
  ring

theorem cap_eq {o : ℝ} (ho : o < D.a) :
    D.shortFrom o D.a - D.shortFrom o D.b =
      (D.b-D.a)*(1-D.zeroShare o-D.poleShare o) := by
  rw [D.short_split ho (D.ab'.trans D.bc),D.short_split (ho.trans D.ab') D.bc]
  have h₁ := sub_pos.mpr ho
  have h₂ := sub_pos.mpr (ho.trans D.ab')
  have h₃ := sub_pos.mpr (ho.trans (D.ab'.trans D.bc))
  have h₄ := sub_pos.mpr (D.ab'.trans D.bc)
  have h₅ := sub_pos.mpr D.bc
  unfold zeroShare poleShare
  field_simp
  ring

end
end SPR.N9.Twelve.Frame
