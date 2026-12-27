import SPR.N8.Comparison.Far

/-!
# The common rational model before choosing the price
-/

namespace SPR.N8.Comparison

noncomputable section

open Gram Panels Envelope

/-- A point in a chart including its two positive amplitude denominators.
The weight w itself may vanish. -/
structure Valid (d : Data ℝ) : Prop where
  z : 0 < d.z
  D : 0 < d.D
  t : 0 < d.t
  U : 0 < d.U
  f : 0 < d.f
  s : 0 < d.s
  y : 0 < d.y
  k : 0 < d.k
  m : 0 < d.m
  X : 0 < d.X

def model (d : Data ℝ) (x : ℝ) : Shape :=
  ⟨d.f / d.s, d.z, d.U, d.L, d.D, 1 / d.n, x, d.D * d.k / d.y⟩

def normal (d : Data ℝ) := model d (d.X / d.M)
def basic (d : Data ℝ) := model d (1 / d.c)

namespace Valid

variable {d : Data ℝ} (h : Valid d)
include h

theorem n : 0 < d.n := add_pos one_pos h.z
theorem L : 0 < d.L := add_pos h.D h.t
theorem c : 0 < d.c := add_pos h.z h.D
theorem M : 0 < d.M := mul_pos (mul_pos h.n h.y) h.m
theorem Y : 0 < d.Y := mul_pos h.m
  (add_pos (mul_pos h.z h.y) (mul_pos (mul_pos h.n h.D) h.k))

theorem regular (x : ℝ) : Regular (model d x) :=
  ⟨div_pos h.f h.s, h.D, lt_add_of_pos_right _ h.t, h.U,
    div_pos (mul_pos h.D h.k) h.y, div_pos one_pos h.n⟩

theorem rate (x : ℝ) : (model d x).C / (model d x).D = d.j / d.M := by
  dsimp only [model, Data.j, Data.M]
  field_simp [h.D.ne', h.y.ne', h.n.ne', h.m.ne']

theorem slope (x : ℝ) : (model d x).ν = d.s * d.Y / (d.f * d.M) := by
  dsimp only [model, Shape.ν, Data.Y, Data.M]
  field_simp [h.f.ne', h.s.ne', h.y.ne', h.n.ne', h.m.ne']
  unfold Data.n
  ring

theorem H : 0 < d.H := add_pos (mul_pos (mul_pos h.f h.X) (add_pos h.z h.L))
  (mul_pos (mul_pos h.s h.Y) h.L)

/-- The price X/M has already been placed in the chosen interval. -/
theorem pole : (normal d).g = d.G / d.H := by
  rw [normal, Shape.g, h.slope]
  dsimp only [model]
  have he : d.X / d.M * (d.z + d.L) + d.s * d.Y / (d.f * d.M) * d.L =
      d.H / (d.f * d.M) := by
    unfold Data.H
    field_simp [h.f.ne', h.M.ne']
  rw [he, div_div_eq_mul_div]
  unfold Data.G Data.b
  field_simp [h.M.ne', h.H.ne']

end Valid

end
end SPR.N8.Comparison
