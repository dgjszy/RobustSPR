import SPR.N9.Fifth115.Interpolate

/-!
# The fifth marked row with its other true odd endpoint
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

structure Fifth where
  v : ℝ
  ε : ℝ
  ξ : ℝ
  u : ℝ
  N : ℝ
  θ : ℝ
  θp : 0 < θ
  e0 : ε < 0
  ex : D.η < ξ
  xp : ξ < D.π
  iu : D.i < u
  uv : u < v
  sv : D.s < v
  vd : v < D.d
  vn : D.ν < N
  nN : N < D.n
  actual : D.weak v * D.low v +
    D.g*θ*((v-D.c)*(v-D.d)*(v-D.j)*((v-ε)*(v-ξ)*(v-u)*(v-N))) = 0

namespace Fifth
variable {D} (F : D.Fifth)
theorem tv : D.τ < F.v := D.τs.trans F.sv
theorem vp : 0 < F.v := D.αp.trans (D.ατ.trans F.tv)
theorem vx : F.v < D.x := F.vd.trans D.dx
theorem cv : D.c < F.v := D.cs.trans F.sv
theorem ξv : F.ξ < F.v := F.xp.trans (D.πi.trans (F.iu.trans F.uv))
theorem vj : F.v < D.j := F.vx.trans D.xj'
theorem vN : F.v < F.N := F.vx.trans (D.xν'.trans F.vn)

def head := (F.v-D.r)*(F.v-D.s)*(F.v-D.α) /
  ((F.v-D.c)*(F.v-F.ε)*(F.v-F.ξ))

def direction := (D.h-F.v)*(D.l-F.v)*(D.k-F.v)*(D.n-F.v) /
  ((D.j-F.v)*(F.N-F.v))

def charge := F.head * ((F.v-D.i)/(F.θ*(F.v-F.u))) * F.direction

theorem charge_eq : D.g*(D.d-F.v) = F.charge := by
  have he := F.actual
  have h₁ := sub_pos.mpr F.cv
  have h₂ := sub_pos.mpr (F.e0.trans F.vp)
  have h₃ := sub_pos.mpr F.ξv
  have h₄ := F.θp
  have h₅ := sub_pos.mpr F.uv
  have h₆ := sub_pos.mpr F.vj
  have h₇ := sub_pos.mpr F.vN
  unfold weak low at he
  unfold charge head direction
  field_simp
  linear_combination -he
end Fifth

end
end SPR.N9.Twelve.Frame
