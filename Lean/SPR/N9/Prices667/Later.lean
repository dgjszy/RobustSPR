import SPR.N9.Prices667.Bound

/-!
# Second evaluation of the same quadratic at the third weak odd root
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)
open Scalar

open Bow
theorem kj : M.k < M.j := M.kγ.trans (M.γL.trans (M.Lw.trans M.wj))
theorem jl : M.j < M.l := M.jy.trans (M.ym.trans M.ml)
theorem jn : M.j < M.n := M.jq.trans M.qn

theorem weighted_later {R : ℝ[X]} (h : M.Residual R) :
    weighted R M.q M.l M.d < weighted R M.q M.l M.j := by
  have hd := M.dj.trans M.jl
  have h₁ := initial_rate h
  have ht := h.top.symm ▸ M.sp
  have hl := h.bound.nonneg M.l (M.pd.le.trans hd.le)
  have h₂ := chord_lt (R := R) ht hl M.lq (M.lowv.trans M.vd).le M.alow hd
  have h₃ := chord_lt (R := R) ht hl M.lq M.dj.le (M.lowv.trans M.vd) M.jl
  rw [← sub_pos,chord h.bound.degree hd M.jl]
  exact mul_pos (sub_pos.mpr M.dj) (h₁.trans (h₂.trans h₃))

theorem mark_j {R : ℝ[X]} (h : M.Residual R) :
    0 < weighted R M.q M.l M.j ∧
    Tag (weighted R M.q M.l M.j) (Real.log M.κ +
      (gap M.r M.j+gap M.s M.j+gap M.h M.j+gap M.j M.l) + (gap M.i M.j+gap M.k M.j+gap M.j M.n) -
      2*(gap M.v M.j+gap M.f M.j) - gap M.j M.q - gap M.j M.l) := by
  apply divided_tag h (M.fg.trans M.gj) M.jq (M.ag.trans M.gj) M.jl
  rw [M.lowerEval,M.weakC,sub_self,mul_zero,zero_mul,mul_zero,zero_mul,add_zero]
  exact ((Tag.same M.kp).mul
    ((((Tag.up (M.rd.trans M.dj)).mul (Tag.up (M.sg.trans M.gj))).mul
      (Tag.up M.hj)).mul (Tag.down M.jl))).mul
    (((Tag.up (M.ig.trans M.gj)).mul (Tag.up M.kj)).mul (Tag.down M.jn))

def jointPrice := gap M.h M.j + gap M.k M.j - gap M.d M.h - gap M.d M.k +
  gap M.d M.q - gap M.j M.q + gap M.j M.n - gap M.d M.n

theorem initial_bound :
    Real.log (M.Z M.f) + Real.log (M.Z M.v) - Real.log (M.Z M.r) < M.jointPrice := by
  obtain ⟨R,h⟩ := M.obtain_quad
  obtain ⟨hd,h₁⟩ := mark_d h
  obtain ⟨_,h₂⟩ := M.mark_j h
  have he := h₁.compare h₂ hd (M.weighted_later h)
  have hf := cross (M.iA.trans M.Af) M.fd M.dj
  have hs := cross M.sv M.vd M.dj
  rw [Z,Z,Z,Real.log_div (sub_pos.mpr (M.fd.trans M.dj)).ne' (sub_pos.mpr M.fd).ne',
    Real.log_div (sub_pos.mpr (M.vd.trans M.dj)).ne' (sub_pos.mpr M.vd).ne',
    Real.log_div (sub_pos.mpr (M.rd.trans M.dj)).ne' (sub_pos.mpr M.rd).ne']
  unfold jointPrice
  unfold gap at *
  linarith only [he,hf,hs]

end
end SPR.N9.LastSeven.Face
