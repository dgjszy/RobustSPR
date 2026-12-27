import SPR.N9.Span.Gain
import SPR.N8.Horizontal.Fees

/-!
# The two charges at the actual common scale
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

open SPR.N8.Horizontal (even upper)

def geometry : SPR.N8.Horizontal.Layout :=
  ⟨L.a,L.b,L.u,L.v,L.x,L.y,L.r,L.c,L.s,L.d,L.h,L.j,L.l,L.α,L.β,L.γ,L.ζ,L.i,L.k,L.n,
    L.rp,L.ra,L.aα,L.αb,L.bc,L.cu,L.ui,L.iβ,L.βv,L.vs,L.sd,L.dh,L.hx,L.xγ,L.γy,
    L.yj,L.jl,L.vk,L.kx,L.γn,L.nζ,L.jζ.le,L.dγ.le,L.nl.le⟩

theorem first_fee {F : SPR.N8.Horizontal.Frame} (p : SPR.N8.Horizontal.Projection L.geometry F) :
    (1 - F.A) * (1 - F.B) * (1 + 3 * (F.s / F.f)) < F.price := by
  have he : L.geometry.first = L.cost L.c := L.explicit_cost.symm
  have h := p.first_fee
  rw [he] at h
  have hw := sub_pos.mpr L.cx
  have hd := sub_pos.mpr L.dx
  have hx := Real.sqrt_le_sqrt (show (L.x-L.d)^2 ≤ (L.x-L.c)*(L.x-L.d) by
    rw [sq]; exact mul_le_mul_of_nonneg_right (sub_le_sub_left L.cd.le _) hd.le)
  rw [Real.sqrt_sq hd.le] at hx
  have ht : 1 + 3*(F.s/F.f) < L.cost L.c / (L.x-L.c) := by
    have hh := L.gain
    rw [add_sq,Real.sq_sqrt (mul_pos hw hd).le] at hh
    rw [p.fraction]
    change 1+3*((L.x-L.d)/(L.x-L.c)) < _
    field_simp
    apply lt_of_mul_lt_mul_right _ hw.le
    linarith only [hh,mul_le_mul_of_nonneg_left hx hw.le]
  have hp := mul_pos (sub_pos.mpr F.At) (sub_pos.mpr F.Bt)
  refine (mul_lt_mul_of_pos_left ht hp).trans ?_
  rw [← mul_div_assoc,div_lt_iff₀ hw]
  exact h

theorem weak_value (t : ℝ) :
    L.X₀.eval t = (L.D.P true).coeff 4 * even L.geometry t := by
  rw [X₀,L.valid.hi_eval]
  change _ * ((t-L.r)*(t-L.s)*(t-L.h)*(t-L.l)) =
    _ * ((L.r-t)*(L.s-t)*(L.h-t)*(L.l-t))
  ring

theorem edge_value (t : ℝ) :
    L.F.eval t = L.F.coeff 4 * upper L.geometry t := by
  rw [F,L.valid.edge_eval]
  change _ * ((t-L.α)*(t-L.β)*(t-L.γ)*(t-L.ζ)) =
    _ * ((L.α-t)*(L.β-t)*(L.γ-t)*(L.ζ-t))
  ring

theorem physical {t : ℝ} (ht : (L.D.P false).eval t = 0) :
    L.R.eval t = L.A * even L.geometry t * upper L.geometry t := by
  rw [L.cross true ht,L.weak_value,L.edge_value,A,X₀]
  ac_rfl

theorem lower_sheet (v : Bool) (t : ℝ) (ht : 0 < t) :
    (L.D.P true).coeff 4 * even L.geometry t * L.E.eval t ≤ (L.D.Q v true).eval t := by
  rw [← L.weak_value]
  have he := (L.valid.sheet v false).nonneg t ht.le
  simp only [X₀,E,Data.Q,Data.W,eval_add,eval_mul,eval_sub] at he ⊢
  linarith only [he]


end
end SPR.N9.Span.Layout

