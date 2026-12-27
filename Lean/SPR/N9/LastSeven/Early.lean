import SPR.N9.LastSeven.Chain

/-!
# A two-point upper comparison without any shifted denominator
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
variable (M : Face)

private theorem subtract {a r b u s : ℝ} (ha : 0 ≤ a) (har : a < r)
    (hr : r < b) (hb : b < u) (_hs : u < s)
    (h : b*((u-r)*(s-u)) < u*((b-r)*(s-b))) :
    (r-a)*(s-a) < (b-a)*(u-a) := by
  have h₀ : r*s < b*u := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hb).le
    linarith only [h]
  apply lt_of_mul_lt_mul_left _ (ha.trans_lt har).le
  linarith only [mul_lt_mul_of_pos_left h₀ (sub_pos.mpr har),
    mul_nonneg ha (mul_pos (sub_pos.mpr hr) (sub_pos.mpr (hr.trans hb))).le]

private theorem lower {t x y : ℝ} (h : x < y) (k : y < t) :
    Desc (t-x) (t-y) 1 1 :=
  ⟨sub_pos.mpr (h.trans k),sub_pos.mpr k,one_pos,one_pos,by simpa using sub_lt_sub_left h t⟩

theorem start_rate : (M.r-M.a)*(M.s-M.a) < (M.b-M.a)*(M.u-M.a) := by
  have h₁ := (Desc.cross M.bρ M.ρη M.ηu).mul (Desc.future M.bu M.uc M.cπ)
  have h₂ := (Desc.future M.bu (M.uf.trans M.fd) (M.dg.trans (M.gB.trans M.Bh))).mul
    (Desc.future M.bu (M.ug.trans M.gB) (M.Bk.trans M.kγ))
  have h₃ := (Desc.future M.bu (M.uw.trans M.wj) (M.jy.trans (M.ym.trans M.ml))).mul
    (Desc.future M.bu (M.ug.trans (M.gB.trans (M.Bh.trans M.hL))) (M.Lw.trans (M.wy.trans (M.yN.trans M.Nδ))))
  have h₄ := (h₁.mul h₂).mul (h₃.mul
    ((lower M.bu (M.uq.trans (M.qn.trans M.nz))).mul
      (lower M.bu (M.uq.trans (M.qn.trans (M.nW.trans M.Wo))))))
  have hb : (M.D.Q true false).eval M.b = 0 := M.contact 1
  have hu : (M.D.Q true false).eval M.u = 0 := M.contact 2
  rw [M.both,M.weakC,M.H_low] at hb hu
  apply subtract M.init M.ar M.rb M.bu (M.uc.trans M.cs)
  apply h₄.recover M.mp M.sp (show 0 < M.u from M.pos 2 (by decide))
    (show 0 < M.b from M.pos 1 (by decide))
  · simp only [show M.b-M.s = -(M.s-M.b) from (neg_sub _ _).symm,
    show M.b-M.h = -(M.h-M.b) from (neg_sub _ _).symm,
    show M.b-M.l = -(M.l-M.b) from (neg_sub _ _).symm,
    show M.b-M.ρ = -(M.ρ-M.b) from (neg_sub _ _).symm,
    show M.b-M.π = -(M.π-M.b) from (neg_sub _ _).symm,
    show M.b-M.γ = -(M.γ-M.b) from (neg_sub _ _).symm,
    show M.b-M.δ = -(M.δ-M.b) from (neg_sub _ _).symm,
    show M.b-M.c = -(M.c-M.b) from (neg_sub _ _).symm,
    show M.b-M.d = -(M.d-M.b) from (neg_sub _ _).symm,
    show M.b-M.j = -(M.j-M.b) from (neg_sub _ _).symm,
    show M.b-M.z = -(M.z-M.b) from (neg_sub _ _).symm,
    show M.b-M.η = -(M.η-M.b) from (neg_sub _ _).symm,
    show M.b-M.B = -(M.B-M.b) from (neg_sub _ _).symm,
    show M.b-M.L = -(M.L-M.b) from (neg_sub _ _).symm,
    show M.b-M.o = -(M.o-M.b) from (neg_sub _ _).symm,
    neg_mul,mul_neg,neg_neg] at hb
    rw [neg_add_eq_zero] at hb
    simp only [mul_one]
    convert hb using 1 <;> ac_rfl
  simp only [show M.u-M.s = -(M.s-M.u) from (neg_sub _ _).symm,
    show M.u-M.h = -(M.h-M.u) from (neg_sub _ _).symm,
    show M.u-M.l = -(M.l-M.u) from (neg_sub _ _).symm,
    show M.u-M.π = -(M.π-M.u) from (neg_sub _ _).symm,
    show M.u-M.γ = -(M.γ-M.u) from (neg_sub _ _).symm,
    show M.u-M.δ = -(M.δ-M.u) from (neg_sub _ _).symm,
    show M.u-M.c = -(M.c-M.u) from (neg_sub _ _).symm,
    show M.u-M.d = -(M.d-M.u) from (neg_sub _ _).symm,
    show M.u-M.j = -(M.j-M.u) from (neg_sub _ _).symm,
    show M.u-M.z = -(M.z-M.u) from (neg_sub _ _).symm,
    show M.u-M.B = -(M.B-M.u) from (neg_sub _ _).symm,
    show M.u-M.L = -(M.L-M.u) from (neg_sub _ _).symm,
    show M.u-M.o = -(M.o-M.u) from (neg_sub _ _).symm,
    neg_mul,mul_neg,neg_neg] at hu
  rw [← sub_eq_add_neg,sub_eq_zero] at hu
  simp only [mul_one]
  convert hu using 1 <;> ac_rfl

end
end SPR.N9.LastSeven.Face
