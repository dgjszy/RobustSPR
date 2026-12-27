import SPR.N9.Pair55.Conflict
import SPR.N9.Tangent.Factors
import SPR.N9.Tangent.Width
import SPR.N9.Pole.Rise

/-!
# The two right roots on the first chord pay the entire initial derivative
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Tangent

noncomputable section

variable (L : Layout 5)


theorem product_log :
    step L.a L.b L.u + step L.a L.b L.v < step L.a L.b L.c + step L.a L.b L.z := by
  have he := L.first_log
  rw [L.low.weak_growth L.high L.valid true] at he
  have hr := step_left L.ab L.rp L.ra
  have hd := step_right L.ab (L.bv.trans L.vd) L.dγ
  linarith! only [he,hr,hd]

private theorem ordered {A B C D : ℝ} (hb : B < A) (hc : C < B) (_hd : D < C)
    (ha : A < 1) (hp : (1 - B) * (1 - C) < (1 - A) * (1 - D)) : A + D < B + C := by
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr ha)).mp
  linarith only [hp,mul_pos (sub_pos.mpr hb) (sub_pos.mpr (hc.trans hb))]

def deficit (t : ℝ) := Tangent.gap L.a L.b t

theorem deficit_pair :
    L.deficit L.c + L.deficit L.z < L.deficit L.u + L.deficit L.v := by
  have hh := L.bc.trans L.cz
  have he := gap_product L.ab L.bu L.bv L.bc hh L.product_log
  have hz := L.vγ.trans (L.γj.trans (L.jζ.trans L.ζz))
  have hp := ordered (gap_anti L.ab L.bc L.cu) (gap_anti L.ab L.bu L.uv)
    (gap_anti L.ab L.bv hz) (gap_small L.ab L.bc) he
  exact hp

theorem deficit_bound :
    L.deficit L.c + L.deficit L.d + L.deficit L.j + L.deficit L.z <
      2 * (L.deficit L.u + L.deficit L.v) := by
  have hp := L.deficit_pair
  unfold deficit at hp ⊢
  linarith only [hp,gap_anti L.ab L.bu (L.uv.trans L.vd),
    gap_anti L.ab L.bv (L.vγ.trans L.γj)]

theorem reference_read :
    ∃ v, Reading L.a L.b (L.D.P true) v
      (-(L.deficit L.c + L.deficit L.d + L.deficit L.j + L.deficit L.z)) := by
  have he := Shift.factor (L.valid.w_order true).injective (L.valid.deg true)
    (L.valid.w_zero true)
  rw [SPR.General.RadiusBound.nodeProduct,Fin.prod_univ_four] at he
  have hd : (L.D.P true).coeff 4 ≠ 0 := (L.valid.lead _).ne'
  have hm : (C ((L.D.P true).coeff 4)).eval L.a ≠ 0 := by rwa [eval_C]
  have h₀ := Reading.constant (y := L.b) hm (by simp)
  have hr := (((Reading.linear (y := L.b) L.ac.ne).mul
    (Reading.linear (L.ac.trans L.cd).ne)).mul
    (Reading.linear (L.ac.trans L.cj).ne)).mul (Reading.linear (L.ac.trans L.cz).ne)
  have hh := h₀.mul hr
  change L.D.P true = C ((L.D.P true).coeff 4) *
    ((X-C L.c)*(X-C L.d)*(X-C L.j)*(X-C L.z)) at he
  rw [← he] at hh
  have hr' : 0 + ((-((L.b-L.a)/(L.c-L.a)) + -((L.b-L.a)/(L.d-L.a)) +
      -((L.b-L.a)/(L.j-L.a))) + -((L.b-L.a)/(L.z-L.a))) =
      -(L.deficit L.c + L.deficit L.d + L.deficit L.j + L.deficit L.z) := by
    unfold deficit Tangent.gap
    ring
  rw [hr'] at hh
  exact ⟨_,hh⟩

theorem X_read :
    Reading L.a L.b X (1 - L.deficit 0) (-L.deficit 0) := by
  simpa [deficit,Tangent.gap] using Reading.linear (y := L.b) L.low.pos.ne'

theorem marks :
    Sheet (L.Q - X * L.D.P true * L.W) 9 ∧
      (L.Q - X * L.D.P true * L.W).eval L.a = 0 ∧
      (L.Q - X * L.D.P true * L.W).eval L.b = 0 := by
  rw [show L.Q - X * L.D.P true * L.W = L.R by unfold R Q W Data.Q Data.W; ring]
  exact ⟨L.valid.sheet true false,L.low.zero true false (by decide) (by decide),
    L.high.zero true false (by decide) (by decide)⟩


end
end SPR.N9.Crown.Layout


