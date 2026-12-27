import SPR.N8.Bridge112.Data

/-!
# Comparing the two readings without expanding the quartics
-/

namespace SPR.N8.Bridge112

open Polynomial

noncomputable section

namespace Positions

variable (P : Positions)

def shape (x : ℝ) := P.A x / (P.B x*P.M x)

def margin (x : ℝ) :=
  (x - P.r) / (P.a - P.r) * (P.a / x) * ((P.h - x) / (P.h - P.a)) * ((P.d - P.a) / (P.d - x))

def gain (x : ℝ) := (P.s-x)/(P.s-P.a)*P.margin x

def ratio (x : ℝ) := (P.f-x)/(P.f-P.a)

theorem margin_pos {x : ℝ} (ha : P.a ≤ x) (hw : x ≤ P.w) : 0 < P.margin x :=
  mul_pos (mul_pos (mul_pos (div_pos (sub_pos.mpr (P.ra.trans_le ha)) (sub_pos.mpr P.ra))
    (div_pos P.ap (P.ap.trans_le ha))) (div_pos (sub_pos.mpr (hw.trans_lt P.wh))
    (sub_pos.mpr (P.aw.trans P.wh)))) (div_pos (sub_pos.mpr (P.aw.trans P.wd))
    (sub_pos.mpr (hw.trans_lt P.wd)))

theorem gain_pos {x : ℝ} (ha : P.a ≤ x) (hw : x ≤ P.w) : 0 < P.gain x :=
  mul_pos (div_pos (sub_pos.mpr (hw.trans_lt P.ws)) (sub_pos.mpr (P.aw.trans P.ws)))
    (P.margin_pos ha hw)

theorem ratio_pos {x : ℝ} (hw : x ≤ P.w) : 0 < P.ratio x :=
  div_pos (sub_pos.mpr (hw.trans_lt P.wf)) (sub_pos.mpr (P.aw.trans P.wf))

theorem shape_a : 0 < P.shape P.a :=
  div_pos (P.posA P.ra P.aw.le) (mul_pos (P.posB P.ap P.aw.le) (P.posM P.aw.le))

def other (t : ℝ) := (P.γ-t)/(P.β-t)*((P.δ-t)/(P.j-t))*((P.l-t)/(P.N-t))

def direct (t : ℝ) := (t-P.r)/t*((P.h-t)/(P.d-t))*(P.s-t)*(P.f-t)

theorem direct_pos {x : ℝ} (ha : P.a ≤ x) (hw : x ≤ P.w) : 0 < P.direct x :=
  mul_pos (mul_pos (mul_pos (div_pos (sub_pos.mpr (P.ra.trans_le ha)) (P.ap.trans_le ha))
    (div_pos (sub_pos.mpr (hw.trans_lt P.wh)) (sub_pos.mpr (hw.trans_lt P.wd))))
    (sub_pos.mpr (hw.trans_lt P.ws))) (sub_pos.mpr (hw.trans_lt P.wf))

private theorem increasing {u v x y : ℝ} (h : u ≤ v) (hxy : x ≤ y) (hy : y < u) :
    (v - x) / (u - x) ≤ (v - y) / (u - y) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (hxy.trans_lt hy)) (sub_pos.mpr hy)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hxy)]

theorem other_mono {x : ℝ} (ha : P.a ≤ x) (hw : x ≤ P.w) : P.other P.a ≤ P.other x := by
  have hx := hw.trans_lt P.wβ
  have hj := hw.trans_lt P.wj
  have hn := hw.trans_lt P.wn
  have h₁ := increasing (P.bk.trans P.kg).le ha hx
  have h₂ := increasing P.jd ha hj
  have h₃ := increasing P.nl ha hn
  exact mul_le_mul (mul_le_mul h₁ h₂
    (div_pos (sub_pos.mpr (P.aw.trans P.wδ)) (sub_pos.mpr (P.aw.trans P.wj))).le
    (div_pos (sub_pos.mpr (hw.trans_lt P.wg)) (sub_pos.mpr hx)).le) h₃
    (div_pos (sub_pos.mpr (P.aw.trans P.wl)) (sub_pos.mpr (P.aw.trans P.wn))).le
    (mul_pos (div_pos (sub_pos.mpr (hw.trans_lt P.wg)) (sub_pos.mpr hx))
      (div_pos (sub_pos.mpr (hw.trans_lt P.wδ)) (sub_pos.mpr hj))).le

theorem shape_eq (x : ℝ) : P.shape x = P.direct x * P.other x / P.g := by
  simp only [shape,A,B,M,direct,other,div_eq_mul_inv,mul_inv]
  ac_rfl

theorem factor {x : ℝ} (ha : P.a ≤ x) (hw : x ≤ P.w) :
    P.shape P.a * (P.gain x * P.ratio x) ≤ P.shape x := by
  have h₁ := sub_pos.mpr P.ra
  have h₂ := P.ap
  have h₃ := sub_pos.mpr (P.aw.trans P.wh)
  have h₄ := sub_pos.mpr (P.aw.trans P.wd)
  have h₅ := sub_pos.mpr (P.aw.trans P.ws)
  have h₆ := sub_pos.mpr (P.aw.trans P.wf)
  have he : P.direct P.a * (P.gain x * P.ratio x) = P.direct x := by
    unfold direct gain margin ratio
    field_simp
  rw [P.shape_eq,P.shape_eq,div_mul_eq_mul_div,mul_right_comm,he]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (P.other_mono ha hw) (P.direct_pos ha hw).le) P.gp.le

end Positions

end
end SPR.N8.Bridge112
