import SPR.N9.DoubleFour.Rates
import SPR.N8.Fourth.Endpoint

/-!
# The same distances before normalizing the frequency unit
-/

namespace SPR.N9.DoubleFour

noncomputable section


open SPR.N8.Horizontal

def actual (A : Layout) (x : ℝ) :=
  2/(x-A.a)+2/(x-A.b)-1/(x-A.c)+1/(A.d-x)-2/(A.w-x)

def anchor (A : Layout) (x : ℝ) :=
  (x-A.a)*(x-A.b)*(A.w-x)/((x-A.u)*(x-A.v))

def price (A : Layout) :=
  (A.c-A.a)*(A.c-A.b)^2*(A.w-A.c)/((A.c-A.α)*(A.u-A.c)*(A.v-A.c))

/-- The extra terms are reciprocal distances to one or both remaining weak roots. -/
structure Source (A : Layout) where
  W : Width
  extra : ℝ → ℝ
  ep : SPR.N8.Fourth.EndBound A
  gain : ((A.w-A.c) + Real.sqrt ((A.w-A.c)*(A.w-A.d)))^2 < price A * (A.w-A.c)
  grow : anchor A A.c < anchor A A.d
  low : 0 ≤ extra A.u
  small : extra A.u < 2 / (A.y-A.u)
  inc : extra A.u ≤ extra A.v
  read : ∀ x, x = A.u ∨ x = A.v →
    W.rate x = actual A x - 2/(A.y-x) + extra x

namespace Source
variable {A : Layout} (F : Source A)
include F

theorem start : 0 < actual A A.u := by
  linarith only [F.W.pos A.up,F.read _ (Or.inl rfl),F.small]

theorem difference : actual A A.v - actual A A.u <
    (A.v-A.u)*(9/(4*A.c^2)+2/((A.w-A.u)*(A.w-A.v))) := by
  have h₁ := sub_pos.mpr (A.uw.trans A.wy)
  have h₂ := sub_pos.mpr (A.vw.trans A.wy)
  have he : 2/(A.y-A.v)-2/(A.y-A.u) = (A.v-A.u)*(2/((A.y-A.u)*(A.y-A.v))) := by
    field_simp
    ring
  have hl : 2/((A.y-A.u)*(A.y-A.v)) ≤ 2/((A.w-A.u)*(A.w-A.v)) := by
    have := sub_pos.mpr A.uw
    have := sub_pos.mpr A.vw
    gcongr <;> exact A.wy.le
  have h := F.W.diff A.cp A.cu A.uv
  rw [F.read _ (Or.inl rfl),F.read _ (Or.inr rfl)] at h
  linarith only [h,he,F.inc,mul_le_mul_of_nonneg_left hl (sub_pos.mpr A.uv).le]

omit F in
private theorem later :
    (A.y-A.b)/((A.y-A.u)*(A.y-A.v)) ≤ (A.w-A.b)/((A.w-A.u)*(A.w-A.v)) := by
  have hw := sub_pos.mpr A.uw
  have hy := sub_pos.mpr (A.uw.trans A.wy)
  have h₁ : (A.y-A.b)/(A.y-A.u) ≤ (A.w-A.b)/(A.w-A.u) := by
    rw [div_le_div_iff₀ hy hw]
    linarith only [mul_pos (sub_pos.mpr A.bu) (sub_pos.mpr A.wy)]
  rw [← div_div,← div_div]
  exact div_le_div₀ (div_nonneg (sub_pos.mpr A.bw).le hw.le) h₁
    (sub_pos.mpr A.vw) (sub_le_sub_right A.wy.le _)

theorem weighted : (A.v-A.b)*actual A A.v - (A.u-A.b)*actual A A.u <
    (A.v-A.u)*(5/A.c+2*(A.w-A.b)/((A.w-A.u)*(A.w-A.v))) := by
  have h₁ := sub_pos.mpr (A.uw.trans A.wy)
  have h₂ := sub_pos.mpr (A.vw.trans A.wy)
  have he : (A.v-A.b)*(2/(A.y-A.v))-(A.u-A.b)*(2/(A.y-A.u)) =
      2*(A.v-A.u)*((A.y-A.b)/((A.y-A.u)*(A.y-A.v))) := by
    field_simp
    ring
  have hi := mul_le_mul (sub_le_sub_right A.uv.le A.b) F.inc F.low
    (sub_pos.mpr (A.bu.trans A.uv)).le
  have h := F.W.paid A.bp A.bc A.cu A.uv
  rw [F.read _ (Or.inl rfl),F.read _ (Or.inr rfl)] at h
  have hl := mul_le_mul_of_nonneg_left (later (A := A)) (sub_pos.mpr A.uv).le
  simp only [div_eq_mul_inv] at he hl h ⊢
  linarith only [h,he,hi,hl]

end Source

end
end SPR.N9.DoubleFour

