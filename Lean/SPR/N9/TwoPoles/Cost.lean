import SPR.N9.TwoPoles.Prices

/-!
# Keeping the two distinct upper distances in the price
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N8.Lower44
variable (C : Chart)

def headPrice (t : ℝ) := (t-C.c)/(t-C.τ) * ((t-C.η)/(t-C.τ))
def lossD (t : ℝ) := (t-C.d)/(t-C.x)
def lossY (t : ℝ) := (t-C.β)/(t-C.y)
def post (t : ℝ) := (t-C.j)/(t-C.x) * ((t-C.ν)/(t-C.β))

def leadPrice (t : ℝ) := C.lossD t * C.lossY t ^ 2 / t

theorem prices_pos {t : ℝ} (ht : C.h ≤ t) :
    0 < C.lossD t ∧ 0 < C.lossY t ∧ 0 < C.leadPrice t := by
  have hx := C.xh.trans_le ht
  have hd := C.dx.trans hx
  have hy := C.yh.trans_le ht
  have hβ := C.βh.trans_le ht
  have hp := C.ph.trans_le ht
  unfold leadPrice lossD lossY
  have h₁ := div_pos (sub_pos.mpr hd) (sub_pos.mpr hx)
  have h₂ := div_pos (sub_pos.mpr hβ) (sub_pos.mpr hy)
  exact ⟨h₁,h₂,div_pos (mul_pos h₁ (sq_pos_of_pos h₂)) hp⟩

theorem at_weak {L : Twin.Pair} (h : C.Fact L) {t : ℝ} (ht : C.h ≤ t)
    (he : t = C.h ∨ t = C.l) :
    quote L t = C.gain false * C.leadPrice t * C.headPrice t * C.post t := by
  have hn := C.actual h t
  have hx : C.fiveLayout.X t = 0 := by
    change (C.r-t)*(C.s-t)*(C.h-t)*(C.l-t) = 0
    rcases he with rfl|rfl <;> simp
  rw [hx,zero_mul,zero_add] at hn
  change ((t-C.x)*(t-C.y))^2*((t-C.τ)^2*L.val t) =
    t*((C.c-t)*(C.d-t)*(C.j-t))*(C.gain false*((C.η-t)*(C.β-t)*(C.ν-t))) at hn
  have hp := C.ph.trans_le ht
  have hτ := sub_pos.mpr (C.τh.trans_le ht)
  have hy := sub_pos.mpr (C.yh.trans_le ht)
  have hβ := sub_pos.mpr (C.βh.trans_le ht)
  have hx := sub_pos.mpr (C.xh.trans_le ht)
  unfold quote leadPrice headPrice lossD lossY post
  field_simp
  linear_combination hn

end
end SPR.N9.Pole44.Chart
