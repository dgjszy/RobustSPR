import SPR.N9.FifthSpan.Price
import SPR.N9.FifthSpan.Discriminant
import SPR.N9.OuterPair.Legs

/-!
# Attaching the simultaneous costs to the actual pair of outer poles
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 FifthSpan
variable (C : Chart)

theorem inner_pair (hs : C.row = 6) :
    2 * (C.γ - C.h) ^ 2 < (C.h - C.τ - (C.γ - C.h)) * (C.h - C.β) := by
  obtain ⟨N, hn⟩ := C.lowerFactor
  have he := C.joint_cost hn
  have hp := C.hm.trans (C.mγ hs)
  have hg := sub_pos.mpr hp
  have ha := sub_lt_sub_right (lt_min C.γj C.γν) C.h
  have hb := sub_lt_sub_right (C.γj.trans_le (le_max_left C.j C.ν)) C.h
  have hh := mul_lt_mul ha (add_lt_add_left (mul_lt_mul_of_pos_left hb zero_lt_two) (C.h - C.y)).le
    (add_pos (mul_pos zero_lt_two hg) (sub_pos.mpr C.yh)) (hg.trans ha).le
  have hx : 2 * (C.γ - C.h) ^ 2 < (C.h - C.τ - (C.γ - C.h)) * (C.h - C.y) := by
    linarith only [hh.trans he]
  have hu := pos_of_mul_pos_left ((by positivity : 0 < 2 * (C.γ - C.h) ^ 2).trans hx)
    (sub_pos.mpr C.yh).le
  exact hx.trans (mul_lt_mul_of_pos_left (sub_lt_sub_left (C.βk.trans C.ky) _) hu)

/-- Every admissible cost J gives a strict bound on the same third true even root. -/
theorem span_bound (hs : C.row = 6) {L : Twin.Pair} (hv : (C.capture hs L).Live)
    {K Q J : ℝ} (hq : 0 < Q) (hk : K ≤ (C.realFifth hs L).headFloor)
    (he : Q ≤ (C.realFifth hs L).sideFloor)
    (hj : 0 ≤ J) (ht : permits K Q (C.capture hs L).mass J) :
    J * (C.γ - C.τ) < K * (C.v - C.τ) := by
  let F := C.realFifth hs L
  have hp := F.height_price hv (Room115.odd_single C hs L).first_budget
  have hu := add_le_add (mul_le_mul_of_nonneg_right hk (sub_pos.mpr F.vh).le)
    (mul_le_mul_of_nonneg_right he (sub_pos.mpr C.βh).le)
  have hb := FifthSpan.span hq hj ht (sub_pos.mpr C.βh)
    (sub_pos.mpr (C.hm.trans (C.mγ hs))) (C.inner_pair hs) (V := C.v - C.τ)
  rw [sub_sub_sub_cancel_right,show C.h - C.τ + (C.γ - C.h) = C.γ - C.τ by ring] at hb
  exact hb (hu.trans_lt hp)

end
end SPR.N9.Pole44.Chart
