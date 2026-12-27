import SPR.N9.SingleFifth.Tail

/-!
# Compare first and fifth readings with the same initial mass
-/
noncomputable section
namespace SPR.N9.SingleFifth
open Twelve
variable {D : Frame} (F : D.Fifth)

def slack := (D.h - F.v) / (D.h - D.τ) * ((D.β - F.v) / (D.β - D.τ))

theorem slack_pos : 0 < slack F :=
  mul_pos (div_pos (sub_pos.mpr F.vh) (sub_pos.mpr D.τh))
    (div_pos (sub_pos.mpr F.vb) (sub_pos.mpr D.τβ))

theorem fifth :
    F.head * ((F.v - D.i) / (F.v - F.u)) * (D.h - F.v) * (late F * D.bundle D.τ * ((D.β - F.v) / (D.β - D.τ))) <
      D.g * (D.d - F.v) := by
  rw [F.charge_eq,F.unroll]
  have hf : F.head * ((F.v - D.i) / (F.v - F.u)) = F.frontScale * F.θ := by
    have hh := sub_pos.mpr F.uv
    have ht := F.θp
    rw [Frame.Fifth.frontScale]
    field_simp
  rw [hf]
  have he := mul_lt_mul_of_pos_left (tail F) (mul_pos F.front_pos (sub_pos.mpr F.vh))
  simp only [mul_assoc,mul_left_comm,mul_comm] at he ⊢
  exact he

theorem price (h : D.Live) :
    F.head * ((F.v - D.i) / (F.v - F.u)) * slack F * late F < D.initial * ((D.d - F.v) / (D.d - D.τ)) := by
  have hs := mul_pos (sub_pos.mpr D.τh) D.bundle_pos
  apply (mul_lt_mul_iff_left₀ hs).mp
  have hk : D.initial * ((D.d - F.v) / (D.d - D.τ)) * ((D.h - D.τ) * D.bundle D.τ) =
      D.g * (D.d - F.v) := by
    rw [mul_right_comm,← D.unbundle,← h.start_eq,mul_assoc,
      mul_div_cancel₀ _ (sub_pos.mpr D.τd).ne']
  rw [hk]
  refine lt_of_eq_of_lt ?_ (fifth F)
  rw [slack]
  have hh := sub_pos.mpr D.τh
  field_simp

end SPR.N9.SingleFifth
end
