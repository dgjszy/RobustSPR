import SPR.N9.SingleChord.Ceiling

/-!
# Keep the last odd displacement in the fifth charge

The ratio of the last roots is read before estimating either of them.
-/
noncomputable section
namespace SPR.N9.SingleFifth
open Twelve
variable {D : Frame} (F : D.Fifth)

def late := (D.β - D.τ) * (D.ν - D.τ) / (F.θ * (F.N - D.τ))

theorem late_pos : 0 < late F :=
  div_pos (mul_pos (sub_pos.mpr D.τβ) (sub_pos.mpr D.τν))
    (mul_pos F.θp (sub_pos.mpr (F.tv.trans F.vN)))

theorem cancel :
    late F * D.bundle D.τ * F.θ = (D.k - D.τ) * (D.premium D.τ * ((D.n - D.τ) / (F.N - D.τ))) := by
  have ht := F.θp
  have hn := sub_pos.mpr (F.tv.trans F.vN)
  have hb := sub_pos.mpr D.τβ
  have hq := sub_pos.mpr D.τν
  rw [late,Frame.bundle,Frame.back,Frame.risk]
  field_simp

theorem tail :
    late F * D.bundle D.τ * F.θ * ((D.β - F.v) / (D.β - D.τ)) <
      (D.k - F.v) * F.frontTail F.v := by
  have hh : (D.k - D.τ) * ((D.β - F.v) / (D.β - D.τ)) < D.k - F.v := by
    rw [← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr D.τβ)]
    linarith only [mul_pos (sub_pos.mpr D.βk) (sub_pos.mpr F.tv)]
  rw [cancel,mul_right_comm]
  have hx := mul_pos (div_pos (sub_pos.mpr D.τl) (sub_pos.mpr D.τj))
    (div_pos (sub_pos.mpr D.τn) (sub_pos.mpr (F.tv.trans F.vN)))
  exact mul_lt_mul hh F.first_tail.le hx (sub_pos.mpr (F.vb.trans D.βk)).le

theorem head_pos : 0 < F.head :=
  div_pos (mul_pos (mul_pos (sub_pos.mpr (D.rs'.trans F.sv)) (sub_pos.mpr F.sv))
    (sub_pos.mpr (D.ατ.trans F.tv)))
    (mul_pos (mul_pos (sub_pos.mpr F.cv) (sub_pos.mpr (F.e0.trans F.vp))) (sub_pos.mpr F.ξv))

theorem front :
    F.head < F.frontScale * F.θ := by
  have hh := sub_pos.mpr F.uv
  have ht := F.θp
  rw [Frame.Fifth.frontScale]
  field_simp
  linarith only [mul_pos (head_pos F) (sub_pos.mpr F.iu)]

end SPR.N9.SingleFifth
end
