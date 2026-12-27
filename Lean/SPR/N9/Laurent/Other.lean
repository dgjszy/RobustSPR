import SPR.N9.Laurent.Decompose

/-!
# The right spectrum keeps the full quartic companion
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


structure Factor where
  C : ℝ → ℝ
  σ : ℝ
  ps : 0 < σ
  sr : σ < F.I.ρ
  rise : Form.Rising C (1 + F.I.ζ) 0 F.B.τ F.I.β F.I.Ω
  eq : ∀ t, (t * (t - F.I.β)) ^ 2 * F.B.Q₀ t =
    (F.I.ζ * ((t + F.I.ρ) * (t - F.I.Ω))) ^ 2 * F.B.R F.B.L t+
      F.B.D.eval t / F.I.ω * ((t + σ) * C t)

theorem factor : Nonempty F.Factor := by
  obtain ⟨C,σ,h₁,h₂,⟨R⟩,he⟩ := F.P.companion
  exact ⟨⟨C,σ,h₁,h₂,R,he⟩⟩

theorem second (b : Bool) (H : F.Factor) {z : ℝ} (hz : F.A.y < z) :
    F.divs b z * (F.G b z * F.line z ^ 2 + F.J b H.C H.σ z) = F.B.q (z - F.I.ρ) := by
  have he := H.eq (z - F.I.ρ)
  rw [← F.evalD,sub_add_cancel,show z - F.I.ρ - F.I.β = z - F.β by
    unfold β; ring,show z - F.I.ρ - F.I.Ω = z - F.o by unfold o; ring] at he
  have hr := sub_pos.mpr (F.ry.trans hz)
  have hb := sub_pos.mpr (F.bu.trans (F.A.uy.trans hz))
  apply mul_right_cancel₀ (sq_pos_of_pos (mul_pos hr hb)).ne'
  rw [Data.q,F.B.odd,← F.U,mul_add,add_mul,F.rest b H.C H.σ hz,line,companion]
  linear_combination (F.I.ζ * (z - F.o)) ^ 2 * F.decompose b hz - F.A.U z ^ 2 * he

end Frame

end
end SPR.N9.Laurent

