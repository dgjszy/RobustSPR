import SPR.N8.Five.Ordinate

/-!
# The strict sign changes of the companion cubic and the square identity
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

namespace Project

variable {B : Data} {I : Interp B} (P : Project I)

theorem origin : P.N 0 < 0 := add_neg
  (mul_neg_of_neg_of_pos (sub_neg.mpr I.bp) P.zero)
  (mul_neg_of_pos_of_neg I.zp (mul_neg_of_neg_of_pos (sub_neg.mpr I.po) B.tR))

theorem atTau : 0 < P.N B.τ := by
  simpa [N,Layout.R] using mul_pos_of_neg_of_neg (sub_neg.mpr I.tb) P.tau

theorem atBeta : P.N I.β < 0 := by
  simpa [N] using mul_neg_of_pos_of_neg I.zp (mul_neg_of_neg_of_pos
    (sub_neg.mpr I.bo) (B.Rpos (B.open_early I.ab I.bu)))

theorem atOmega : 0 < P.N I.Ω := by
  simpa [N] using mul_pos (sub_pos.mpr I.bo) P.omega

include P

/-- The projection used for the comparison at the terminal pair. -/
theorem cubic : ∃ C, Nonempty (Form.Rising C (1 + I.ζ) 0 B.τ I.β I.Ω) ∧
    ∀ t, (t - I.β) ^ 2 * B.Q₀ t = (I.ζ * (t - I.Ω)) ^ 2 * B.R B.L t + B.D.eval t / I.ω * C t := by
  obtain ⟨C,hc,he,hg⟩ := P.cut
  refine ⟨C,hc.rise B.τp I.tb I.bo ?_ ?_ ?_ ?_,?_⟩
  · exact neg_of_mul_neg_right ((he 0) ▸ P.origin : B.U 0*C 0 < 0) (B.Uearly B.upos).le
  · exact pos_of_mul_pos_right ((he B.τ) ▸ P.atTau : 0 < B.U B.τ*C B.τ) (B.Uearly B.τu).le
  · exact neg_of_mul_neg_right ((he I.β) ▸ P.atBeta : B.U I.β*C I.β < 0) (B.Uearly I.bu).le
  · exact pos_of_mul_pos_right ((he I.Ω) ▸ P.atOmega : 0 < B.U I.Ω*C I.Ω) (B.Ulate I.vo).le
  · intro t
    have hh := he t
    unfold N at hh
    rw [I.gap,mul_div_cancel_left₀ _ I.wp.ne']
    linear_combination (t-I.β)*hg t-I.ζ*(t-I.Ω)*hh

end Project

end
end SPR.N8.Five
