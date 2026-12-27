import SPR.N9.Billing.Rates

/-!
# The exact relative derivative of the normalized even width
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


theorem e₀ :
    S.eRate S.a = S.e + 2 + 2 * S.V + S.K + S.J - S.L₁ + S.Z + S.N + S.R₁ := by
  rw [eRate,S.ueq,e,V,K,J,L₁,Z,N,R₁]
  ring

theorem move {y : ℝ} (hb : S.b < y) :
    1 / (y - S.b) = 1 / (y - S.a) / (1 - S.B * (1 / (y - S.a))) := by
  have h₁ := sub_pos.mpr hb
  have h₂ := sub_pos.mpr (S.bp.trans hb)
  rw [B]
  have hh : 1 - (S.b - S.a) * (1 / (y - S.a)) = (y - S.b) / (y - S.a) := by field_simp; ring
  rw [hh]
  field_simp

theorem second_rate :
    S.eRate S.b = S.eb + 2 / S.δ + 2 * S.V / (1 - S.B * S.V) + S.K / (1 - S.B * S.K) +
    S.J / (1 - S.B * S.J) - S.L₁ / (1 - S.B * S.L₁) + S.Z / (1 - S.B * S.Z) +
    S.N / (1 - S.B * S.N) + S.R₁ / (1 - S.B * S.R₁) := by
  have hv := S.L.bv S.mark
  have hh := hv.trans S.L.vh
  have hj := hh.trans S.L.hj
  have hl := hj.trans S.L.jl
  have hN := hh.trans S.L.hN
  rw [eRate,S.ubs,show 2 / (S.L.v - S.b) = 2 * (1 / (S.L.v - S.b)) by ring,
    S.move hv,S.move (hv.trans S.L.vk),S.move hj,S.move hl,S.move (hl.trans S.L.lz),
    S.move hN,S.move (hN.trans (S.L.Nn.trans S.L.nW₄)),eb,V,K,J,L₁,Z,N,R₁]
  ring

theorem kvalue : S.G S.b = (S.t - S.B) * S.even S.b := by
  have he := S.K_min.1
  rw [diffK,S.sb] at he
  exact sub_eq_zero.mp he

theorem pvalue : S.g₀ = S.t * S.even S.a + S.C * S.odd S.a := by
  have he := S.P_min.1
  change S.g₀ - S.t * S.even S.a - S.C * S.odd S.a = 0 at he
  linarith only [he]

theorem M_form : S.M = 1 - S.t * (S.even S.a / S.g₀) := by
  have h₀ := S.gp
  rw [M]
  field_simp
  linarith only [S.pvalue]

end Site

end
end SPR.N9.Billing

