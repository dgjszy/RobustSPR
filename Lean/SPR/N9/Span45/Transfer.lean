import SPR.N9.Span45.Upper

/-!
# Pay one of two roots by the unused central contact
-/
namespace SPR.N9.Across45.Layout
noncomputable section

open Polynomial Normal Bands Ratio
variable (L : Layout)

theorem top_log :
    Real.log L.top - Real.log (1+L.top) - Real.log L.bot =
      growth L.u L.v L.F - growth L.u L.v L.F₁ := by
  rw [L.last_price,top,bot,Real.log_div L.black.ne' L.Epos.ne',
    Real.log_div L.blue.ne' L.Epos.ne',Real.log_div (neg_pos.mpr L.red).ne' L.F₁_pos.ne',
    Real.log_neg_eq_log]
  unfold growth changeLog
  ring

theorem transfer {t : ℝ} (ht : t = L.h ∨ t = L.γ) :
    Real.log L.top - Real.log (1+L.top) - Real.log L.bot < L.gain L.β - L.gain t := by
  have hb := L.early.balance L.early₂ L.ok false true (by decide) (by decide)
  rw [L.early.edge_growth L.early₂ L.ok true true (by decide),
    L.early.weak_growth L.early₂ L.ok true,L.chord_P] at hb
  change L.gain L.r + L.gain L.s + L.gain L.h + L.gain L.l + growth L.u L.v L.F =
    L.gain 0+(L.gain L.c+L.gain L.d+L.gain L.j+L.gain L.z)+
    (L.gain L.ξ+L.gain L.β+L.gain L.N+L.gain L.O) at hb
  rw [L.top_log,L.chord_F₁]
  have hp : L.gain L.c < L.gain L.π := step_left L.uv
    (L.ca.trans (L.aξ.trans L.ξπ)) L.πu
  have hr : L.gain 0 < L.gain L.r := step_left L.uv L.rpos (L.rc.trans L.cu)
  have hs : L.gain L.ξ < L.gain L.s := step_left L.uv L.ξs L.su
  have hl : L.gain L.j < L.gain L.l := step_right L.uv L.vj (L.jm.trans (L.mp.trans L.pl))
  have hN : L.gain L.N < L.gain L.δ := step_right L.uv L.vN L.Nδ
  have hz : L.gain L.z < 0 := step_neg L.uv L.vz
  have ho : L.gain L.O < 0 := step_neg L.uv L.vO
  have hw : 0 < L.gain L.ρ := step_pos L.uv L.ρu
  have hd : L.gain L.d + L.gain t < L.gain L.h + L.gain L.γ := by
    rcases ht with rfl|rfl
    · rw [add_comm (L.gain L.h) (L.gain L.γ)]
      exact add_lt_add_left (step_right L.uv L.vd (L.dx.trans L.xγ)) _
    exact add_lt_add_left (step_right L.uv L.vd (L.dx.trans L.xh)) _
  linarith only [hb,hp,hr,hs,hl,hN,hz,ho,hw,hd]

end
end SPR.N9.Across45.Layout
