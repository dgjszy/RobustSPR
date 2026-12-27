import SPR.N9.EndPair.Opening

/-!
# Fifteen disjoint open intervals independent of the initial contact
-/
namespace SPR.N9.EndPair
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View

namespace Chart
variable (C : Chart)

def lowEnd : Fin 15 → ℝ := ![C.α,C.a,C.b,C.gate,C.π,C.u,C.v,C.K,C.f,C.g,C.Y,C.L,C.w,C.p,C.δ]
def highEnd : Fin 15 → ℝ := ![C.stop₁,C.b,C.stop₃,C.ξ,C.u,C.v,C.i,C.f,C.g,C.B,C.γ,C.w,C.p,C.N,C.q]

theorem separate (i : Fin 14) : C.highEnd i.castSucc ≤ C.lowEnd i.succ := by
  fin_cases i
  · exact C.door.zs
  · exact le_rfl
  · exact C.door.es
  · exact (C.ξπ).le
  · exact le_rfl
  · exact le_rfl
  · exact (C.iK).le
  · exact le_rfl
  · exact le_rfl
  · exact (C.BY).le
  · exact (C.γL).le
  · exact le_rfl
  · exact le_rfl
  · exact (C.Nδ).le


private theorem locate_gap {p : ℝ[X]} {a b : ℝ} {s : Bool} (h : a < b)
    (ha : Signed s (p.eval a)) (hb : Signed (!s) (p.eval b)) :
    ∃ z, (a < z ∧ z < b) ∧ p.eval z = 0 := by
  cases s
  · exact intermediate_value_Ioo h.le p.continuous.continuousOn
      (show 0 ∈ Set.Ioo (p.eval a) (p.eval b) from ⟨ha,hb⟩)
  · exact intermediate_value_Ioo' h.le p.continuous.continuousOn
      (show 0 ∈ Set.Ioo (p.eval b) (p.eval a) from ⟨hb,ha⟩)

theorem locate (i : Fin 15) :
    ∃ z, (C.lowEnd i < z ∧ z < C.highEnd i) ∧ C.Lp.eval z = 0 := by
  fin_cases i
  · exact locate_gap C.door.az C.signα C.door.first
  · exact locate_gap C.ab C.door.next C.door.middle
  · exact locate_gap C.door.ae C.door.middle C.door.before
  · exact locate_gap C.gateξ C.door.last C.signξ
  · exact locate_gap (C.πu) C.signπ C.signu
  · exact locate_gap (C.us.trans C.sv) C.signu C.signv
  · exact locate_gap (C.vi) C.signv C.signi
  · exact locate_gap (C.Kf) C.signK C.signf
  · exact locate_gap (C.fd.trans C.dg) C.signf C.signg
  · exact locate_gap (C.gB) C.signg C.signB
  · exact locate_gap (C.Yγ) C.signY C.signγ
  · exact locate_gap (C.Lw) C.signL C.signw
  · exact locate_gap (C.wj.trans C.jp) C.signw C.signp
  · exact locate_gap (C.pN) C.signp C.signN
  · exact locate_gap (C.δq) C.signδ C.signq

end Chart

end
end SPR.N9.EndPair
