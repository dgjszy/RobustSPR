import SPR.N9.Terminal.Front

/-!
# Sixteen disjoint open windows

Adjacent windows share K, Y and γ. No sign is required at i, k or n.
-/
namespace SPR.N9.Terminal
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

def lowEnd : Fin 16 → ℝ := ![0,C.α,C.z,C.a,C.e,C.π,C.b,C.stop,C.K,C.v,C.x,C.Y,C.γ,C.y,C.p,C.δ]
def highEnd : Fin 16 → ℝ := ![C.ω,C.gate.z₀,C.a,C.gate.e₀,C.π,C.b,C.stop,C.K,C.v,C.x,C.Y,C.γ,C.y,C.p,C.N,C.q]

theorem separate (i : Fin 15) : C.highEnd i.castSucc ≤ C.lowEnd i.succ := by
  fin_cases i
  · exact (C.ωα).le
  · exact C.gate.zs
  · exact le_rfl
  · exact C.gate.es
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact (C.Nδ).le

private theorem gap {p : ℝ[X]} {a b : ℝ} {s : Bool} (h : a < b)
    (ha : Signed s (p.eval a)) (hb : Signed (!s) (p.eval b)) :
    ∃ z, (a < z ∧ z < b) ∧ p.eval z = 0 := by
  cases s
  · exact intermediate_value_Ioo h.le p.continuous.continuousOn
      (show 0 ∈ Set.Ioo (p.eval a) (p.eval b) from ⟨ha,hb⟩)
  · exact intermediate_value_Ioo' h.le p.continuous.continuousOn
      (show 0 ∈ Set.Ioo (p.eval b) (p.eval a) from ⟨hb,ha⟩)

theorem root (i : Fin 16) :
    ∃ z, (C.lowEnd i < z ∧ z < C.highEnd i) ∧ C.L.eval z = 0 := by
  fin_cases i
  · exact gap (C.origin) C.sign0 C.signω
  · exact gap C.gate.az C.signα C.gate.first
  · exact gap C.gate.za C.gate.next C.gate.middle
  · exact gap C.gate.ae C.gate.middle C.gate.before
  · exact gap (C.gate.ex.trans C.ξπ) C.gate.last C.signπ
  · exact gap (C.πb) C.signπ C.signb
  · exact gap C.bu C.signb C.signu
  · exact gap C.above C.signu C.signK
  · exact gap (C.Kv) C.signK C.signv
  · exact gap (C.vd.trans C.dx) C.signv C.signx
  · exact gap (C.xk.trans C.kY) C.signx C.signY
  · exact gap (C.Yγ) C.signY C.signγ
  · exact gap (C.γn.trans C.ny) C.signγ C.signy
  · exact gap (C.yj.trans C.jp) C.signy C.signp
  · exact gap (C.pN) C.signp C.signN
  · exact gap (C.δq) C.signδ C.signq

end Chart

end
end SPR.N9.Terminal
