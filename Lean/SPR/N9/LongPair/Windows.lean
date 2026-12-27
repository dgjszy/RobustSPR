import SPR.N9.LongPair.Front

/-!
# Sixteen open windows including the common last margin
-/
namespace SPR.N9.LongPair
noncomputable section

open Polynomial Bands Ratio Shift

namespace Chart
variable (C : Chart)

def lowEnd : Fin 16 → ℝ := ![C.α,C.a,C.b,C.t₀,C.π,C.u,C.v,C.K,C.f,C.g,C.Y,C.L,C.w,C.p,C.δ,C.e]
def highEnd : Fin 16 → ℝ := ![C.gate.z₀,C.b,C.gate.e₀,C.ξ,C.u,C.v,C.i,C.f,C.g,C.B,C.γ,C.w,C.p,C.N,C.q,C.o]

theorem separate (i : Fin 15) : C.highEnd i.castSucc ≤ C.lowEnd i.succ := by
  fin_cases i
  · exact C.gate.zs
  · exact le_refl C.b
  · exact C.gate.es
  · exact (C.ξπ).le
  · exact le_refl C.u
  · exact le_refl C.v
  · exact (C.iK).le
  · exact le_refl C.f
  · exact le_refl C.g
  · exact (C.BY).le
  · exact (C.γL).le
  · exact le_refl C.w
  · exact le_refl C.p
  · exact (C.Nδ).le
  · exact (C.ql.trans (C.lz.trans C.ze)).le

private theorem gap {p : ℝ[X]} {a b : ℝ} {s : Bool} (h : a < b)
    (ha : Signed s (p.eval a)) (hb : Signed (!s) (p.eval b)) :
    ∃ z, (a < z ∧ z < b) ∧ p.eval z = 0 := by
  cases s
  · exact intermediate_value_Ioo h.le p.continuous.continuousOn
      (show 0 ∈ Set.Ioo (p.eval a) (p.eval b) from ⟨ha,hb⟩)
  · exact intermediate_value_Ioo' h.le p.continuous.continuousOn
      (show 0 ∈ Set.Ioo (p.eval b) (p.eval a) from ⟨hb,ha⟩)

theorem locate (i : Fin 16) :
    ∃ z, (C.lowEnd i < z ∧ z < C.highEnd i) ∧ C.Lp.eval z = 0 := by
  fin_cases i
  · exact gap C.gate.az C.signα C.gate.first
  · exact gap C.gate.za C.gate.next C.gate.middle
  · exact gap C.gate.ae C.gate.middle C.gate.before
  · exact gap C.gate.ex C.gate.last C.signξ
  · exact gap (C.πu) C.signπ C.signu
  · exact gap (C.us.trans C.sv) C.signu C.signv
  · exact gap (C.vi) C.signv C.signi
  · exact gap (C.Kf) C.signK C.signf
  · exact gap (C.fd.trans C.dg) C.signf C.signg
  · exact gap (C.gB) C.signg C.signB
  · exact gap (C.Yγ) C.signY C.signγ
  · exact gap (C.Lw) C.signL C.signw
  · exact gap (C.wj.trans C.jp) C.signw C.signp
  · exact gap (C.pN) C.signp C.signN
  · exact gap (C.δq) C.signδ C.signq
  · exact gap C.eo C.signe C.signo

end Chart

end
end SPR.N9.LongPair
