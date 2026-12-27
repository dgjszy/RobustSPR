import SPR.N9.Residues.Outer
import SPR.N9.Residues.Gains

/-!
# Transport along the first two contacts without changing the box
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

def cut := edge L.a L.b

theorem bL₃ : L.b < L.L₃ := L.bγ.trans L.γL₃
theorem bo : L.b < L.o := (L.bL₃.trans L.L₃N).trans
  ((L.ok.upper true true (by decide : (2 : Fin 4) < 3)).trans L.W₄o)
theorem bl : L.b < L.l := L.bδ.trans (L.δy.trans L.yl)
theorem bj : L.b < L.j := L.bγ.trans L.γj
theorem bz : L.b < L.z := L.bq.trans L.qz
theorem bs : L.b < L.s := L.bξ.trans L.ξs
theorem bπ : L.b < L.π := L.bξ.trans L.ξπ
theorem bd : L.b < L.d := L.bA.trans L.Ad

theorem cut_P :
    (L.cut L.r * L.cut L.s * L.cut L.h * L.cut L.l) *
        (L.cut L.ρ * L.cut L.π * L.cut L.γ * L.cut L.δ) * L.a =
      L.b * (L.cut L.c * L.cut L.d * L.cut L.j * L.cut L.z) *
        (L.cut L.η * L.cut L.B * L.cut L.L₃ * L.cut L.o) := by
  have ha : L.X.eval L.a * L.F₁.eval L.a + L.a * L.C.eval L.a * L.H.eval L.a = 0 :=
    L.zero L.a₀ (by decide) (by decide)
  have hb : L.X.eval L.b * L.F₁.eval L.b + L.b * L.C.eval L.b * L.H.eval L.b = 0 :=
    L.zero L.b₀ (by decide) (by decide)
  have hx : L.X.eval L.a < 0 := L.a₀.sign false
  apply balance_gain (mul_ne_zero hx.ne (L.ok.first false true L.aρ).ne') ha
  have h {e : ℝ} (he : L.b < e) := (L.ab.trans he).ne
  simp only [X,F₁,C,H,L.ok.edge_eval,L.ok.weak_eval] at hb ⊢
  change L.X.coeff 4 * ((L.b-L.r)*(L.b-L.s)*(L.b-L.h)*(L.b-L.l)) *
    (L.F₁.coeff 4 * ((L.b-L.ρ)*(L.b-L.π)*(L.b-L.γ)*(L.b-L.δ))) +
    L.b * (L.C.coeff 4 * ((L.b-L.c)*(L.b-L.d)*(L.b-L.j)*(L.b-L.z))) *
    (L.H.coeff 4 * ((L.b-L.η)*(L.b-L.B)*(L.b-L.L₃)*(L.b-L.o))) = 0 at hb
  rw [gain_four L.b L.ra.ne' (h L.bs) (h L.bh) (h L.bl),
    gain_four L.b L.aρ.ne (h L.bπ) (h L.bγ) (h L.bδ),
    gain_four L.b (h L.bc) (h L.bd) (h L.bj) (h L.bz),
    gain_four L.b (L.aρ.trans L.ρη).ne (h L.bB) (h L.bL₃) (h L.bo)] at hb
  exact hb

end Row
end
end SPR.N9.Residues
