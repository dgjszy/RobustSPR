import SPR.N9.Residues.Inner
import SPR.N9.Residues.RawChart

/-!
# The lower odd value pays for the full increment of the upper block
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

def inside (t e : ℝ) := (e - t) / (L.q - e)

theorem high_gain (t : ℝ) : L.H₁.eval t =
    L.inside t L.ξ * L.inside t L.A * L.inside t L.N * L.inside t L.W₄ * L.H₁.eval L.q := by
  have he (e : ℝ) : edge L.q t e = -L.inside t e := by
    unfold edge inside
    rw [← div_neg,neg_sub]
  have hg := gain_four (c := L.H₁.coeff 4) t L.ξq.ne' L.Aq.ne' L.Nq.ne' L.W₄q.ne'
  simp only [he,neg_mul,mul_neg,neg_neg] at hg
  unfold H₁
  rw [L.ok.edge_eval,L.ok.edge_eval true true L.q]
  exact hg

theorem Hq_pos : 0 < L.H₁.eval L.q := L.last true true L.W₄q
theorem Ha_pos : 0 < L.H.eval L.a := L.ok.first true false (L.aρ.trans L.ρη)

theorem odd_rebate :
    L.H₁.eval L.a - L.H₁.eval L.η ≤ L.H.eval L.a := by
  have he := L.ok.width_mono true L.ap (L.aρ.trans L.ρη).le
  rw [Data.W,eval_sub,eval_sub,L.ok.root true false 0] at he
  change L.H₁.eval L.a - L.H.eval L.a ≤ L.H₁.eval L.η - 0 at he
  linarith only [he]

theorem volume :
    L.raw L.η * (L.raw L.A + L.raw L.ξ - L.raw L.η) *
      L.raw L.N * L.raw L.W₄ * L.H₁.eval L.q < L.H.eval L.a := by
  have h1 := L.ηb.trans L.bξ
  have h2 := L.ηb.trans L.bA
  have h3 := L.ηb.trans (L.bL₃.trans L.L₃N)
  have h4 := h3.trans (L.ok.upper true true (by decide : (2 : Fin 4) < 3))
  have hp {t : ℝ} (h : L.η < t) (k : t < L.q) : 0 < L.inside L.η t :=
    div_pos (sub_pos.mpr h) (sub_pos.mpr k)
  have h {e : ℝ} (he : L.η < e) (hq : e < L.q) :
      L.inside L.η e < L.raw e - L.raw L.η := inner_step (L.aρ.trans L.ρη) he hq
  have hv := inner_bill L.yaη (hp h1 L.ξq) (hp h2 L.Aq) (hp h3 L.Nq) (hp h4 L.W₄q)
    (h h1 L.ξq) (h h2 L.Aq) (h h3 L.Nq) (h h4 L.W₄q)
  refine lt_of_lt_of_le ?_ L.odd_rebate
  rw [L.high_gain L.a,L.high_gain L.η,← sub_mul]
  exact mul_lt_mul_of_pos_right hv L.Hq_pos

end Row
end
end SPR.N9.Residues
