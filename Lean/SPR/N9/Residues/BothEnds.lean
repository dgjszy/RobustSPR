import SPR.N9.Residues.Unit

/-!
# Weak products transported all the way from q to a
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

theorem cut_raw (e : ℝ) : edge L.q L.a e = -L.raw e := by
  rw [edge,raw,← div_neg,neg_sub]

theorem weak_even :
    L.X.eval L.a = L.raw L.r * L.raw L.s * L.raw L.h * L.raw L.l * L.X.eval L.q := by
  have h := gain_four (c := L.X.coeff 4) L.a (L.ra.trans L.aq).ne' L.sq.ne' L.hq.ne'
    (L.lm.trans L.mq).ne'
  simp only [L.cut_raw,neg_mul,mul_neg,neg_neg] at h
  unfold X
  rw [L.ok.weak_eval,L.ok.weak_eval false L.q]
  exact h

theorem weak_odd :
    L.C.eval L.a = L.raw L.c * L.raw L.d * L.raw L.j * L.raw L.z * L.C.eval L.q := by
  have h := gain_four (c := L.C.coeff 4) L.a (L.cu.trans (L.uξ.trans L.ξq)).ne'
    L.dq.ne' (L.jδ.trans L.δq).ne' L.qz.ne
  simp only [L.cut_raw,neg_mul,mul_neg,neg_neg] at h
  unfold C
  rw [L.ok.weak_eval,L.ok.weak_eval true L.q]
  exact h

theorem amp_rows :
    -(-L.raw L.r * L.raw L.s * L.raw L.h * L.raw L.l) * L.X.eval L.q * L.F₁.eval L.a +
      L.a * (-(L.raw L.c * L.raw L.d * L.raw L.j * -L.raw L.z) * L.C.eval L.q) *
        L.H.eval L.a = 0 := by
  have he : L.X.eval L.a * L.F₁.eval L.a + L.a * L.C.eval L.a * L.H.eval L.a = 0 :=
    L.zero L.a₀ (by decide) (by decide)
  rw [L.weak_even,L.weak_odd] at he
  simpa only [neg_mul,mul_neg,neg_neg] using he

end Row
end
end SPR.N9.Residues
