import SPR.N8.Central.Readings

/-!
# Two ways of reading the residual at its physical scale

Keep the normalization at zero for the first comparison. For the
second comparison the variable base can be either zero or r.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle Chord

namespace Data

variable (A : Data)

def g := G A.p₄ 0 A.N A.n
def mass := P₀ A.p₄ 0 A.N A.n

theorem g_pos {t : ℝ} (ht : 0 < t) (hn : t < A.N) (hs : 0 < A.S.eval t) :
    0 < A.g t :=
  div_pos (Z_pos A.pos ht (hn.trans A.Nn) (A.res_pos hs)) (sub_pos.mpr hn)

theorem ga : 0 < A.g A.a := A.g_pos A.ap
  (A.ab.trans (A.bx.trans (A.xy.trans A.yN))) A.sa

theorem gb : 0 < A.g A.b := A.g_pos A.bp (A.bx.trans (A.xy.trans A.yN)) A.sb

theorem g_eq {t : ℝ} (ht : 0 < t) (hn : t < A.N) :
    A.S.eval t = A.p₄.coeff 4 * A.g t * t * (A.N - t) * (A.n - t) *
      (A.v - t) ^ 2 * (A.u - t) ^ 2 := by
  have h₁ := sub_pos.mpr hn
  have h₂ := sub_pos.mpr (hn.trans A.Nn)
  have h₃ := A.pos
  rw [A.fact.factor,g,G,Z,J,sub_zero]
  field_simp

theorem ratio_G {a b z : ℝ} (hz : 0 ≤ z) (ha : z < a) (hab : a < b) (hb : b < A.N) :
    let f := Chord.dist a b
    ratio a b A.S = G A.p₄ z A.N A.n b / G A.p₄ z A.N A.n a *
      (f z * f A.N * f A.n) * (f A.u * f A.v) ^ 2 := by
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr (ha.trans hab)
  have h₃ := sub_pos.mpr hb
  have h₄ := sub_pos.mpr (hab.trans hb)
  have h₅ := sub_pos.mpr (hb.trans A.Nn)
  have h₆ := sub_pos.mpr (hab.trans (hb.trans A.Nn))
  have hp := A.pos
  have ha' := hz.trans_lt ha
  have h₇ := A.fact.ray.nonneg _ ha'.le
  have h₈ := A.fact.ray.nonneg _ (ha'.trans hab).le
  have hf : Chord.dist a b z * Chord.dist a b A.N * Chord.dist a b A.n =
      (b-z)/(a-z)*((A.N-b)/(A.N-a))*((A.n-b)/(A.n-a)) := by
    simp only [Chord.dist,abs_sub_comm b A.N,abs_sub_comm a A.N,
      abs_sub_comm b A.n,abs_sub_comm a A.n,abs_of_pos h₁,abs_of_pos h₂,
      abs_of_pos h₃,abs_of_pos h₄,abs_of_pos h₅,abs_of_pos h₆]
  dsimp only
  rw [A.fact.ratio_eq,hf,ratio,abs_of_nonneg h₇,abs_of_nonneg h₈]
  unfold G Z J
  field_simp

end Data

end
end SPR.N8.Central
