import SPR.N8.Chord.Placement

/-!
# Algebraic readings of the five-contact pattern

Keep both lower-odd spectra and both actual even ends. Only the
upper even end changes at the optional fifth position. The ordinary
width has a zero constant coefficient in this orientation.
-/

namespace SPR.N8.Back

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

/-- The equation obtained by eliminating the two full contact values. -/
def Paired (L : Layout) :=
  let f := Chord.dist L.a L.b
  f L.r * f L.s * f L.h * f L.l * (f L.ρ * f L.f * f L.γ * f L.δ) =
    L.b / L.a * (f L.c * f L.d * f L.j * (f L.η * f L.β * f L.N))

/-- The unnormalized spectra satisfy all these identities simultaneously. -/
structure Physical extends Layout where
  P : ℝ[X]
  F : ℝ[X]
  E : ℝ[X]
  S : ℝ[X]
  U : ℝ[X]
  paired : Paired toLayout
  quartic : Middle.Four P r s h l
  low : Middle.Four F α i k n
  low_pos : 0 < F.eval 0
  width : Middle.Width E
  origin : E.coeff 0 = 0
  weak : Early.Ray S
  other : Early.Ray U
  deg : S.natDegree ≤ 8
  deg' : U.natDegree ≤ 8
  identity : ∀ v, S.eval v + P.eval v * E.eval v = U.eval v
  at_a : U.eval a = 0
  at_b : U.eval b = 0
  at_τ : S.eval τ = 0
  at_x : S.eval x = 0
  at_z : (if switched then U else S).eval z = 0
  sign_a : P.eval a < 0
  sign_b : P.eval b < 0
  f_a : 0 < F.eval a + E.eval a
  f_b : F.eval b + E.eval b < 0
  f_γ : F.eval γ + E.eval γ = 0
  f_z : switched = true → F.eval z + E.eval z < 0

variable {K : Box 8} (W : Witness K) {sw : Bool} {t a b x z : Fin W.chart.rows}

theorem measured (R : W.Regular) (h : Pattern W.chart W.left W.right sw t a b x z) :
    Paired (placement W R h) := by
  let P := ev true (evenAxis W.poly)
  let Q := od true (oddAxis W.poly)
  let v := W.atNode true
  have ha := h.2.2.2.2.2.2.2.1
  have hb := h.2.2.2.2.2.2.2.2.1
  have he (i) (hi : cell W.chart W.left W.right true i = 1) :
      P.eval (v i) * (E K true true).eval (v i) +
        v i * Q.eval (v i) * (H K true false).eval (v i) = 0 := by
    have hh := W.atNode_zero true i
    dsimp only at hh
    rw [hi] at hh
    change (View.spectrum K W.poly true true false).eval (v i) = 0 at hh
    simpa only [View.spectrum,eval_add,eval_mul,eval_X] using hh
  have hf := Chord.ratio_cancel (W.atNode_pos true a) (W.atNode_pos true b)
    (he a ha) (he b hb)
  have hp : P ≠ 0 := by
    have ha' := W.weak_even true a
    rw [ha] at ha'
    exact fun hh ↦ (show P.eval (v a) < 0 from ha').ne (by simp [hh])
  have hq : Q ≠ 0 := by
    have ha' := W.weak_odd true a
    rw [ha] at ha'
    exact fun hh ↦ (show 0 < Q.eval (v a) from ha').ne' (by simp [hh])
  have g := R.four true
  rw [Chord.ratio_four hp g.degree g.rs g.sh g.hk g.first g.second g.third g.fourth,
    W.ratio_even, W.ratio_odd, Chord.ratio_triple hq
      (od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _)))
      (R.root_mono true (by decide : (1 : Fin 7) < 3))
      (R.root_mono true (by decide : (3 : Fin 7) < 5))
      (R.root_odd _ _ rfl) (R.root_odd _ _ rfl) (R.root_odd _ _ rfl)] at hf
  exact hf

end
end SPR.N8.Back
