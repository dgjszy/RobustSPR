import SPR.N8.Upper566.Spectra
import SPR.N8.Bridge112.Read

/-!
# Both leading coefficients and the normalized upper spectrum
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {t a b w v x m p q : Fin W.chart.rows}
  (R : W.Regular) (H : Pattern W.chart W.left W.right t a b w v x m p q)

open Lower44 Five

def evenScale (W : Witness K) := (ev false (evenAxis W.poly)).leadingCoeff
def oddScale (W : Witness K) := -(od false (oddAxis W.poly)).leadingCoeff

theorem amplitudes :
    0 < evenScale W ∧ 0 < scale W false ∧
    (View.spectrum K W.poly false true false).coeff 8 = scale W false ∧
    ∀ z, (ev false (evenAxis W.poly)).eval z = evenScale W * (place R H).X z := by
  let P := ev false (evenAxis W.poly)
  have hs : startLoss W.chart false = 0 := by simp [startLoss, H.1.1]
  have hp : 0 < P.eval 0 := W.positive_at_start _ hs
  have hn : P ≠ 0 := by intro he; simp [he] at hp
  obtain ⟨h₁,h₂⟩ := (R.four false).top hp (R.root_pos _ _)
  obtain ⟨h₃,h₄⟩ := (W.even_four false true).top (E_zero W.stable _ _) (W.band_pos _ _ _)
  rw [Bridge112.direct_top W] at h₃ h₄
  refine ⟨h₁, mul_pos h₁ h₃, ?_, fun z => ?_⟩
  · rw [W.spectrum_top, h₂, h₄]
    rfl
  · rw [(R.four false).factor hn]
    simp only [Frame.X, quartic, mul_assoc]
    rfl

theorem odd :
    0 < oddScale W ∧ ∀ z,
      z * (od false (oddAxis W.poly)).eval z = oddScale W * (place R H).T z := by
  let F := place R H
  let Q := od false (oddAxis W.poly)
  have qt := W.weak_odd false t
  rw [H.1.2.2.2.2.2.2.1] at qt
  change 0 < Q.eval F.τ at qt
  have hq : Q ≠ 0 := by intro hz; simp [hz] at qt
  have he (z : ℝ) : z * Q.eval z = oddScale W * F.T z := by
    let f : Fin 3 → ℝ := ![F.c, F.d, F.j]
    have hm : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact F.cs.trans F.sd
      · exact F.dx.trans (F.xh.trans F.hj)
    have hz (i : Fin 3) : Q.eval (f i) = 0 := by
      fin_cases i
      · exact R.root_odd false 1 rfl
      · exact R.root_odd false 3 rfl
      · exact R.root_odd false 5 rfl
    have hd : Q.natDegree ≤ 3 := od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _))
    conv_lhs => rw [factor_of_distinct_roots hq hd _ hm.injective hz, Fin.prod_univ_three]
    change _ = -Q.leadingCoeff * F.T z
    simp [f, Frame.T, cubic]
    ring
  refine ⟨?_, he⟩
  have ht := mul_pos F.tp qt
  rw [he] at ht
  have hc := F.head.trans (F.ra.trans (F.ab.trans F.bc))
  have hd := hc.trans (F.cs.trans F.sd)
  have hj := hd.trans (F.dx.trans (F.xh.trans F.hj))
  exact pos_of_mul_pos_left ht (mul_pos F.tp (mul_pos (mul_pos (sub_pos.mpr hc)
    (sub_pos.mpr hd)) (sub_pos.mpr hj))).le

theorem factor :
    ∃ L : Twin.Pair, ∀ z, (View.spectrum K W.poly false true false).eval z =
      scale W false * (place R H).P L z := by
  let F := place R H
  obtain ⟨_, hp, he, _⟩ := amplitudes R H
  have za := W.atNode_zero false a
  have zb := W.atNode_zero false b
  have zm := W.atNode_zero false m
  dsimp only at za zb zm
  obtain ⟨_, _, _, _, _, _, _, ca, cb, _, cm, _⟩ := H.1
  rw [ca] at za
  rw [cb] at zb
  rw [cm] at zm
  obtain ⟨L, hl⟩ := peel (W.ray false true false R.low)
    (Nat.le_of_add_right_le (W.spectrum_degree _ _ _)) (he.trans_gt hp)
    F.ap F.ab (F.bx.trans F.xz) za zb zm
  rw [he] at hl
  exact ⟨L, hl⟩

end
end SPR.N8.Upper566
