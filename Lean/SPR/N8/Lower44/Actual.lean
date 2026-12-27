import SPR.N8.Lower44.Normal
import SPR.N8.Lower44.Roots

/-!
# Cancelling the even scale and reading the two lower axes
-/

namespace SPR.N8.Lower44

open Polynomial

noncomputable section

open General General.RadiusBound TailPeak Five View

variable {K : Box 8} {W : Witness K} {o : Bool}
  {t a u v x y m p : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o true t a u v x y m p)

def trueE (W : Witness K) (o e : Bool) := quartic
  (W.band o 0 e) (W.band o 2 e) (W.band o 4 e) (W.band o 6 e)

def trueH (W : Witness K) (o e : Bool) := cubic
  (W.band o 1 e) (W.band o 3 e) (W.band o 5 e)

theorem value (W : Witness K) (o e : Bool) (z : ℝ) :
    (E K o e).eval z = (E K o e).leadingCoeff * trueE W o e z := by
  have hp := E_zero W.stable o e
  have hn : E K o e ≠ 0 := by intro hz; simp [hz] at hp
  rw [(W.even_four o e).factor hn]
  unfold trueE quartic
  ring

variable (N : Normal W o (place R h))

theorem normalized : N.δ * (E K o false).leadingCoeff = 1 := by
  apply mul_left_cancel₀ N.sp.ne'
  rw [← mul_assoc,N.lead,mul_one,scale]

theorem endWidth :
    N.δ * (ev o (evenWidth K)).eval (W.band o 1 false) ≤
      -trueE W o false (W.band o 1 false) := by
  let z := W.band o 1 false
  have hh : (E K o true).eval z < 0 := by
    have hp := ((W.even_four o true).top (E_zero W.stable _ _) (W.band_pos _ _ _)).1
    rw [value W]
    unfold trueE quartic
    apply mul_neg_of_pos_of_neg hp
    apply mul_neg_of_neg_of_pos
    · apply mul_neg_of_neg_of_pos
      · apply mul_neg_of_neg_of_pos
        · exact sub_neg.mpr (W.band_lt o (by decide))
        · exact sub_pos.mpr (W.band_lt o (by decide))
      · exact sub_pos.mpr (W.band_lt o (by decide))
    · exact sub_pos.mpr (W.band_lt o (by decide))
  rw [← even_gap,eval_sub,mul_sub,value W o false,← mul_assoc,normalized R h N,one_mul]
  unfold z at hh
  linarith only [mul_neg_of_pos_of_neg N.dp hh]

def gain := N.γ * -(H K o false).coeff 3

theorem lower (z : ℝ) :
    (place R h).S N.L z = (place R h).X z * trueE W o false z +
    (place R h).T z * (gain R h N * trueH W o false z) := by
  have he := N.base z
  rw [View.spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X,N.axis,
    (amplitudes R h).2.2.2 z,← N.lead,value W,W.odd_factor] at he
  have ht := congrArg (fun q => scale W o * (place R h).X z * q * trueE W o false z)
    (normalized R h N)
  unfold trueH gain cubic
  apply mul_left_cancel₀ N.sp.ne'
  dsimp only at ht
  linarith only [he,ht]

end
end SPR.N8.Lower44
