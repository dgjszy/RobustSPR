import SPR.N8.Shared44.Source
import SPR.N8.Bridge112.First

/-!
# Supply the two remaining corners from the true octic witness
-/

namespace SPR.N8.Shared44

open Polynomial

noncomputable section

open Scale44 General General.RadiusBound View Bridge112

variable {K : Box 8} {W : Witness K} {e : Bool}
    {t a b u v x y m p : Fin W.chart.rows}
    (R : W.Regular) (h : Bridge112.Pattern W.chart W.left W.right e t a b u v x y m p)
    (N : Lower44.Normal W false (Lower44.place R h.2))
    (hp : 0 < N.L.val (data R h N).s)

/-- The first seven contacts supply the same readings with either ending. -/
theorem at_second : 0 < N.L.val (data R h N).s := by
  let L := Lower44.place R h.2
  let P := data R h N
  have hx : L.X P.s = 0 := by change L.X L.s = 0; simp [Five.Layout.X]
  have ht : 0 < P.T P.s := mul_pos (mul_pos (mul_pos (P.wp.trans P.ws)
    (sub_pos.mpr P.sd)) (sub_pos.mpr (P.sd.trans P.dh |>.trans P.hj))) (sub_pos.mpr P.cs)
  have hb := P.sd.trans (P.dx.trans P.xb)
  have hn := hb.trans (P.bk.trans (P.kg.trans P.gn))
  have hh : P.H P.s < 0 := mul_neg_of_pos_of_neg
    (mul_pos (mul_pos P.gp (sub_pos.mpr hb)) (sub_pos.mpr hn)) (sub_neg.mpr (P.ew.trans P.ws))
  have he := first R h N P.s
  rw [N.left,read_e] at he
  change _ * (L.S N.L P.s + N.δ * L.X P.s * _) =
    _ * (L.X P.s * _ - P.T P.s * P.H P.s) at he
  rw [hx,mul_zero,zero_mul,zero_mul,add_zero,zero_sub] at he
  have hp' := (mul_left_cancel₀ N.sp.ne' he).trans_gt (neg_pos.mpr (mul_neg_of_pos_of_neg ht hh))
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp' (sq_nonneg _)) (sq_nonneg _)

def basis : Basis :=
  ⟨⟨data R h N,(bounds R h N).1,(bounds R h N).2.1,
    (data R h N).zz rfl⟩, N.L, hp⟩

def source : (basis R h N hp).Source := by
  let B := basis R h N hp
  let L := Lower44.place R h.2
  have he (z : ℝ) : B.S z = L.S N.L z := rfl
  have hx (z : ℝ) : B.X z = L.X z := rfl
  refine ⟨fun z => N.δ*(View.ev false (evenWidth K)).eval z,?_,?_,?_,?_,?_⟩
  · exact differentiable_const _ |>.mul (View.ev false (evenWidth K)).differentiable
  · intro i j hi hij
    exact mul_le_mul_of_nonneg_left ((W.even_width false).mono hi.le hij) N.dp.le
  · intro i j hi hij
    exact mul_le_mul_of_nonneg_left ((W.odd_width false).mono hi.le hij) N.gp.le
  · intro z
    change B.S z + B.X z * (N.δ * _) = (pos R h N).E z -
      (pos R h N).T z * (pos R h N).H z
    rw [he,hx]
    apply mul_left_cancel₀ N.sp.ne'
    rw [← first R h N,N.left]
    change _ = Five.scale W false * (L.S N.L z+N.δ*L.X z*(View.ev false (evenWidth K)).eval z)
    ring
  · intro z hz
    change 0 ≤ B.S z - (pos R h N).T z * (N.γ*(D K false).eval z)
    rw [he,read_t]
    have hh := W.spectrum_nonneg false false true z hz
    rw [N.low] at hh
    have hh' : 0 ≤ L.S N.L z+N.γ*L.T z*(D K false).eval z :=
      nonneg_of_mul_nonneg_right hh N.sp
    change 0 ≤ L.S N.L z - -L.T z * _
    linarith only [hh']

end
end SPR.N8.Shared44
