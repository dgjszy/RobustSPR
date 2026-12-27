import SPR.N9.Spur.Line

/-!
# Sign of the interpolating cubic and position of its first root
-/

namespace SPR.N9.Spur

noncomputable section

open Polynomial SPR.N8
open SPR.N8.Twin (Pair quad)
open SPR.N8.Middle (Width)
open SPR.N8.Five (Layout Form)
namespace Line

variable {B : Data} (F : Line B)

def diff (t : ℝ) := B.H.eval t + F.f t * B.V t

theorem rising :
    Nonempty (Form.Rising F.diff (B.H.coeff 3 + F.w) B.u B.v B.x B.y) := by
  have h : Form 3 (B.H.coeff 3 + F.w) F.diff := by
    simpa only [mul_one,diff] using! (Form.poly B.hd).add (F.form.mul B.Vform)
  apply h.rise B.uv B.vx B.xy
  · rw [diff,F.u]
    have he := B.upos
    field_simp
    linarith only [B.hu]
  · rw [diff,F.v]
    have h := B.vpos
    field_simp
    linarith only [B.hv]
  · simpa [diff,Layout.V] using B.hx
  · simpa [diff,Layout.V] using B.hy

theorem dominates : B.D.coeff 4 < F.w := by
  obtain ⟨R⟩ := F.rising
  linarith only [R.pos,B.upper]

theorem pos : 0 < F.w := (B.dw.coeff 4).trans_lt F.dominates

theorem zero : ∃ β, B.a < β ∧ β < B.u ∧ ∀ t, F.f t = F.w * (t - β) := by
  obtain ⟨R⟩ := F.rising
  have hn := R.left B.au.le
  unfold diff at hn
  have ha : F.f B.a < 0 := neg_of_mul_neg_left
    (by linarith only [hn,B.ha] : F.f B.a * B.V B.a < 0) (B.Vearly B.ax).le
  have hu := pos_of_mul_pos_left (F.u.symm ▸ div_pos (B.dw.pos B.u B.upos) B.upos :
    0 < F.f B.u * B.V B.u) (B.Vearly B.ux).le
  obtain ⟨β,hb,hu,he⟩ := F.form.root B.au ha hu
  refine ⟨β,hb,hu,fun t => ?_⟩
  rw [F.form.affine] at he ⊢
  linear_combination he

end Line


end
end SPR.N9.Spur

