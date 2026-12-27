import SPR.N8.Vertical.Image
import SPR.N8.Vertical.Late
import SPR.N8.Vertical.Transform

/-!
# The two radius bounds and the normalized early centre
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Projection
open Horizontal (node Frame quadAt)

namespace Mapped

variable {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

theorem late (h : Early P.toLayout Q) : C.N < F.h := by
  rw [Residual.N,← p.y]
  apply mul_lt_mul_of_pos_left _ F.sp
  rw [Horizontal.chi,lt_div_iff₀ (sub_pos.mpr P.dy)]
  apply lt_of_pow_lt_pow_left₀ 2 (sub_pos.mpr P.cy).le
  apply lt_of_mul_lt_mul_right _ p.second.dp.le
  rw [mul_pow,mul_right_comm,p.second.sq]
  simpa only [mul_comm] using P.disk_late h

theorem upper (h : Early P.toLayout Q) : C.m ≤ C.e ∧ C.e ≤ 1 ∧ (F.A + F.B) / 2 ≤ C.m := by
  have ht := disk p.first P.ap P.ab P.bc P.cd (P.early_radius h) P.early_center
  rw [p.a,p.b] at ht
  exact ht

theorem far (hm : P.b < P.M.m) : C.n ≤ C.g :=
  center p.second (P.bp.trans hm).le

theorem near (hm : P.M.m ≤ P.b) : C.n ≤ 1 ∧ C.g ≤ 1 := by
  obtain ⟨_,hn,hg,_⟩ := p.second.earlier
    (show 0 < (P.b+P.c)/2 by linarith only [P.bp,P.bc])
    (by linarith only [hm,P.bc]) (by linarith only [P.bc]) P.cd
  exact ⟨hn,hg⟩

theorem soft (h : Early P.toLayout Q) :
    C.e ^ 2 * (1 + F.O ^ 2) < 2 * F.O ^ 2 := by
  have hd := P.dp
  have he : C.e^2*(P.d^2+P.c^2) < 2*P.c^2 := by
    apply lt_of_mul_lt_mul_right _ p.first.dp.le
    rw [mul_right_comm,p.first.sq]
    have ha := P.early_radius h
    have hb : P.L.p < P.c^2 := ha.trans (by
      rw [pow_two]
      exact (mul_lt_mul_of_pos_right P.ac P.bp).trans (mul_lt_mul_of_pos_left P.bc P.cp))
    have ht : 0 < P.d^2-P.c^2 := sub_pos.mpr (pow_lt_pow_left₀ P.cd P.cp.le (by decide))
    have hr := mul_pos (mul_pos P.early_center P.cp) (sq_pos_of_pos (sub_pos.mpr P.cd))
    unfold Twin.Pair.val Twin.quad
    linarith only [hr,mul_pos ht (sub_pos.mpr hb)]
  rw [← p.O]
  field_simp
  linarith only [he]

theorem hard (h : Early P.toLayout Q) (hm : P.b < P.M.m) : C.e < F.O := by
  rw [← p.O,lt_div_iff₀ P.dp]
  apply lt_of_pow_lt_pow_left₀ 2 P.cp.le
  apply lt_of_mul_lt_mul_right _ p.first.dp.le
  rw [mul_pow,mul_right_comm,p.first.sq]
  have h₁ : P.L.p/P.c + P.L.p/P.d < 2*P.L.m := by
    have ha := P.ap
    have hb := P.bp
    have he : P.L.p/P.a+P.L.p/P.b < 2*P.L.m := by
      field_simp
      linarith only [P.disk h hm]
    refine lt_of_le_of_lt (add_le_add ?_ ?_) he
    · exact div_le_div_of_nonneg_left P.L.pp.le ha P.ac.le
    · exact div_le_div_of_nonneg_left P.L.pp.le hb (P.bc.trans P.cd).le
  have := P.cp
  have := P.dp
  field_simp at h₁
  unfold Twin.Pair.val Twin.quad
  linarith only [mul_lt_mul_of_pos_right h₁ (sub_pos.mpr P.cd)]

end Mapped

end
end SPR.N8.Vertical
