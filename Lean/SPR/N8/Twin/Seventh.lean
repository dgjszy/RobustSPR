import SPR.N8.Twin.Fourth

/-!
# The terminal seventh cell forces a double root
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

theorem Pair.center_zero (B : Pair) {t : ℝ} (ht : 0 < t) (hz : B.val t = 0) :
    B.m = t := by
  have hm : 0 < B.m := by
    by_contra! hh
    unfold val quad at hz
    linarith only [hz,sq_nonneg t,mul_nonpos_of_nonpos_of_nonneg hh ht.le,B.pp]
  have hh := B.lower hm.le t
  rw [hz] at hh
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))).symm

theorem from_seven {S Q : ℝ[X]} (P : Data S Q) {t : ℝ} (hl : P.l < t)
    (ht : Q.eval t = 0) : Nonempty (Neighbour P) := by
  obtain ⟨J,hJ⟩ := Head.extract P.ray P.qd P.xp P.xy P.xe P.ye
  obtain ⟨L,M,hf⟩ := Twin.split hJ.degree (hJ.top.trans_gt P.qtop) hJ.ray
  have he (s) := hJ.factor s
  simp_rw [hf,hJ.top] at he
  have hy := P.yh.trans (P.hl.trans hl)
  have hx := P.xy.trans hy
  have hp := P.yp.trans hy
  have hq : P.Late t :=
    ⟨(P.dh'.trans hl).le,by linarith only [hy,P.height,P.hl,hl]⟩
  rw [he] at ht
  have h₁ := (mul_eq_zero.mp ht).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hx.ne))
  have h₂ := (mul_eq_zero.mp h₁).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr hy.ne))
  rcases mul_eq_zero.mp h₂ with ha|hb
  · have hz := L.center_zero hp ((mul_eq_zero.mp ha).resolve_left P.qtop.ne')
    refine ⟨⟨M,L,hz.symm ▸ hq,fun s => ?_⟩⟩
    rw [he,mul_right_comm (Q.coeff 8) (L.val s)]
  · exact ⟨⟨L,M,(M.center_zero hp hb).symm ▸ hq,he⟩⟩

end
end SPR.N8.Twin
