import SPR.N9.Projection.Angle

/-!
# One permitted auxiliary m realizes every projected lower bound
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Projection
variable (P : Data)

namespace Tests
variable {P} (g : P.Tests)
include g

theorem s1 : P.s < 1 := by
  have he := P.ss.trans_lt g.Y1
  nlinarith only [he,sq_nonneg (P.s - 1)]

theorem hs1 : P.h * P.s ^ 2 < 1 := by
  rw [P.ss]
  exact (mul_lt_of_lt_one_left P.Yp P.h1).trans g.Y1

omit g in
theorem proj_aux {d : ℝ} (w : P.Range d) (h : P.s ≤ d) :
    P.h * P.s * d < 1 :=
  (mul_le_of_le_one_right (mul_pos P.hp P.sp).le w.m1).trans_lt
    ((mul_lt_of_lt_one_left P.sp P.h1).trans_le (h.trans w.m1))

/-- At the scale maximum the square loss is either zero or bounded by the projected one. -/
theorem select {d : ℝ} (w : P.Range d) (h : P.s ≤ d) :
    ∃ m, P.Range m ∧ P.proj d * P.h ≤ P.angular m * P.t := by
  have hi := sub_pos.mp (single P.bp P.b1 w.sq1)
  have hd := proj_aux w h
  rcases le_total P.ρ d with hl|hl
  · refine ⟨d,w,?_⟩
    rw [← P.scale_eq w]
    have ha := sub_pos.mp (w.root g P.tp P.t1)
    have hx : P.h * P.s * (P.scale * d) < 1 := by
      rw [← P.sc_eq,show P.h * (P.scale * P.ρ) * (P.scale * d) =
        d * P.ρ * (P.h * P.scale ^ 2) by ring,P.sc_sq]
      exact ha
    have he : P.s ≤ P.scale * d := P.sc_eq.ge.trans (mul_le_mul_of_nonneg_left hl P.scp.le)
    exact mul_le_mul_of_nonneg_right (curve_order P.hp hi g.hs1 hx hd he
      (mul_le_of_le_one_left w.mpos.le P.sc1.le)) P.hp.le
  have wr : P.Range P.ρ :=
    ⟨P.rhop,g.rho1.le,w.low.trans (pow_le_pow_left₀ w.mpos.le hl 2)⟩
  refine ⟨P.ρ,wr,?_⟩
  have hr := sub_pos.mp (single P.bp P.b1 wr.sq1)
  rw [← P.scale_eq wr,P.sc_eq,peak hr g.hs1,← peak hi g.hs1]
  exact mul_le_mul_of_nonneg_right (curve_order P.hp hi g.hs1 (by
    rw [mul_assoc,← sq]; exact g.hs1) hd le_rfl h) P.hp.le

theorem projected {d Z C : ℝ} (w : P.Range d) (h : P.s ≤ d)
    (hz : 0 ≤ Z) (u : P.Gap Z C) :
    P.proj d * (C + P.h) * (Z + P.b) < C - Z := by
  obtain ⟨m,hm,he⟩ := g.select w h
  have ht := g.tilted hm u hz
  have hc := hz.trans_lt u.pos
  have hb := add_pos_of_nonneg_of_pos hz P.bp
  have hu := mul_lt_mul_of_pos_right ht (mul_pos P.tp (add_pos hc P.hp))
  have hv := mul_le_mul_of_nonneg_right he
    (mul_pos (mul_pos (add_pos hc P.tp) (add_pos hc P.hp)) hb).le
  apply lt_of_mul_lt_mul_right _ (mul_pos P.hp (add_pos hc P.tp)).le
  linarith only [hu,hv,mul_pos (mul_pos hc (sub_pos.mpr P.th)) (sub_pos.mpr u.pos)]
end Tests
end
end SPR.N9.Plane.Data
