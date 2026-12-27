import SPR.N9.Fall.Cost

/-!
# Prices at the first true upper-even and lower-odd roots
-/

namespace SPR.N9.Fall

noncomputable section


open Polynomial Bands Normal Ratio

namespace Frame

variable (F : Frame)


theorem ai : F.a < F.i := F.ac.trans (F.cπ.trans F.πi)
theorem aA : F.a < F.A := F.ai.trans F.iA
theorem ak : F.a < F.k := F.af.trans F.fk
theorem ah : F.a < F.h := F.av.trans F.vh
theorem an : F.a < F.n := F.ah.trans F.hn
theorem aN : F.a < F.N := F.ah.trans F.hN

private theorem edge (e u : Bool) (x : ℝ) : (F.D.A e u).eval x =
    (F.D.A e u).coeff 4 * ((F.D.z e u 0 - x)*(F.D.z e u 1 - x)*
      (F.D.z e u 2 - x)*(F.D.z e u 3 - x)) := by
  rw [F.valid.edge_eval]
  ring

theorem first_even :
    F.E'.eval F.a < F.E.coeff 4 * (F.η-F.a)*(F.A-F.a)*(F.k-F.a)*(F.n-F.a) := by
  have h := F.valid.width_mono false F.ear.pos F.aρ.le
  have hz : F.E'.eval F.ρ = 0 := F.valid.root _ _ _
  change (F.E'-F.E).eval F.a ≤ (F.E'-F.E).eval F.ρ at h
  rw [eval_sub,eval_sub,hz] at h
  unfold E at h
  rw [F.edge false false F.a,F.edge false false F.ρ] at h
  change F.E'.eval F.a - F.E.coeff 4*((F.α-F.a)*(F.i-F.a)*(F.k-F.a)*(F.n-F.a)) ≤
    0 - F.E.coeff 4*((F.α-F.ρ)*(F.i-F.ρ)*(F.k-F.ρ)*(F.n-F.ρ)) at h
  have he : 0 < F.E.coeff 4 := F.valid.top _ _
  have h₁ := F.ρc.trans (F.cπ.trans F.πi)
  have h₂ := h₁.trans (F.if₀.trans F.fk)
  have h₃ := h₂.trans (F.kh.trans F.hn)
  have hm := mul_lt_mul (sub_lt_sub_left F.aρ F.k) (sub_le_sub_left F.aρ.le F.n)
    (sub_pos.mpr h₃) (sub_pos.mpr F.ak).le
  have hy := mul_lt_mul_of_pos_left hm
    (mul_pos (mul_pos he (sub_pos.mpr F.αρ)) (sub_pos.mpr h₁))
  have hh := mul_lt_mul (sub_lt_sub_right F.ρη F.a) (sub_le_sub_right F.iA.le F.a)
    (sub_pos.mpr F.ai) (sub_pos.mpr F.aη).le
  have ht := mul_lt_mul_of_pos_right hh (mul_pos (mul_pos he (sub_pos.mpr F.ak))
    (sub_pos.mpr F.an))
  have h₄ := mul_pos (mul_pos (mul_pos (mul_pos he (sub_pos.mpr F.aρ)) (sub_pos.mpr F.αρ))
    (sub_pos.mpr F.ak)) (sub_pos.mpr F.an)
  linarith only [h,hy,ht,h₄]

theorem first_odd :
    F.H'.coeff 4 * (F.η-F.a)*(F.A-F.a)*(F.N-F.a)*(F.W-F.a) < F.H.eval F.a := by
  have h := F.valid.width_mono true F.ear.pos F.aη.le
  have hz : F.H.eval F.η = 0 := F.valid.root _ _ _
  change (F.H'-F.H).eval F.a ≤ (F.H'-F.H).eval F.η at h
  rw [eval_sub,eval_sub,hz] at h
  unfold H' at h
  rw [F.edge true true F.a,F.edge true true F.η] at h
  change F.H'.coeff 4*((F.ξ-F.a)*(F.A-F.a)*(F.N-F.a)*(F.W-F.a))-F.H.eval F.a ≤
    F.H'.coeff 4*((F.ξ-F.η)*(F.A-F.η)*(F.N-F.η)*(F.W-F.η))-0 at h
  have he : 0 < F.H'.coeff 4 := F.valid.top _ _
  have h₁ := F.ηξ.trans (F.ξπ.trans (F.πi.trans F.iA))
  have h₂ := h₁.trans (F.Av.trans (F.vh.trans F.hN))
  have h₃ := h₂.trans (F.Nn.trans F.nW)
  have hm := mul_lt_mul (sub_lt_sub_left F.aη F.N) (sub_le_sub_left F.aη.le F.W)
    (sub_pos.mpr h₃) (sub_pos.mpr F.aN).le
  have hy := mul_lt_mul_of_pos_left hm
    (mul_pos (mul_pos he (sub_pos.mpr F.ηξ)) (sub_pos.mpr h₁))
  have ht := mul_pos (mul_pos (mul_pos (mul_pos he (sub_pos.mpr F.ηξ)) (sub_pos.mpr F.aη))
    (sub_pos.mpr F.aN)) (sub_pos.mpr (F.aη.trans h₃))
  linarith only [h,hy,ht]

end Frame

end
end SPR.N9.Fall

