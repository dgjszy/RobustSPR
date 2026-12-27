import SPR.N9.CubicCut.Strip

/-!
# Finite sign test for a linear term and two positive poles
-/
namespace SPR.N9.CubicCut
noncomputable section

open SPR.N8

def H (e b c : ℝ) := b^2-3*e*c
def J (e b c k : ℝ) := 2*b^3-9*e*b*c+27*e^2*k

theorem depress (e b c k u : ℝ) :
    curve (H e b c) (J e b c k) (b+3*e*u) = 27*e^2*poly e b c k u := by
  unfold curve H J poly
  ring

theorem positive_ray {e k : ℝ} (he : 0 < e) (hk : 0 < k) (b c : ℝ) :
    (∃ u, 0 < u ∧ poly e b c k u < 0) ↔ signs b (H e b c) (J e b c k) := by
  have hp : 0 < 27*e^2 := by positivity
  have hx : 0 < curve (H e b c) (J e b c k) b := by
    simpa [poly] using ((mul_pos hp hk).trans_eq
      (show 27*e^2*k = curve (H e b c) (J e b c k) (b+3*e*0) by rw [depress]; simp [poly]))
  rw [← check hx]
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨_,lt_add_of_pos_right b (mul_pos (by positivity) hu),
      (depress ..).trans_lt (mul_neg_of_pos_of_neg hp h)⟩
  rintro ⟨y,hy,h⟩
  have hv : 0 < 3*e := by positivity
  have hq := depress e b c k ((y-b)/(3*e))
  rw [mul_div_cancel₀ _ hv.ne',add_sub_cancel] at hq
  refine ⟨_,div_pos (sub_pos.mpr hy) hv,?_⟩
  by_contra! hn
  exact h.not_ge (hq.symm ▸ mul_nonneg hp.le hn)

def pass (t e k d m : ℝ) :=
  let b := B t e k d m
  let c := C t e k m
  signs b (H e b c) (J e b c k)

/-- The sign of the linear term d is unrestricted. -/
theorem iff_pass {t e k : ℝ} (ht : 0 < t) (he : 0 < e) (hk : 0 < k) (d m : ℝ) :
    (∃ w, 0 < w ∧ w < t ∧ m+(e/(t-w)+k/w+d*w) < 0) ↔ pass t e k d m :=
  (strip ht e k d m).trans (positive_ray he hk _ _)

end
end SPR.N9.CubicCut
