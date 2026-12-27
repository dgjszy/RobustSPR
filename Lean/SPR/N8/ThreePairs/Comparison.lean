import SPR.N8.ThreePairs.Product

/-!
# Strict two-point comparison using the same upper spectrum

Both lower-even contacts annihilate the same corner. Its two equations
eliminate the even weak factor from the ratio. Strictness follows from
the opposite signs of the upper odd endpoint at the two contacts.
-/

namespace SPR.N8.Chord

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

theorem ratio_cancel {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {P A Q H : ℝ[X]}
    (ex : P.eval x * A.eval x + x * Q.eval x * H.eval x = 0)
    (ey : P.eval y * A.eval y + y * Q.eval y * H.eval y = 0) :
    ratio x y P * ratio x y A = y/x * (ratio x y Q * ratio x y H) := by
  have e₁ : |P.eval x * A.eval x| = x * (|Q.eval x| * |H.eval x|) := by
    rw [eq_neg_of_add_eq_zero_left ex,abs_neg,abs_mul,abs_mul,abs_of_pos hx,mul_assoc]
  have e₂ : |P.eval y * A.eval y| = y * (|Q.eval y| * |H.eval y|) := by
    rw [eq_neg_of_add_eq_zero_left ey,abs_neg,abs_mul,abs_mul,abs_of_pos hy,mul_assoc]
  rw [← ratio_mul,ratio,eval_mul,eval_mul,e₁,e₂,mul_div_mul_comm,
    mul_div_mul_comm,ratio,ratio]

/-- A strict upper bound on the chord ratio before pairing its factors. -/
theorem compare {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {P A Q H F S : ℝ[X]}
    (ex : P.eval x * A.eval x + x * Q.eval x * H.eval x = 0)
    (ey : P.eval y * A.eval y + y * Q.eval y * H.eval y = 0)
    (sx : S.eval x = P.eval x * F.eval x + x * Q.eval x * H.eval x)
    (sy : S.eval y = P.eval y * F.eval y + y * Q.eval y * H.eval y)
    (hsy : 0 ≤ S.eval y) (hpx : 0 < P.eval x) (hfx : 0 < F.eval x)
    (hqx : Q.eval x < 0) (hqy : Q.eval y < 0) (hhx : H.eval x < 0) (hhy : 0 < H.eval y) :
    0 < S.eval x ∧ 0 < ratio x y A ∧
      ratio x y S * ratio x y A <
        y/x * (ratio x y Q * ratio x y H * ratio x y F) := by
  have h₁ := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hx hqx) hhx
  have h₂ := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hy hqy) hhy
  have hap : 0 < ratio x y A := by
    have hax : A.eval x ≠ 0 := by intro h; rw [h,mul_zero,zero_add] at ex; exact h₁.ne' ex
    have hay : A.eval y ≠ 0 := by intro h; rw [h,mul_zero,zero_add] at ey; exact h₂.ne ey
    exact div_pos (abs_pos.mpr hay) (abs_pos.mpr hax)
  have hf := mul_pos hpx hfx
  have hx' : P.eval x * F.eval x < S.eval x := by linarith only [sx,h₁]
  have hy' : S.eval y < P.eval y * F.eval y := by linarith only [sy,h₂]
  have h₃ := hf.trans hx'
  have h₄ := hsy.trans_lt hy'
  have hlt : ratio x y S < ratio x y P * ratio x y F := by
    rw [← ratio_mul,ratio,ratio,eval_mul,eval_mul,abs_of_pos hf,abs_of_pos h₄,
      abs_of_nonneg hsy,abs_of_pos h₃,div_lt_div_iff₀ h₃ hf]
    exact (mul_lt_mul_of_pos_right hy' hf).trans (mul_lt_mul_of_pos_left hx' h₄)
  refine ⟨h₃,hap,(mul_lt_mul_of_pos_right hlt hap).trans_eq ?_⟩
  rw [mul_right_comm, ratio_cancel hx hy ex ey, mul_assoc]

/-- Once the physical contacts have been identified, the ten-factor
comparison gives strict descent after removing the three double roots. -/
theorem three_factors {K : Box 8} {W : Witness K} {d : Bool} {x y u v w c₁ c₂ c₃ : ℝ}
    (h : Order W d u v x y w c₁ c₂ c₃) {P Q S : ℝ[X]} (hd : Q.natDegree ≤ 3)
    (h₁ : Q.eval c₁ = 0) (h₂ : Q.eval c₂ = 0) (h₃ : Q.eval c₃ = 0)
    (hx : 0 < x)
    (ex : P.eval x * (E K d false).eval x + x * Q.eval x * (H K d true).eval x = 0)
    (ey : P.eval y * (E K d false).eval y + y * Q.eval y * (H K d true).eval y = 0)
    (hs : ∀ t, S.eval t = P.eval t * (E K d true).eval t + t * Q.eval t * (H K d true).eval t)
    (hsy : 0 ≤ S.eval y) (hpx : 0 < P.eval x) (hfx : 0 < (E K d true).eval x)
    (hqx : Q.eval x < 0) (hqy : Q.eval y < 0)
    (hhx : (H K d true).eval x < 0) (hhy : 0 < (H K d true).eval y) :
    0 < S.eval x ∧ ratio x y S < y / x *
      (dist x y u ^ 2 * dist x y v ^ 2 *
        (dist x y c₃ * dist x y (W.band d 4 true) * dist x y (W.band d 5 true))) := by
  obtain ⟨hpos,hr,ht⟩ := compare hx (hx.trans h.xy) ex ey (hs x) (hs y) hsy hpx hfx
    hqx hqy hhx hhy
  have hn : Q ≠ 0 := by intro hz; simp [hz] at hqx
  have hp := product_three h hn hd h₁ h₂ h₃
  refine ⟨hpos,lt_of_mul_lt_mul_right ?_ hr.le⟩
  rw [mul_assoc (y/x)]
  exact ht.trans_le (mul_le_mul_of_nonneg_left hp (div_pos (hx.trans h.xy) hx).le)

/-- Once the physical contacts have been identified, the ten-factor
comparison gives strict descent after removing the three double roots. -/
theorem two_factors {K : Box 8} {W : Witness K} {d : Bool} {x y u v w c₁ c₂ c₃ : ℝ}
    (h : Order W d u v x y w c₁ c₂ c₃) {P Q S : ℝ[X]} (hd : Q.natDegree ≤ 3)
    (h₁ : Q.eval c₁ = 0) (h₂ : Q.eval c₂ = 0) (h₃ : Q.eval c₃ = 0)
    (hx : 0 < x)
    (ex : P.eval x * (E K d false).eval x + x * Q.eval x * (H K d true).eval x = 0)
    (ey : P.eval y * (E K d false).eval y + y * Q.eval y * (H K d true).eval y = 0)
    (hs : ∀ t, S.eval t = P.eval t * (E K d true).eval t + t * Q.eval t * (H K d true).eval t)
    (hsy : 0 ≤ S.eval y) (hpx : 0 < P.eval x) (hfx : 0 < (E K d true).eval x)
    (hqx : Q.eval x < 0) (hqy : Q.eval y < 0)
    (hhx : (H K d true).eval x < 0) (hhy : 0 < (H K d true).eval y) :
    0 < S.eval x ∧ ratio x y S < y / x *
      (dist x y u ^ 2 * dist x y v ^ 2 *
        (dist x y c₃ * dist x y (W.band d 4 true))) := by
  obtain ⟨hp,ht⟩ := three_factors h hd h₁ h₂ h₃ hx ex ey hs hsy hpx hfx hqx hqy hhx hhy
  have hn : y < W.band d 5 true :=
    h.y_third.trans (W.band_lt d (by decide))
  have he : dist x y (W.band d 5 true) ≤ 1 := by
    rw [dist,abs_sub_comm y,abs_sub_comm x,abs_of_pos (sub_pos.mpr hn),
      abs_of_pos (sub_pos.mpr (h.xy.trans hn)),div_le_one (sub_pos.mpr (h.xy.trans hn))]
    exact sub_le_sub_left h.xy.le _
  have ht' := dist_nonneg x y c₃
  have ht'' := dist_nonneg x y (W.band d 4 true)
  have hy := hx.trans h.xy
  refine ⟨hp,ht.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) he) (by positivity)) (by positivity)

/-- Replace the two remaining roots by the later double contact. -/
theorem descent {K : Box 8} {W : Witness K} {d : Bool} {x y u v w c₁ c₂ c₃ : ℝ}
    (h : Order W d u v x y w c₁ c₂ c₃) {P Q S : ℝ[X]} (hd : Q.natDegree ≤ 3)
    (h₁ : Q.eval c₁ = 0) (h₂ : Q.eval c₂ = 0) (h₃ : Q.eval c₃ = 0)
    (hx : 0 < x)
    (ex : P.eval x * (E K d false).eval x + x * Q.eval x * (H K d true).eval x = 0)
    (ey : P.eval y * (E K d false).eval y + y * Q.eval y * (H K d true).eval y = 0)
    (hs : ∀ t, S.eval t = P.eval t * (E K d true).eval t + t * Q.eval t * (H K d true).eval t)
    (hsy : 0 ≤ S.eval y) (hpx : 0 < P.eval x) (hfx : 0 < (E K d true).eval x)
    (hqx : Q.eval x < 0) (hqy : Q.eval y < 0)
    (hhx : (H K d true).eval x < 0) (hhy : 0 < (H K d true).eval y) :
    0 < S.eval x ∧ ratio x y S < y / x *
      (dist x y u ^ 2 * dist x y v ^ 2 *
        dist x y w ^ 2) := by
  obtain ⟨hp,ht⟩ := two_factors h hd h₁ h₂ h₃ hx ex ey hs hsy hpx hfx hqx hqy hhx hhy
  have h₄ : W.band d 4 false < W.band d 4 true := W.band_lt d (by decide)
  have h₅ := right h.xy (h.after.trans h.later) h.tail.le
  have h₆ := right h.xy (h.y_third.trans h₄) h.third.le
  refine ⟨hp,ht.trans_le ?_⟩
  rw [sq (dist x y w)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul h₅ h₆ (dist_nonneg ..) (dist_nonneg ..)) (by positivity))
      (div_pos (hx.trans h.xy) hx).le

end
end SPR.N8.Chord
