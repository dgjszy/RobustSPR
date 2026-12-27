import SPR.N9.Plane.Log

/-!
# Transfer both orientations without a sign choice for the divided difference
-/
namespace SPR.N9.Plane
noncomputable section

open RatioCost Twin
namespace Link
variable (U : Link)

theorem ratio {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    U.data.k * U.data.base (1 - x) = U.f x := by
  have hp := U.δp
  have hq := U.βp
  have ht := add_pos hx (U.P.dp.trans U.P.db)
  have hd : 1 - (1 + U.P.δ) / (1 + U.P.β) * (1 / (1 + U.P.δ)) * (1 - x) =
      (x + U.P.β) / (1 + U.P.β) := by
    field_simp
    ring
  simp only [Data.base,data,f]
  rw [hd,show 1 - (1 - U.P.D) / (1 - x) = (U.P.D - x) / (1 - x) from ?_]
  · rw [← mul_assoc]
    congr 1
    field_simp
    ring
  have hu := sub_pos.mpr hx'
  field_simp
  ring

theorem translate {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    U.data.k * U.data.first (1 - x) = U.g x ∧ U.data.k * U.data.last (1 - x) = U.j x := by
  have ht : U.data.z + (1 - x) = U.P.σ - x := by simp only [data]; ring
  have hu : U.data.c + (1 - x) = U.P.C - x := by simp only [data]; ring
  have hh : U.data.h - (1 - x) = x - U.P.H := by simp only [data]; ring
  have hd : 1 - U.data.a / (1 - x) = (U.P.D - x) / (1 - x) := by
    have hp := sub_pos.mpr hx'
    simp only [data]
    field_simp
    ring
  rw [Data.first,Data.last,← mul_assoc,U.ratio hx hx',ht,hu,hh,hd,sub_sub_cancel,
    ← mul_assoc,← mul_assoc,U.ratio hx hx']
  exact ⟨rfl,rfl⟩

theorem falls {f : ℝ → ℝ} (h : f (1 - U.S.x) < f (1 - U.S.y)) : U.data.falls f := by
  change (1 - U.t - (1 - U.P.B)) * (f (1 - U.t) - f (1 - U.P.B)) < 0
  rcases U.order with he|he
  · rw [← he.1,← he.2]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (sub_lt_sub_left U.S.xy _)) (sub_pos.mpr h)
  rw [← he.1,← he.2]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr (sub_lt_sub_left U.S.xy _)) (sub_neg.mpr h)

theorem slopes : U.data.falls U.data.first ∧ U.data.falls U.data.last := by
  obtain ⟨hx,hx'⟩ := U.translate U.S.xp U.S.x1
  obtain ⟨hy,hy'⟩ := U.translate U.S.yp U.S.y1
  obtain ⟨h,h'⟩ := U.rise
  rw [← hx,← hy] at h
  rw [← hx',← hy'] at h'
  exact ⟨U.falls (lt_of_mul_lt_mul_left h U.data.kp.le),
    U.falls (lt_of_mul_lt_mul_left h' U.data.kp.le)⟩

end Link

end
end SPR.N9.Plane
