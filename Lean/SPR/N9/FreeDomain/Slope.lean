import SPR.N9.FreeDomain.Budget
import SPR.N9.FreeDomain.Physical

/-!
# A smaller admissible slope realizes the exact tabulated radius

Only the bounded full-price chart shrinks the radius. The two positive
residues remain the same when we lower the slope bound.
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open FreeTable FreeDomain SPR.N8.Intersection

private theorem reduce_slope {u x d r : ℝ} (hu : 0 < u) (hd : 0 < d)
    (hr : 0 < r) (hc : r ≤ x - u) :
    ∃ y, u < y ∧ y ≤ x ∧ (y - u) * (x + d) = r * (y + d) := by
  have hp : 0 < x + d - r := by linarith
  have hx : 0 < x + d := by linarith
  refine ⟨u + r * (u + d) / (x + d - r),lt_add_of_pos_right _
    (div_pos (mul_pos hr (add_pos hu hd)) hp),?_,?_⟩
  · rw [← le_sub_iff_add_le',div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hc hx.le]
  · field_simp
    ring

theorem ba_span : V.b * V.a * (V.l - 1) = V.z := by
  have h := V.az
  rw [z,sub_add_sub_cancel] at h
  rw [mul_assoc,h,mul_comm,V.bz.symm]

theorem slope_exists {q : Zone} {s : Tier} (h : V.Region q) (t : Stage V.τ V.m s) :
    let T := (s.real V.m).T
    ∃ H : V.Choice, H.T = T ∧
      (H.X * V.z - V.b * V.a) * V.height q T =
        q.r (V.price q T) V.b V.a * (H.X * V.z + V.intensity T * (1 - V.b * V.a)) := by
  intro T
  have hb := mul_pos V.bp V.ap
  have ht : 0 ≤ T := V.mp.le.trans t.low
  have hx : V.b * V.a < V.price q T := V.crosses h t.low
  have hr : 0 < q.r (V.price q T) V.b V.a ∧
      q.r (V.price q T) V.b V.a ≤ V.price q T - V.b * V.a := by
    unfold Zone.r
    split
    · next he =>
        have hw : q.full := by rw [he]; rfl
        exact ⟨mul_pos (hb.trans hx) (sub_pos.mpr V.a1),by
          linarith only [mul_le_mul_of_nonneg_right (V.full_price h t.low hw) V.ap.le]⟩
    · exact ⟨sub_pos.mpr hx,le_rfl⟩
  obtain ⟨y,hy,hy',he⟩ := reduce_slope hb
    (mul_pos (V.intensity_pos ht) V.lambda_pos) hr.1 hr.2
  have hs : 1 < y / V.z * (V.l - 1) := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ V.z_pos,one_mul]
    exact V.ba_span.symm.trans_lt (mul_lt_mul_of_pos_right hy (sub_pos.mpr V.oneL))
  have hc : V.ceiling * (1 + V.m * (y / V.z)) ≤ V.floor T := by
    apply le_trans _ (V.price_ok h t.low)
    have hz := V.z_pos
    have hm := V.mp
    have hp := V.ceiling_pos
    gcongr
  refine ⟨⟨T,y / V.z,ht,t.high,hc,hs⟩,rfl,?_⟩
  dsimp only
  rw [div_mul_cancel₀ _ V.z_pos.ne']
  exact he

end SPR.N9.FreeRate.View
end
