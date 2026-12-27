import SPR.N8.Radius.Read

/-!
# Curvature comparison for m = 2
-/

namespace SPR.N8.Radius

open Polynomial

noncomputable section

open Lean.Grind.CommRing Slope.Test Slope.Mixed

private theorem test2_0 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy' : y < 1) :
    let a := N 4+x
    let e := N 0+N 4*y
    0 ≤ c₀ 2 4 a e ∧
    0 ≤ c₁ 2 4 a e := by
  let a : Expr := N 4+.var 3
  let e : Expr := N 0+N 4*.var 0
  exact ⟨sound (e := c₀ 2 4 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl,
    sound (e := c₁ 2 4 a e) (by decide +kernel)
      hy hy' le_rfl zero_lt_one le_rfl zero_lt_one hx le_rfl⟩

theorem payment2 {a e L : ℝ} (ha : 4 ≤ a) (h0 : 0 ≤ e) (he : e < 4)
    (hp : 0 ≤ L) :
    0 ≤ c₀ 2 4 a e + L * c₁ 2 4 a e := by
  obtain ⟨x,hx,ha'⟩ := exists_nonneg_add_of_le ha
  have h4 := he
  obtain ⟨y,hy,hy',hy''⟩ := split h0 h4
  have h := test2_0 hx hy hy'
  dsimp only at h
  norm_num [N] at h hy''
  rw [ha',← hy''] at h
  exact add_nonneg h.1 (mul_nonneg hp h.2)

end
end SPR.N8.Radius
