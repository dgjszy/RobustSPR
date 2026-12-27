import SPR.N9.Anchor.Odds

/-!
# Factor all ratios from their actual physical ordinates
-/

namespace SPR.N9.Anchor

noncomputable section

open Polynomial Bands Ratio Normal

namespace Frame

variable (L : Frame)

private theorem ratio {P : ℝ[X]} {z k e f g h : ℝ} (hk : 0 < k)
    (he : ∀ t, P.eval t = k * ((t - e) * (t - f) * (t - g) * (t - h))) :
    P.eval z / P.eval L.τ =
      (e - z) / (e - L.τ) * ((f - z) / (f - L.τ)) * ((g - z) / (g - L.τ)) *
        ((h - z) / (h - L.τ)) := by
  rw [he,he,mul_div_mul_left _ _ hk.ne']
  simp only [div_mul_div_comm]
  congr 1 <;> ring

theorem P_a : L.P.eval L.a / L.P.eval L.τ =
    L.n L.r * L.n L.s * L.n L.h * L.n L.l :=
  L.ratio (e := L.r) (f := L.s) (g := L.h) (h := L.l)
    (L.valid.lead false) (L.valid.weak_eval false)

theorem P_b : L.P.eval L.b / L.P.eval L.τ =
    L.m L.r * L.m L.s * L.m L.h * L.m L.l :=
  L.ratio (e := L.r) (f := L.s) (g := L.h) (h := L.l)
    (L.valid.lead false) (L.valid.weak_eval false)

theorem C₀_a : L.C₀.eval L.a / L.C₀.eval L.τ =
    L.n L.c * L.n L.d * L.n L.j * L.n L.z :=
  L.ratio (e := L.c) (f := L.d) (g := L.j) (h := L.z)
    (L.valid.lead true) (L.valid.weak_eval true)

theorem C₀_b : L.C₀.eval L.b / L.C₀.eval L.τ =
    L.m L.c * L.m L.d * L.m L.j * L.m L.z :=
  L.ratio (e := L.c) (f := L.d) (g := L.j) (h := L.z)
    (L.valid.lead true) (L.valid.weak_eval true)

theorem F_a : L.F.eval L.a / L.F.eval L.τ =
    L.n L.ρ * L.n L.π * L.n L.γ * L.n L.δ :=
  L.ratio (e := L.ρ) (f := L.π) (g := L.γ) (h := L.δ)
    (L.valid.top false true) (L.valid.edge_eval false true)

theorem F_b : L.F.eval L.b / L.F.eval L.τ =
    L.m L.ρ * L.m L.π * L.m L.γ * L.m L.δ :=
  L.ratio (e := L.ρ) (f := L.π) (g := L.γ) (h := L.δ)
    (L.valid.top false true) (L.valid.edge_eval false true)

theorem H₀_a : L.H₀.eval L.a / L.H₀.eval L.τ =
    L.n L.η * L.n L.B * L.n L.L₀ * L.n L.o :=
  L.ratio (e := L.η) (f := L.B) (g := L.L₀) (h := L.o)
    (L.valid.top true false) (L.valid.edge_eval true false)

theorem H_b : L.H.eval L.b / L.H.eval L.τ =
    L.m L.ξ * L.m L.A * L.m L.N * L.m L.W :=
  L.ratio (e := L.ξ) (f := L.A) (g := L.N) (h := L.W)
    (L.valid.top true true) (L.valid.edge_eval true true)

end Frame

end
end SPR.N9.Anchor

