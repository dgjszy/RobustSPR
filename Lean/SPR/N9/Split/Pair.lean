import SPR.N9.Split.Evaluate
import SPR.N9.Split.Bounds

/-!
# Transfer from a pair of quartics with nonnegative coefficient differences
-/

namespace SPR.N9.Split

noncomputable section

open Polynomial

/-- The two endpoint quartics of one true axis. A root at zero is allowed. -/
structure Pair where
  W : ℝ[X]
  α : ℝ
  i : ℝ
  k : ℝ
  n : ℝ
  ρ : ℝ
  π : ℝ
  γ : ℝ
  δ : ℝ
  κ : ℝ
  μ : ℝ
  κp : 0 < κ
  μp : 0 < μ
  a0 : 0 ≤ α
  ar : α < ρ
  rs : ρ < π
  si : π < i
  ik : i < k
  kg : k < γ
  gd : γ < δ
  dn : δ < n
  deg : W.natDegree ≤ 4
  nn : ∀ j, 0 ≤ W.coeff j
  one : 0 < W.coeff 1
  three : 0 < W.coeff 3
  prod : ∀ t : ℝ, W.eval t =
    μ * ((t-ρ)*(t-π)*(t-γ)*(t-δ)) - κ * ((t-α)*(t-i)*(t-k)*(t-n))

namespace Pair

variable (F : Pair)

theorem ip : 0 < F.i := ((F.a0.trans_lt F.ar).trans F.rs).trans F.si
theorem kp : 0 < F.k := F.ip.trans F.ik
theorem gp : 0 < F.γ := F.kp.trans F.kg
theorem dp : 0 < F.δ := F.gp.trans F.gd
theorem np : 0 < F.n := F.dp.trans F.dn

def near : Side :=
  ⟨F.α / F.i,F.ρ / F.i,F.π / F.i,div_nonneg F.a0 F.ip.le,
    div_lt_div_of_pos_right F.ar F.ip,div_lt_div_of_pos_right F.rs F.ip,
    (div_lt_one F.ip).mpr F.si⟩

def far : Side :=
  ⟨F.k / F.n,F.k / F.δ,F.k / F.γ,(div_pos F.kp F.np).le,
    div_lt_div_of_pos_left F.kp F.dp F.dn,div_lt_div_of_pos_left F.kp F.gp F.gd,
    (div_lt_one F.gp).mpr F.kg⟩

def p := F.μ * F.γ * F.δ / (F.κ * F.k * F.n)

def scale : Scale :=
  ⟨F.i / F.k,F.p,F.near,F.far,div_pos F.ip F.kp,(div_lt_one F.kp).mpr F.ik,
    div_pos (mul_pos (mul_pos F.μp F.gp) F.dp) (mul_pos (mul_pos F.κp F.kp) F.np)⟩

theorem sy : F.scale.y = F.i / F.γ := by
  change F.i / F.k * (F.k / F.γ) = _
  field_simp [F.kp.ne']

theorem sz : F.scale.z = F.i / F.δ := by
  change F.i / F.k * (F.k / F.δ) = _
  field_simp [F.kp.ne']

theorem sw : F.scale.w = F.i / F.n := by
  change F.i / F.k * (F.k / F.n) = _
  field_simp [F.kp.ne']

theorem scaled (t : ℝ) :
    F.W.eval (F.i * t) = F.κ * F.k * F.n * F.i^2 * F.scale.value t := by
  rw [F.prod,Scale.value,F.sy,F.sz,F.sw]
  simp only [scale,near,p]
  field_simp [F.κp.ne',F.ip.ne',F.kp.ne',F.np.ne',F.gp.ne',F.dp.ne']
  ring

theorem valid : F.scale.Positive :=
  F.scale.from_width F.deg F.nn F.one F.three
    (mul_pos (mul_pos (mul_pos F.κp F.kp) F.np) (pow_pos F.ip 2)) F.ip F.scaled

end Pair
end
end SPR.N9.Split

