import SPR.N8.Hermite445.Second
import SPR.N8.Lower445.Shift

/-!
# Double tangencies on the physical comparison spectrum
-/

namespace SPR.N8.Hermite445

noncomputable section

open Polynomial

open Filter Topology Scale44 Shared44 Lower445

namespace Physical

variable (B : Reading)

def arc : Arc := ⟨B.P.r, B.P.s, B.P.τ, B.L⟩

def k (t : ℝ) := B.data.E t *
    (1 + (B.P.h - B.P.x) * (1 / (B.P.x - t))) * (1 + (B.P.l - B.P.z) * (1 / (B.P.z - t))) *
    (1 / (B.P.x - t)) * (1 / (B.P.z - t))

abbrev Valid :=
  (∀ t, 0 < t → 0 ≤ B.P.E t - B.P.T t * B.P.H t) ∧
    Nonempty (Jet B.P.a B.P.b B.data.E)

def slope (H : Valid B) : Jet B.P.a B.P.b (k B) := by
  have hx := B.P.bs.trans B.sx
  have hy := B.P.bs.trans B.sy
  have hh := B.P.xz.trans B.zy
  have hl := B.zy.trans (B.P.hj.trans B.P.jl)
  exact ((((Classical.choice H.2).mul (Jet.fraction B.P.ab hx hh.le)).mul
    (Jet.fraction B.P.ab hy hl.le)).mul (Jet.recip B.P.ab hx)).mul (Jet.recip B.P.ab hy)

def factor (t : ℝ) := ((t - B.P.x) * (t - B.P.z)) ^ 2

theorem price {t : ℝ} (ht : t < B.P.x) :
    factor B t * k B t = (B.P.h - t) * (B.P.l - t) * B.data.E t := by
  have hx := sub_pos.mpr ht
  have hy := sub_pos.mpr (ht.trans B.P.xz)
  unfold factor k
  rw [← neg_sub B.P.x t, ← neg_sub B.P.z t, neg_mul_neg]
  field_simp
  ring

theorem decomposition {t : ℝ} (ht : t < B.P.x) :
    factor B t * ((arc B).W t - (arc B).D t * k B t) = B.P.E t - B.P.T t * B.P.H t := by
  rw [mul_sub, mul_left_comm (factor B t), price B ht, ← B.data.eq]
  unfold factor arc Arc.W Arc.D Basis.S Basis.X
  ring

theorem factor_pos {t : ℝ} (ht : t < B.P.x) : 0 < factor B t :=
  sq_pos_of_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht.ne)
    (sub_ne_zero.mpr (ht.trans B.P.xz).ne))

theorem touch (H : Valid B) {t : ℝ} (hp : 0 < t) (ht : t < B.P.x)
    (he : B.P.E t = B.P.T t * B.P.H t) : (arc B).Touch (k B) t := by
  constructor
  · have hh := decomposition B ht
    rw [he, sub_self] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (factor_pos B ht).ne')
  · filter_upwards [lt_mem_nhds hp, gt_mem_nhds ht] with x hx hy
    have hh := H.1 x hx
    rw [← decomposition B hy] at hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (factor_pos B hy))

theorem readings (H : Valid B) :
    (arc B).Touch (k B) B.P.a ∧ (arc B).Touch (k B) B.P.b :=
  ⟨touch B H B.P.ap (B.P.ab.trans (B.P.bs.trans B.sx)) B.P.firstEq,
    touch B H (B.P.ap.trans B.P.ab) (B.P.bs.trans B.sx) B.P.secondEq⟩

end Physical

end
end SPR.N8.Hermite445
