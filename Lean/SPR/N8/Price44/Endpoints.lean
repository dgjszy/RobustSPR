import SPR.N8.Price44.Bounds

/-!
# Reading finite endpoint fractions and interpolating affine bounds
-/

namespace SPR.N8.Price44

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

def val (q : Fr) := (q.n:ℝ)/q.d

theorem exactVal (q : Fr) (hd : 0 < q.d) : Lo q (val q) ∧ Hi q (val q) := by
  have hp : (0:ℝ) < q.d := by exact_mod_cast hd
  have h : val q*q.d = q.n := div_mul_cancel₀ _ hp.ne'
  exact ⟨⟨by unfold val; positivity,h.ge⟩,⟨by unfold val; positivity,h.le⟩⟩

theorem below {q : Fr} {x : ℝ} (h : Lo q x) (hd : 0 < q.d) : val q ≤ x :=
  (div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < q.d)).mpr h.le

theorem above {q : Fr} {x : ℝ} (h : Hi q x) (hd : 0 < q.d) : x ≤ val q :=
  (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < q.d)).mpr h.le

theorem vacuous {x : ℝ} {q : Fr} (hx : 0 ≤ x) (hd : q.d = 0) : Hi q x :=
  ⟨hx,by simp [hd]⟩


end Test

end
end SPR.N8.Price44
