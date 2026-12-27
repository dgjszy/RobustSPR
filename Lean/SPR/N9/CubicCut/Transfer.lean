import SPR.N9.CubicCut.Exact

/-!
# Removing the auxiliary point and the square roots from the two strip tests
-/
namespace SPR.N9.CubicCut
noncomputable section

open SPR.N8

theorem criterion {t e k d : ℝ} (ht : 0 < t) (he : 0 < e) (hk : 0 < k) (hd : 0 < d)
    (m z : ℝ) :
    (∀ y, 0 < y → y < t → 0 < k-d*y^2 → m + Recover115.test t e k d y < z) ↔
    pass t e k d (m-z) := by
  rw [← iff_pass ht he hk]
  have hc := Recover115.criterion (m := 1+m-z) ht he hk hd
  constructor
  · intro h
    obtain ⟨w,hw,hh,hr⟩ := hc.mpr (by
      intro y hy hy' hp
      linarith only [h y hy hy' hp])
    exact ⟨w,hw,hh,by linarith only [hr]⟩
  rintro ⟨w,hw,hh,hr⟩ y hy hy' hp
  have hs := hc.mp ⟨w,hw,hh,by linarith only [hr]⟩ y hy hy' hp
  linarith only [hs]

end
end SPR.N9.CubicCut
