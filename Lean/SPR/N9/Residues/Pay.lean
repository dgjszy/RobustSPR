import SPR.N9.Residues.Gains

/-!
# Separate the two moving roots from the four paid pairs
-/
namespace SPR.N9.Residues
noncomputable section

theorem pay {r s h l u p g t c d j z v B w o q a b : ℝ}
    (he : r * s * h * l * (u * p * g * t) * a = b * (c * d * j * z) * (v * B * w * o))
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hj : 0 < j) (hz : 0 < z) (hB : 0 < B)
    (hv : 0 < -v) (hw : 0 < w * o) (ht : 0 < t)
    (hr : b < r * a) (hu : -v < -u) (hh : d < h) (hg : B < g) (hl : j < l)
    (hpair : w * o < q * t) (hZ : z < 1) : s * p < c * q := by
  have step {x y z t : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : x < z) (ht : y < t) :
      x * y < z * t := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hz ht.le hx.le (hy.trans ht)
  have hm := step (mul_pos hb hv) (mul_pos hd hB) (step hb hv hr hu) (step hd hB hh hg)
  have hn := step (mul_pos hj hz) hw (step hj hz hl hZ) hpair
  have hi := step (mul_pos (mul_pos hb hv) (mul_pos hd hB))
    (mul_pos (mul_pos hj hz) hw) hm hn
  let k := r * a * -u * (h * g) * l * t
  have hk : 0 < k := mul_pos (mul_pos (mul_pos (mul_pos (hb.trans hr) (hv.trans hu))
    (mul_pos (hd.trans hh) (hB.trans hg))) (hj.trans hl)) ht
  apply lt_of_mul_lt_mul_left _ hk.le
  unfold k
  linarith only [he,mul_lt_mul_of_pos_left hi hc]

end
end SPR.N9.Residues
