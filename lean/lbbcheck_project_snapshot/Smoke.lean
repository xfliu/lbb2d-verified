import Mathlib
example : Real.sqrt 4 = 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
theorem smoke : (2:ℝ) ≤ Real.sqrt 5 := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
#print axioms smoke
