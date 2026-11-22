import Lbbcheck.CertSqf64Eval
import Lbbcheck.CertSqf256Eval

/-!
# `0 ≤ eps ≤ 1` for the exported `eps` (decided on the parsed export, like the checker)

`check_sound` does not export `eps ≤ 1`; the reliability theorem needs `0 ≤ ε ≤ 1`.
-/

open LbbExec LbbCheck

/-- `0 ≤ epsn`, `0 < epsd`, `epsn ≤ epsd`. -/
def epsOk (c : Cert) : Bool :=
  decide (0 ≤ c.epsn) && decide (0 < c.epsd) && decide (c.epsn ≤ c.epsd)

theorem sqf64EpsOk : epsOk sqf64 = true := by native_decide
theorem sqf256EpsOk : epsOk sqf256 = true := by native_decide

theorem rEps_bounds (c : Cert) (h : epsOk c = true) : 0 ≤ rEps c ∧ rEps c ≤ 1 := by
  simp only [epsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold rEps
  have hd : (0 : ℝ) < c.epsd := by exact_mod_cast h2
  constructor
  · exact div_nonneg (by exact_mod_cast h1) hd.le
  · rw [div_le_one hd]; exact_mod_cast h3
