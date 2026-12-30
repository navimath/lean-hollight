import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_REAL_ADD_AC :
  ∀ (n m p : ℝ), m + n = n + m ∧ m + n + p = m + (n + p) ∧ m + (n + p) = n + (m + p)

axiom hol_REAL_ADD_RINV :
  ∀ (x : ℝ), x + -x = ↑(0 : ℕ)

axiom hol_REAL_EQ_ADD_LCANCEL :
  ∀ (x y z : ℝ), (x + y = x + z) = (y = z)

axiom hol_REAL_EQ_ADD_RCANCEL :
  ∀ (x y z : ℝ), (x + z = y + z) = (x = y)

axiom hol_REAL_MUL_RZERO :
  ∀ (x : ℝ), x * ↑(0 : ℕ) = ↑(0 : ℕ)

axiom hol_REAL_MUL_LZERO :
  ∀ (x : ℝ), ↑(0 : ℕ) * x = ↑(0 : ℕ)

axiom hol_REAL_NEG_NEG :
  ∀ (x : ℝ), - -x = x

axiom hol_REAL_MUL_RNEG :
  ∀ (x y : ℝ), x * -y = -(x * y)

axiom hol_REAL_MUL_LNEG :
  ∀ (x y : ℝ), -x * y = -(x * y)

axiom hol_REAL_NEG_ADD :
  ∀ (x y : ℝ), -(x + y) = -x + -y

axiom hol_REAL_ADD_RID :
  ∀ (x : ℝ), x + ↑(0 : ℕ) = x

axiom hol_REAL_NEG_0 :
  -(↑(0 : ℕ) : ℝ) = (↑(0 : ℕ) : ℝ)

axiom hol_REAL_LE_LNEG :
  ∀ (x y : ℝ), (-x ≤ y) = (↑(0 : ℕ) ≤ x + y)

axiom hol_REAL_LE_NEG2 :
  ∀ (x y : ℝ), (-x ≤ -y) = (y ≤ x)

axiom hol_REAL_LE_RNEG :
  ∀ (x y : ℝ), (x ≤ -y) = (x + y ≤ ↑(0 : ℕ))

axiom hol_REAL_OF_NUM_POW :
  ∀ (x n : ℕ), (↑x : ℝ) ^ n = (↑(x ^ n) : ℝ)

axiom hol_REAL_POW_NEG :
  ∀ (x : ℝ) (n : ℕ), (-x) ^ n = if Even n then x ^ n else -x ^ n

axiom hol_REAL_ABS_NUM :
  ∀ (n : ℕ), |((↑n : ℝ))| = (↑n : ℝ)

axiom hol_REAL_ABS_NEG :
  ∀ (x : ℝ), |(-x)| = |(x)|
