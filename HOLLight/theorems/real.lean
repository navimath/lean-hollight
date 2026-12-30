import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_REAL_OF_NUM_LT :
  ∀ (m n : ℕ), ((↑m : ℝ) < (↑n : ℝ)) = (m < n)

axiom hol_REAL_OF_NUM_GE :
  ∀ (m n : ℕ), ((↑m : ℝ) ≥ (↑n : ℝ)) = (m ≥ n)

axiom hol_REAL_OF_NUM_GT :
  ∀ (m n : ℕ), ((↑m : ℝ) > (↑n : ℝ)) = (m > n)

axiom hol_REAL_OF_NUM_MAX :
  ∀ (m n : ℕ), max (↑m : ℝ) (↑n : ℝ) = (↑(max m n) : ℝ)

axiom hol_REAL_OF_NUM_MIN :
  ∀ (m n : ℕ), min (↑m : ℝ) (↑n : ℝ) = (↑(min m n) : ℝ)

axiom hol_REAL_OF_NUM_SUC :
  ∀ (n : ℕ), (↑n : ℝ) + (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ) = (↑(n + (1 : ℕ)) : ℝ)

axiom hol_REAL_OF_NUM_SUB :
  ∀ (m n : ℕ), m ≤ n → (↑n : ℝ) - (↑m : ℝ) = (↑(n - m) : ℝ)

axiom hol_REAL_OF_NUM_SUB_CASES :
  ∀ (m n : ℕ), (↑m : ℝ) - (↑n : ℝ) = if n ≤ m then (↑(m - n) : ℝ) else -(↑(n - m) : ℝ)

axiom hol_REAL_OF_NUM_CLAUSES :
  (∀ (m n : ℕ), ((↑m : ℝ) = (↑n : ℝ)) = (m = n)) ∧
    (∀ (m n : ℕ), ((↑m : ℝ) ≥ (↑n : ℝ)) = (m ≥ n)) ∧
      (∀ (m n : ℕ), ((↑m : ℝ) > (↑n : ℝ)) = (m > n)) ∧
        (∀ (m n : ℕ), ((↑m : ℝ) ≤ (↑n : ℝ)) = (m ≤ n)) ∧
          (∀ (m n : ℕ), ((↑m : ℝ) < (↑n : ℝ)) = (m < n)) ∧
            (∀ (m n : ℕ), max (↑m : ℝ) (↑n : ℝ) = (↑(max m n) : ℝ)) ∧
              (∀ (m n : ℕ), min (↑m : ℝ) (↑n : ℝ) = (↑(min m n) : ℝ)) ∧
                (∀ (m n : ℕ), (↑m : ℝ) + (↑n : ℝ) = (↑(m + n) : ℝ)) ∧
                  (∀ (m n : ℕ), (↑m : ℝ) * (↑n : ℝ) = (↑(m * n) : ℝ)) ∧ ∀ (x n : ℕ), (↑x : ℝ) ^ n = (↑(x ^ n) : ℝ)

axiom hol_REAL_MUL_AC :
  ∀ (n m p : ℝ), m * n = n * m ∧ m * n * p = m * (n * p) ∧ m * (n * p) = n * (m * p)

axiom hol_REAL_ADD_RDISTRIB :
  ∀ (x y z : ℝ), (x + y) * z = x * z + y * z

axiom hol_REAL_LT_LADD_IMP :
  ∀ (x y z : ℝ), y < z → x + y < x + z

axiom hol_REAL_LT_MUL :
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y → ↑(0 : ℕ) < x * y

axiom hol_REAL_EQ_ADD_LCANCEL_0 :
  ∀ (x y : ℝ), (x + y = x) = (y = ↑(0 : ℕ))

axiom hol_REAL_EQ_ADD_RCANCEL_0 :
  ∀ (x y : ℝ), (x + y = y) = (x = ↑(0 : ℕ))

axiom hol_REAL_LNEG_UNIQ :
  ∀ (x y : ℝ), (x + y = ↑(0 : ℕ)) = (x = -y)

axiom hol_REAL_RNEG_UNIQ :
  ∀ (x y : ℝ), (x + y = ↑(0 : ℕ)) = (y = -x)

axiom hol_REAL_NEG_LMUL :
  ∀ (x y : ℝ), -(x * y) = -x * y

axiom hol_REAL_NEG_RMUL :
  ∀ (x y : ℝ), -(x * y) = x * -y

axiom hol_REAL_NEG_MUL2 :
  ∀ (x y : ℝ), -x * -y = x * y

axiom hol_REAL_LT_LADD :
  ∀ (x y z : ℝ), (x + y < x + z) = (y < z)

axiom hol_REAL_LT_RADD :
  ∀ (x y z : ℝ), (x + z < y + z) = (x < y)

axiom hol_REAL_LT_ANTISYM :
  ∀ (x y : ℝ), ¬(x < y ∧ y < x)

axiom hol_REAL_LT_GT :
  ∀ (x y : ℝ), x < y → ¬y < x

axiom hol_REAL_NOT_EQ :
  ∀ (x y : ℝ), (¬x = y) = (x < y ∨ y < x)

axiom hol_REAL_NOT_LE :
  ∀ (x y : ℝ), (¬x ≤ y) = (y < x)

axiom hol_REAL_LET_ANTISYM :
  ∀ (x y : ℝ), ¬(x ≤ y ∧ y < x)

axiom hol_REAL_NEG_LT0 :
  ∀ (x : ℝ), (-x < ↑(0 : ℕ)) = (↑(0 : ℕ) < x)

axiom hol_REAL_NEG_GT0 :
  ∀ (x : ℝ), (↑(0 : ℕ) < -x) = (x < ↑(0 : ℕ))

axiom hol_REAL_NEG_LE0 :
  ∀ (x : ℝ), (-x ≤ ↑(0 : ℕ)) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_NEG_GE0 :
  ∀ (x : ℝ), (↑(0 : ℕ) ≤ -x) = (x ≤ ↑(0 : ℕ))

axiom hol_REAL_LT_TOTAL :
  ∀ (x y : ℝ), x = y ∨ x < y ∨ y < x

axiom hol_REAL_LT_NEGTOTAL :
  ∀ (x : ℝ), x = ↑(0 : ℕ) ∨ ↑(0 : ℕ) < x ∨ ↑(0 : ℕ) < -x

axiom hol_REAL_LE_01 :
  (↑(0 : ℕ) : ℝ) ≤ (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ)

axiom hol_REAL_LT_01 :
  (↑(0 : ℕ) : ℝ) < (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ)

axiom hol_REAL_LE_LADD :
  ∀ (x y z : ℝ), (x + y ≤ x + z) = (y ≤ z)

axiom hol_REAL_LE_RADD :
  ∀ (x y z : ℝ), (x + z ≤ y + z) = (x ≤ y)

axiom hol_REAL_LT_ADD2 :
  ∀ (w x y z : ℝ), w < x ∧ y < z → w + y < x + z

axiom hol_REAL_LE_ADD2 :
  ∀ (w x y z : ℝ), w ≤ x ∧ y ≤ z → w + y ≤ x + z

axiom hol_REAL_LT_LNEG :
  ∀ (x y : ℝ), (-x < y) = (↑(0 : ℕ) < x + y)

axiom hol_REAL_LT_RNEG :
  ∀ (x y : ℝ), (x < -y) = (x + y < ↑(0 : ℕ))

axiom hol_REAL_LT_ADDNEG :
  ∀ (x y z : ℝ), (y < x + -z) = (y + z < x)

axiom hol_REAL_LT_ADDNEG2 :
  ∀ (x y z : ℝ), (x + -y < z) = (x < z + y)

axiom hol_REAL_LT_ADD1 :
  ∀ (x y : ℝ), x ≤ y → x < y + ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_SUB_ADD :
  ∀ (x y : ℝ), x - y + y = x

axiom hol_REAL_SUB_ADD2 :
  ∀ (x y : ℝ), y + (x - y) = x

axiom hol_REAL_SUB_REFL :
  ∀ (x : ℝ), x - x = ↑(0 : ℕ)

axiom hol_REAL_LE_DOUBLE :
  ∀ (x : ℝ), (↑(0 : ℕ) ≤ x + x) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_LE_NEGL :
  ∀ (x : ℝ), (-x ≤ x) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_LE_NEGR :
  ∀ (x : ℝ), (x ≤ -x) = (x ≤ ↑(0 : ℕ))

axiom hol_REAL_NEG_EQ_0 :
  ∀ (x : ℝ), (-x = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))

axiom hol_REAL_ADD_SUB :
  ∀ (x y : ℝ), x + y - x = y

axiom hol_REAL_NEG_EQ :
  ∀ (x y : ℝ), (-x = y) = (x = -y)

axiom hol_REAL_NEG_MINUS1 :
  ∀ (x : ℝ), -x = -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * x

axiom hol_REAL_LT_IMP_NE :
  ∀ (x y : ℝ), x < y → ¬x = y

axiom hol_REAL_LE_ADDR :
  ∀ (x y : ℝ), (x ≤ x + y) = (↑(0 : ℕ) ≤ y)

axiom hol_REAL_LE_ADDL :
  ∀ (x y : ℝ), (y ≤ x + y) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_LT_ADDR :
  ∀ (x y : ℝ), (x < x + y) = (↑(0 : ℕ) < y)

axiom hol_REAL_LT_ADDL :
  ∀ (x y : ℝ), (y < x + y) = (↑(0 : ℕ) < x)

axiom hol_REAL_SUB_SUB :
  ∀ (x y : ℝ), x - y - x = -y

axiom hol_REAL_LT_ADD_SUB :
  ∀ (x y z : ℝ), (x + y < z) = (x < z - y)

axiom hol_REAL_LT_SUB_RADD :
  ∀ (x y z : ℝ), (x - y < z) = (x < z + y)

axiom hol_REAL_LT_SUB_LADD :
  ∀ (x y z : ℝ), (x < y - z) = (x + z < y)

axiom hol_REAL_LE_SUB_LADD :
  ∀ (x y z : ℝ), (x ≤ y - z) = (x + z ≤ y)

axiom hol_REAL_LE_SUB_RADD :
  ∀ (x y z : ℝ), (x - y ≤ z) = (x ≤ z + y)

axiom hol_REAL_ADD2_SUB2 :
  ∀ (a b c d : ℝ), a + b - (c + d) = a - c + (b - d)

axiom hol_REAL_SUB_LZERO :
  ∀ (x : ℝ), ↑(0 : ℕ) - x = -x

axiom hol_REAL_SUB_RZERO :
  ∀ (x : ℝ), x - ↑(0 : ℕ) = x

axiom hol_REAL_LET_ADD2 :
  ∀ (w x y z : ℝ), w ≤ x ∧ y < z → w + y < x + z

axiom hol_REAL_LTE_ADD2 :
  ∀ (w x y z : ℝ), w < x ∧ y ≤ z → w + y < x + z

axiom hol_REAL_SUB_LNEG :
  ∀ (x y : ℝ), -x - y = -(x + y)

axiom hol_REAL_SUB_RNEG :
  ∀ (x y : ℝ), x - -y = x + y

axiom hol_REAL_SUB_NEG2 :
  ∀ (x y : ℝ), -x - -y = y - x

axiom hol_REAL_SUB_TRIANGLE :
  ∀ (a b c : ℝ), a - b + (b - c) = a - c

axiom hol_REAL_EQ_SUB_LADD :
  ∀ (x y z : ℝ), (x = y - z) = (x + z = y)

axiom hol_REAL_EQ_SUB_RADD :
  ∀ (x y z : ℝ), (x - y = z) = (x = z + y)

axiom hol_REAL_SUB_SUB2 :
  ∀ (x y : ℝ), x - (x - y) = y

axiom hol_REAL_ADD_SUB2 :
  ∀ (x y : ℝ), x - (x + y) = -y

axiom hol_REAL_EQ_IMP_LE :
  ∀ (x y : ℝ), x = y → x ≤ y

axiom hol_REAL_LT_IMP_NZ :
  ∀ (x : ℝ), ↑(0 : ℕ) < x → ¬x = ↑(0 : ℕ)

axiom hol_REAL_DIFFSQ :
  ∀ (x y : ℝ), (x + y) * (x - y) = x * x - y * y

axiom hol_REAL_EQ_NEG2 :
  ∀ (x y : ℝ), (-x = -y) = (x = y)

axiom hol_REAL_LT_NEG2 :
  ∀ (x y : ℝ), (-x < -y) = (y < x)

axiom hol_REAL_SUB_LDISTRIB :
  ∀ (x y z : ℝ), x * (y - z) = x * y - x * z

axiom hol_REAL_SUB_RDISTRIB :
  ∀ (x y z : ℝ), (x - y) * z = x * z - y * z

axiom hol_REAL_ABS_ZERO :
  ∀ (x : ℝ), (|(x)| = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))

axiom hol_REAL_ABS_0 :
  |((↑(0 : ℕ) : ℝ))| = (↑(0 : ℕ) : ℝ)

axiom hol_REAL_ABS_1 :
  |((↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ))| = (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ)

axiom hol_REAL_ABS_TRIANGLE :
  ∀ (x y : ℝ), |(x + y)| ≤ |(x)| + |(y)|

axiom hol_REAL_ABS_TRIANGLE_LE :
  ∀ (x y z : ℝ), |(x)| + |(y - x)| ≤ z → |(y)| ≤ z

axiom hol_REAL_ABS_TRIANGLE_LT :
  ∀ (x y z : ℝ), |(x)| + |(y - x)| < z → |(y)| < z

axiom hol_REAL_ABS_POS :
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ |(x)|

axiom hol_REAL_ABS_SUB :
  ∀ (x y : ℝ), |(x - y)| = |(y - x)|

axiom hol_REAL_ABS_NZ :
  ∀ (x : ℝ), (¬x = ↑(0 : ℕ)) = (↑(0 : ℕ) < |(x)|)

axiom hol_REAL_ABS_ABS :
  ∀ (x : ℝ), |(|(x)|)| = |(x)|

axiom hol_REAL_ABS_LE :
  ∀ (x : ℝ), x ≤ |(x)|

axiom hol_REAL_ABS_REFL :
  ∀ (x : ℝ), (|(x)| = x) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_ABS_BETWEEN :
  ∀ (x y d : ℝ), (↑(0 : ℕ) < d ∧ x - d < y ∧ y < x + d) = (|(y - x)| < d)

axiom hol_REAL_ABS_BOUND :
  ∀ (x y d : ℝ), |(x - y)| < d → y < x + d

axiom hol_REAL_ABS_STILLNZ :
  ∀ (x y : ℝ), |(x - y)| < |(y)| → ¬x = ↑(0 : ℕ)

axiom hol_REAL_ABS_CASES :
  ∀ (x : ℝ), x = ↑(0 : ℕ) ∨ ↑(0 : ℕ) < |(x)|

axiom hol_REAL_ABS_BETWEEN1 :
  ∀ (x y z : ℝ), x < z ∧ |(y - x)| < z - x → y < z

axiom hol_REAL_ABS_SIGN :
  ∀ (x y : ℝ), |(x - y)| < y → ↑(0 : ℕ) < x

axiom hol_REAL_ABS_SIGN2 :
  ∀ (x y : ℝ), |(x - y)| < -y → x < ↑(0 : ℕ)

axiom hol_REAL_ABS_CIRCLE :
  ∀ (x y h : ℝ), |(h)| < |(y)| - |(x)| → |(x + h)| < |(y)|

axiom hol_REAL_SUB_ABS :
  ∀ (x y : ℝ), |(x)| - |(y)| ≤ |(x - y)|

axiom hol_REAL_ABS_SUB_ABS :
  ∀ (x y : ℝ), |(|(x)| - |(y)|)| ≤ |(x - y)|

axiom hol_REAL_ABS_BETWEEN2 :
  ∀ (x0 x y0 y : ℝ),
    x0 < y0 ∧
        ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * |(x - x0)| < y0 - x0 ∧
          ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * |(y - y0)| < y0 - x0 →
      x < y

axiom hol_REAL_ABS_BOUNDS :
  ∀ (x k : ℝ), (|(x)| ≤ k) = (-k ≤ x ∧ x ≤ k)

axiom hol_REAL_BOUNDS_LE :
  ∀ (x k : ℝ), (-k ≤ x ∧ x ≤ k) = (|(x)| ≤ k)

axiom hol_REAL_BOUNDS_LT :
  ∀ (x k : ℝ), (-k < x ∧ x < k) = (|(x)| < k)

axiom hol_REAL_MIN_MAX :
  ∀ (x y : ℝ), min x y = -max (-x) (-y)

axiom hol_REAL_MAX_MIN :
  ∀ (x y : ℝ), max x y = -min (-x) (-y)

axiom hol_REAL_MAX_MAX :
  ∀ (x y : ℝ), x ≤ max x y ∧ y ≤ max x y

axiom hol_REAL_MIN_MIN :
  ∀ (x y : ℝ), min x y ≤ x ∧ min x y ≤ y

axiom hol_REAL_MAX_SYM :
  ∀ (x y : ℝ), max x y = max y x

axiom hol_REAL_MIN_SYM :
  ∀ (x y : ℝ), min x y = min y x

axiom hol_REAL_LE_MAX :
  ∀ (x y z : ℝ), (z ≤ max x y) = (z ≤ x ∨ z ≤ y)

axiom hol_REAL_LE_MIN :
  ∀ (x y z : ℝ), (z ≤ min x y) = (z ≤ x ∧ z ≤ y)

axiom hol_REAL_LT_MAX :
  ∀ (x y z : ℝ), (z < max x y) = (z < x ∨ z < y)

axiom hol_REAL_LT_MIN :
  ∀ (x y z : ℝ), (z < min x y) = (z < x ∧ z < y)

axiom hol_REAL_MAX_LE :
  ∀ (x y z : ℝ), (max x y ≤ z) = (x ≤ z ∧ y ≤ z)

axiom hol_REAL_MIN_LE :
  ∀ (x y z : ℝ), (min x y ≤ z) = (x ≤ z ∨ y ≤ z)

axiom hol_REAL_MAX_LT :
  ∀ (x y z : ℝ), (max x y < z) = (x < z ∧ y < z)

axiom hol_REAL_MIN_LT :
  ∀ (x y z : ℝ), (min x y < z) = (x < z ∨ y < z)

axiom hol_REAL_MAX_ASSOC :
  ∀ (x y z : ℝ), max x (max y z) = max (max x y) z

axiom hol_REAL_MIN_ASSOC :
  ∀ (x y z : ℝ), min x (min y z) = min (min x y) z

axiom hol_REAL_MAX_ACI :
  ∀ (z x y : ℝ),
    max x y = max y x ∧
      max (max x y) z = max x (max y z) ∧ max x (max y z) = max y (max x z) ∧ max x x = x ∧ max x (max x y) = max x y

axiom hol_REAL_MIN_ACI :
  ∀ (z x y : ℝ),
    min x y = min y x ∧
      min (min x y) z = min x (min y z) ∧ min x (min y z) = min y (min x z) ∧ min x x = x ∧ min x (min x y) = min x y

axiom hol_REAL_ABS_MUL :
  ∀ (x y : ℝ), |(x * y)| = |(x)| * |(y)|

axiom hol_REAL_POW_LE :
  ∀ (x : ℝ) (n : ℕ), ↑(0 : ℕ) ≤ x → ↑(0 : ℕ) ≤ x ^ n

axiom hol_REAL_POW_LT :
  ∀ (x : ℝ) (n : ℕ), ↑(0 : ℕ) < x → ↑(0 : ℕ) < x ^ n

axiom hol_REAL_ABS_POW :
  ∀ (x : ℝ) (n : ℕ), |(x ^ n)| = |(x)| ^ n

axiom hol_REAL_LE_LMUL :
  ∀ (x y z : ℝ), ↑(0 : ℕ) ≤ x ∧ y ≤ z → x * y ≤ x * z

axiom hol_REAL_LE_RMUL :
  ∀ (x y z : ℝ), x ≤ y ∧ ↑(0 : ℕ) ≤ z → x * z ≤ y * z

axiom hol_REAL_LT_LMUL :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < x ∧ y < z → x * y < x * z

axiom hol_REAL_LT_RMUL :
  ∀ (x y z : ℝ), x < y ∧ ↑(0 : ℕ) < z → x * z < y * z

axiom hol_REAL_EQ_MUL_LCANCEL :
  ∀ (x y z : ℝ), (x * y = x * z) = (x = ↑(0 : ℕ) ∨ y = z)

axiom hol_REAL_EQ_MUL_RCANCEL :
  ∀ (x y z : ℝ), (x * z = y * z) = (x = y ∨ z = ↑(0 : ℕ))

axiom hol_REAL_MUL_LINV_UNIQ :
  ∀ (x y : ℝ), x * y = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → y⁻¹ = x

axiom hol_REAL_MUL_RINV_UNIQ :
  ∀ (x y : ℝ), x * y = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → x⁻¹ = y

axiom hol_REAL_INV_INV :
  ∀ (x : ℝ), x⁻¹⁻¹ = x

axiom hol_REAL_EQ_INV2 :
  ∀ (x y : ℝ), (x⁻¹ = y⁻¹) = (x = y)

axiom hol_REAL_INV_EQ_0 :
  ∀ (x : ℝ), (x⁻¹ = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))

axiom hol_REAL_LT_INV :
  ∀ (x : ℝ), ↑(0 : ℕ) < x → ↑(0 : ℕ) < x⁻¹

axiom hol_REAL_LT_INV_EQ :
  ∀ (x : ℝ), (↑(0 : ℕ) < x⁻¹) = (↑(0 : ℕ) < x)

axiom hol_REAL_INV_NEG :
  ∀ (x : ℝ), (-x)⁻¹ = -x⁻¹

axiom hol_REAL_LE_INV_EQ :
  ∀ (x : ℝ), (↑(0 : ℕ) ≤ x⁻¹) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_LE_INV :
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x → ↑(0 : ℕ) ≤ x⁻¹

axiom hol_REAL_MUL_RINV :
  ∀ (x : ℝ), ¬x = ↑(0 : ℕ) → x * x⁻¹ = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_INV_1 :
  (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ)⁻¹ = (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ)

axiom hol_REAL_INV_EQ_1 :
  ∀ (x : ℝ), (x⁻¹ = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (x = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_REAL_DIV_1 :
  ∀ (x : ℝ), x / ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = x

axiom hol_REAL_DIV_REFL :
  ∀ (x : ℝ), ¬x = ↑(0 : ℕ) → x / x = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_DIV_RMUL :
  ∀ (x y : ℝ), ¬y = ↑(0 : ℕ) → x / y * y = x

axiom hol_REAL_DIV_LMUL :
  ∀ (x y : ℝ), ¬y = ↑(0 : ℕ) → y * (x / y) = x

axiom hol_REAL_DIV_EQ_1 :
  ∀ (x y : ℝ), (x / y = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (x = y ∧ ¬x = ↑(0 : ℕ) ∧ ¬y = ↑(0 : ℕ))

axiom hol_REAL_ABS_INV :
  ∀ (x : ℝ), |(x⁻¹)| = |(x)|⁻¹

axiom hol_REAL_ABS_DIV :
  ∀ (x y : ℝ), |(x / y)| = |(x)| / |(y)|

axiom hol_REAL_INV_MUL :
  ∀ (x y : ℝ), (x * y)⁻¹ = x⁻¹ * y⁻¹

axiom hol_REAL_INV_DIV :
  ∀ (x y : ℝ), (x / y)⁻¹ = y / x

axiom hol_REAL_POW_MUL :
  ∀ (x y : ℝ) (n : ℕ), (x * y) ^ n = x ^ n * y ^ n

axiom hol_REAL_POW_INV :
  ∀ (x : ℝ) (n : ℕ), x⁻¹ ^ n = (x ^ n)⁻¹

axiom hol_REAL_INV_POW :
  ∀ (x : ℝ) (n : ℕ), (x ^ n)⁻¹ = x⁻¹ ^ n

axiom hol_REAL_POW_DIV :
  ∀ (x y : ℝ) (n : ℕ), (x / y) ^ n = x ^ n / y ^ n

axiom hol_REAL_DIV_EQ_0 :
  ∀ (x y : ℝ), (x / y = ↑(0 : ℕ)) = (x = ↑(0 : ℕ) ∨ y = ↑(0 : ℕ))

axiom hol_REAL_POW_ADD :
  ∀ (x : ℝ) (m n : ℕ), x ^ (m + n) = x ^ m * x ^ n

axiom hol_REAL_POW_NZ :
  ∀ (x : ℝ) (n : ℕ), ¬x = ↑(0 : ℕ) → ¬x ^ n = ↑(0 : ℕ)

axiom hol_REAL_POW_SUB :
  ∀ (x : ℝ) (m n : ℕ), ¬x = ↑(0 : ℕ) ∧ m ≤ n → x ^ (n - m) = x ^ n / x ^ m

axiom hol_REAL_LT_LCANCEL_IMP :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < x ∧ x * y < x * z → y < z

axiom hol_REAL_LT_RCANCEL_IMP :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z ∧ x * z < y * z → x < y

axiom hol_REAL_LE_LCANCEL_IMP :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < x ∧ x * y ≤ x * z → y ≤ z

axiom hol_REAL_LE_RCANCEL_IMP :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z ∧ x * z ≤ y * z → x ≤ y

axiom hol_REAL_LE_RMUL_EQ :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x * z ≤ y * z) = (x ≤ y)

axiom hol_REAL_LE_LMUL_EQ :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (z * x ≤ z * y) = (x ≤ y)

axiom hol_REAL_LT_RMUL_EQ :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x * z < y * z) = (x < y)

axiom hol_REAL_LT_LMUL_EQ :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (z * x < z * y) = (x < y)

axiom hol_REAL_LE_MUL_EQ :
  (∀ (x y : ℝ), ↑(0 : ℕ) < x → (↑(0 : ℕ) ≤ x * y) = (↑(0 : ℕ) ≤ y)) ∧
    ∀ (x y : ℝ), ↑(0 : ℕ) < y → (↑(0 : ℕ) ≤ x * y) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_LT_MUL_EQ :
  (∀ (x y : ℝ), ↑(0 : ℕ) < x → (↑(0 : ℕ) < x * y) = (↑(0 : ℕ) < y)) ∧
    ∀ (x y : ℝ), ↑(0 : ℕ) < y → (↑(0 : ℕ) < x * y) = (↑(0 : ℕ) < x)

axiom hol_REAL_MUL_POS_LT :
  ∀ (x y : ℝ), (↑(0 : ℕ) < x * y) = (↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y ∨ x < ↑(0 : ℕ) ∧ y < ↑(0 : ℕ))

axiom hol_REAL_MUL_POS_LE :
  ∀ (x y : ℝ),
    (↑(0 : ℕ) ≤ x * y) = (x = ↑(0 : ℕ) ∨ y = ↑(0 : ℕ) ∨ ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y ∨ x < ↑(0 : ℕ) ∧ y < ↑(0 : ℕ))

axiom hol_REAL_LE_RDIV_EQ :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x ≤ y / z) = (x * z ≤ y)

axiom hol_REAL_LE_LDIV_EQ :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x / z ≤ y) = (x ≤ y * z)

axiom hol_REAL_LT_RDIV_EQ :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x < y / z) = (x * z < y)

axiom hol_REAL_LT_LDIV_EQ :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x / z < y) = (x < y * z)

axiom hol_REAL_EQ_RDIV_EQ :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x = y / z) = (x * z = y)

axiom hol_REAL_EQ_LDIV_EQ :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x / z = y) = (x = y * z)

axiom hol_REAL_LT_DIV2_EQ :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x / z < y / z) = (x < y)

axiom hol_REAL_LE_DIV2_EQ :
  ∀ (x y z : ℝ), ↑(0 : ℕ) < z → (x / z ≤ y / z) = (x ≤ y)

axiom hol_REAL_MUL_2 :
  ∀ (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * x = x + x

axiom hol_REAL_POW_EQ_0 :
  ∀ (x : ℝ) (n : ℕ), (x ^ n = ↑(0 : ℕ)) = (x = ↑(0 : ℕ) ∧ ¬n = (0 : ℕ))

axiom hol_REAL_LE_MUL2 :
  ∀ (w x y z : ℝ), ↑(0 : ℕ) ≤ w ∧ w ≤ x ∧ ↑(0 : ℕ) ≤ y ∧ y ≤ z → w * y ≤ x * z

axiom hol_REAL_LT_MUL2 :
  ∀ (w x y z : ℝ), ↑(0 : ℕ) ≤ w ∧ w < x ∧ ↑(0 : ℕ) ≤ y ∧ y < z → w * y < x * z

axiom hol_REAL_LT_SQUARE :
  ∀ (x : ℝ), (↑(0 : ℕ) < x * x) = ¬x = ↑(0 : ℕ)

axiom hol_REAL_POW_1 :
  ∀ (x : ℝ), x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = x

axiom hol_REAL_POW_ONE :
  ∀ (n : ℕ), (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ) ^ n = (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ)

axiom hol_REAL_LT_INV2 :
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ x < y → y⁻¹ < x⁻¹

axiom hol_REAL_LE_INV2 :
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ x ≤ y → y⁻¹ ≤ x⁻¹

axiom hol_REAL_LT_LINV :
  ∀ (x y : ℝ), ↑(0 : ℕ) < y ∧ y⁻¹ < x → x⁻¹ < y

axiom hol_REAL_LT_RINV :
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ x < y⁻¹ → y < x⁻¹

axiom hol_REAL_LE_LINV :
  ∀ (x y : ℝ), ↑(0 : ℕ) < y ∧ y⁻¹ ≤ x → x⁻¹ ≤ y

axiom hol_REAL_LE_RINV :
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ x ≤ y⁻¹ → y ≤ x⁻¹

axiom hol_REAL_INV_LE_1 :
  ∀ (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x → x⁻¹ ≤ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_INV_1_LE :
  ∀ (x : ℝ), ↑(0 : ℕ) < x ∧ x ≤ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x⁻¹

axiom hol_REAL_INV_LT_1 :
  ∀ (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x → x⁻¹ < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_INV_1_LT :
  ∀ (x : ℝ), ↑(0 : ℕ) < x ∧ x < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x⁻¹

axiom hol_REAL_SUB_INV :
  ∀ (x y : ℝ), ¬x = ↑(0 : ℕ) ∧ ¬y = ↑(0 : ℕ) → x⁻¹ - y⁻¹ = (y - x) / (x * y)

axiom hol_REAL_DOWN :
  ∀ (d : ℝ), ↑(0 : ℕ) < d → ∃ (e : ℝ), ↑(0 : ℕ) < e ∧ e < d

axiom hol_REAL_DOWN2 :
  ∀ (d1 d2 : ℝ), ↑(0 : ℕ) < d1 ∧ ↑(0 : ℕ) < d2 → ∃ (e : ℝ), ↑(0 : ℕ) < e ∧ e < d1 ∧ e < d2

axiom hol_REAL_POW_LE2 :
  ∀ (n : ℕ) (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ x ≤ y → x ^ n ≤ y ^ n

axiom hol_REAL_POW_LE_1 :
  ∀ (n : ℕ) (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x → ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x ^ n

axiom hol_REAL_POW_1_LE :
  ∀ (n : ℕ) (x : ℝ), ↑(0 : ℕ) ≤ x ∧ x ≤ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → x ^ n ≤ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_POW_MONO :
  ∀ (m n : ℕ) (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x ∧ m ≤ n → x ^ m ≤ x ^ n

axiom hol_REAL_POW_LT2 :
  ∀ (n : ℕ) (x y : ℝ), ¬n = (0 : ℕ) ∧ ↑(0 : ℕ) ≤ x ∧ x < y → x ^ n < y ^ n

axiom hol_REAL_POW_LT_1 :
  ∀ (n : ℕ) (x : ℝ), ¬n = (0 : ℕ) ∧ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x → ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x ^ n

axiom hol_REAL_POW_1_LT :
  ∀ (n : ℕ) (x : ℝ),
    ¬n = (0 : ℕ) ∧ ↑(0 : ℕ) ≤ x ∧ x < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → x ^ n < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_POW_MONO_LT :
  ∀ (m n : ℕ) (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x ∧ m < n → x ^ m < x ^ n

axiom hol_REAL_POW_POW :
  ∀ (x : ℝ) (m n : ℕ), (x ^ m) ^ n = x ^ (m * n)

axiom hol_REAL_EQ_RCANCEL_IMP :
  ∀ (x y z : ℝ), ¬z = ↑(0 : ℕ) ∧ x * z = y * z → x = y

axiom hol_REAL_EQ_LCANCEL_IMP :
  ∀ (x y z : ℝ), ¬z = ↑(0 : ℕ) ∧ z * x = z * y → x = y

axiom hol_REAL_LT_DIV :
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y → ↑(0 : ℕ) < x / y

axiom hol_REAL_LE_DIV :
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y → ↑(0 : ℕ) ≤ x / y

axiom hol_REAL_DIV_POW2 :
  ∀ (x : ℝ) (m n : ℕ), ¬x = ↑(0 : ℕ) → x ^ m / x ^ n = if n ≤ m then x ^ (m - n) else (x ^ (n - m))⁻¹

axiom hol_REAL_DIV_POW2_ALT :
  ∀ (x : ℝ) (m n : ℕ), ¬x = ↑(0 : ℕ) → x ^ m / x ^ n = if n < m then x ^ (m - n) else (x ^ (n - m))⁻¹

axiom hol_REAL_LT_POW2 :
  ∀ (n : ℕ), (↑(0 : ℕ) : ℝ) < (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) : ℝ) ^ n

axiom hol_REAL_LE_POW2 :
  ∀ (n : ℕ),
    (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ) ≤ (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) : ℝ) ^ n

axiom hol_REAL_POW2_ABS :
  ∀ (x : ℝ),
    |(x)| ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
      x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_REAL_LE_SQUARE_ABS :
  ∀ (x y : ℝ),
    (|(x)| ≤ |(y)|) =
      (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ≤
        y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_REAL_LT_SQUARE_ABS :
  ∀ (x y : ℝ),
    (|(x)| < |(y)|) =
      (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) <
        y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_REAL_EQ_SQUARE_ABS :
  ∀ (x y : ℝ),
    (|(x)| = |(y)|) =
      (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_REAL_LE_POW_2 :
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_REAL_LT_POW_2 :
  ∀ (x : ℝ), (↑(0 : ℕ) < x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) = ¬x = ↑(0 : ℕ)

axiom hol_REAL_SOS_EQ_0 :
  ∀ (x y : ℝ),
    (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) +
          y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        ↑(0 : ℕ)) =
      (x = ↑(0 : ℕ) ∧ y = ↑(0 : ℕ))

axiom hol_REAL_POW_ZERO :
  ∀ (n : ℕ), (↑(0 : ℕ) : ℝ) ^ n = if n = (0 : ℕ) then (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ) else (↑(0 : ℕ) : ℝ)

axiom hol_REAL_POW_MONO_INV :
  ∀ (m n : ℕ) (x : ℝ), ↑(0 : ℕ) ≤ x ∧ x ≤ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ n ≤ m → x ^ m ≤ x ^ n

axiom hol_REAL_POW_LE2_REV :
  ∀ (n : ℕ) (x y : ℝ), ¬n = (0 : ℕ) ∧ ↑(0 : ℕ) ≤ y ∧ x ^ n ≤ y ^ n → x ≤ y

axiom hol_REAL_POW_LT2_REV :
  ∀ (n : ℕ) (x y : ℝ), ↑(0 : ℕ) ≤ y ∧ x ^ n < y ^ n → x < y

axiom hol_REAL_POW_EQ :
  ∀ (n : ℕ) (x y : ℝ), ¬n = (0 : ℕ) ∧ ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y ∧ x ^ n = y ^ n → x = y

axiom hol_REAL_POW_EQ_ABS :
  ∀ (n : ℕ) (x y : ℝ), ¬n = (0 : ℕ) ∧ x ^ n = y ^ n → |(x)| = |(y)|

axiom hol_REAL_POW_EQ_1_IMP :
  ∀ (x : ℝ) (n : ℕ), ¬n = (0 : ℕ) ∧ x ^ n = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → |(x)| = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_POW_EQ_1 :
  ∀ (x : ℝ) (n : ℕ),
    (x ^ n = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
      (|(x)| = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ (x < ↑(0 : ℕ) → Even n) ∨ n = (0 : ℕ))

axiom hol_REAL_POW_LT2_ODD :
  ∀ (n : ℕ) (x y : ℝ), x < y ∧ Odd n → x ^ n < y ^ n

axiom hol_REAL_POW_LE2_ODD :
  ∀ (n : ℕ) (x y : ℝ), x ≤ y ∧ Odd n → x ^ n ≤ y ^ n

axiom hol_REAL_POW_LT2_ODD_EQ :
  ∀ (n : ℕ) (x y : ℝ), Odd n → (x ^ n < y ^ n) = (x < y)

axiom hol_REAL_POW_LE2_ODD_EQ :
  ∀ (n : ℕ) (x y : ℝ), Odd n → (x ^ n ≤ y ^ n) = (x ≤ y)

axiom hol_REAL_POW_EQ_ODD_EQ :
  ∀ (n : ℕ) (x y : ℝ), Odd n → (x ^ n = y ^ n) = (x = y)

axiom hol_REAL_POW_EQ_ODD :
  ∀ (n : ℕ) (x y : ℝ), Odd n ∧ x ^ n = y ^ n → x = y

axiom hol_REAL_POW_EQ_EQ :
  ∀ (n : ℕ) (x y : ℝ), (x ^ n = y ^ n) = if Even n then n = (0 : ℕ) ∨ |(x)| = |(y)| else x = y

axiom hol_REAL_EVENPOW_ABS :
  ∀ (x : ℝ) (n : ℕ), Even n → |(x)| ^ n = x ^ n

axiom hol_REAL_OF_NUM_MOD :
  ∀ (m n : ℕ), (↑(m % n) : ℝ) = (↑m : ℝ) - (↑(m / n) : ℝ) * (↑n : ℝ)

axiom hol_REAL_OF_NUM_DIV :
  ∀ (m n : ℕ), (↑(m / n) : ℝ) = (↑m : ℝ) / (↑n : ℝ) - (↑(m % n) : ℝ) / (↑n : ℝ)

axiom hol_REAL_CONVEX_BOUND2_LT :
  ∀ (b x y a u v : ℝ),
    x < a ∧ y < b ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → u * x + v * y < u * a + v * b

axiom hol_REAL_CONVEX_BOUND2_LE :
  ∀ (b x y a u v : ℝ),
    x ≤ a ∧ y ≤ b ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → u * x + v * y ≤ u * a + v * b

axiom hol_REAL_CONVEX_BOUND_LT :
  ∀ (x y a u v : ℝ),
    x < a ∧ y < a ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → u * x + v * y < a

axiom hol_REAL_CONVEX_BOUND_LE :
  ∀ (x y a u v : ℝ),
    x ≤ a ∧ y ≤ a ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → u * x + v * y ≤ a

axiom hol_REAL_CONVEX_BOUND_GT :
  ∀ (x y a u v : ℝ),
    a < x ∧ a < y ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → a < u * x + v * y

axiom hol_REAL_CONVEX_BOUND_GE :
  ∀ (x y a u v : ℝ),
    a ≤ x ∧ a ≤ y ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → a ≤ u * x + v * y

axiom hol_REAL_CONVEX_BOUNDS_LE :
  ∀ (x y a b u v : ℝ),
    a ≤ x ∧ x ≤ b ∧ a ≤ y ∧ y ≤ b ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) →
      a ≤ u * x + v * y ∧ u * x + v * y ≤ b

axiom hol_REAL_CONVEX_BOUNDS_LT :
  ∀ (x y a b u v : ℝ),
    a < x ∧ x < b ∧ a < y ∧ y < b ∧ ↑(0 : ℕ) ≤ u ∧ ↑(0 : ℕ) ≤ v ∧ u + v = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) →
      a < u * x + v * y ∧ u * x + v * y < b

axiom hol_REAL_ARCH_SIMPLE :
  ∀ (x : ℝ), ∃ (n : ℕ), x ≤ ↑n

axiom hol_REAL_ARCH_LT :
  ∀ (x : ℝ), ∃ (n : ℕ), x < ↑n

axiom hol_REAL_ARCH :
  ∀ (x : ℝ), ↑(0 : ℕ) < x → ∀ (y : ℝ), ∃ (n : ℕ), y < ↑n * x

axiom hol_REAL_ARCH_INV :
  ∀ (e : ℝ), ((↑(0 : ℕ) : ℝ) < e) = ∃ (n : ℕ), ¬n = (0 : ℕ) ∧ (↑(0 : ℕ) : ℝ) < (↑n : ℝ)⁻¹ ∧ (↑n : ℝ)⁻¹ < e

axiom hol_REAL_POW_LBOUND :
  ∀ (x : ℝ) (n : ℕ), ↑(0 : ℕ) ≤ x → ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + ↑n * x ≤ (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + x) ^ n

axiom hol_REAL_ARCH_POW :
  ∀ (x y : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x → ∃ (n : ℕ), y < x ^ n

axiom hol_REAL_ARCH_POW2 :
  ∀ (x : ℝ), ∃ (n : ℕ), x < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^ n

axiom hol_REAL_ARCH_POW_INV :
  ∀ (x y : ℝ), ↑(0 : ℕ) < y ∧ x < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → ∃ (n : ℕ), x ^ n < y

axiom hol_real_sgn :
  ∀ (x : ℝ),
    x.sign =
      if ↑(0 : ℕ) < x then ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))
      else if x < ↑(0 : ℕ) then -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) else ↑(0 : ℕ)

axiom hol_REAL_SGN_0 :
  (↑(0 : ℕ) : ℝ).sign = (↑(0 : ℕ) : ℝ)

axiom hol_REAL_SGN_NEG :
  ∀ (x : ℝ), (-x).sign = -x.sign

axiom hol_REAL_SGN_ABS :
  ∀ (x : ℝ), x.sign * |(x)| = x

axiom hol_REAL_SGN_ABS_ALT :
  ∀ (x : ℝ), x.sign * x = |(x)|

axiom hol_REAL_EQ_SGN_ABS :
  ∀ (x y : ℝ), (x = y) = (x.sign = y.sign ∧ |(x)| = |(y)|)

axiom hol_REAL_ABS_SGN :
  ∀ (x : ℝ), |(x.sign)| = |(x)|.sign

axiom hol_REAL_SGN :
  ∀ (x : ℝ), x.sign = x / |(x)|

axiom hol_REAL_SGN_MUL :
  ∀ (x y : ℝ), (x * y).sign = x.sign * y.sign

axiom hol_REAL_SGN_INV :
  ∀ (x : ℝ), x⁻¹.sign = x.sign

axiom hol_REAL_SGN_DIV :
  ∀ (x y : ℝ), (x / y).sign = x.sign / y.sign

axiom hol_REAL_SGN_EQ :
  (∀ (x : ℝ), (x.sign = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))) ∧
    (∀ (x : ℝ), (x.sign = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (x > ↑(0 : ℕ))) ∧
      ∀ (x : ℝ), (x.sign = -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (x < ↑(0 : ℕ))

axiom hol_REAL_SGN_CASES :
  ∀ (x : ℝ), x.sign = ↑(0 : ℕ) ∨ x.sign = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∨ x.sign = -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_SGN_INEQS :
  (∀ (x : ℝ), (↑(0 : ℕ) ≤ x.sign) = (↑(0 : ℕ) ≤ x)) ∧
    (∀ (x : ℝ), (↑(0 : ℕ) < x.sign) = (↑(0 : ℕ) < x)) ∧
      (∀ (x : ℝ), (↑(0 : ℕ) ≥ x.sign) = (↑(0 : ℕ) ≥ x)) ∧
        (∀ (x : ℝ), (↑(0 : ℕ) > x.sign) = (↑(0 : ℕ) > x)) ∧
          (∀ (x : ℝ), (↑(0 : ℕ) = x.sign) = (↑(0 : ℕ) = x)) ∧
            (∀ (x : ℝ), (x.sign ≤ ↑(0 : ℕ)) = (x ≤ ↑(0 : ℕ))) ∧
              (∀ (x : ℝ), (x.sign < ↑(0 : ℕ)) = (x < ↑(0 : ℕ))) ∧
                (∀ (x : ℝ), (x.sign ≥ ↑(0 : ℕ)) = (x ≥ ↑(0 : ℕ))) ∧
                  (∀ (x : ℝ), (x.sign > ↑(0 : ℕ)) = (x > ↑(0 : ℕ))) ∧ ∀ (x : ℝ), (x.sign = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))

axiom hol_REAL_SGN_POW :
  ∀ (x : ℝ) (n : ℕ), (x ^ n).sign = x.sign ^ n

axiom hol_REAL_SGN_POW_2 :
  ∀ (x : ℝ), (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))).sign = |(x)|.sign

axiom hol_REAL_SGN_REAL_SGN :
  ∀ (x : ℝ), x.sign.sign = x.sign

axiom hol_REAL_INV_SGN :
  ∀ (x : ℝ), x.sign⁻¹ = x.sign

axiom hol_REAL_SGN_EQ_INEQ :
  ∀ (x y : ℝ), (x.sign = y.sign) = (x = y ∨ |(x - y)| < max |(x)| |(y)|)

axiom hol_REAL_SGNS_EQ :
  ∀ (x y : ℝ),
    (x.sign = y.sign) =
      ((x = ↑(0 : ℕ)) = (y = ↑(0 : ℕ)) ∧ (x > ↑(0 : ℕ)) = (y > ↑(0 : ℕ)) ∧ (x < ↑(0 : ℕ)) = (y < ↑(0 : ℕ)))

axiom hol_REAL_SGNS_EQ_ALT :
  ∀ (x y : ℝ),
    (x.sign = y.sign) = ((x = ↑(0 : ℕ) → y = ↑(0 : ℕ)) ∧ (x > ↑(0 : ℕ) → y > ↑(0 : ℕ)) ∧ (x < ↑(0 : ℕ) → y < ↑(0 : ℕ)))

axiom hol_REAL_WLOG_LE :
  ∀ (P : ℝ → Set ℝ), ((∀ (x y : ℝ), P x y = P y x) ∧ ∀ (x y : ℝ), x ≤ y → P x y) → ∀ (x y : ℝ), P x y

axiom hol_REAL_WLOG_LT :
  ∀ (P : ℝ → Set ℝ),
    ((∀ (x : ℝ), P x x) ∧ (∀ (x y : ℝ), P x y = P y x) ∧ ∀ (x y : ℝ), x < y → P x y) → ∀ (x y : ℝ), P x y

axiom hol_REAL_WLOG_LE_3 :
  ∀ (P : ℝ → ℝ → Set ℝ),
    ((∀ (x y z : ℝ), P x y z → P y x z ∧ P x z y) ∧ ∀ (x y z : ℝ), x ≤ y ∧ y ≤ z → P x y z) → ∀ (x y z : ℝ), P x y z

axiom hol_sqrt :
  ∀ (x : ℝ),
    SQRT_HOL x =
      Classical.epsilon fun (y : ℝ) ↦
        y.sign = x.sign ∧ y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = |(x)|

axiom hol_SQRT_UNIQUE :
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ y ∧ y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x → SQRT_HOL x = y

axiom hol_POW_2_SQRT :
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x → SQRT_HOL (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) = x

axiom hol_SQRT_0 :
  SQRT_HOL ↑(0 : ℕ) = ↑(0 : ℕ)

axiom hol_SQRT_1 :
  SQRT_HOL ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_POW_2_SQRT_ABS :
  ∀ (x : ℝ), SQRT_HOL (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) = |(x)|

axiom hol_SQRT_WORKS_GEN :
  ∀ (x : ℝ),
    (SQRT_HOL x).sign = x.sign ∧ SQRT_HOL x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = |(x)|

axiom hol_SQRT_UNIQUE_GEN :
  ∀ (x y : ℝ),
    y.sign = x.sign ∧ y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = |(x)| → SQRT_HOL x = y

axiom hol_SQRT_NEG :
  ∀ (x : ℝ), SQRT_HOL (-x) = -SQRT_HOL x

axiom hol_REAL_SGN_SQRT :
  ∀ (x : ℝ), (SQRT_HOL x).sign = x.sign

axiom hol_SQRT_WORKS :
  ∀ (x : ℝ),
    ↑(0 : ℕ) ≤ x →
      ↑(0 : ℕ) ≤ SQRT_HOL x ∧ SQRT_HOL x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x

axiom hol_REAL_POS_EQ_SQUARE :
  ∀ (x : ℝ), (↑(0 : ℕ) ≤ x) = ∃ (y : ℝ), y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x

axiom hol_SQRT_POS_LE :
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x → ↑(0 : ℕ) ≤ SQRT_HOL x

axiom hol_SQRT_POW_2 :
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x → SQRT_HOL x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x

axiom hol_SQRT_POW2 :
  ∀ (x : ℝ), (SQRT_HOL x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x) = (↑(0 : ℕ) ≤ x)

axiom hol_SQRT_MUL :
  ∀ (x y : ℝ), SQRT_HOL (x * y) = SQRT_HOL x * SQRT_HOL y

axiom hol_SQRT_INV :
  ∀ (x : ℝ), SQRT_HOL x⁻¹ = (SQRT_HOL x)⁻¹

axiom hol_SQRT_DIV :
  ∀ (x y : ℝ), SQRT_HOL (x / y) = SQRT_HOL x / SQRT_HOL y

axiom hol_SQRT_LT_0 :
  ∀ (x : ℝ), (↑(0 : ℕ) < SQRT_HOL x) = (↑(0 : ℕ) < x)

axiom hol_SQRT_EQ_0 :
  ∀ (x : ℝ), (SQRT_HOL x = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))

axiom hol_SQRT_LE_0 :
  ∀ (x : ℝ), (↑(0 : ℕ) ≤ SQRT_HOL x) = (↑(0 : ℕ) ≤ x)

axiom hol_REAL_ABS_SQRT :
  ∀ (x : ℝ), |(SQRT_HOL x)| = SQRT_HOL |(x)|

axiom hol_SQRT_MONO_LT :
  ∀ (x y : ℝ), x < y → SQRT_HOL x < SQRT_HOL y

axiom hol_SQRT_MONO_LE :
  ∀ (x y : ℝ), x ≤ y → SQRT_HOL x ≤ SQRT_HOL y

axiom hol_SQRT_MONO_LT_EQ :
  ∀ (x y : ℝ), (SQRT_HOL x < SQRT_HOL y) = (x < y)

axiom hol_SQRT_MONO_LE_EQ :
  ∀ (x y : ℝ), (SQRT_HOL x ≤ SQRT_HOL y) = (x ≤ y)

axiom hol_SQRT_INJ :
  ∀ (x y : ℝ), (SQRT_HOL x = SQRT_HOL y) = (x = y)

axiom hol_SQRT_EQ_1 :
  ∀ (x : ℝ), (SQRT_HOL x = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (x = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_SQRT_POS_LT :
  ∀ (x : ℝ), ↑(0 : ℕ) < x → ↑(0 : ℕ) < SQRT_HOL x

axiom hol_REAL_LE_LSQRT :
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ y ∧ x ≤ y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) → SQRT_HOL x ≤ y

axiom hol_REAL_LE_RSQRT :
  ∀ (x y : ℝ), x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ≤ y → x ≤ SQRT_HOL y

axiom hol_REAL_LT_LSQRT :
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ y ∧ x < y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) → SQRT_HOL x < y

axiom hol_REAL_LT_RSQRT :
  ∀ (x y : ℝ), x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) < y → x < SQRT_HOL y

axiom hol_SQRT_EVEN_POW2 :
  ∀ (n : ℕ),
    Even n →
      SQRT_HOL (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^ n) =
        ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^
          (n / ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_REAL_DIV_SQRT :
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x → x / SQRT_HOL x = SQRT_HOL x

axiom hol_REAL_RSQRT_LE :
  ∀ (x y : ℝ),
    ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y ∧ x ≤ SQRT_HOL y → x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ≤ y

axiom hol_REAL_LSQRT_LE :
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ SQRT_HOL x ≤ y → x ≤ y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_REAL_SQRT_POW_2 :
  ∀ (x : ℝ), SQRT_HOL x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = |(x)|

axiom hol_REAL_ABS_LE_SQRT_POS :
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y → |(SQRT_HOL x - SQRT_HOL y)| ≤ SQRT_HOL |(x - y)|

axiom hol_REAL_ABS_LE_SQRT :
  ∀ (x y : ℝ),
    |(SQRT_HOL x - SQRT_HOL y)| ≤ SQRT_HOL (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * |(x - y)|)
