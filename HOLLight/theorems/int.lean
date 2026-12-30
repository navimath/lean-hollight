import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_integer :
  ∀ (x : ℝ), (∃ (n : ℕ), |(x)| = ↑n) = ∃ (n : ℕ), |(x)| = ↑n

axiom hol_is_int :
  ∀ (x : ℝ), (∃ (n : ℕ), |(x)| = ↑n) = ∃ (n : ℕ), x = ↑n ∨ x = -↑n

axiom hol_dest_int_rep :
  ∀ (i : ℤ), ∃ (n : ℕ), (↑i : ℝ) = (↑n : ℝ) ∨ (↑i : ℝ) = -(↑n : ℝ)

axiom hol_INTEGER_REAL_OF_INT :
  ∀ (x : ℤ), ∃ (n : ℕ), |((↑x : ℝ))| = (↑n : ℝ)

axiom hol_int_eq :
  ∀ (x y : ℤ), (x = y) = ((↑x : ℝ) = (↑y : ℝ))

axiom hol_int_le :
  ∀ (x y : ℤ), (x ≤ y) = ((↑x : ℝ) ≤ (↑y : ℝ))

axiom hol_int_lt :
  ∀ (x y : ℤ), (x < y) = ((↑x : ℝ) < (↑y : ℝ))

axiom hol_int_ge :
  ∀ (x y : ℤ), (x ≥ y) = ((↑x : ℝ) ≥ (↑y : ℝ))

axiom hol_int_gt :
  ∀ (x y : ℤ), (x > y) = ((↑x : ℝ) > (↑y : ℝ))

axiom hol_int_of_num :
  ∀ (n : ℕ), (↑n : ℤ) = ⌊(↑n : ℝ)⌋

axiom hol_int_of_num_th :
  ∀ (n : ℕ), (↑(↑n : ℤ) : ℝ) = (↑n : ℝ)

axiom hol_int_neg :
  ∀ (i : ℤ), -i = ⌊-(↑i : ℝ)⌋

axiom hol_int_neg_th :
  ∀ (x : ℤ), (↑(-x) : ℝ) = -(↑x : ℝ)

axiom hol_int_add :
  ∀ (x y : ℤ), x + y = ⌊(↑x : ℝ) + (↑y : ℝ)⌋

axiom hol_int_add_th :
  ∀ (x y : ℤ), (↑(x + y) : ℝ) = (↑x : ℝ) + (↑y : ℝ)

axiom hol_int_sub :
  ∀ (x y : ℤ), x - y = ⌊(↑x : ℝ) - (↑y : ℝ)⌋

axiom hol_int_sub_th :
  ∀ (x y : ℤ), (↑(x - y) : ℝ) = (↑x : ℝ) - (↑y : ℝ)

axiom hol_int_mul :
  ∀ (x y : ℤ), x * y = ⌊(↑x : ℝ) * (↑y : ℝ)⌋

axiom hol_int_mul_th :
  ∀ (x y : ℤ), (↑(x * y) : ℝ) = (↑x : ℝ) * (↑y : ℝ)

axiom hol_int_abs :
  ∀ (x : ℤ), |(x)| = ⌊|((↑x : ℝ))|⌋

axiom hol_int_abs_th :
  ∀ (x : ℤ), (↑|(x)| : ℝ) = |((↑x : ℝ))|

axiom hol_int_sgn :
  ∀ (x : ℤ), x.sign = ⌊(↑x : ℝ).sign⌋

axiom hol_int_sgn_th :
  ∀ (x : ℤ), (↑x.sign : ℝ) = (↑x : ℝ).sign

axiom hol_int_max :
  ∀ (x y : ℤ), max x y = ⌊max (↑x : ℝ) (↑y : ℝ)⌋

axiom hol_int_max_th :
  ∀ (x y : ℤ), (↑(max x y) : ℝ) = max (↑x : ℝ) (↑y : ℝ)

axiom hol_int_min :
  ∀ (x y : ℤ), min x y = ⌊min (↑x : ℝ) (↑y : ℝ)⌋

axiom hol_int_min_th :
  ∀ (x y : ℤ), (↑(min x y) : ℝ) = min (↑x : ℝ) (↑y : ℝ)

axiom hol_int_pow :
  ∀ (x : ℤ) (n : ℕ), x ^ n = ⌊(↑x : ℝ) ^ n⌋

axiom hol_int_pow_th :
  ∀ (x : ℤ) (n : ℕ), (↑(x ^ n) : ℝ) = (↑x : ℝ) ^ n

axiom hol_REAL_OF_INT_CLAUSES :
  (∀ (x y : ℤ), ((↑x : ℝ) = (↑y : ℝ)) = (x = y)) ∧
    (∀ (x y : ℤ), ((↑x : ℝ) ≥ (↑y : ℝ)) = (x ≥ y)) ∧
      (∀ (x y : ℤ), ((↑x : ℝ) > (↑y : ℝ)) = (x > y)) ∧
        (∀ (x y : ℤ), ((↑x : ℝ) ≤ (↑y : ℝ)) = (x ≤ y)) ∧
          (∀ (x y : ℤ), ((↑x : ℝ) < (↑y : ℝ)) = (x < y)) ∧
            (∀ (x y : ℤ), max (↑x : ℝ) (↑y : ℝ) = (↑(max x y) : ℝ)) ∧
              (∀ (x y : ℤ), min (↑x : ℝ) (↑y : ℝ) = (↑(min x y) : ℝ)) ∧
                (∀ (n : ℕ), (↑n : ℝ) = (↑(↑n : ℤ) : ℝ)) ∧
                  (∀ (x : ℤ), -(↑x : ℝ) = (↑(-x) : ℝ)) ∧
                    (∀ (x : ℤ), |((↑x : ℝ))| = (↑|(x)| : ℝ)) ∧
                      (∀ (x y : ℤ), max (↑x : ℝ) (↑y : ℝ) = (↑(max x y) : ℝ)) ∧
                        (∀ (x y : ℤ), min (↑x : ℝ) (↑y : ℝ) = (↑(min x y) : ℝ)) ∧
                          (∀ (x : ℤ), (↑x : ℝ).sign = (↑x.sign : ℝ)) ∧
                            (∀ (x y : ℤ), (↑x : ℝ) + (↑y : ℝ) = (↑(x + y) : ℝ)) ∧
                              (∀ (x y : ℤ), (↑x : ℝ) - (↑y : ℝ) = (↑(x - y) : ℝ)) ∧
                                (∀ (x y : ℤ), (↑x : ℝ) * (↑y : ℝ) = (↑(x * y) : ℝ)) ∧
                                  ∀ (x : ℤ) (n : ℕ), (↑x : ℝ) ^ n = (↑(x ^ n) : ℝ)

axiom hol_INT_IMAGE :
  ∀ (x : ℤ), (∃ (n : ℕ), x = ↑n) ∨ ∃ (n : ℕ), x = -↑n

axiom hol_FORALL_INT_CASES :
  ∀ (P : Set ℤ), (∀ (x : ℤ), P x) = ((∀ (n : ℕ), P ↑n) ∧ ∀ (n : ℕ), P (-↑n))

axiom hol_EXISTS_INT_CASES :
  ∀ (P : Set ℤ), (∃ (x : ℤ), P x) = ((∃ (n : ℕ), P ↑n) ∨ ∃ (n : ℕ), P (-↑n))

axiom hol_INT_LT_DISCRETE :
  ∀ (x y : ℤ), (x < y) = (x + ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ y)

axiom hol_INT_GT_DISCRETE :
  ∀ (x y : ℤ), (x > y) = (x ≥ y + ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_INT_ABS_0 :
  |((↑(0 : ℕ) : ℤ))| = (↑(0 : ℕ) : ℤ)

axiom hol_INT_ABS_1 :
  |((↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℤ))| = (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℤ)

axiom hol_INT_ABS_ABS :
  ∀ (x : ℤ), |(|(x)|)| = |(x)|

axiom hol_INT_ABS_BETWEEN :
  ∀ (x y d : ℤ), (↑(0 : ℕ) < d ∧ x - d < y ∧ y < x + d) = (|(y - x)| < d)

axiom hol_INT_ABS_BETWEEN1 :
  ∀ (x y z : ℤ), x < z ∧ |(y - x)| < z - x → y < z

axiom hol_INT_ABS_BETWEEN2 :
  ∀ (x0 x y0 y : ℤ),
    x0 < y0 ∧
        ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * |(x - x0)| < y0 - x0 ∧
          ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * |(y - y0)| < y0 - x0 →
      x < y

axiom hol_INT_ABS_BOUND :
  ∀ (x y d : ℤ), |(x - y)| < d → y < x + d

axiom hol_INT_ABS_BOUNDS :
  ∀ (x k : ℤ), (|(x)| ≤ k) = (-k ≤ x ∧ x ≤ k)

axiom hol_INT_ABS_CASES :
  ∀ (x : ℤ), x = ↑(0 : ℕ) ∨ ↑(0 : ℕ) < |(x)|

axiom hol_INT_ABS_CIRCLE :
  ∀ (x y h : ℤ), |(h)| < |(y)| - |(x)| → |(x + h)| < |(y)|

axiom hol_INT_ABS_LE :
  ∀ (x : ℤ), x ≤ |(x)|

axiom hol_INT_ABS_MUL :
  ∀ (x y : ℤ), |(x * y)| = |(x)| * |(y)|

axiom hol_INT_ABS_NEG :
  ∀ (x : ℤ), |(-x)| = |(x)|

axiom hol_INT_ABS_NUM :
  ∀ (n : ℕ), |((↑n : ℤ))| = (↑n : ℤ)

axiom hol_INT_ABS_NZ :
  ∀ (x : ℤ), (¬x = ↑(0 : ℕ)) = (↑(0 : ℕ) < |(x)|)

axiom hol_INT_ABS_POS :
  ∀ (x : ℤ), ↑(0 : ℕ) ≤ |(x)|

axiom hol_INT_ABS_POW :
  ∀ (x : ℤ) (n : ℕ), |(x ^ n)| = |(x)| ^ n

axiom hol_INT_ABS_REFL :
  ∀ (x : ℤ), (|(x)| = x) = (↑(0 : ℕ) ≤ x)

axiom hol_INT_ABS_SGN :
  ∀ (x : ℤ), |(x.sign)| = |(x)|.sign

axiom hol_INT_ABS_SIGN :
  ∀ (x y : ℤ), |(x - y)| < y → ↑(0 : ℕ) < x

axiom hol_INT_ABS_SIGN2 :
  ∀ (x y : ℤ), |(x - y)| < -y → x < ↑(0 : ℕ)

axiom hol_INT_ABS_STILLNZ :
  ∀ (x y : ℤ), |(x - y)| < |(y)| → ¬x = ↑(0 : ℕ)

axiom hol_INT_ABS_SUB :
  ∀ (x y : ℤ), |(x - y)| = |(y - x)|

axiom hol_INT_ABS_SUB_ABS :
  ∀ (x y : ℤ), |(|(x)| - |(y)|)| ≤ |(x - y)|

axiom hol_INT_ABS_TRIANGLE :
  ∀ (x y : ℤ), |(x + y)| ≤ |(x)| + |(y)|

axiom hol_INT_ABS_ZERO :
  ∀ (x : ℤ), (|(x)| = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))

axiom hol_INT_ADD2_SUB2 :
  ∀ (a b c d : ℤ), a + b - (c + d) = a - c + (b - d)

axiom hol_INT_ADD_AC :
  ∀ (n m p : ℤ), m + n = n + m ∧ m + n + p = m + (n + p) ∧ m + (n + p) = n + (m + p)

axiom hol_INT_ADD_ASSOC :
  ∀ (x y z : ℤ), x + (y + z) = x + y + z

axiom hol_INT_ADD_LDISTRIB :
  ∀ (x y z : ℤ), x * (y + z) = x * y + x * z

axiom hol_INT_ADD_LID :
  ∀ (x : ℤ), ↑(0 : ℕ) + x = x

axiom hol_INT_ADD_LINV :
  ∀ (x : ℤ), -x + x = ↑(0 : ℕ)

axiom hol_INT_ADD_RDISTRIB :
  ∀ (x y z : ℤ), (x + y) * z = x * z + y * z

axiom hol_INT_ADD_RID :
  ∀ (x : ℤ), x + ↑(0 : ℕ) = x

axiom hol_INT_ADD_RINV :
  ∀ (x : ℤ), x + -x = ↑(0 : ℕ)

axiom hol_INT_ADD_SUB :
  ∀ (x y : ℤ), x + y - x = y

axiom hol_INT_ADD_SUB2 :
  ∀ (x y : ℤ), x - (x + y) = -y

axiom hol_INT_ADD_SYM :
  ∀ (x y : ℤ), x + y = y + x

axiom hol_INT_BOUNDS_LE :
  ∀ (x k : ℤ), (-k ≤ x ∧ x ≤ k) = (|(x)| ≤ k)

axiom hol_INT_BOUNDS_LT :
  ∀ (x k : ℤ), (-k < x ∧ x < k) = (|(x)| < k)

axiom hol_INT_DIFFSQ :
  ∀ (x y : ℤ), (x + y) * (x - y) = x * x - y * y

axiom hol_INT_ENTIRE :
  ∀ (x y : ℤ), (x * y = ↑(0 : ℕ)) = (x = ↑(0 : ℕ) ∨ y = ↑(0 : ℕ))

axiom hol_INT_EQ_ADD_LCANCEL :
  ∀ (x y z : ℤ), (x + y = x + z) = (y = z)

axiom hol_INT_EQ_ADD_LCANCEL_0 :
  ∀ (x y : ℤ), (x + y = x) = (y = ↑(0 : ℕ))

axiom hol_INT_EQ_ADD_RCANCEL :
  ∀ (x y z : ℤ), (x + z = y + z) = (x = y)

axiom hol_INT_EQ_ADD_RCANCEL_0 :
  ∀ (x y : ℤ), (x + y = y) = (x = ↑(0 : ℕ))

axiom hol_INT_EQ_IMP_LE :
  ∀ (x y : ℤ), x = y → x ≤ y

axiom hol_INT_EQ_LCANCEL_IMP :
  ∀ (x y z : ℤ), ¬z = ↑(0 : ℕ) ∧ z * x = z * y → x = y

axiom hol_INT_EQ_MUL_LCANCEL :
  ∀ (x y z : ℤ), (x * y = x * z) = (x = ↑(0 : ℕ) ∨ y = z)

axiom hol_INT_EQ_MUL_RCANCEL :
  ∀ (x y z : ℤ), (x * z = y * z) = (x = y ∨ z = ↑(0 : ℕ))

axiom hol_INT_EQ_NEG2 :
  ∀ (x y : ℤ), (-x = -y) = (x = y)

axiom hol_INT_EQ_RCANCEL_IMP :
  ∀ (x y z : ℤ), ¬z = ↑(0 : ℕ) ∧ x * z = y * z → x = y

axiom hol_INT_EQ_SGN_ABS :
  ∀ (x y : ℤ), (x = y) = (x.sign = y.sign ∧ |(x)| = |(y)|)

axiom hol_INT_EQ_SQUARE_ABS :
  ∀ (x y : ℤ),
    (|(x)| = |(y)|) =
      (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_INT_EQ_SUB_LADD :
  ∀ (x y z : ℤ), (x = y - z) = (x + z = y)

axiom hol_INT_EQ_SUB_RADD :
  ∀ (x y z : ℤ), (x - y = z) = (x = z + y)

axiom hol_INT_EVENPOW_ABS :
  ∀ (x : ℤ) (n : ℕ), Even n → |(x)| ^ n = x ^ n

axiom hol_INT_LET_ADD :
  ∀ (x y : ℤ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) < y → ↑(0 : ℕ) < x + y

axiom hol_INT_LET_ADD2 :
  ∀ (w x y z : ℤ), w ≤ x ∧ y < z → w + y < x + z

axiom hol_INT_LET_ANTISYM :
  ∀ (x y : ℤ), ¬(x ≤ y ∧ y < x)

axiom hol_INT_LET_TOTAL :
  ∀ (x y : ℤ), x ≤ y ∨ y < x

axiom hol_INT_LET_TRANS :
  ∀ (x y z : ℤ), x ≤ y ∧ y < z → x < z

axiom hol_INT_LE_01 :
  (↑(0 : ℕ) : ℤ) ≤ (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℤ)

axiom hol_INT_LE_ADD :
  ∀ (x y : ℤ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y → ↑(0 : ℕ) ≤ x + y

axiom hol_INT_LE_ADD2 :
  ∀ (w x y z : ℤ), w ≤ x ∧ y ≤ z → w + y ≤ x + z

axiom hol_INT_LE_ADDL :
  ∀ (x y : ℤ), (y ≤ x + y) = (↑(0 : ℕ) ≤ x)

axiom hol_INT_LE_ADDR :
  ∀ (x y : ℤ), (x ≤ x + y) = (↑(0 : ℕ) ≤ y)

axiom hol_INT_LE_ANTISYM :
  ∀ (x y : ℤ), (x ≤ y ∧ y ≤ x) = (x = y)

axiom hol_INT_LE_DOUBLE :
  ∀ (x : ℤ), (↑(0 : ℕ) ≤ x + x) = (↑(0 : ℕ) ≤ x)

axiom hol_INT_LE_LADD :
  ∀ (x y z : ℤ), (x + y ≤ x + z) = (y ≤ z)

axiom hol_INT_LE_LADD_IMP :
  ∀ (x y z : ℤ), y ≤ z → x + y ≤ x + z

axiom hol_INT_LE_LCANCEL_IMP :
  ∀ (x y z : ℤ), ↑(0 : ℕ) < x ∧ x * y ≤ x * z → y ≤ z

axiom hol_INT_LE_LMUL :
  ∀ (x y z : ℤ), ↑(0 : ℕ) ≤ x ∧ y ≤ z → x * y ≤ x * z

axiom hol_INT_LE_LMUL_EQ :
  ∀ (x y z : ℤ), ↑(0 : ℕ) < z → (z * x ≤ z * y) = (x ≤ y)

axiom hol_INT_LE_LNEG :
  ∀ (x y : ℤ), (-x ≤ y) = (↑(0 : ℕ) ≤ x + y)

axiom hol_INT_LE_LT :
  ∀ (x y : ℤ), (x ≤ y) = (x < y ∨ x = y)

axiom hol_INT_LE_MAX :
  ∀ (x y z : ℤ), (z ≤ max x y) = (z ≤ x ∨ z ≤ y)

axiom hol_INT_LE_MIN :
  ∀ (x y z : ℤ), (z ≤ min x y) = (z ≤ x ∧ z ≤ y)

axiom hol_INT_LE_MUL :
  ∀ (x y : ℤ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y → ↑(0 : ℕ) ≤ x * y

axiom hol_INT_LE_MUL2 :
  ∀ (w x y z : ℤ), ↑(0 : ℕ) ≤ w ∧ w ≤ x ∧ ↑(0 : ℕ) ≤ y ∧ y ≤ z → w * y ≤ x * z

axiom hol_INT_LE_MUL_EQ :
  (∀ (x y : ℤ), ↑(0 : ℕ) < x → (↑(0 : ℕ) ≤ x * y) = (↑(0 : ℕ) ≤ y)) ∧
    ∀ (x y : ℤ), ↑(0 : ℕ) < y → (↑(0 : ℕ) ≤ x * y) = (↑(0 : ℕ) ≤ x)

axiom hol_INT_LE_NEG2 :
  ∀ (x y : ℤ), (-x ≤ -y) = (y ≤ x)

axiom hol_INT_LE_NEGL :
  ∀ (x : ℤ), (-x ≤ x) = (↑(0 : ℕ) ≤ x)

axiom hol_INT_LE_NEGR :
  ∀ (x : ℤ), (x ≤ -x) = (x ≤ ↑(0 : ℕ))

axiom hol_INT_LE_NEGTOTAL :
  ∀ (x : ℤ), ↑(0 : ℕ) ≤ x ∨ ↑(0 : ℕ) ≤ -x

axiom hol_INT_LE_POW2 :
  ∀ (n : ℕ),
    (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℤ) ≤ (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) : ℤ) ^ n

axiom hol_INT_LE_POW_2 :
  ∀ (x : ℤ), ↑(0 : ℕ) ≤ x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_INT_LE_RADD :
  ∀ (x y z : ℤ), (x + z ≤ y + z) = (x ≤ y)

axiom hol_INT_LE_RCANCEL_IMP :
  ∀ (x y z : ℤ), ↑(0 : ℕ) < z ∧ x * z ≤ y * z → x ≤ y

axiom hol_INT_LE_REFL :
  ∀ (x : ℤ), x ≤ x

axiom hol_INT_LE_RMUL :
  ∀ (x y z : ℤ), x ≤ y ∧ ↑(0 : ℕ) ≤ z → x * z ≤ y * z

axiom hol_INT_LE_RMUL_EQ :
  ∀ (x y z : ℤ), ↑(0 : ℕ) < z → (x * z ≤ y * z) = (x ≤ y)

axiom hol_INT_LE_RNEG :
  ∀ (x y : ℤ), (x ≤ -y) = (x + y ≤ ↑(0 : ℕ))

axiom hol_INT_LE_SQUARE :
  ∀ (x : ℤ), ↑(0 : ℕ) ≤ x * x

axiom hol_INT_LE_SQUARE_ABS :
  ∀ (x y : ℤ),
    (|(x)| ≤ |(y)|) =
      (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ≤
        y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_INT_LE_SUB_LADD :
  ∀ (x y z : ℤ), (x ≤ y - z) = (x + z ≤ y)

axiom hol_INT_LE_SUB_RADD :
  ∀ (x y z : ℤ), (x - y ≤ z) = (x ≤ z + y)

axiom hol_INT_LE_TOTAL :
  ∀ (x y : ℤ), x ≤ y ∨ y ≤ x

axiom hol_INT_LE_TRANS :
  ∀ (x y z : ℤ), x ≤ y ∧ y ≤ z → x ≤ z

axiom hol_INT_LNEG_UNIQ :
  ∀ (x y : ℤ), (x + y = ↑(0 : ℕ)) = (x = -y)

axiom hol_INT_LTE_ADD :
  ∀ (x y : ℤ), ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) ≤ y → ↑(0 : ℕ) < x + y

axiom hol_INT_LTE_ADD2 :
  ∀ (w x y z : ℤ), w < x ∧ y ≤ z → w + y < x + z

axiom hol_INT_LTE_ANTISYM :
  ∀ (x y : ℤ), ¬(x < y ∧ y ≤ x)

axiom hol_INT_LTE_TOTAL :
  ∀ (x y : ℤ), x < y ∨ y ≤ x

axiom hol_INT_LTE_TRANS :
  ∀ (x y z : ℤ), x < y ∧ y ≤ z → x < z

axiom hol_INT_LT_01 :
  (↑(0 : ℕ) : ℤ) < (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℤ)

axiom hol_INT_LT_ADD :
  ∀ (x y : ℤ), ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y → ↑(0 : ℕ) < x + y

axiom hol_INT_LT_ADD1 :
  ∀ (x y : ℤ), x ≤ y → x < y + ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_INT_LT_ADD2 :
  ∀ (w x y z : ℤ), w < x ∧ y < z → w + y < x + z

axiom hol_INT_LT_ADDL :
  ∀ (x y : ℤ), (y < x + y) = (↑(0 : ℕ) < x)

axiom hol_INT_LT_ADDNEG :
  ∀ (x y z : ℤ), (y < x + -z) = (y + z < x)

axiom hol_INT_LT_ADDNEG2 :
  ∀ (x y z : ℤ), (x + -y < z) = (x < z + y)

axiom hol_INT_LT_ADDR :
  ∀ (x y : ℤ), (x < x + y) = (↑(0 : ℕ) < y)

axiom hol_INT_LT_ADD_SUB :
  ∀ (x y z : ℤ), (x + y < z) = (x < z - y)

axiom hol_INT_LT_ANTISYM :
  ∀ (x y : ℤ), ¬(x < y ∧ y < x)

axiom hol_INT_LT_GT :
  ∀ (x y : ℤ), x < y → ¬y < x

axiom hol_INT_LT_IMP_LE :
  ∀ (x y : ℤ), x < y → x ≤ y

axiom hol_INT_LT_IMP_NE :
  ∀ (x y : ℤ), x < y → ¬x = y

axiom hol_INT_LT_LADD :
  ∀ (x y z : ℤ), (x + y < x + z) = (y < z)

axiom hol_INT_LT_LADD_IMP :
  ∀ (x y z : ℤ), y < z → x + y < x + z

axiom hol_INT_LT_LCANCEL_IMP :
  ∀ (x y z : ℤ), ↑(0 : ℕ) < x ∧ x * y < x * z → y < z

axiom hol_INT_LT_LE :
  ∀ (x y : ℤ), (x < y) = (x ≤ y ∧ ¬x = y)

axiom hol_INT_LT_LMUL :
  ∀ (x y z : ℤ), ↑(0 : ℕ) < x ∧ y < z → x * y < x * z

axiom hol_INT_LT_LMUL_EQ :
  ∀ (x y z : ℤ), ↑(0 : ℕ) < z → (z * x < z * y) = (x < y)

axiom hol_INT_LT_LNEG :
  ∀ (x y : ℤ), (-x < y) = (↑(0 : ℕ) < x + y)

axiom hol_INT_LT_MAX :
  ∀ (x y z : ℤ), (z < max x y) = (z < x ∨ z < y)

axiom hol_INT_LT_MIN :
  ∀ (x y z : ℤ), (z < min x y) = (z < x ∧ z < y)

axiom hol_INT_LT_MUL :
  ∀ (x y : ℤ), ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y → ↑(0 : ℕ) < x * y

axiom hol_INT_LT_MUL2 :
  ∀ (w x y z : ℤ), ↑(0 : ℕ) ≤ w ∧ w < x ∧ ↑(0 : ℕ) ≤ y ∧ y < z → w * y < x * z

axiom hol_INT_LT_MUL_EQ :
  (∀ (x y : ℤ), ↑(0 : ℕ) < x → (↑(0 : ℕ) < x * y) = (↑(0 : ℕ) < y)) ∧
    ∀ (x y : ℤ), ↑(0 : ℕ) < y → (↑(0 : ℕ) < x * y) = (↑(0 : ℕ) < x)

axiom hol_INT_LT_NEG2 :
  ∀ (x y : ℤ), (-x < -y) = (y < x)

axiom hol_INT_LT_NEGTOTAL :
  ∀ (x : ℤ), x = ↑(0 : ℕ) ∨ ↑(0 : ℕ) < x ∨ ↑(0 : ℕ) < -x

axiom hol_INT_LT_POW2 :
  ∀ (n : ℕ), (↑(0 : ℕ) : ℤ) < (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) : ℤ) ^ n

axiom hol_INT_LT_POW_2 :
  ∀ (x : ℤ), (↑(0 : ℕ) < x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) = ¬x = ↑(0 : ℕ)

axiom hol_INT_LT_RADD :
  ∀ (x y z : ℤ), (x + z < y + z) = (x < y)

axiom hol_INT_LT_RCANCEL_IMP :
  ∀ (x y z : ℤ), ↑(0 : ℕ) < z ∧ x * z < y * z → x < y

axiom hol_INT_LT_REFL :
  ∀ (x : ℤ), ¬x < x

axiom hol_INT_LT_RMUL :
  ∀ (x y z : ℤ), x < y ∧ ↑(0 : ℕ) < z → x * z < y * z

axiom hol_INT_LT_RMUL_EQ :
  ∀ (x y z : ℤ), ↑(0 : ℕ) < z → (x * z < y * z) = (x < y)

axiom hol_INT_LT_RNEG :
  ∀ (x y : ℤ), (x < -y) = (x + y < ↑(0 : ℕ))

axiom hol_INT_LT_SQUARE :
  ∀ (x : ℤ), (↑(0 : ℕ) < x * x) = ¬x = ↑(0 : ℕ)

axiom hol_INT_LT_SQUARE_ABS :
  ∀ (x y : ℤ),
    (|(x)| < |(y)|) =
      (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) <
        y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_INT_LT_SUB_LADD :
  ∀ (x y z : ℤ), (x < y - z) = (x + z < y)

axiom hol_INT_LT_SUB_RADD :
  ∀ (x y z : ℤ), (x - y < z) = (x < z + y)

axiom hol_INT_LT_TOTAL :
  ∀ (x y : ℤ), x = y ∨ x < y ∨ y < x

axiom hol_INT_LT_TRANS :
  ∀ (x y z : ℤ), x < y ∧ y < z → x < z

axiom hol_INT_MAX_ACI :
  ∀ (z x y : ℤ),
    max x y = max y x ∧
      max (max x y) z = max x (max y z) ∧ max x (max y z) = max y (max x z) ∧ max x x = x ∧ max x (max x y) = max x y

axiom hol_INT_MAX_ASSOC :
  ∀ (x y z : ℤ), max x (max y z) = max (max x y) z

axiom hol_INT_MAX_LE :
  ∀ (x y z : ℤ), (max x y ≤ z) = (x ≤ z ∧ y ≤ z)

axiom hol_INT_MAX_LT :
  ∀ (x y z : ℤ), (max x y < z) = (x < z ∧ y < z)

axiom hol_INT_MAX_MAX :
  ∀ (x y : ℤ), x ≤ max x y ∧ y ≤ max x y

axiom hol_INT_MAX_MIN :
  ∀ (x y : ℤ), max x y = -min (-x) (-y)

axiom hol_INT_MAX_SYM :
  ∀ (x y : ℤ), max x y = max y x

axiom hol_INT_MIN_ACI :
  ∀ (z x y : ℤ),
    min x y = min y x ∧
      min (min x y) z = min x (min y z) ∧ min x (min y z) = min y (min x z) ∧ min x x = x ∧ min x (min x y) = min x y

axiom hol_INT_MIN_ASSOC :
  ∀ (x y z : ℤ), min x (min y z) = min (min x y) z

axiom hol_INT_MIN_LE :
  ∀ (x y z : ℤ), (min x y ≤ z) = (x ≤ z ∨ y ≤ z)

axiom hol_INT_MIN_LT :
  ∀ (x y z : ℤ), (min x y < z) = (x < z ∨ y < z)

axiom hol_INT_MIN_MAX :
  ∀ (x y : ℤ), min x y = -max (-x) (-y)

axiom hol_INT_MIN_MIN :
  ∀ (x y : ℤ), min x y ≤ x ∧ min x y ≤ y

axiom hol_INT_MIN_SYM :
  ∀ (x y : ℤ), min x y = min y x

axiom hol_INT_MUL_2 :
  ∀ (x : ℤ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * x = x + x

axiom hol_INT_MUL_AC :
  ∀ (n m p : ℤ), m * n = n * m ∧ m * n * p = m * (n * p) ∧ m * (n * p) = n * (m * p)

axiom hol_INT_MUL_ASSOC :
  ∀ (x y z : ℤ), x * (y * z) = x * y * z

axiom hol_INT_MUL_LID :
  ∀ (x : ℤ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * x = x

axiom hol_INT_MUL_LNEG :
  ∀ (x y : ℤ), -x * y = -(x * y)

axiom hol_INT_MUL_LZERO :
  ∀ (x : ℤ), ↑(0 : ℕ) * x = ↑(0 : ℕ)

axiom hol_INT_MUL_POS_LE :
  ∀ (x y : ℤ),
    (↑(0 : ℕ) ≤ x * y) = (x = ↑(0 : ℕ) ∨ y = ↑(0 : ℕ) ∨ ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y ∨ x < ↑(0 : ℕ) ∧ y < ↑(0 : ℕ))

axiom hol_INT_MUL_POS_LT :
  ∀ (x y : ℤ), (↑(0 : ℕ) < x * y) = (↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y ∨ x < ↑(0 : ℕ) ∧ y < ↑(0 : ℕ))

axiom hol_INT_MUL_RID :
  ∀ (x : ℤ), x * ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = x

axiom hol_INT_MUL_RNEG :
  ∀ (x y : ℤ), x * -y = -(x * y)

axiom hol_INT_MUL_RZERO :
  ∀ (x : ℤ), x * ↑(0 : ℕ) = ↑(0 : ℕ)

axiom hol_INT_MUL_SYM :
  ∀ (x y : ℤ), x * y = y * x

axiom hol_INT_NEG_0 :
  -(↑(0 : ℕ) : ℤ) = (↑(0 : ℕ) : ℤ)

axiom hol_INT_NEG_ADD :
  ∀ (x y : ℤ), -(x + y) = -x + -y

axiom hol_INT_NEG_EQ :
  ∀ (x y : ℤ), (-x = y) = (x = -y)

axiom hol_INT_NEG_EQ_0 :
  ∀ (x : ℤ), (-x = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))

axiom hol_INT_NEG_GE0 :
  ∀ (x : ℤ), (↑(0 : ℕ) ≤ -x) = (x ≤ ↑(0 : ℕ))

axiom hol_INT_NEG_GT0 :
  ∀ (x : ℤ), (↑(0 : ℕ) < -x) = (x < ↑(0 : ℕ))

axiom hol_INT_NEG_LE0 :
  ∀ (x : ℤ), (-x ≤ ↑(0 : ℕ)) = (↑(0 : ℕ) ≤ x)

axiom hol_INT_NEG_LMUL :
  ∀ (x y : ℤ), -(x * y) = -x * y

axiom hol_INT_NEG_LT0 :
  ∀ (x : ℤ), (-x < ↑(0 : ℕ)) = (↑(0 : ℕ) < x)

axiom hol_INT_NEG_MINUS1 :
  ∀ (x : ℤ), -x = -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * x

axiom hol_INT_NEG_MUL2 :
  ∀ (x y : ℤ), -x * -y = x * y

axiom hol_INT_NEG_NEG :
  ∀ (x : ℤ), - -x = x

axiom hol_INT_NEG_RMUL :
  ∀ (x y : ℤ), -(x * y) = x * -y

axiom hol_INT_NEG_SUB :
  ∀ (x y : ℤ), -(x - y) = y - x

axiom hol_INT_NOT_EQ :
  ∀ (x y : ℤ), (¬x = y) = (x < y ∨ y < x)

axiom hol_INT_NOT_LE :
  ∀ (x y : ℤ), (¬x ≤ y) = (y < x)

axiom hol_INT_NOT_LT :
  ∀ (x y : ℤ), (¬x < y) = (y ≤ x)

axiom hol_INT_OF_NUM_ADD :
  ∀ (m n : ℕ), (↑m : ℤ) + (↑n : ℤ) = (↑(m + n) : ℤ)

axiom hol_INT_OF_NUM_CLAUSES :
  (∀ (m n : ℕ), ((↑m : ℤ) = (↑n : ℤ)) = (m = n)) ∧
    (∀ (m n : ℕ), ((↑m : ℤ) ≥ (↑n : ℤ)) = (m ≥ n)) ∧
      (∀ (m n : ℕ), ((↑m : ℤ) > (↑n : ℤ)) = (m > n)) ∧
        (∀ (m n : ℕ), ((↑m : ℤ) ≤ (↑n : ℤ)) = (m ≤ n)) ∧
          (∀ (m n : ℕ), ((↑m : ℤ) < (↑n : ℤ)) = (m < n)) ∧
            (∀ (m n : ℕ), max (↑m : ℤ) (↑n : ℤ) = (↑(max m n) : ℤ)) ∧
              (∀ (m n : ℕ), min (↑m : ℤ) (↑n : ℤ) = (↑(min m n) : ℤ)) ∧
                (∀ (m n : ℕ), (↑m : ℤ) + (↑n : ℤ) = (↑(m + n) : ℤ)) ∧
                  (∀ (m n : ℕ), (↑m : ℤ) * (↑n : ℤ) = (↑(m * n) : ℤ)) ∧ ∀ (x n : ℕ), (↑x : ℤ) ^ n = (↑(x ^ n) : ℤ)

axiom hol_INT_OF_NUM_EQ :
  ∀ (m n : ℕ), ((↑m : ℤ) = (↑n : ℤ)) = (m = n)

axiom hol_INT_OF_NUM_GE :
  ∀ (m n : ℕ), ((↑m : ℤ) ≥ (↑n : ℤ)) = (m ≥ n)

axiom hol_INT_OF_NUM_GT :
  ∀ (m n : ℕ), ((↑m : ℤ) > (↑n : ℤ)) = (m > n)

axiom hol_INT_OF_NUM_LE :
  ∀ (m n : ℕ), ((↑m : ℤ) ≤ (↑n : ℤ)) = (m ≤ n)

axiom hol_INT_OF_NUM_LT :
  ∀ (m n : ℕ), ((↑m : ℤ) < (↑n : ℤ)) = (m < n)

axiom hol_INT_OF_NUM_MAX :
  ∀ (m n : ℕ), max (↑m : ℤ) (↑n : ℤ) = (↑(max m n) : ℤ)

axiom hol_INT_OF_NUM_MIN :
  ∀ (m n : ℕ), min (↑m : ℤ) (↑n : ℤ) = (↑(min m n) : ℤ)

axiom hol_INT_OF_NUM_MOD :
  ∀ (m n : ℕ), (↑(m % n) : ℤ) = (↑m : ℤ) - (↑(m / n) : ℤ) * (↑n : ℤ)

axiom hol_INT_OF_NUM_MUL :
  ∀ (m n : ℕ), (↑m : ℤ) * (↑n : ℤ) = (↑(m * n) : ℤ)

axiom hol_INT_OF_NUM_POW :
  ∀ (x n : ℕ), (↑x : ℤ) ^ n = (↑(x ^ n) : ℤ)

axiom hol_INT_OF_NUM_SUB :
  ∀ (m n : ℕ), m ≤ n → (↑n : ℤ) - (↑m : ℤ) = (↑(n - m) : ℤ)

axiom hol_INT_OF_NUM_SUB_CASES :
  ∀ (m n : ℕ), (↑m : ℤ) - (↑n : ℤ) = if n ≤ m then (↑(m - n) : ℤ) else -(↑(n - m) : ℤ)

axiom hol_INT_OF_NUM_SUC :
  ∀ (n : ℕ), (↑n : ℤ) + (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℤ) = (↑(n + (1 : ℕ)) : ℤ)

axiom hol_INT_POS :
  ∀ (n : ℕ), (↑(0 : ℕ) : ℤ) ≤ (↑n : ℤ)

axiom hol_INT_POS_EQ_SQUARE :
  ∀ (x : ℤ), (↑(0 : ℕ) ≤ x) = ∃ (y : ℝ), y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = ↑x

axiom hol_INT_POS_NZ :
  ∀ (x : ℤ), ↑(0 : ℕ) < x → ¬x = ↑(0 : ℕ)

axiom hol_INT_POW2_ABS :
  ∀ (x : ℤ),
    |(x)| ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
      x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_INT_POW_1 :
  ∀ (x : ℤ), x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = x

axiom hol_INT_POW_1_LE :
  ∀ (n : ℕ) (x : ℤ), ↑(0 : ℕ) ≤ x ∧ x ≤ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → x ^ n ≤ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_INT_POW_1_LT :
  ∀ (n : ℕ) (x : ℤ),
    ¬n = (0 : ℕ) ∧ ↑(0 : ℕ) ≤ x ∧ x < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → x ^ n < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_INT_POW_2 :
  ∀ (x : ℤ), x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x * x

axiom hol_INT_POW_ADD :
  ∀ (x : ℤ) (m n : ℕ), x ^ (m + n) = x ^ m * x ^ n

axiom hol_INT_POW_EQ :
  ∀ (n : ℕ) (x y : ℤ), ¬n = (0 : ℕ) ∧ ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y ∧ x ^ n = y ^ n → x = y

axiom hol_INT_POW_EQ_0 :
  ∀ (x : ℤ) (n : ℕ), (x ^ n = ↑(0 : ℕ)) = (x = ↑(0 : ℕ) ∧ ¬n = (0 : ℕ))

axiom hol_INT_POW_EQ_1 :
  ∀ (x : ℤ) (n : ℕ),
    (x ^ n = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
      (|(x)| = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ (x < ↑(0 : ℕ) → Even n) ∨ n = (0 : ℕ))

axiom hol_INT_POW_EQ_1_IMP :
  ∀ (x : ℤ) (n : ℕ), ¬n = (0 : ℕ) ∧ x ^ n = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) → |(x)| = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_INT_POW_EQ_ABS :
  ∀ (n : ℕ) (x y : ℤ), ¬n = (0 : ℕ) ∧ x ^ n = y ^ n → |(x)| = |(y)|

axiom hol_INT_POW_EQ_EQ :
  ∀ (n : ℕ) (x y : ℤ), (x ^ n = y ^ n) = if Even n then n = (0 : ℕ) ∨ |(x)| = |(y)| else x = y

axiom hol_INT_POW_EQ_ODD :
  ∀ (n : ℕ) (x y : ℤ), Odd n ∧ x ^ n = y ^ n → x = y

axiom hol_INT_POW_EQ_ODD_EQ :
  ∀ (n : ℕ) (x y : ℤ), Odd n → (x ^ n = y ^ n) = (x = y)

axiom hol_INT_POW_LBOUND :
  ∀ (x : ℤ) (n : ℕ), ↑(0 : ℕ) ≤ x → ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + ↑n * x ≤ (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + x) ^ n

axiom hol_INT_POW_LE :
  ∀ (x : ℤ) (n : ℕ), ↑(0 : ℕ) ≤ x → ↑(0 : ℕ) ≤ x ^ n

axiom hol_INT_POW_LE2 :
  ∀ (n : ℕ) (x y : ℤ), ↑(0 : ℕ) ≤ x ∧ x ≤ y → x ^ n ≤ y ^ n

axiom hol_INT_POW_LE2_ODD :
  ∀ (n : ℕ) (x y : ℤ), x ≤ y ∧ Odd n → x ^ n ≤ y ^ n

axiom hol_INT_POW_LE2_ODD_EQ :
  ∀ (n : ℕ) (x y : ℤ), Odd n → (x ^ n ≤ y ^ n) = (x ≤ y)

axiom hol_INT_POW_LE2_REV :
  ∀ (n : ℕ) (x y : ℤ), ¬n = (0 : ℕ) ∧ ↑(0 : ℕ) ≤ y ∧ x ^ n ≤ y ^ n → x ≤ y

axiom hol_INT_POW_LE_1 :
  ∀ (n : ℕ) (x : ℤ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x → ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x ^ n

axiom hol_INT_POW_LT :
  ∀ (x : ℤ) (n : ℕ), ↑(0 : ℕ) < x → ↑(0 : ℕ) < x ^ n

axiom hol_INT_POW_LT2 :
  ∀ (n : ℕ) (x y : ℤ), ¬n = (0 : ℕ) ∧ ↑(0 : ℕ) ≤ x ∧ x < y → x ^ n < y ^ n

axiom hol_INT_POW_LT2_ODD :
  ∀ (n : ℕ) (x y : ℤ), x < y ∧ Odd n → x ^ n < y ^ n

axiom hol_INT_POW_LT2_ODD_EQ :
  ∀ (n : ℕ) (x y : ℤ), Odd n → (x ^ n < y ^ n) = (x < y)

axiom hol_INT_POW_LT2_REV :
  ∀ (n : ℕ) (x y : ℤ), ↑(0 : ℕ) ≤ y ∧ x ^ n < y ^ n → x < y

axiom hol_INT_POW_LT_1 :
  ∀ (n : ℕ) (x : ℤ), ¬n = (0 : ℕ) ∧ ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x → ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x ^ n

axiom hol_INT_POW_MONO :
  ∀ (m n : ℕ) (x : ℤ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x ∧ m ≤ n → x ^ m ≤ x ^ n

axiom hol_INT_POW_MONO_LT :
  ∀ (m n : ℕ) (x : ℤ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) < x ∧ m < n → x ^ m < x ^ n

axiom hol_INT_POW_MUL :
  ∀ (x y : ℤ) (n : ℕ), (x * y) ^ n = x ^ n * y ^ n

axiom hol_INT_POW_NEG :
  ∀ (x : ℤ) (n : ℕ), (-x) ^ n = if Even n then x ^ n else -x ^ n

axiom hol_INT_POW_NZ :
  ∀ (x : ℤ) (n : ℕ), ¬x = ↑(0 : ℕ) → ¬x ^ n = ↑(0 : ℕ)

axiom hol_INT_POW_ONE :
  ∀ (n : ℕ), (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℤ) ^ n = (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℤ)

axiom hol_INT_POW_POW :
  ∀ (x : ℤ) (m n : ℕ), (x ^ m) ^ n = x ^ (m * n)

axiom hol_INT_POW_ZERO :
  ∀ (n : ℕ), (↑(0 : ℕ) : ℤ) ^ n = if n = (0 : ℕ) then (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℤ) else (↑(0 : ℕ) : ℤ)

axiom hol_INT_RNEG_UNIQ :
  ∀ (x y : ℤ), (x + y = ↑(0 : ℕ)) = (y = -x)

axiom hol_INT_SGN :
  ∀ (x : ℤ),
    x.sign =
      if ↑(0 : ℕ) < x then ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))
      else if x < ↑(0 : ℕ) then -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) else ↑(0 : ℕ)

axiom hol_INT_SGNS_EQ :
  ∀ (x y : ℤ),
    (x.sign = y.sign) =
      ((x = ↑(0 : ℕ)) = (y = ↑(0 : ℕ)) ∧ (x > ↑(0 : ℕ)) = (y > ↑(0 : ℕ)) ∧ (x < ↑(0 : ℕ)) = (y < ↑(0 : ℕ)))

axiom hol_INT_SGNS_EQ_ALT :
  ∀ (x y : ℤ),
    (x.sign = y.sign) = ((x = ↑(0 : ℕ) → y = ↑(0 : ℕ)) ∧ (x > ↑(0 : ℕ) → y > ↑(0 : ℕ)) ∧ (x < ↑(0 : ℕ) → y < ↑(0 : ℕ)))

axiom hol_INT_SGN_0 :
  (↑(0 : ℕ) : ℤ).sign = (↑(0 : ℕ) : ℤ)

axiom hol_INT_SGN_ABS :
  ∀ (x : ℤ), x.sign * |(x)| = x

axiom hol_INT_SGN_ABS_ALT :
  ∀ (x : ℤ), x.sign * x = |(x)|

axiom hol_INT_SGN_CASES :
  ∀ (x : ℤ), x.sign = ↑(0 : ℕ) ∨ x.sign = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∨ x.sign = -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_INT_SGN_EQ :
  (∀ (x : ℤ), (x.sign = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))) ∧
    (∀ (x : ℤ), (x.sign = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (x > ↑(0 : ℕ))) ∧
      ∀ (x : ℤ), (x.sign = -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (x < ↑(0 : ℕ))

axiom hol_INT_SGN_EQ_INEQ :
  ∀ (x y : ℤ), (x.sign = y.sign) = (x = y ∨ |(x - y)| < max |(x)| |(y)|)

axiom hol_INT_SGN_INEQS :
  (∀ (x : ℤ), (↑(0 : ℕ) ≤ x.sign) = (↑(0 : ℕ) ≤ x)) ∧
    (∀ (x : ℤ), (↑(0 : ℕ) < x.sign) = (↑(0 : ℕ) < x)) ∧
      (∀ (x : ℤ), (↑(0 : ℕ) ≥ x.sign) = (↑(0 : ℕ) ≥ x)) ∧
        (∀ (x : ℤ), (↑(0 : ℕ) > x.sign) = (↑(0 : ℕ) > x)) ∧
          (∀ (x : ℤ), (↑(0 : ℕ) = x.sign) = (↑(0 : ℕ) = x)) ∧
            (∀ (x : ℤ), (x.sign ≤ ↑(0 : ℕ)) = (x ≤ ↑(0 : ℕ))) ∧
              (∀ (x : ℤ), (x.sign < ↑(0 : ℕ)) = (x < ↑(0 : ℕ))) ∧
                (∀ (x : ℤ), (x.sign ≥ ↑(0 : ℕ)) = (x ≥ ↑(0 : ℕ))) ∧
                  (∀ (x : ℤ), (x.sign > ↑(0 : ℕ)) = (x > ↑(0 : ℕ))) ∧ ∀ (x : ℤ), (x.sign = ↑(0 : ℕ)) = (x = ↑(0 : ℕ))

axiom hol_INT_SGN_INT_SGN :
  ∀ (x : ℤ), x.sign.sign = x.sign

axiom hol_INT_SGN_MUL :
  ∀ (x y : ℤ), (x * y).sign = x.sign * y.sign

axiom hol_INT_SGN_NEG :
  ∀ (x : ℤ), (-x).sign = -x.sign

axiom hol_INT_SGN_POW :
  ∀ (x : ℤ) (n : ℕ), (x ^ n).sign = x.sign ^ n

axiom hol_INT_SGN_POW_2 :
  ∀ (x : ℤ), (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))).sign = |(x)|.sign

axiom hol_INT_SOS_EQ_0 :
  ∀ (x y : ℤ),
    (x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) +
          y ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        ↑(0 : ℕ)) =
      (x = ↑(0 : ℕ) ∧ y = ↑(0 : ℕ))

axiom hol_INT_SUB_0 :
  ∀ (x y : ℤ), (x - y = ↑(0 : ℕ)) = (x = y)

axiom hol_INT_SUB_ABS :
  ∀ (x y : ℤ), |(x)| - |(y)| ≤ |(x - y)|

axiom hol_INT_SUB_ADD :
  ∀ (x y : ℤ), x - y + y = x

axiom hol_INT_SUB_ADD2 :
  ∀ (x y : ℤ), y + (x - y) = x

axiom hol_INT_SUB_LDISTRIB :
  ∀ (x y z : ℤ), x * (y - z) = x * y - x * z

axiom hol_INT_SUB_LE :
  ∀ (x y : ℤ), (↑(0 : ℕ) ≤ x - y) = (y ≤ x)

axiom hol_INT_SUB_LNEG :
  ∀ (x y : ℤ), -x - y = -(x + y)

axiom hol_INT_SUB_LT :
  ∀ (x y : ℤ), (↑(0 : ℕ) < x - y) = (y < x)

axiom hol_INT_SUB_LZERO :
  ∀ (x : ℤ), ↑(0 : ℕ) - x = -x

axiom hol_INT_SUB_NEG2 :
  ∀ (x y : ℤ), -x - -y = y - x

axiom hol_INT_SUB_RDISTRIB :
  ∀ (x y z : ℤ), (x - y) * z = x * z - y * z

axiom hol_INT_SUB_REFL :
  ∀ (x : ℤ), x - x = ↑(0 : ℕ)

axiom hol_INT_SUB_RNEG :
  ∀ (x y : ℤ), x - -y = x + y

axiom hol_INT_SUB_RZERO :
  ∀ (x : ℤ), x - ↑(0 : ℕ) = x

axiom hol_INT_SUB_SUB :
  ∀ (x y : ℤ), x - y - x = -y

axiom hol_INT_SUB_SUB2 :
  ∀ (x y : ℤ), x - (x - y) = y

axiom hol_INT_SUB_TRIANGLE :
  ∀ (a b c : ℤ), a - b + (b - c) = a - c

axiom hol_INT_WLOG_LE :
  ∀ (P : ℤ → Set ℤ), ((∀ (x y : ℤ), P x y = P y x) ∧ ∀ (x y : ℤ), x ≤ y → P x y) → ∀ (x y : ℤ), P x y

axiom hol_INT_WLOG_LT :
  ∀ (P : ℤ → Set ℤ),
    ((∀ (x : ℤ), P x x) ∧ (∀ (x y : ℤ), P x y = P y x) ∧ ∀ (x y : ℤ), x < y → P x y) → ∀ (x y : ℤ), P x y

axiom hol_INT_WLOG_LE_3 :
  ∀ (P : ℤ → ℤ → Set ℤ),
    ((∀ (x y z : ℤ), P x y z → P y x z ∧ P x z y) ∧ ∀ (x y z : ℤ), x ≤ y ∧ y ≤ z → P x y z) → ∀ (x y z : ℤ), P x y z

axiom hol_INT_FORALL_POS :
  ∀ (P : Set ℤ), (∀ (n : ℕ), P ↑n) = ∀ (i : ℤ), ↑(0 : ℕ) ≤ i → P i

axiom hol_INT_EXISTS_POS :
  ∀ (P : Set ℤ), (∃ (n : ℕ), P ↑n) = ∃ (i : ℤ), ↑(0 : ℕ) ≤ i ∧ P i

axiom hol_INT_FORALL_ABS :
  ∀ (P : Set ℤ), (∀ (n : ℕ), P ↑n) = ∀ (x : ℤ), P |(x)|

axiom hol_INT_EXISTS_ABS :
  ∀ (P : Set ℤ), (∃ (n : ℕ), P ↑n) = ∃ (x : ℤ), P |(x)|

axiom hol_INT_POW :
  ∀ (x : ℤ), x ^ (0 : ℕ) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ ∀ (n : ℕ), x ^ (n + (1 : ℕ)) = x * x ^ n

axiom hol_INT_ABS :
  ∀ (x : ℤ), |(x)| = if ↑(0 : ℕ) ≤ x then x else -x

axiom hol_INT_GE :
  ∀ (x y : ℤ), (x ≥ y) = (y ≤ x)

axiom hol_INT_GT :
  ∀ (x y : ℤ), (x > y) = (y < x)

axiom hol_INT_LT :
  ∀ (x y : ℤ), (x < y) = ¬y ≤ x

axiom hol_INT_SUB :
  ∀ (x y : ℤ), x - y = x + -y

axiom hol_INT_MAX :
  ∀ (x y : ℤ), max x y = if x ≤ y then y else x

axiom hol_INT_MIN :
  ∀ (x y : ℤ), min x y = if x ≤ y then x else y

axiom hol_INT_OF_NUM_EXISTS :
  ∀ (x : ℤ), (∃ (n : ℕ), x = ↑n) = (↑(0 : ℕ) ≤ x)

axiom hol_INT_LE_DISCRETE :
  ∀ (x y : ℤ), (x ≤ y) = (x < y + ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_INT_LE_TRANS_LE :
  ∀ (x y : ℤ), (x ≤ y) = ∀ (z : ℤ), y ≤ z → x ≤ z

axiom hol_INT_LE_TRANS_LT :
  ∀ (x y : ℤ), (x ≤ y) = ∀ (z : ℤ), y < z → x < z

axiom hol_INT_MUL_EQ_1 :
  ∀ (x y : ℤ),
    (x * y = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
      (x = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ y = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∨
        x = -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ y = -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_INT_ABS_MUL_1 :
  ∀ (x y : ℤ),
    (|(x * y)| = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
      (|(x)| = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ |(y)| = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_INT_WOP :
  ∀ (P : Set ℤ), (∃ (x : ℤ), ↑(0 : ℕ) ≤ x ∧ P x) = ∃ (x : ℤ), ↑(0 : ℕ) ≤ x ∧ P x ∧ ∀ (y : ℤ), ↑(0 : ℕ) ≤ y ∧ P y → x ≤ y

axiom hol_INT_ARCH :
  ∀ (x d : ℤ), ¬d = ↑(0 : ℕ) → ∃ (c : ℤ), x < c * d

axiom hol_INT_DIVMOD_EXIST_0 :
  ∀ (m n : ℤ),
    ∃ (q : ℤ) (r : ℤ), if n = ↑(0 : ℕ) then q = ↑(0 : ℕ) ∧ r = m else ↑(0 : ℕ) ≤ r ∧ r < |(n)| ∧ m = q * n + r

axiom hol_INT_DIVISION :
  ∀ (m n : ℤ), ¬n = ↑(0 : ℕ) → m = m / n * n + m % n ∧ ↑(0 : ℕ) ≤ m % n ∧ m % n < |(n)|

axiom hol_INT_DIVISION_SIMP :
  ∀ (m n : ℤ), m / n * n + m % n = m

axiom hol_INT_REM_POS :
  ∀ (a b : ℤ), ¬b = ↑(0 : ℕ) → ↑(0 : ℕ) ≤ a % b

axiom hol_INT_DIV_0 :
  ∀ (m : ℤ), m / ↑(0 : ℕ) = ↑(0 : ℕ)

axiom hol_INT_REM_0 :
  ∀ (m : ℤ), m % ↑(0 : ℕ) = m

axiom hol_INT_REM_POS_EQ :
  ∀ (m n : ℤ), (↑(0 : ℕ) ≤ m % n) = (n = ↑(0 : ℕ) → ↑(0 : ℕ) ≤ m)

axiom hol_INT_REM_DIV :
  ∀ (m n : ℤ), m % n = m - m / n * n

axiom hol_INT_LT_REM :
  ∀ (x n : ℤ), ↑(0 : ℕ) < n → x % n < n

axiom hol_INT_LT_REM_EQ :
  ∀ (m n : ℤ), (m % n < n) = (↑(0 : ℕ) < n ∨ n = ↑(0 : ℕ) ∧ m < ↑(0 : ℕ))

axiom hol_cong :
  ∀ {A : Type} [Nonempty A] (rel : A → Set A) (x y : A), rel x y = rel x y

axiom hol_real_mod :
  ∀ (x y n : ℝ),
    (∃ (q : ℝ), (∃ (n : ℕ), |(q)| = ↑n) ∧ x - y = q * n) = ∃ (q : ℝ), (∃ (n : ℕ), |(q)| = ↑n) ∧ x - y = q * n

axiom hol_int_divides :
  ∀ (b a : ℤ), (a ∣ b) = ∃ (x : ℤ), b = a * x

axiom hol_INT_DIVIDES_LE :
  ∀ (x y : ℤ), x ∣ y → |(x)| ≤ |(y)| ∨ y = ↑(0 : ℕ)

axiom hol_int_mod :
  ∀ (n x y : ℤ), (n ∣ x - y) = (n ∣ x - y)

axiom hol_int_congruent :
  ∀ (x y n : ℤ), (fun (x y : ℤ) ↦ n ∣ x - y) x y = ∃ (d : ℤ), x - y = n * d

axiom hol_INT_CONG_IMP_EQ :
  ∀ (x y n : ℤ), |(x - y)| < n ∧ (fun (x y : ℤ) ↦ n ∣ x - y) x y → x = y

axiom hol_int_coprime :
  ∀ (a b : ℤ), IsCoprime (a, b).1 (a, b).2 = ∃ (x : ℤ) (y : ℤ), a * x + b * y = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_INT_DIVMOD_UNIQ :
  ∀ (m n q r : ℤ), m = q * n + r ∧ ↑(0 : ℕ) ≤ r ∧ r < |(n)| → m / n = q ∧ m % n = r

axiom hol_INT_DIV_UNIQ :
  ∀ (m n q r : ℤ), m = q * n + r ∧ ↑(0 : ℕ) ≤ r ∧ r < |(n)| → m / n = q

axiom hol_INT_REM_UNIQ :
  ∀ (m n q r : ℤ), m = q * n + r ∧ ↑(0 : ℕ) ≤ r ∧ r < |(n)| → m % n = r

axiom hol_INT_REM_LT :
  ∀ (m n : ℤ), (¬n = ↑(0 : ℕ) → ↑(0 : ℕ) ≤ m) ∧ m < n → m % n = m

axiom hol_INT_DIV_LT :
  ∀ (m n : ℤ), (¬n = ↑(0 : ℕ) → ↑(0 : ℕ) ≤ m) ∧ m < n → m / n = ↑(0 : ℕ)

axiom hol_INT_REM_RNEG :
  ∀ (m n : ℤ), m % -n = m % n

axiom hol_INT_DIV_RNEG :
  ∀ (m n : ℤ), m / -n = -(m / n)

axiom hol_INT_REM_RABS :
  ∀ (x y : ℤ), x % |(y)| = x % y

axiom hol_INT_REM_REM :
  ∀ (m n : ℤ), m % n % n = m % n

axiom hol_INT_REM_EQ :
  ∀ (m n p : ℤ), (m % p = n % p) = (fun (x y : ℤ) ↦ p ∣ x - y) m n

axiom hol_INT_REM_ZERO :
  ∀ (n : ℤ), ↑(0 : ℕ) % n = ↑(0 : ℕ)

axiom hol_INT_DIV_ZERO :
  ∀ (n : ℤ), ↑(0 : ℕ) / n = ↑(0 : ℕ)

axiom hol_INT_REM_EQ_0 :
  ∀ (m n : ℤ), (m % n = ↑(0 : ℕ)) = (n ∣ m)

axiom hol_INT_MUL_DIV_EQ :
  (∀ (m n : ℤ), (n * (m / n) = m) = (n ∣ m)) ∧ ∀ (m n : ℤ), (m / n * n = m) = (n ∣ m)

axiom hol_INT_CONG_LREM :
  ∀ (x y n : ℤ), (fun (x y : ℤ) ↦ n ∣ x - y) (x % n) y = (fun (x y : ℤ) ↦ n ∣ x - y) x y

axiom hol_INT_CONG_RREM :
  ∀ (x y n : ℤ), (fun (x y : ℤ) ↦ n ∣ x - y) x (y % n) = (fun (x y : ℤ) ↦ n ∣ x - y) x y

axiom hol_INT_REM_MOD_SELF :
  ∀ (m n : ℤ), (fun (x y : ℤ) ↦ n ∣ x - y) (m % n) m

axiom hol_INT_REM_REM_MUL :
  (∀ (m n p : ℤ), m % (n * p) % n = m % n) ∧ ∀ (m n p : ℤ), m % (n * p) % p = m % p

axiom hol_INT_CONG_SOLVE_BOUNDS :
  ∀ (a n : ℤ), ¬n = ↑(0 : ℕ) → ∃ (x : ℤ), ↑(0 : ℕ) ≤ x ∧ x < |(n)| ∧ (fun (x y : ℤ) ↦ n ∣ x - y) x a

axiom hol_INT_NEG_REM :
  ∀ (n p : ℤ), -(n % p) % p = -n % p

axiom hol_INT_ADD_REM :
  ∀ (m n p : ℤ), (m % p + n % p) % p = (m + n) % p

axiom hol_INT_SUB_REM :
  ∀ (m n p : ℤ), (m % p - n % p) % p = (m - n) % p

axiom hol_INT_MUL_REM :
  ∀ (m n p : ℤ), m % p * (n % p) % p = m * n % p

axiom hol_INT_POW_REM :
  ∀ (m : ℤ) (n : ℕ) (p : ℤ), (m % p) ^ n % p = m ^ n % p

axiom hol_INT_OF_NUM_REM :
  ∀ (m n : ℕ), (↑m : ℤ) % (↑n : ℤ) = (↑(m % n) : ℤ)

axiom hol_INT_OF_NUM_DIV :
  ∀ (m n : ℕ), (↑m : ℤ) / (↑n : ℤ) = (↑(m / n) : ℤ)

axiom hol_INT_REM_REFL :
  ∀ (n : ℤ), n % n = ↑(0 : ℕ)

axiom hol_INT_DIV_REFL :
  ∀ (n : ℤ), n / n = if n = ↑(0 : ℕ) then ↑(0 : ℕ) else ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_INT_REM_LNEG :
  ∀ (m n : ℤ), -m % n = if m % n = ↑(0 : ℕ) then ↑(0 : ℕ) else |(n)| - m % n

axiom hol_INT_DIV_LNEG :
  ∀ (m n : ℤ), -m / n = if m % n = ↑(0 : ℕ) then -(m / n) else -(m / n) - n.sign

axiom hol_INT_DIV_NEG2 :
  ∀ (m n : ℤ), -m / -n = if m % n = ↑(0 : ℕ) then m / n else m / n + n.sign

axiom hol_INT_REM_NEG2 :
  ∀ (m n : ℤ), -m % -n = if m % n = ↑(0 : ℕ) then ↑(0 : ℕ) else |(n)| - m % n

axiom hol_INT_REM_1 :
  ∀ (n : ℤ), n % ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = ↑(0 : ℕ)

axiom hol_INT_DIV_1 :
  ∀ (n : ℤ), n / ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = n

axiom hol_INT_REM_MUL :
  (∀ (m n : ℤ), m * n % n = ↑(0 : ℕ)) ∧ ∀ (m n : ℤ), m * n % m = ↑(0 : ℕ)

axiom hol_INT_DIV_MUL :
  (∀ (m n : ℤ), ¬n = ↑(0 : ℕ) → m * n / n = m) ∧ ∀ (m n : ℤ), ¬m = ↑(0 : ℕ) → m * n / m = n

axiom hol_INT_DIV_LT_EQ :
  ∀ (a b c : ℤ), ↑(0 : ℕ) < a → (b / a < c) = (b < a * c)

axiom hol_INT_LE_DIV_EQ :
  ∀ (a b c : ℤ), ↑(0 : ℕ) < a → (c ≤ b / a) = (a * c ≤ b)

axiom hol_INT_DIV_LE_EQ :
  ∀ (a b c : ℤ), ↑(0 : ℕ) < a → (b / a ≤ c) = (b < a * (c + ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_INT_LT_DIV_EQ :
  ∀ (a b c : ℤ), ↑(0 : ℕ) < a → (c < b / a) = (a * (c + ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ≤ b)

axiom hol_INT_DIV_LE :
  ∀ (m n : ℤ), |(m / n)| ≤ |(m)|

axiom hol_INT_REM_MUL_REM :
  ∀ (m n p : ℤ), ↑(0 : ℕ) ≤ n → m % (n * p) = n * (m / n % p) + m % n

axiom hol_INT_DIV_DIV :
  ∀ (m n p : ℤ), ↑(0 : ℕ) ≤ n → m / n / p = m / (n * p)

axiom hol_INT_DIV_EQ_0 :
  ∀ (m n : ℤ), (m / n = ↑(0 : ℕ)) = (n = ↑(0 : ℕ) ∨ ↑(0 : ℕ) ≤ m ∧ m < |(n)|)

axiom hol_INT_REM_EQ_SELF :
  ∀ (m n : ℤ), (m % n = m) = (n = ↑(0 : ℕ) ∨ ↑(0 : ℕ) ≤ m ∧ m < |(n)|)

axiom hol_INT_REM_UNIQUE :
  ∀ (m n p : ℤ), (m % n = p) = ((n = ↑(0 : ℕ) ∧ m = p ∨ ↑(0 : ℕ) ≤ p ∧ p < |(n)|) ∧ (fun (x y : ℤ) ↦ n ∣ x - y) m p)

axiom hol_INT_DIV_REM :
  ∀ (m n p : ℤ), ↑(0 : ℕ) ≤ n → m / n % p = m % (n * p) / n

axiom hol_INT_REM_REM_LE :
  ∀ (m n p : ℤ), ¬n = ↑(0 : ℕ) ∧ |(n)| ≤ |(p)| → m % n % p = m % n

axiom hol_INT_LE_DIV :
  ∀ (m n : ℤ), ↑(0 : ℕ) ≤ m ∧ ↑(0 : ℕ) ≤ n → ↑(0 : ℕ) ≤ m / n

axiom hol_INT_LT_DIV :
  ∀ (m n : ℤ), ↑(0 : ℕ) < n ∧ n ≤ m → ↑(0 : ℕ) < m / n

axiom hol_INT_REM_LE_EQ :
  ∀ (m n : ℤ), (m % n ≤ m) = (n = ↑(0 : ℕ) ∨ ↑(0 : ℕ) ≤ m)

axiom hol_INT_REM_LE :
  ∀ (m n p : ℤ), (n = ↑(0 : ℕ) ∨ ↑(0 : ℕ) ≤ m) ∧ m ≤ p → m % n ≤ p

axiom hol_INT_REM_MUL_ADD :
  (∀ (m n p : ℤ), (m * n + p) % n = p % n) ∧
    (∀ (m n p : ℤ), (n * m + p) % n = p % n) ∧
      (∀ (m n p : ℤ), (p + m * n) % n = p % n) ∧ ∀ (m n p : ℤ), (p + n * m) % n = p % n

axiom hol_INT_DIV_MUL_ADD :
  (∀ (m n p : ℤ), ¬n = ↑(0 : ℕ) → (m * n + p) / n = m + p / n) ∧
    (∀ (m n p : ℤ), ¬n = ↑(0 : ℕ) → (n * m + p) / n = m + p / n) ∧
      (∀ (m n p : ℤ), ¬n = ↑(0 : ℕ) → (p + m * n) / n = p / n + m) ∧
        ∀ (m n p : ℤ), ¬n = ↑(0 : ℕ) → (p + n * m) / n = p / n + m

axiom hol_INT_CONG_DIV2 :
  ∀ (a b m n : ℤ), m * n ∣ a - b → (fun (x y : ℤ) ↦ n ∣ x - y) (a / m) (b / m)

axiom hol_INT_REM_2_CASES :
  ∀ (n : ℤ),
    n % ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = ↑(0 : ℕ) ∨
      n % ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_NOT_INT_REM_2 :
  (∀ (n : ℤ),
      (¬n % ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = ↑(0 : ℕ)) =
        (n % ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) ∧
    ∀ (n : ℤ),
      (¬n % ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        (n % ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = ↑(0 : ℕ))

axiom hol_INT_REM_2_DIVIDES :
  (∀ (n : ℤ),
      (n % ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = ↑(0 : ℕ)) =
        (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ n)) ∧
    ∀ (n : ℤ),
      (n % ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        ¬↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ n

axiom hol_INT_REM_2_EXPAND :
  ∀ (x : ℤ),
    x % ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
      if ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ x then ↑(0 : ℕ)
      else ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_INT_REM_2_NEG :
  ∀ (x : ℤ),
    -x % ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
      x % ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_INT_DIVIDES_DIV_SELF :
  ∀ (n d : ℤ), d ∣ n → n / d ∣ n

axiom hol_INT_DIV_BY_DIV :
  ∀ (m n : ℤ), ¬n = ↑(0 : ℕ) ∧ m ∣ n → n / (n / m) = m

axiom hol_INT_DIVIDES_DIV_DIVIDES :
  ∀ (n d e : ℤ), d ∣ n ∧ (n = ↑(0 : ℕ) → e = ↑(0 : ℕ)) → (n / d ∣ e) = (n ∣ d * e)

axiom hol_INT_DIVIDES_DIVIDES_DIV :
  ∀ (n d e : ℤ), d ∣ n → (e ∣ n / d) = (d * e ∣ n)

axiom hol_INT_DIVIDES_DIVIDES_DIV_EQ :
  ∀ (n d e : ℤ), (d ∣ n ∧ e ∣ n / d) = (d * e ∣ n)

axiom hol_INT_2_DIVIDES_ADD :
  ∀ (m n : ℤ),
    (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ m + n) =
      ((↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ m) =
        (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ n))

axiom hol_INT_2_DIVIDES_SUB :
  ∀ (m n : ℤ),
    (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ m - n) =
      ((↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ m) =
        (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ n))

axiom hol_INT_2_DIVIDES_MUL :
  ∀ (m n : ℤ),
    (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ m * n) =
      (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ m ∨
        ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ n)

axiom hol_INT_2_DIVIDES_POW :
  ∀ (n : ℤ) (k : ℕ),
    (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ n ^ k) =
      (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∣ n ∧ ¬k = (0 : ℕ))

axiom hol_WF_INT_MEASURE :
  ∀ {A : Type} [Nonempty A] (P : Set A) (m : A → ℤ),
    ((∀ (x : A), ↑(0 : ℕ) ≤ m x) ∧ ∀ (x : A), (∀ (y : A), m y < m x → P y) → P x) → ∀ (x : A), P x

axiom hol_WF_INT_MEASURE_2 :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B) (m : A → B → ℤ),
    ((∀ (x : A) (y : B), ↑(0 : ℕ) ≤ m x y) ∧
        ∀ (x : A) (y : B), (∀ (x' : A) (y' : B), m x' y' < m x y → P x' y') → P x y) →
      ∀ (x : A) (y : B), P x y

axiom hol_INT_GCD_EXISTS :
  ∀ (a b : ℤ), ∃ (d : ℤ), d ∣ a ∧ d ∣ b ∧ ∃ (x : ℤ) (y : ℤ), d = a * x + b * y

axiom hol_INT_GCD_EXISTS_POS :
  ∀ (a b : ℤ), ∃ (d : ℤ), ↑(0 : ℕ) ≤ d ∧ d ∣ a ∧ d ∣ b ∧ ∃ (x : ℤ) (y : ℤ), d = a * x + b * y

axiom hol_int_lcm :
  ∀ (m n : ℤ), ↑((m, n).1.lcm (m, n).2) = if m * n = ↑(0 : ℕ) then ↑(0 : ℕ) else |(m * n)| / ↑((m, n).1.gcd (m, n).2)

axiom hol_INT_DIVIDES_LABS :
  ∀ (d n : ℤ), (|(d)| ∣ n) = (d ∣ n)

axiom hol_INT_DIVIDES_RABS :
  ∀ (d n : ℤ), (d ∣ |(n)|) = (d ∣ n)

axiom hol_INT_DIVIDES_ABS :
  (∀ (d n : ℤ), (|(d)| ∣ n) = (d ∣ n)) ∧ ∀ (d n : ℤ), (d ∣ |(n)|) = (d ∣ n)

axiom hol_INT_LCM_POS :
  ∀ (m n : ℤ), (↑(0 : ℕ) : ℤ) ≤ (↑((m, n).1.lcm (m, n).2) : ℤ)

axiom hol_INT_MUL_GCD_LCM :
  ∀ (m n : ℤ), ↑((m, n).1.gcd (m, n).2) * ↑((m, n).1.lcm (m, n).2) = |(m * n)|

axiom hol_INT_MUL_LCM_GCD :
  ∀ (m n : ℤ), ↑((m, n).1.lcm (m, n).2) * ↑((m, n).1.gcd (m, n).2) = |(m * n)|

axiom hol_INT_DIVIDES_LCM_GCD :
  ∀ (m n d : ℤ), (d ∣ ↑((m, n).1.lcm (m, n).2)) = (d * ↑((m, n).1.gcd (m, n).2) ∣ m * n)

axiom hol_INT_LCM_DIVIDES :
  ∀ (m n d : ℤ), (↑((m, n).1.lcm (m, n).2) ∣ d) = (m ∣ d ∧ n ∣ d)

axiom hol_INT_LCM :
  ∀ (m n : ℤ),
    m ∣ ↑((m, n).1.lcm (m, n).2) ∧
      n ∣ ↑((m, n).1.lcm (m, n).2) ∧ ∀ (d : ℤ), m ∣ d ∧ n ∣ d → ↑((m, n).1.lcm (m, n).2) ∣ d

axiom hol_num_of_int :
  ∀ (x : ℤ), num_of_int x = Classical.epsilon fun (n : ℕ) ↦ ↑n = x

axiom hol_NUM_OF_INT_OF_NUM :
  ∀ (n : ℕ), num_of_int ↑n = n

axiom hol_INT_OF_NUM_OF_INT :
  ∀ (x : ℤ), ↑(0 : ℕ) ≤ x → ↑(num_of_int x) = x

axiom hol_NUM_OF_INT :
  ∀ (x : ℤ), (↑(0 : ℕ) ≤ x) = (↑(num_of_int x) = x)

axiom hol_NUM_OF_INT_ADD :
  ∀ (x y : ℤ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y → num_of_int (x + y) = num_of_int x + num_of_int y

axiom hol_NUM_OF_INT_MUL :
  ∀ (x y : ℤ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y → num_of_int (x * y) = num_of_int x * num_of_int y

axiom hol_NUM_OF_INT_POW :
  ∀ (x : ℤ) (n : ℕ), ↑(0 : ℕ) ≤ x → num_of_int (x ^ n) = num_of_int x ^ n

axiom hol_num_divides :
  ∀ (a b : ℕ), num_divides a b = ((↑a : ℤ) ∣ (↑b : ℤ))

axiom hol_num_mod :
  ∀ (n x y : ℕ), num_mod n x y = ((↑n : ℤ) ∣ (↑x : ℤ) - (↑y : ℤ))

axiom hol_num_congruent :
  ∀ (x y n : ℕ), num_mod n x y = (fun (x y : ℤ) ↦ ↑n ∣ x - y) ↑x ↑y

axiom hol_num_coprime :
  ∀ (a b : ℕ), num_coprime (a, b) = IsCoprime ((↑a : ℤ), (↑b : ℤ)).1 ((↑a : ℤ), (↑b : ℤ)).2

axiom hol_num_gcd :
  ∀ (a b : ℕ), num_gcd (a, b) = num_of_int ↑((↑a, ↑b).1.gcd (↑a, ↑b).2)

axiom hol_num_lcm :
  ∀ (a b : ℕ), num_lcm (a, b) = num_of_int ↑((↑a, ↑b).1.lcm (↑a, ↑b).2)

axiom hol_BINARY_INDUCT :
  ∀ (P : Set ℕ),
    (P (0 : ℕ) ∧
        ∀ (n : ℕ),
          P n →
            P (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n) ∧
              P (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) →
      ∀ (n : ℕ), P n

axiom hol_NUM_CASES_BINARY :
  ∀ (P : Set ℕ),
    (∀ (n : ℕ), P n) =
      ((∀ (n : ℕ), P (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n)) ∧
        ∀ (n : ℕ),
          P (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_num_WF_DOWN :
  ∀ (P : Set ℕ) (m : ℕ), ((∀ (n : ℕ), m ≤ n → P n) ∧ ∀ (n : ℕ), (n < m ∧ ∀ (p : ℕ), n < p → P p) → P n) → ∀ (n : ℕ), P n

axiom hol_INT_REM_REM_POW_MIN :
  ∀ (x p : ℤ) (m n : ℕ), x % p ^ m % p ^ n = x % p ^ min m n

axiom hol_NUM_GCD :
  ∀ (a b : ℕ), (↑(num_gcd (a, b)) : ℤ) = (↑(((↑a : ℤ), (↑b : ℤ)).1.gcd ((↑a : ℤ), (↑b : ℤ)).2) : ℤ)

axiom hol_NUM_LCM :
  ∀ (a b : ℕ), (↑(num_lcm (a, b)) : ℤ) = (↑(((↑a : ℤ), (↑b : ℤ)).1.lcm ((↑a : ℤ), (↑b : ℤ)).2) : ℤ)

axiom hol_CONG :
  ∀ (x y n : ℕ), num_mod n x y = (x % n = y % n)

axiom hol_CONG_LMOD :
  ∀ (x y n : ℕ), num_mod n (x % n) y = num_mod n x y

axiom hol_CONG_RMOD :
  ∀ (x y n : ℕ), num_mod n x (y % n) = num_mod n x y

axiom hol_CONG_DIV2 :
  ∀ (a b m n : ℕ), num_mod (m * n) a b → num_mod n (a / m) (b / m)

axiom hol_divides :
  ∀ (b a : ℕ), num_divides a b = ∃ (x : ℕ), b = a * x

axiom hol_DIVIDES_LE :
  ∀ (m n : ℕ), num_divides m n → m ≤ n ∨ n = (0 : ℕ)

axiom hol_DIVIDES_LE_STRONG :
  ∀ (m n : ℕ), num_divides m n → (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ m ∧ m ≤ n ∨ n = (0 : ℕ)

axiom hol_DIVIDES_LE_IMP :
  ∀ (m n : ℕ), num_divides m n ∧ (n = (0 : ℕ) → m = (0 : ℕ)) → m ≤ n

axiom hol_PROPERLY_DIVIDES_LE_IMP :
  ∀ (m n : ℕ),
    num_divides m n ∧ ¬n = (0 : ℕ) ∧ ¬m = n → ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * m ≤ n

axiom hol_DIVIDES_ANTISYM :
  ∀ (m n : ℕ), (num_divides m n ∧ num_divides n m) = (m = n)

axiom hol_DIVIDES_ONE :
  ∀ (n : ℕ), num_divides n ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = (n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_DIV_ADD :
  ∀ (d a b : ℕ), num_divides d a ∨ num_divides d b → (a + b) / d = a / d + b / d

axiom hol_DIVIDES_MOD :
  ∀ (m n : ℕ), num_divides m n = (n % m = (0 : ℕ))

axiom hol_DIVIDES_DIV_MULT :
  ∀ (m n : ℕ), num_divides m n = (n / m * m = n)

axiom hol_DIV_BY_DIV :
  ∀ (m n : ℕ), ¬n = (0 : ℕ) ∧ num_divides m n → n / (n / m) = m

axiom hol_DIVIDES_DIV_DIVIDES :
  ∀ (n d e : ℕ), num_divides d n ∧ (n = (0 : ℕ) → e = (0 : ℕ)) → num_divides (n / d) e = num_divides n (d * e)

axiom hol_DIVIDES_DIV_SELF :
  ∀ (n d : ℕ), num_divides d n → num_divides (n / d) n

axiom hol_DIVIDES_DIVIDES_DIV :
  ∀ (n d e : ℕ), num_divides d n → num_divides e (n / d) = num_divides (d * e) n

axiom hol_DIVIDES_DIVIDES_DIV_EQ :
  ∀ (n d e : ℕ), (num_divides d n ∧ num_divides e (n / d)) = num_divides (d * e) n

axiom hol_DIVIDES_DIVIDES_DIV_IMP :
  ∀ (n d e : ℕ), num_divides (d * e) n → num_divides e (n / d)

axiom hol_MULT_DIV :
  (∀ (m n p : ℕ), num_divides p m → m * n / p = m / p * n) ∧ ∀ (m n p : ℕ), num_divides p n → m * n / p = m * (n / p)

axiom hol_COPRIME_LMOD :
  ∀ (a n : ℕ), num_coprime (a % n, n) = num_coprime (a, n)

axiom hol_COPRIME_RMOD :
  ∀ (a n : ℕ), num_coprime (n, a % n) = num_coprime (n, a)

axiom hol_INT_CONG_NUM_EXISTS :
  ∀ (x y : ℤ), (y = ↑(0 : ℕ) → ↑(0 : ℕ) ≤ x) → ∃ (n : ℕ), (fun (x y_1 : ℤ) ↦ y ∣ x - y_1) (↑n) x

axiom hol_GCD :
  ∀ (a b : ℕ),
    (num_divides (num_gcd (a, b)) a ∧ num_divides (num_gcd (a, b)) b) ∧
      ∀ (e : ℕ), num_divides e a ∧ num_divides e b → num_divides e (num_gcd (a, b))

axiom hol_coprime :
  ∀ (a b : ℕ), num_coprime (a, b) = ∀ (d : ℕ), num_divides d a ∧ num_divides d b → d = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_prime :
  ∀ (p : ℕ),
    prime p = (¬p = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∧ ∀ (x : ℕ), num_divides x p → x = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∨ x = p)

axiom hol_ONE_OR_PRIME :
  ∀ (p : ℕ),
    (p = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∨ prime p) = ∀ (n : ℕ), num_divides n p → n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∨ n = p

axiom hol_ONE_OR_PRIME_DIVIDES_OR_COPRIME :
  ∀ (p : ℕ), (p = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∨ prime p) = ∀ (n : ℕ), num_divides p n ∨ num_coprime (p, n)

axiom hol_PRIME_COPRIME_EQ_NONDIVISIBLE :
  ∀ (p : ℕ), prime p = ∀ (n : ℕ), num_coprime (p, n) = ¬num_divides p n

axiom hol_ZERO_ONE_OR_PRIME_DIVPROD :
  ∀ (p a b : ℕ),
    p = (0 : ℕ) ∨ p = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∨ prime p →
      num_divides p (a * b) = (num_divides p a ∨ num_divides p b)

axiom hol_ZERO_ONE_OR_PRIME :
  ∀ (p : ℕ),
    (p = (0 : ℕ) ∨ p = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∨ prime p) =
      ∀ (a b : ℕ), num_divides p (a * b) → num_divides p a ∨ num_divides p b

axiom hol_real_zpow :
  ∀ (z : ℝ) (i : ℤ), real_zpow z i = if ↑(0 : ℕ) ≤ i then z ^ num_of_int i else (z ^ num_of_int (-i))⁻¹

axiom hol_REAL_POW_ZPOW :
  ∀ (x : ℝ) (n : ℕ), x ^ n = real_zpow x ↑n

axiom hol_REAL_ZPOW_NUM :
  ∀ (x : ℝ) (n : ℕ), real_zpow x ↑n = x ^ n

axiom hol_REAL_ZPOW_0 :
  ∀ (x : ℝ), real_zpow x ↑(0 : ℕ) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_ZPOW_1 :
  ∀ (x : ℝ), real_zpow x ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = x

axiom hol_REAL_ZPOW_2 :
  ∀ (x : ℝ), real_zpow x ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x * x

axiom hol_REAL_ZPOW_ONE :
  ∀ (n : ℤ), real_zpow (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) n = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_ZPOW_NEG :
  ∀ (x : ℝ) (n : ℤ), real_zpow x (-n) = (real_zpow x n)⁻¹

axiom hol_REAL_ZPOW_MINUS1 :
  ∀ (x : ℝ), real_zpow x (-↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x⁻¹

axiom hol_REAL_ZPOW_ZERO :
  ∀ (n : ℤ), real_zpow (↑(0 : ℕ)) n = if n = ↑(0 : ℕ) then ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) else ↑(0 : ℕ)

axiom hol_REAL_ZPOW_POW :
  (∀ (x : ℝ) (n : ℕ), real_zpow x ↑n = x ^ n) ∧ ∀ (x : ℝ) (n : ℕ), real_zpow x (-↑n) = (x ^ n)⁻¹

axiom hol_REAL_INV_ZPOW :
  ∀ (x : ℝ) (n : ℤ), (real_zpow x n)⁻¹ = real_zpow x⁻¹ n

axiom hol_REAL_ZPOW_INV :
  ∀ (x : ℝ) (n : ℤ), real_zpow x⁻¹ n = (real_zpow x n)⁻¹

axiom hol_REAL_ZPOW_ZPOW :
  ∀ (x : ℝ) (m n : ℤ), real_zpow (real_zpow x m) n = real_zpow x (m * n)

axiom hol_REAL_ZPOW_MUL :
  ∀ (x y : ℝ) (n : ℤ), real_zpow (x * y) n = real_zpow x n * real_zpow y n

axiom hol_REAL_ZPOW_DIV :
  ∀ (x y : ℝ) (n : ℤ), real_zpow (x / y) n = real_zpow x n / real_zpow y n

axiom hol_REAL_ZPOW_ADD :
  ∀ (x : ℝ) (m n : ℤ), ¬x = ↑(0 : ℕ) → real_zpow x (m + n) = real_zpow x m * real_zpow x n

axiom hol_REAL_ZPOW_SUB :
  ∀ (x : ℝ) (m n : ℤ), ¬x = ↑(0 : ℕ) → real_zpow x (m - n) = real_zpow x m / real_zpow x n

axiom hol_REAL_ZPOW_LE :
  ∀ (x : ℝ) (n : ℤ), ↑(0 : ℕ) ≤ x → ↑(0 : ℕ) ≤ real_zpow x n

axiom hol_REAL_ZPOW_LT :
  ∀ (x : ℝ) (n : ℤ), ↑(0 : ℕ) < x → ↑(0 : ℕ) < real_zpow x n

axiom hol_REAL_ZPOW_EQ_0 :
  ∀ (x : ℝ) (n : ℤ), (real_zpow x n = ↑(0 : ℕ)) = (x = ↑(0 : ℕ) ∧ ¬n = ↑(0 : ℕ))

axiom hol_REAL_ABS_ZPOW :
  ∀ (x : ℝ) (n : ℤ), |(real_zpow x n)| = real_zpow |(x)| n

axiom hol_REAL_SGN_ZPOW :
  ∀ (x : ℝ) (n : ℤ), (real_zpow x n).sign = real_zpow x.sign n
