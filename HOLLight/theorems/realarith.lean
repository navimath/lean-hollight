import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_REAL_LTE_TOTAL :
  ∀ (x y : ℝ), x < y ∨ y ≤ x

axiom hol_REAL_LET_TOTAL :
  ∀ (x y : ℝ), x ≤ y ∨ y < x

axiom hol_REAL_LT_IMP_LE :
  ∀ (x y : ℝ), x < y → x ≤ y

axiom hol_REAL_LTE_TRANS :
  ∀ (x y z : ℝ), x < y ∧ y ≤ z → x < z

axiom hol_REAL_LET_TRANS :
  ∀ (x y z : ℝ), x ≤ y ∧ y < z → x < z

axiom hol_REAL_LT_TRANS :
  ∀ (x y z : ℝ), x < y ∧ y < z → x < z

axiom hol_REAL_LE_ADD :
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y → ↑(0 : ℕ) ≤ x + y

axiom hol_REAL_LTE_ANTISYM :
  ∀ (x y : ℝ), ¬(x < y ∧ y ≤ x)

axiom hol_REAL_SUB_LE :
  ∀ (x y : ℝ), (↑(0 : ℕ) ≤ x - y) = (y ≤ x)

axiom hol_REAL_NEG_SUB :
  ∀ (x y : ℝ), -(x - y) = y - x

axiom hol_REAL_LE_LT :
  ∀ (x y : ℝ), (x ≤ y) = (x < y ∨ x = y)

axiom hol_REAL_SUB_LT :
  ∀ (x y : ℝ), (↑(0 : ℕ) < x - y) = (y < x)

axiom hol_REAL_NOT_LT :
  ∀ (x y : ℝ), (¬x < y) = (y ≤ x)

axiom hol_REAL_SUB_0 :
  ∀ (x y : ℝ), (x - y = ↑(0 : ℕ)) = (x = y)

axiom hol_REAL_LT_LE :
  ∀ (x y : ℝ), (x < y) = (x ≤ y ∧ ¬x = y)

axiom hol_REAL_LT_REFL :
  ∀ (x : ℝ), ¬x < x

axiom hol_REAL_LTE_ADD :
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) ≤ y → ↑(0 : ℕ) < x + y

axiom hol_REAL_LET_ADD :
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) < y → ↑(0 : ℕ) < x + y

axiom hol_REAL_LT_ADD :
  ∀ (x y : ℝ), ↑(0 : ℕ) < x ∧ ↑(0 : ℕ) < y → ↑(0 : ℕ) < x + y

axiom hol_REAL_ENTIRE :
  ∀ (x y : ℝ), (x * y = ↑(0 : ℕ)) = (x = ↑(0 : ℕ) ∨ y = ↑(0 : ℕ))

axiom hol_REAL_LE_NEGTOTAL :
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x ∨ ↑(0 : ℕ) ≤ -x

axiom hol_REAL_LE_SQUARE :
  ∀ (x : ℝ), ↑(0 : ℕ) ≤ x * x

axiom hol_REAL_MUL_RID :
  ∀ (x : ℝ), x * ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = x

axiom hol_REAL_POW_2 :
  ∀ (x : ℝ), x ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = x * x

axiom hol_REAL_POLY_CLAUSES :
  (∀ (x y z : ℝ), x + (y + z) = x + y + z) ∧
    (∀ (x y : ℝ), x + y = y + x) ∧
      (∀ (x : ℝ), ↑(0 : ℕ) + x = x) ∧
        (∀ (x y z : ℝ), x * (y * z) = x * y * z) ∧
          (∀ (x y : ℝ), x * y = y * x) ∧
            (∀ (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * x = x) ∧
              (∀ (x : ℝ), ↑(0 : ℕ) * x = ↑(0 : ℕ)) ∧
                (∀ (x y z : ℝ), x * (y + z) = x * y + x * z) ∧
                  (∀ (x : ℝ), x ^ (0 : ℕ) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∧
                    ∀ (x : ℝ) (n : ℕ), x ^ (n + (1 : ℕ)) = x * x ^ n

axiom hol_REAL_POLY_NEG_CLAUSES :
  (∀ (x : ℝ), -x = -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * x) ∧ ∀ (x y : ℝ), x - y = x + -↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * y

axiom hol_REAL_POS :
  ∀ (n : ℕ), (↑(0 : ℕ) : ℝ) ≤ (↑n : ℝ)

axiom hol_REAL_LT_NZ :
  ∀ (n : ℕ), (¬(↑n : ℝ) = (↑(0 : ℕ) : ℝ)) = ((↑(0 : ℕ) : ℝ) < (↑n : ℝ))

axiom hol_REAL_POS_LT :
  ∀ (n : ℕ), (↑(0 : ℕ) : ℝ) < (↑(n + (1 : ℕ)) : ℝ)
