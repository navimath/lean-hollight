import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_PRE :
  (0 : ℕ) - (1 : ℕ) = (0 : ℕ) ∧ ∀ (n : ℕ), n + (1 : ℕ) - (1 : ℕ) = n

axiom hol_ADD :
  (∀ (n : ℕ), (0 : ℕ) + n = n) ∧ ∀ (m n : ℕ), m + (1 : ℕ) + n = m + n + (1 : ℕ)

axiom hol_ADD_0 :
  ∀ (m : ℕ), m + (0 : ℕ) = m

axiom hol_ADD_SUC :
  ∀ (m n : ℕ), m + (n + (1 : ℕ)) = m + n + (1 : ℕ)

axiom hol_ADD_CLAUSES :
  (∀ (n : ℕ), (0 : ℕ) + n = n) ∧
    (∀ (m : ℕ), m + (0 : ℕ) = m) ∧
      (∀ (m n : ℕ), m + (1 : ℕ) + n = m + n + (1 : ℕ)) ∧ ∀ (m n : ℕ), m + (n + (1 : ℕ)) = m + n + (1 : ℕ)

axiom hol_ADD_SYM :
  ∀ (m n : ℕ), m + n = n + m

axiom hol_ADD_ASSOC :
  ∀ (m n p : ℕ), m + (n + p) = m + n + p

axiom hol_ADD_AC :
  ∀ (n m p : ℕ), m + n = n + m ∧ m + n + p = m + (n + p) ∧ m + (n + p) = n + (m + p)

axiom hol_ADD_EQ_0 :
  ∀ (m n : ℕ), (m + n = (0 : ℕ)) = (m = (0 : ℕ) ∧ n = (0 : ℕ))

axiom hol_EQ_ADD_LCANCEL :
  ∀ (m n p : ℕ), (m + n = m + p) = (n = p)

axiom hol_EQ_ADD_RCANCEL :
  ∀ (m n p : ℕ), (m + p = n + p) = (m = n)

axiom hol_EQ_ADD_LCANCEL_0 :
  ∀ (m n : ℕ), (m + n = m) = (n = (0 : ℕ))

axiom hol_EQ_ADD_RCANCEL_0 :
  ∀ (m n : ℕ), (m + n = n) = (m = (0 : ℕ))

axiom hol_BIT0 :
  ∀ (n : ℕ), n + n = n + n

axiom hol_BIT1 :
  ∀ (n : ℕ), n + n + (1 : ℕ) = n + n + (1 : ℕ)

axiom hol_BIT0_THM :
  ∀ (n : ℕ), n + n = n + n

axiom hol_BIT1_THM :
  ∀ (n : ℕ), n + n + (1 : ℕ) = n + n + (1 : ℕ)

axiom hol_ONE :
  (0 : ℕ) + (0 : ℕ) + (1 : ℕ) = (0 : ℕ) + (1 : ℕ)

axiom hol_TWO :
  (0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) + (1 : ℕ)

axiom hol_ADD1 :
  ∀ (m : ℕ), m + (1 : ℕ) = m + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_MULT :
  (∀ (n : ℕ), (0 : ℕ) * n = (0 : ℕ)) ∧ ∀ (m n : ℕ), (m + (1 : ℕ)) * n = m * n + n

axiom hol_MULT_0 :
  ∀ (m : ℕ), m * (0 : ℕ) = (0 : ℕ)

axiom hol_MULT_SUC :
  ∀ (m n : ℕ), m * (n + (1 : ℕ)) = m + m * n

axiom hol_MULT_CLAUSES :
  (∀ (n : ℕ), (0 : ℕ) * n = (0 : ℕ)) ∧
    (∀ (m : ℕ), m * (0 : ℕ) = (0 : ℕ)) ∧
      (∀ (n : ℕ), ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * n = n) ∧
        (∀ (m : ℕ), m * ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = m) ∧
          (∀ (m n : ℕ), (m + (1 : ℕ)) * n = m * n + n) ∧ ∀ (m n : ℕ), m * (n + (1 : ℕ)) = m + m * n

axiom hol_MULT_SYM :
  ∀ (m n : ℕ), m * n = n * m

axiom hol_LEFT_ADD_DISTRIB :
  ∀ (m n p : ℕ), m * (n + p) = m * n + m * p

axiom hol_RIGHT_ADD_DISTRIB :
  ∀ (m n p : ℕ), (m + n) * p = m * p + n * p

axiom hol_MULT_ASSOC :
  ∀ (m n p : ℕ), m * (n * p) = m * n * p

axiom hol_MULT_AC :
  ∀ (n m p : ℕ), m * n = n * m ∧ m * n * p = m * (n * p) ∧ m * (n * p) = n * (m * p)

axiom hol_MULT_EQ_0 :
  ∀ (m n : ℕ), (m * n = (0 : ℕ)) = (m = (0 : ℕ) ∨ n = (0 : ℕ))

axiom hol_EQ_MULT_LCANCEL :
  ∀ (m n p : ℕ), (m * n = m * p) = (m = (0 : ℕ) ∨ n = p)

axiom hol_EQ_MULT_RCANCEL :
  ∀ (m n p : ℕ), (m * p = n * p) = (m = n ∨ p = (0 : ℕ))

axiom hol_MULT_2 :
  ∀ (n : ℕ), ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n = n + n

axiom hol_MULT_EQ_1 :
  ∀ (m n : ℕ),
    (m * n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = (m = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∧ n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_EXP :
  (∀ (m : ℕ), m ^ (0 : ℕ) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ ∀ (m n : ℕ), m ^ (n + (1 : ℕ)) = m * m ^ n

axiom hol_EXP_EQ_0 :
  ∀ (m n : ℕ), (m ^ n = (0 : ℕ)) = (m = (0 : ℕ) ∧ ¬n = (0 : ℕ))

axiom hol_EXP_EQ_1 :
  ∀ (x n : ℕ), (x ^ n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = (x = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∨ n = (0 : ℕ))

axiom hol_EXP_ZERO :
  ∀ (n : ℕ), (0 : ℕ) ^ n = if n = (0 : ℕ) then (0 : ℕ) + (0 : ℕ) + (1 : ℕ) else (0 : ℕ)

axiom hol_EXP_ADD :
  ∀ (m n p : ℕ), m ^ (n + p) = m ^ n * m ^ p

axiom hol_EXP_ONE :
  ∀ (n : ℕ), ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ^ n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_EXP_1 :
  ∀ (n : ℕ), n ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = n

axiom hol_EXP_2 :
  ∀ (n : ℕ), n ^ ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = n * n

axiom hol_MULT_EXP :
  ∀ (p m n : ℕ), (m * n) ^ p = m ^ p * n ^ p

axiom hol_EXP_MULT :
  ∀ (m n p : ℕ), m ^ (n * p) = (m ^ n) ^ p

axiom hol_EXP_EXP :
  ∀ (x m n : ℕ), (x ^ m) ^ n = x ^ (m * n)

axiom hol_LE :
  (∀ (m : ℕ), (m ≤ (0 : ℕ)) = (m = (0 : ℕ))) ∧ ∀ (m n : ℕ), (m ≤ n + (1 : ℕ)) = (m = n + (1 : ℕ) ∨ m ≤ n)

axiom hol_LT :
  (∀ (m : ℕ), (m < (0 : ℕ)) = False) ∧ ∀ (m n : ℕ), (m < n + (1 : ℕ)) = (m = n ∨ m < n)

axiom hol_GE :
  ∀ (n m : ℕ), (m ≥ n) = (n ≤ m)

axiom hol_GT :
  ∀ (n m : ℕ), (m > n) = (n < m)

axiom hol_MAX :
  ∀ (m n : ℕ), max m n = if m ≤ n then n else m

axiom hol_MIN :
  ∀ (m n : ℕ), min m n = if m ≤ n then m else n

axiom hol_LE_SUC_LT :
  ∀ (m n : ℕ), (m + (1 : ℕ) ≤ n) = (m < n)

axiom hol_LT_SUC_LE :
  ∀ (m n : ℕ), (m < n + (1 : ℕ)) = (m ≤ n)

axiom hol_LE_SUC :
  ∀ (m n : ℕ), (m + (1 : ℕ) ≤ n + (1 : ℕ)) = (m ≤ n)

axiom hol_LT_SUC :
  ∀ (m n : ℕ), (m + (1 : ℕ) < n + (1 : ℕ)) = (m < n)

axiom hol_LE_0 :
  ∀ (n : ℕ), (0 : ℕ) ≤ n

axiom hol_LT_0 :
  ∀ (n : ℕ), (0 : ℕ) < n + (1 : ℕ)

axiom hol_LE_REFL :
  ∀ (n : ℕ), n ≤ n

axiom hol_LT_REFL :
  ∀ (n : ℕ), ¬n < n

axiom hol_LT_IMP_NE :
  ∀ (m n : ℕ), m < n → ¬m = n

axiom hol_LE_ANTISYM :
  ∀ (m n : ℕ), (m ≤ n ∧ n ≤ m) = (m = n)

axiom hol_LT_ANTISYM :
  ∀ (m n : ℕ), ¬(m < n ∧ n < m)

axiom hol_LET_ANTISYM :
  ∀ (m n : ℕ), ¬(m ≤ n ∧ n < m)

axiom hol_LTE_ANTISYM :
  ∀ (m n : ℕ), ¬(m < n ∧ n ≤ m)

axiom hol_LE_TRANS :
  ∀ (m n p : ℕ), m ≤ n ∧ n ≤ p → m ≤ p

axiom hol_LT_TRANS :
  ∀ (m n p : ℕ), m < n ∧ n < p → m < p

axiom hol_LET_TRANS :
  ∀ (m n p : ℕ), m ≤ n ∧ n < p → m < p

axiom hol_LTE_TRANS :
  ∀ (m n p : ℕ), m < n ∧ n ≤ p → m < p

axiom hol_LE_CASES :
  ∀ (m n : ℕ), m ≤ n ∨ n ≤ m

axiom hol_LT_CASES :
  ∀ (m n : ℕ), m < n ∨ n < m ∨ m = n

axiom hol_LET_CASES :
  ∀ (m n : ℕ), m ≤ n ∨ n < m

axiom hol_LTE_CASES :
  ∀ (m n : ℕ), m < n ∨ n ≤ m

axiom hol_LE_LT :
  ∀ (m n : ℕ), (m ≤ n) = (m < n ∨ m = n)

axiom hol_LT_LE :
  ∀ (m n : ℕ), (m < n) = (m ≤ n ∧ ¬m = n)

axiom hol_NOT_LE :
  ∀ (m n : ℕ), (¬m ≤ n) = (n < m)

axiom hol_NOT_LT :
  ∀ (m n : ℕ), (¬m < n) = (n ≤ m)

axiom hol_LT_IMP_LE :
  ∀ (m n : ℕ), m < n → m ≤ n

axiom hol_EQ_IMP_LE :
  ∀ (m n : ℕ), m = n → m ≤ n

axiom hol_LT_NZ :
  ∀ (n : ℕ), ((0 : ℕ) < n) = ¬n = (0 : ℕ)

axiom hol_LE_1 :
  (∀ (n : ℕ), ¬n = (0 : ℕ) → (0 : ℕ) < n) ∧
    (∀ (n : ℕ), ¬n = (0 : ℕ) → (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n) ∧
      (∀ (n : ℕ), (0 : ℕ) < n → ¬n = (0 : ℕ)) ∧
        (∀ (n : ℕ), (0 : ℕ) < n → (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n) ∧
          (∀ (n : ℕ), (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n → (0 : ℕ) < n) ∧
            ∀ (n : ℕ), (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n → ¬n = (0 : ℕ)

axiom hol_LE_EXISTS :
  ∀ (m n : ℕ), (m ≤ n) = ∃ (d : ℕ), n = m + d

axiom hol_LT_EXISTS :
  ∀ (m n : ℕ), (m < n) = ∃ (d : ℕ), n = m + (d + (1 : ℕ))

axiom hol_LE_ADD :
  ∀ (m n : ℕ), m ≤ m + n

axiom hol_LE_ADDR :
  ∀ (m n : ℕ), n ≤ m + n

axiom hol_LT_ADD :
  ∀ (m n : ℕ), (m < m + n) = ((0 : ℕ) < n)

axiom hol_LT_ADDR :
  ∀ (m n : ℕ), (n < m + n) = ((0 : ℕ) < m)

axiom hol_LE_ADD_LCANCEL :
  ∀ (m n p : ℕ), (m + n ≤ m + p) = (n ≤ p)

axiom hol_LE_ADD_RCANCEL :
  ∀ (m n p : ℕ), (m + p ≤ n + p) = (m ≤ n)

axiom hol_LT_ADD_LCANCEL :
  ∀ (m n p : ℕ), (m + n < m + p) = (n < p)

axiom hol_LT_ADD_RCANCEL :
  ∀ (m n p : ℕ), (m + p < n + p) = (m < n)

axiom hol_LE_ADD2 :
  ∀ (m n p q : ℕ), m ≤ p ∧ n ≤ q → m + n ≤ p + q

axiom hol_LET_ADD2 :
  ∀ (m n p q : ℕ), m ≤ p ∧ n < q → m + n < p + q

axiom hol_LTE_ADD2 :
  ∀ (m n p q : ℕ), m < p ∧ n ≤ q → m + n < p + q

axiom hol_LT_ADD2 :
  ∀ (m n p q : ℕ), m < p ∧ n < q → m + n < p + q

axiom hol_LT_MULT :
  ∀ (m n : ℕ), ((0 : ℕ) < m * n) = ((0 : ℕ) < m ∧ (0 : ℕ) < n)

axiom hol_LE_MULT2 :
  ∀ (m n p q : ℕ), m ≤ n ∧ p ≤ q → m * p ≤ n * q

axiom hol_LT_LMULT :
  ∀ (m n p : ℕ), ¬m = (0 : ℕ) ∧ n < p → m * n < m * p

axiom hol_LE_MULT_LCANCEL :
  ∀ (m n p : ℕ), (m * n ≤ m * p) = (m = (0 : ℕ) ∨ n ≤ p)

axiom hol_LE_MULT_RCANCEL :
  ∀ (m n p : ℕ), (m * p ≤ n * p) = (m ≤ n ∨ p = (0 : ℕ))

axiom hol_LT_MULT_LCANCEL :
  ∀ (m n p : ℕ), (m * n < m * p) = (¬m = (0 : ℕ) ∧ n < p)

axiom hol_LT_MULT_RCANCEL :
  ∀ (m n p : ℕ), (m * p < n * p) = (m < n ∧ ¬p = (0 : ℕ))

axiom hol_LT_MULT2 :
  ∀ (m n p q : ℕ), m < n ∧ p < q → m * p < n * q

axiom hol_LE_SQUARE_REFL :
  ∀ (n : ℕ), n ≤ n * n

axiom hol_LT_POW2_REFL :
  ∀ (n : ℕ), n < ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^ n

axiom hol_WLOG_LE :
  ∀ (P : ℕ → Set ℕ), ((∀ (m n : ℕ), P m n = P n m) ∧ ∀ (m n : ℕ), m ≤ n → P m n) → ∀ (m n : ℕ), P m n

axiom hol_WLOG_LT :
  ∀ (P : ℕ → Set ℕ),
    ((∀ (m : ℕ), P m m) ∧ (∀ (m n : ℕ), P m n = P n m) ∧ ∀ (m n : ℕ), m < n → P m n) → ∀ (m y : ℕ), P m y

axiom hol_WLOG_LE_3 :
  ∀ (P : ℕ → ℕ → Set ℕ),
    ((∀ (x y z : ℕ), P x y z → P y x z ∧ P x z y) ∧ ∀ (x y z : ℕ), x ≤ y ∧ y ≤ z → P x y z) → ∀ (x y z : ℕ), P x y z

axiom hol_num_WF :
  ∀ (P : Set ℕ), (∀ (n : ℕ), (∀ m < n, P m) → P n) → ∀ (n : ℕ), P n

axiom hol_num_WOP :
  ∀ (P : Set ℕ), (∃ (n : ℕ), P n) = ∃ (n : ℕ), P n ∧ ∀ m < n, ¬P m

axiom hol_num_MAX :
  ∀ (P : Set ℕ), ((∃ (x : ℕ), P x) ∧ ∃ (M : ℕ), ∀ (x : ℕ), P x → x ≤ M) = ∃ (m : ℕ), P m ∧ ∀ (x : ℕ), P x → x ≤ m

axiom hol_LE_INDUCT :
  ∀ (P : ℕ → Set ℕ), ((∀ (m : ℕ), P m m) ∧ ∀ (m n : ℕ), m ≤ n ∧ P m n → P m (n + (1 : ℕ))) → ∀ (m n : ℕ), m ≤ n → P m n

axiom hol_num_INDUCTION_DOWN :
  ∀ (P : Set ℕ) (m : ℕ),
    ((∀ (n : ℕ), m ≤ n → P n) ∧ ∀ (n : ℕ), n < m ∧ P (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) → P n) → ∀ (n : ℕ), P n

axiom hol_EVEN :
  Even (0 : ℕ) = True ∧ ∀ (n : ℕ), Even (n + (1 : ℕ)) = ¬Even n

axiom hol_ODD :
  Odd (0 : ℕ) = False ∧ ∀ (n : ℕ), Odd (n + (1 : ℕ)) = ¬Odd n

axiom hol_NOT_EVEN :
  ∀ (n : ℕ), (¬Even n) = Odd n

axiom hol_NOT_ODD :
  ∀ (n : ℕ), (¬Odd n) = Even n

axiom hol_EVEN_OR_ODD :
  ∀ (n : ℕ), Even n ∨ Odd n

axiom hol_EVEN_AND_ODD :
  ∀ (n : ℕ), ¬(Even n ∧ Odd n)

axiom hol_EVEN_ADD :
  ∀ (m n : ℕ), Even (m + n) = (Even m = Even n)

axiom hol_EVEN_MULT :
  ∀ (m n : ℕ), Even (m * n) = (Even m ∨ Even n)

axiom hol_EVEN_EXP :
  ∀ (m n : ℕ), Even (m ^ n) = (Even m ∧ ¬n = (0 : ℕ))

axiom hol_ODD_ADD :
  ∀ (m n : ℕ), Odd (m + n) = ¬Odd m = Odd n

axiom hol_ODD_MULT :
  ∀ (m n : ℕ), Odd (m * n) = (Odd m ∧ Odd n)

axiom hol_ODD_EXP :
  ∀ (m n : ℕ), Odd (m ^ n) = (Odd m ∨ n = (0 : ℕ))

axiom hol_EVEN_DOUBLE :
  ∀ (n : ℕ), Even (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n)

axiom hol_ODD_DOUBLE :
  ∀ (n : ℕ), Odd (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n + (1 : ℕ))

axiom hol_EVEN_EXISTS_LEMMA :
  ∀ (n : ℕ),
    (Even n → ∃ (m : ℕ), n = ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * m) ∧
      (¬Even n → ∃ (m : ℕ), n = ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * m + (1 : ℕ))

axiom hol_EVEN_EXISTS :
  ∀ (n : ℕ), Even n = ∃ (m : ℕ), n = ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * m

axiom hol_ODD_EXISTS :
  ∀ (n : ℕ), Odd n = ∃ (m : ℕ), n = ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * m + (1 : ℕ)

axiom hol_EVEN_ODD_DECOMPOSITION :
  ∀ (n : ℕ),
    (∃ (k : ℕ) (m : ℕ), Odd m ∧ n = ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^ k * m) =
      ¬n = (0 : ℕ)

axiom hol_SUB :
  (∀ (m : ℕ), m - (0 : ℕ) = m) ∧ ∀ (m n : ℕ), m - (n + (1 : ℕ)) = m - n - (1 : ℕ)

axiom hol_SUB_0 :
  ∀ (m : ℕ), (0 : ℕ) - m = (0 : ℕ) ∧ m - (0 : ℕ) = m

axiom hol_SUB_PRESUC :
  ∀ (m n : ℕ), m + (1 : ℕ) - n - (1 : ℕ) = m - n

axiom hol_SUB_SUC :
  ∀ (m n : ℕ), m + (1 : ℕ) - (n + (1 : ℕ)) = m - n

axiom hol_SUB_REFL :
  ∀ (n : ℕ), n - n = (0 : ℕ)

axiom hol_ADD_SUB :
  ∀ (m n : ℕ), m + n - n = m

axiom hol_ADD_SUB2 :
  ∀ (m n : ℕ), m + n - m = n

axiom hol_SUB_EQ_0 :
  ∀ (m n : ℕ), (m - n = (0 : ℕ)) = (m ≤ n)

axiom hol_ADD_SUBR2 :
  ∀ (m n : ℕ), m - (m + n) = (0 : ℕ)

axiom hol_ADD_SUBR :
  ∀ (m n : ℕ), n - (m + n) = (0 : ℕ)

axiom hol_SUB_ADD :
  ∀ (m n : ℕ), n ≤ m → m - n + n = m

axiom hol_SUB_ADD_LCANCEL :
  ∀ (m n p : ℕ), m + n - (m + p) = n - p

axiom hol_SUB_ADD_RCANCEL :
  ∀ (m n p : ℕ), m + p - (n + p) = m - n

axiom hol_LEFT_SUB_DISTRIB :
  ∀ (m n p : ℕ), m * (n - p) = m * n - m * p

axiom hol_RIGHT_SUB_DISTRIB :
  ∀ (m n p : ℕ), (m - n) * p = m * p - n * p

axiom hol_SUC_SUB1 :
  ∀ (n : ℕ), n + (1 : ℕ) - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = n

axiom hol_EVEN_SUB :
  ∀ (m n : ℕ), Even (m - n) = (m ≤ n ∨ Even m = Even n)

axiom hol_ODD_SUB :
  ∀ (m n : ℕ), Odd (m - n) = (n < m ∧ ¬Odd m = Odd n)

axiom hol_FACT :
  Nat.factorial (0 : ℕ) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∧ ∀ (n : ℕ), (n + (1 : ℕ)).factorial = (n + (1 : ℕ)) * n.factorial

axiom hol_FACT_LT :
  ∀ (n : ℕ), (0 : ℕ) < n.factorial

axiom hol_FACT_LE :
  ∀ (n : ℕ), (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n.factorial

axiom hol_FACT_NZ :
  ∀ (n : ℕ), ¬n.factorial = (0 : ℕ)

axiom hol_FACT_MONO :
  ∀ (m n : ℕ), m ≤ n → m.factorial ≤ n.factorial

axiom hol_EXP_LT_0 :
  ∀ (n x : ℕ), ((0 : ℕ) < x ^ n) = (¬x = (0 : ℕ) ∨ n = (0 : ℕ))

axiom hol_LT_EXP :
  ∀ (x m n : ℕ),
    (x ^ m < x ^ n) =
      ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ x ∧ m < n ∨
        x = (0 : ℕ) ∧ ¬m = (0 : ℕ) ∧ n = (0 : ℕ))

axiom hol_LE_EXP :
  ∀ (x m n : ℕ),
    (x ^ m ≤ x ^ n) = if x = (0 : ℕ) then m = (0 : ℕ) → n = (0 : ℕ) else x = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∨ m ≤ n

axiom hol_EQ_EXP :
  ∀ (x m n : ℕ),
    (x ^ m = x ^ n) = if x = (0 : ℕ) then (m = (0 : ℕ)) = (n = (0 : ℕ)) else x = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∨ m = n

axiom hol_EXP_MONO_LE_IMP :
  ∀ (x y n : ℕ), x ≤ y → x ^ n ≤ y ^ n

axiom hol_EXP_MONO_LT_IMP :
  ∀ (x y n : ℕ), x < y ∧ ¬n = (0 : ℕ) → x ^ n < y ^ n

axiom hol_EXP_MONO_LE :
  ∀ (x y n : ℕ), (x ^ n ≤ y ^ n) = (x ≤ y ∨ n = (0 : ℕ))

axiom hol_EXP_MONO_LT :
  ∀ (x y n : ℕ), (x ^ n < y ^ n) = (x < y ∧ ¬n = (0 : ℕ))

axiom hol_EXP_MONO_EQ :
  ∀ (x y n : ℕ), (x ^ n = y ^ n) = (x = y ∨ n = (0 : ℕ))

axiom hol_DIVMOD_EXIST :
  ∀ (m n : ℕ), ¬n = (0 : ℕ) → ∃ (q : ℕ) (r : ℕ), m = q * n + r ∧ r < n

axiom hol_DIVMOD_EXIST_0 :
  ∀ (m n : ℕ), ∃ (q : ℕ) (r : ℕ), if n = (0 : ℕ) then q = (0 : ℕ) ∧ r = m else m = q * n + r ∧ r < n

axiom hol_DIVISION :
  ∀ (m n : ℕ), ¬n = (0 : ℕ) → m = m / n * n + m % n ∧ m % n < n

axiom hol_DIV_ZERO :
  ∀ (n : ℕ), n / (0 : ℕ) = (0 : ℕ)

axiom hol_MOD_ZERO :
  ∀ (n : ℕ), n % (0 : ℕ) = n

axiom hol_DIVISION_SIMP :
  (∀ (m n : ℕ), m / n * n + m % n = m) ∧ ∀ (m n : ℕ), n * (m / n) + m % n = m

axiom hol_EQ_DIVMOD :
  ∀ (p m n : ℕ), (m / p = n / p ∧ m % p = n % p) = (m = n)

axiom hol_MOD_LT_EQ :
  ∀ (m n : ℕ), (m % n < n) = ¬n = (0 : ℕ)

axiom hol_MOD_LT_EQ_LT :
  ∀ (m n : ℕ), (m % n < n) = ((0 : ℕ) < n)

axiom hol_DIVMOD_UNIQ_LEMMA :
  ∀ (m n q1 r1 q2 r2 : ℕ), (m = q1 * n + r1 ∧ r1 < n) ∧ m = q2 * n + r2 ∧ r2 < n → q1 = q2 ∧ r1 = r2

axiom hol_DIVMOD_UNIQ :
  ∀ (m n q r : ℕ), m = q * n + r ∧ r < n → m / n = q ∧ m % n = r

axiom hol_MOD_UNIQ :
  ∀ (m n q r : ℕ), m = q * n + r ∧ r < n → m % n = r

axiom hol_DIV_UNIQ :
  ∀ (m n q r : ℕ), m = q * n + r ∧ r < n → m / n = q

axiom hol_MOD_0 :
  ∀ (n : ℕ), (0 : ℕ) % n = (0 : ℕ)

axiom hol_DIV_0 :
  ∀ (n : ℕ), (0 : ℕ) / n = (0 : ℕ)

axiom hol_MOD_MULT :
  ∀ (m n : ℕ), m * n % m = (0 : ℕ)

axiom hol_DIV_MULT :
  ∀ (m n : ℕ), ¬m = (0 : ℕ) → m * n / m = n

axiom hol_MOD_LT :
  ∀ (m n : ℕ), m < n → m % n = m

axiom hol_MOD_EQ_SELF :
  ∀ (m n : ℕ), (m % n = m) = (n = (0 : ℕ) ∨ m < n)

axiom hol_MOD_CASES :
  ∀ (n p : ℕ),
    n < ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * p → n % p = if n < p then n else n - p

axiom hol_MOD_ADD_CASES :
  ∀ (m n p : ℕ), m < p ∧ n < p → (m + n) % p = if m + n < p then m + n else m + n - p

axiom hol_MOD_EQ :
  ∀ (m n p q : ℕ), m = n + q * p → m % p = n % p

axiom hol_DIV_LE :
  ∀ (m n : ℕ), m / n ≤ m

axiom hol_DIV_MUL_LE :
  ∀ (m n : ℕ), n * (m / n) ≤ m

axiom hol_MOD_LE_TWICE :
  ∀ (m n : ℕ), (0 : ℕ) < m ∧ m ≤ n → ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * (n % m) ≤ n

axiom hol_MOD_1 :
  ∀ (n : ℕ), n % ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = (0 : ℕ)

axiom hol_DIV_1 :
  ∀ (n : ℕ), n / ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = n

axiom hol_DIV_LT :
  ∀ (m n : ℕ), m < n → m / n = (0 : ℕ)

axiom hol_MOD_MOD :
  ∀ (m n p : ℕ), m % (n * p) % n = m % n

axiom hol_MOD_MOD_REFL :
  ∀ (m n : ℕ), m % n % n = m % n

axiom hol_MOD_MOD_LE :
  ∀ (m n p : ℕ), ¬n = (0 : ℕ) ∧ n ≤ p → m % n % p = m % n

axiom hol_MOD_EVEN_2 :
  ∀ (m n : ℕ),
    Even n →
      m % n % ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        m % ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_DIV_MULT2 :
  ∀ (m n p : ℕ), ¬m = (0 : ℕ) → m * n / (m * p) = n / p

axiom hol_MOD_MULT2 :
  ∀ (m n p : ℕ), m * n % (m * p) = m * (n % p)

axiom hol_MOD_EXISTS :
  ∀ (m n : ℕ), (∃ (q : ℕ), m = n * q) = if n = (0 : ℕ) then m = (0 : ℕ) else m % n = (0 : ℕ)

axiom hol_LE_RDIV_EQ :
  ∀ (a b n : ℕ), ¬a = (0 : ℕ) → (n ≤ b / a) = (a * n ≤ b)

axiom hol_RDIV_LT_EQ :
  ∀ (a b n : ℕ), ¬a = (0 : ℕ) → (b / a < n) = (b < a * n)

axiom hol_LE_LDIV_EQ :
  ∀ (a b n : ℕ), ¬a = (0 : ℕ) → (b / a ≤ n) = (b < a * (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_LDIV_LT_EQ :
  ∀ (a b n : ℕ), ¬a = (0 : ℕ) → (n < b / a) = (a * (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ≤ b)

axiom hol_LE_LDIV :
  ∀ (a b n : ℕ), ¬a = (0 : ℕ) ∧ b ≤ a * n → b / a ≤ n

axiom hol_DIV_MONO :
  ∀ (m n p : ℕ), m ≤ n → m / p ≤ n / p

axiom hol_DIV_MONO_LT :
  ∀ (m n p : ℕ), ¬p = (0 : ℕ) ∧ m + p ≤ n → m / p < n / p

axiom hol_DIV_EQ_0 :
  ∀ (m n : ℕ), ¬n = (0 : ℕ) → (m / n = (0 : ℕ)) = (m < n)

axiom hol_MOD_DIV_EQ_0 :
  ∀ (m n : ℕ), ¬n = (0 : ℕ) → m % n / n = (0 : ℕ)

axiom hol_MOD_EQ_0 :
  ∀ (m n : ℕ), (m % n = (0 : ℕ)) = ∃ (q : ℕ), m = q * n

axiom hol_DIV_EQ_SELF :
  ∀ (m n : ℕ), (m / n = m) = (m = (0 : ℕ) ∨ n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_MOD_REFL :
  ∀ (n : ℕ), n % n = (0 : ℕ)

axiom hol_EVEN_MOD :
  ∀ (n : ℕ), Even n = (n % ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (0 : ℕ))

axiom hol_ODD_MOD :
  ∀ (n : ℕ), Odd n = (n % ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_MOD_2_CASES :
  ∀ (n : ℕ),
    n % ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
      if Even n then (0 : ℕ) else (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_EVEN_MOD_EVEN :
  ∀ (m n : ℕ), Even n → Even (m % n) = Even m

axiom hol_ODD_MOD_EVEN :
  ∀ (m n : ℕ), Even n → Odd (m % n) = Odd m

axiom hol_HALF_DOUBLE :
  (∀ (n : ℕ),
      ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n /
          ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        n) ∧
    ∀ (n : ℕ),
      n * ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) /
          ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
        n

axiom hol_DOUBLE_HALF :
  (∀ (n : ℕ),
      Even n →
        ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) *
            (n / ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) =
          n) ∧
    ∀ (n : ℕ),
      Even n →
        n / ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) *
            ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) =
          n

axiom hol_MOD_MULT_RMOD :
  ∀ (m n p : ℕ), m * (p % n) % n = m * p % n

axiom hol_MOD_MULT_LMOD :
  ∀ (m n p : ℕ), m % n * p % n = m * p % n

axiom hol_MOD_MULT_MOD2 :
  ∀ (m n p : ℕ), m % n * (p % n) % n = m * p % n

axiom hol_MOD_EXP_MOD :
  ∀ (m n p : ℕ), (m % n) ^ p % n = m ^ p % n

axiom hol_MOD_MULT_ADD :
  (∀ (m n p : ℕ), (m * n + p) % n = p % n) ∧
    (∀ (m n p : ℕ), (n * m + p) % n = p % n) ∧
      (∀ (m n p : ℕ), (p + m * n) % n = p % n) ∧ ∀ (m n p : ℕ), (p + n * m) % n = p % n

axiom hol_DIV_MULT_ADD :
  (∀ (a b n : ℕ), ¬n = (0 : ℕ) → (a * n + b) / n = a + b / n) ∧
    (∀ (a b n : ℕ), ¬n = (0 : ℕ) → (n * a + b) / n = a + b / n) ∧
      (∀ (a b n : ℕ), ¬n = (0 : ℕ) → (b + a * n) / n = b / n + a) ∧
        ∀ (a b n : ℕ), ¬n = (0 : ℕ) → (b + n * a) / n = b / n + a

axiom hol_MOD_ADD_MOD :
  ∀ (a b n : ℕ), (a % n + b % n) % n = (a + b) % n

axiom hol_DIV_ADD_MOD :
  ∀ (a b n : ℕ), ¬n = (0 : ℕ) → ((a + b) % n = a % n + b % n) = ((a + b) / n = a / n + b / n)

axiom hol_MOD_ADD_EQ_EQ :
  ∀ (n x y : ℕ), ((x + y) % n = x % n + y % n) = (n = (0 : ℕ) ∨ x % n + y % n < n)

axiom hol_DIV_ADD_EQ_EQ :
  ∀ (n x y : ℕ), ((x + y) / n = x / n + y / n) = (n = (0 : ℕ) ∨ x % n + y % n < n)

axiom hol_DIV_ADD_EQ :
  ∀ (n x y : ℕ), x % n + y % n < n → (x + y) / n = x / n + y / n

axiom hol_MOD_ADD_EQ :
  ∀ (n x y : ℕ), x % n + y % n < n → (x + y) % n = x % n + y % n

axiom hol_DIV_REFL :
  ∀ (n : ℕ), ¬n = (0 : ℕ) → n / n = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_MOD_LE :
  ∀ (m n : ℕ), m % n ≤ m

axiom hol_DIV_MONO2 :
  ∀ (m n p : ℕ), ¬p = (0 : ℕ) ∧ p ≤ m → n / m ≤ n / p

axiom hol_DIV_LE_EXCLUSION :
  ∀ (a b c d : ℕ), ¬b = (0 : ℕ) ∧ b * c < (a + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * d → c / d ≤ a / b

axiom hol_DIV_EQ_EXCLUSION :
  ∀ (a b c d : ℕ),
    b * c < (a + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * d ∧ a * d < (c + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * b → a / b = c / d

axiom hol_MULT_DIV_LE :
  ∀ (m n p : ℕ), m * (n / p) ≤ m * n / p

axiom hol_DIV_DIV :
  ∀ (m n p : ℕ), m / n / p = m / (n * p)

axiom hol_DIV_MOD :
  ∀ (m n p : ℕ), m / n % p = m % (n * p) / n

axiom hol_MOD_MULT_MOD :
  ∀ (m n p : ℕ), m % (n * p) = n * (m / n % p) + m % n

axiom hol_MOD_MOD_EXP_MIN :
  ∀ (x p m n : ℕ), x % p ^ m % p ^ n = x % p ^ min m n

axiom hol_MOD_EXP :
  ∀ (m n p : ℕ), ¬m = (0 : ℕ) → m ^ n % m ^ p = if p ≤ n ∨ m = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) then (0 : ℕ) else m ^ n

axiom hol_DIV_EXP :
  ∀ (m n p : ℕ),
    ¬m = (0 : ℕ) →
      m ^ n / m ^ p =
        if p ≤ n then m ^ (n - p) else if m = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) then (0 : ℕ) + (0 : ℕ) + (1 : ℕ) else (0 : ℕ)

axiom hol_FORALL_LT_MOD_THM :
  ∀ (P : Set ℕ) (n : ℕ), (∀ a < n, P a) = (n = (0 : ℕ) ∨ ∀ (a : ℕ), P (a % n))

axiom hol_FORALL_MOD_THM :
  ∀ (P : Set ℕ) (n : ℕ), ¬n = (0 : ℕ) → (∀ (a : ℕ), P (a % n)) = ∀ a < n, P a

axiom hol_EXISTS_LT_MOD_THM :
  ∀ (P : Set ℕ) (n : ℕ), (∃ a < n, P a) = (¬n = (0 : ℕ) ∧ ∃ (a : ℕ), P (a % n))

axiom hol_EXISTS_MOD_THM :
  ∀ (P : Set ℕ) (n : ℕ), ¬n = (0 : ℕ) → (∃ (a : ℕ), P (a % n)) = ∃ a < n, P a

axiom hol_PRE_ELIM_THM :
  ∀ (n : ℕ) (P : Set ℕ), P (n - (1 : ℕ)) = ∀ (m : ℕ), n = m + (1 : ℕ) ∨ m = (0 : ℕ) ∧ n = (0 : ℕ) → P m

axiom hol_SUB_ELIM_THM :
  ∀ (a b : ℕ) (P : Set ℕ), P (a - b) = ∀ (d : ℕ), a = b + d ∨ a < b ∧ d = (0 : ℕ) → P d

axiom hol_DIVMOD_ELIM_THM :
  ∀ (m n : ℕ) (P : ℕ → Set ℕ),
    P (m / n) (m % n) = ∀ (q r : ℕ), n = (0 : ℕ) ∧ q = (0 : ℕ) ∧ r = m ∨ m = q * n + r ∧ r < n → P q r

axiom hol_minimal :
  ∀ (P : Set ℕ),
    (Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m) = Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m

axiom hol_MINIMAL :
  ∀ (P : Set ℕ),
    (∃ (n : ℕ), P n) =
      (P (Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m) ∧
        ∀ m < Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m, ¬P m)

axiom hol_MINIMAL_UNIQUE :
  ∀ (P : Set ℕ) (n : ℕ), (P n ∧ ∀ m < n, ¬P m) → (Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m) = n

axiom hol_LE_MINIMAL :
  ∀ (P : Set ℕ) (n : ℕ),
    (∃ (r : ℕ), P r) → (n ≤ Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m) = ∀ (i : ℕ), P i → n ≤ i

axiom hol_MINIMAL_LE :
  ∀ (P : Set ℕ) (n : ℕ), (∃ (r : ℕ), P r) → ((Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m) ≤ n) = ∃ i ≤ n, P i

axiom hol_MINIMAL_UBOUND :
  ∀ (P : Set ℕ) (n : ℕ), P n → (Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m) ≤ n

axiom hol_MINIMAL_LBOUND :
  ∀ (P : Set ℕ) (n : ℕ), ((∃ (r : ℕ), P r) ∧ ∀ m < n, ¬P m) → n ≤ Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m

axiom hol_MINIMAL_MONO :
  ∀ (P Q : Set ℕ),
    ((∃ (n : ℕ), P n) ∧ ∀ (n : ℕ), P n → Q n) →
      (Classical.epsilon fun (n : ℕ) ↦ Q n ∧ ∀ m < n, ¬Q m) ≤ Classical.epsilon fun (n : ℕ) ↦ P n ∧ ∀ m < n, ¬P m

axiom hol_TRANSITIVE_STEPWISE_LT_EQ :
  ∀ (R' : ℕ → Set ℕ),
    (∀ (x y z : ℕ), R' x y ∧ R' y z → R' x z) → (∀ (m n : ℕ), m < n → R' m n) = ∀ (n : ℕ), R' n (n + (1 : ℕ))

axiom hol_TRANSITIVE_STEPWISE_LT :
  ∀ (R' : ℕ → Set ℕ),
    ((∀ (x y z : ℕ), R' x y ∧ R' y z → R' x z) ∧ ∀ (n : ℕ), R' n (n + (1 : ℕ))) → ∀ (m n : ℕ), m < n → R' m n

axiom hol_TRANSITIVE_STEPWISE_LE_EQ :
  ∀ (R' : ℕ → Set ℕ),
    ((∀ (x : ℕ), R' x x) ∧ ∀ (x y z : ℕ), R' x y ∧ R' y z → R' x z) →
      (∀ (m n : ℕ), m ≤ n → R' m n) = ∀ (n : ℕ), R' n (n + (1 : ℕ))

axiom hol_TRANSITIVE_STEPWISE_LE :
  ∀ (R' : ℕ → Set ℕ),
    ((∀ (x : ℕ), R' x x) ∧ (∀ (x y z : ℕ), R' x y ∧ R' y z → R' x z) ∧ ∀ (n : ℕ), R' n (n + (1 : ℕ))) →
      ∀ (m n : ℕ), m ≤ n → R' m n

axiom hol_DEPENDENT_CHOICE_FIXED :
  ∀ {A : Type} [Nonempty A] (P : ℕ → Set A) (R' : ℕ → A → Set A) (a : A),
    (P (0 : ℕ) a ∧ ∀ (n : ℕ) (x : A), P n x → ∃ (y : A), P (n + (1 : ℕ)) y ∧ R' n x y) →
      ∃ (f : ℕ → A), f (0 : ℕ) = a ∧ (∀ (n : ℕ), P n (f n)) ∧ ∀ (n : ℕ), R' n (f n) (f (n + (1 : ℕ)))

axiom hol_DEPENDENT_CHOICE :
  ∀ {A : Type} [Nonempty A] (P : ℕ → Set A) (R' : ℕ → A → Set A),
    ((∃ (a : A), P (0 : ℕ) a) ∧ ∀ (n : ℕ) (x : A), P n x → ∃ (y : A), P (n + (1 : ℕ)) y ∧ R' n x y) →
      ∃ (f : ℕ → A), (∀ (n : ℕ), P n (f n)) ∧ ∀ (n : ℕ), R' n (f n) (f (n + (1 : ℕ)))
