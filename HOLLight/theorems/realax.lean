import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_dist :
  ∀ (n m : ℕ), (m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1) = m - n + (n - m)

axiom hol_DIST_REFL :
  ∀ (n : ℕ), (n, n).1 - (n, n).2 + ((n, n).2 - (n, n).1) = (0 : ℕ)

axiom hol_DIST_LZERO :
  ∀ (n : ℕ), ((0 : ℕ), n).1 - ((0 : ℕ), n).2 + (((0 : ℕ), n).2 - ((0 : ℕ), n).1) = n

axiom hol_DIST_RZERO :
  ∀ (n : ℕ), (n, (0 : ℕ)).1 - (n, (0 : ℕ)).2 + ((n, (0 : ℕ)).2 - (n, (0 : ℕ)).1) = n

axiom hol_DIST_SYM :
  ∀ (m n : ℕ), (m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1) = (n, m).1 - (n, m).2 + ((n, m).2 - (n, m).1)

axiom hol_DIST_LADD :
  ∀ (m p n : ℕ),
    (m + n, m + p).1 - (m + n, m + p).2 + ((m + n, m + p).2 - (m + n, m + p).1) =
      (n, p).1 - (n, p).2 + ((n, p).2 - (n, p).1)

axiom hol_DIST_RADD :
  ∀ (m p n : ℕ),
    (m + p, n + p).1 - (m + p, n + p).2 + ((m + p, n + p).2 - (m + p, n + p).1) =
      (m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1)

axiom hol_DIST_LADD_0 :
  ∀ (m n : ℕ), (m + n, m).1 - (m + n, m).2 + ((m + n, m).2 - (m + n, m).1) = n

axiom hol_DIST_RADD_0 :
  ∀ (m n : ℕ), (m, m + n).1 - (m, m + n).2 + ((m, m + n).2 - (m, m + n).1) = n

axiom hol_DIST_LMUL :
  ∀ (m n p : ℕ),
    m * ((n, p).1 - (n, p).2 + ((n, p).2 - (n, p).1)) =
      (m * n, m * p).1 - (m * n, m * p).2 + ((m * n, m * p).2 - (m * n, m * p).1)

axiom hol_DIST_RMUL :
  ∀ (m n p : ℕ),
    ((m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1)) * p =
      (m * p, n * p).1 - (m * p, n * p).2 + ((m * p, n * p).2 - (m * p, n * p).1)

axiom hol_DIST_EQ_0 :
  ∀ (m n : ℕ), ((m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1) = (0 : ℕ)) = (m = n)

axiom hol_DIST_ELIM_THM :
  ∀ (y x : ℕ) (P : Set ℕ),
    P ((x, y).1 - (x, y).2 + ((x, y).2 - (x, y).1)) = ∀ (d : ℕ), (x = y + d → P d) ∧ (y = x + d → P d)

axiom hol_DIST_TRIANGLE_LE :
  ∀ (m n p q : ℕ),
    (m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1) + ((n, p).1 - (n, p).2 + ((n, p).2 - (n, p).1)) ≤ q →
      (m, p).1 - (m, p).2 + ((m, p).2 - (m, p).1) ≤ q

axiom hol_DIST_TRIANGLES_LE :
  ∀ (m n p q r s : ℕ),
    (m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1) ≤ r ∧ (p, q).1 - (p, q).2 + ((p, q).2 - (p, q).1) ≤ s →
      (m, p).1 - (m, p).2 + ((m, p).2 - (m, p).1) ≤ (n, q).1 - (n, q).2 + ((n, q).2 - (n, q).1) + (r + s)

axiom hol_BOUNDS_LINEAR :
  ∀ (A B C : ℕ), (∀ (n : ℕ), A * n ≤ B * n + C) = (A ≤ B)

axiom hol_BOUNDS_LINEAR_0 :
  ∀ (A B : ℕ), (∀ (n : ℕ), A * n ≤ B) = (A = (0 : ℕ))

axiom hol_BOUNDS_DIVIDED :
  ∀ (P : ℕ → ℕ), (∃ (B : ℕ), ∀ (n : ℕ), P n ≤ B) = ∃ (A : ℕ) (B : ℕ), ∀ (n : ℕ), n * P n ≤ A * n + B

axiom hol_BOUNDS_NOTZERO :
  ∀ (P : ℕ → ℕ → ℕ) (A B : ℕ),
    (P (0 : ℕ) (0 : ℕ) = (0 : ℕ) ∧ ∀ (m n : ℕ), P m n ≤ A * (m + n) + B) → ∃ (B' : ℕ), ∀ (m n : ℕ), P m n ≤ B' * (m + n)

axiom hol_BOUNDS_IGNORE :
  ∀ (P Q : ℕ → ℕ), (∃ (B : ℕ), ∀ (i : ℕ), P i ≤ Q i + B) = ∃ (B : ℕ) (N' : ℕ), ∀ (i : ℕ), N' ≤ i → P i ≤ Q i + B

axiom hol_is_nadd :
  ∀ (x : ℕ → ℕ),
    is_nadd x =
      ∃ (B : ℕ),
        ∀ (m n : ℕ),
          (m * x n, n * x m).1 - (m * x n, n * x m).2 + ((m * x n, n * x m).2 - (m * x n, n * x m).1) ≤ B * (m + n)

axiom hol_is_nadd_0 :
  is_nadd fun (n : ℕ) ↦ (0 : ℕ)

axiom hol_NADD_CAUCHY :
  ∀ (x : nadd),
    ∃ (B : ℕ),
      ∀ (m n : ℕ),
        (m * dest_nadd x n, n * dest_nadd x m).1 - (m * dest_nadd x n, n * dest_nadd x m).2 +
            ((m * dest_nadd x n, n * dest_nadd x m).2 - (m * dest_nadd x n, n * dest_nadd x m).1) ≤
          B * (m + n)

axiom hol_NADD_BOUND :
  ∀ (x : nadd), ∃ (A : ℕ) (B : ℕ), ∀ (n : ℕ), dest_nadd x n ≤ A * n + B

axiom hol_NADD_MULTIPLICATIVE :
  ∀ (x : nadd),
    ∃ (B : ℕ),
      ∀ (m n : ℕ),
        (dest_nadd x (m * n), m * dest_nadd x n).1 - (dest_nadd x (m * n), m * dest_nadd x n).2 +
            ((dest_nadd x (m * n), m * dest_nadd x n).2 - (dest_nadd x (m * n), m * dest_nadd x n).1) ≤
          B * m + B

axiom hol_NADD_ADDITIVE :
  ∀ (x : nadd),
    ∃ (B : ℕ),
      ∀ (m n : ℕ),
        (dest_nadd x (m + n), dest_nadd x m + dest_nadd x n).1 -
              (dest_nadd x (m + n), dest_nadd x m + dest_nadd x n).2 +
            ((dest_nadd x (m + n), dest_nadd x m + dest_nadd x n).2 -
              (dest_nadd x (m + n), dest_nadd x m + dest_nadd x n).1) ≤
          B

axiom hol_NADD_SUC :
  ∀ (x : nadd),
    ∃ (B : ℕ),
      ∀ (n : ℕ),
        (dest_nadd x (n + (1 : ℕ)), dest_nadd x n).1 - (dest_nadd x (n + (1 : ℕ)), dest_nadd x n).2 +
            ((dest_nadd x (n + (1 : ℕ)), dest_nadd x n).2 - (dest_nadd x (n + (1 : ℕ)), dest_nadd x n).1) ≤
          B

axiom hol_NADD_DIST_LEMMA :
  ∀ (x : nadd),
    ∃ (B : ℕ),
      ∀ (m n : ℕ),
        (dest_nadd x (m + n), dest_nadd x m).1 - (dest_nadd x (m + n), dest_nadd x m).2 +
            ((dest_nadd x (m + n), dest_nadd x m).2 - (dest_nadd x (m + n), dest_nadd x m).1) ≤
          B * n

axiom hol_NADD_DIST :
  ∀ (x : nadd),
    ∃ (B : ℕ),
      ∀ (m n : ℕ),
        (dest_nadd x m, dest_nadd x n).1 - (dest_nadd x m, dest_nadd x n).2 +
            ((dest_nadd x m, dest_nadd x n).2 - (dest_nadd x m, dest_nadd x n).1) ≤
          B * ((m, n).1 - (m, n).2 + ((m, n).2 - (m, n).1))

axiom hol_NADD_ALTMUL :
  ∀ (x y : nadd),
    ∃ (A : ℕ) (B : ℕ),
      ∀ (n : ℕ),
        (n * dest_nadd x (dest_nadd y n), dest_nadd x n * dest_nadd y n).1 -
              (n * dest_nadd x (dest_nadd y n), dest_nadd x n * dest_nadd y n).2 +
            ((n * dest_nadd x (dest_nadd y n), dest_nadd x n * dest_nadd y n).2 -
              (n * dest_nadd x (dest_nadd y n), dest_nadd x n * dest_nadd y n).1) ≤
          A * n + B

axiom hol_nadd_eq :
  ∀ (x y : nadd),
    nadd_eq x y =
      ∃ (B : ℕ),
        ∀ (n : ℕ),
          (dest_nadd x n, dest_nadd y n).1 - (dest_nadd x n, dest_nadd y n).2 +
              ((dest_nadd x n, dest_nadd y n).2 - (dest_nadd x n, dest_nadd y n).1) ≤
            B

axiom hol_NADD_EQ_REFL :
  ∀ (x : nadd), nadd_eq x x

axiom hol_NADD_EQ_SYM :
  ∀ (x y : nadd), nadd_eq x y = nadd_eq y x

axiom hol_NADD_EQ_TRANS :
  ∀ (x y z : nadd), nadd_eq x y ∧ nadd_eq y z → nadd_eq x z

axiom hol_nadd_of_num :
  ∀ (k : ℕ), nadd_of_num k = mk_nadd fun (n : ℕ) ↦ k * n

axiom hol_NADD_OF_NUM :
  ∀ (k : ℕ), dest_nadd (nadd_of_num k) = fun (n : ℕ) ↦ k * n

axiom hol_NADD_OF_NUM_WELLDEF :
  ∀ (m n : ℕ), m = n → nadd_eq (nadd_of_num m) (nadd_of_num n)

axiom hol_NADD_OF_NUM_EQ :
  ∀ (m n : ℕ), nadd_eq (nadd_of_num m) (nadd_of_num n) = (m = n)

axiom hol_nadd_le :
  ∀ (x y : nadd), nadd_le x y = ∃ (B : ℕ), ∀ (n : ℕ), dest_nadd x n ≤ dest_nadd y n + B

axiom hol_NADD_LE_WELLDEF_LEMMA :
  ∀ (x x' y y' : nadd), nadd_eq x x' ∧ nadd_eq y y' ∧ nadd_le x y → nadd_le x' y'

axiom hol_NADD_LE_WELLDEF :
  ∀ (x x' y y' : nadd), nadd_eq x x' ∧ nadd_eq y y' → nadd_le x y = nadd_le x' y'

axiom hol_NADD_LE_REFL :
  ∀ (x : nadd), nadd_le x x

axiom hol_NADD_LE_TRANS :
  ∀ (x y z : nadd), nadd_le x y ∧ nadd_le y z → nadd_le x z

axiom hol_NADD_LE_ANTISYM :
  ∀ (x y : nadd), (nadd_le x y ∧ nadd_le y x) = nadd_eq x y

axiom hol_NADD_LE_TOTAL_LEMMA :
  ∀ (x y : nadd), ¬nadd_le x y → ∀ (B : ℕ), ∃ (n : ℕ), ¬n = (0 : ℕ) ∧ dest_nadd y n + B < dest_nadd x n

axiom hol_NADD_LE_TOTAL :
  ∀ (x y : nadd), nadd_le x y ∨ nadd_le y x

axiom hol_NADD_ARCH :
  ∀ (x : nadd), ∃ (n : ℕ), nadd_le x (nadd_of_num n)

axiom hol_NADD_OF_NUM_LE :
  ∀ (m n : ℕ), nadd_le (nadd_of_num m) (nadd_of_num n) = (m ≤ n)

axiom hol_nadd_add :
  ∀ (x y : nadd), nadd_add x y = mk_nadd fun (n : ℕ) ↦ dest_nadd x n + dest_nadd y n

axiom hol_NADD_ADD :
  ∀ (x y : nadd), dest_nadd (nadd_add x y) = fun (n : ℕ) ↦ dest_nadd x n + dest_nadd y n

axiom hol_NADD_ADD_WELLDEF :
  ∀ (x x' y y' : nadd), nadd_eq x x' ∧ nadd_eq y y' → nadd_eq (nadd_add x y) (nadd_add x' y')

axiom hol_NADD_ADD_SYM :
  ∀ (x y : nadd), nadd_eq (nadd_add x y) (nadd_add y x)

axiom hol_NADD_ADD_ASSOC :
  ∀ (x y z : nadd), nadd_eq (nadd_add x (nadd_add y z)) (nadd_add (nadd_add x y) z)

axiom hol_NADD_ADD_LID :
  ∀ (x : nadd), nadd_eq (nadd_add (nadd_of_num (0 : ℕ)) x) x

axiom hol_NADD_ADD_LCANCEL :
  ∀ (x y z : nadd), nadd_eq (nadd_add x y) (nadd_add x z) → nadd_eq y z

axiom hol_NADD_LE_ADD :
  ∀ (x y : nadd), nadd_le x (nadd_add x y)

axiom hol_NADD_LE_EXISTS :
  ∀ (x y : nadd), nadd_le x y → ∃ (d : nadd), nadd_eq y (nadd_add x d)

axiom hol_NADD_OF_NUM_ADD :
  ∀ (m n : ℕ), nadd_eq (nadd_add (nadd_of_num m) (nadd_of_num n)) (nadd_of_num (m + n))

axiom hol_nadd_mul :
  ∀ (x y : nadd), nadd_mul x y = mk_nadd fun (n : ℕ) ↦ dest_nadd x (dest_nadd y n)

axiom hol_NADD_MUL :
  ∀ (x y : nadd), dest_nadd (nadd_mul x y) = fun (n : ℕ) ↦ dest_nadd x (dest_nadd y n)

axiom hol_NADD_MUL_SYM :
  ∀ (x y : nadd), nadd_eq (nadd_mul x y) (nadd_mul y x)

axiom hol_NADD_MUL_ASSOC :
  ∀ (x y z : nadd), nadd_eq (nadd_mul x (nadd_mul y z)) (nadd_mul (nadd_mul x y) z)

axiom hol_NADD_MUL_LID :
  ∀ (x : nadd), nadd_eq (nadd_mul (nadd_of_num ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) x) x

axiom hol_NADD_LDISTRIB :
  ∀ (x y z : nadd), nadd_eq (nadd_mul x (nadd_add y z)) (nadd_add (nadd_mul x y) (nadd_mul x z))

axiom hol_NADD_MUL_WELLDEF_LEMMA :
  ∀ (x y y' : nadd), nadd_eq y y' → nadd_eq (nadd_mul x y) (nadd_mul x y')

axiom hol_NADD_MUL_WELLDEF :
  ∀ (x x' y y' : nadd), nadd_eq x x' ∧ nadd_eq y y' → nadd_eq (nadd_mul x y) (nadd_mul x' y')

axiom hol_NADD_OF_NUM_MUL :
  ∀ (m n : ℕ), nadd_eq (nadd_mul (nadd_of_num m) (nadd_of_num n)) (nadd_of_num (m * n))

axiom hol_NADD_LE_0 :
  ∀ (x : nadd), nadd_le (nadd_of_num (0 : ℕ)) x

axiom hol_NADD_EQ_IMP_LE :
  ∀ (x y : nadd), nadd_eq x y → nadd_le x y

axiom hol_NADD_LE_LMUL :
  ∀ (x y z : nadd), nadd_le y z → nadd_le (nadd_mul x y) (nadd_mul x z)

axiom hol_NADD_LE_RMUL :
  ∀ (x y z : nadd), nadd_le x y → nadd_le (nadd_mul x z) (nadd_mul y z)

axiom hol_NADD_LE_RADD :
  ∀ (x y z : nadd), nadd_le (nadd_add x z) (nadd_add y z) = nadd_le x y

axiom hol_NADD_LE_LADD :
  ∀ (x y z : nadd), nadd_le (nadd_add x y) (nadd_add x z) = nadd_le y z

axiom hol_NADD_RDISTRIB :
  ∀ (x y z : nadd), nadd_eq (nadd_mul (nadd_add x y) z) (nadd_add (nadd_mul x z) (nadd_mul y z))

axiom hol_NADD_ARCH_MULT :
  ∀ (x : nadd) (k : ℕ),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) → ∃ (N' : ℕ), nadd_le (nadd_of_num k) (nadd_mul (nadd_of_num N') x)

axiom hol_NADD_ARCH_ZERO :
  ∀ (x k : nadd), (∀ (n : ℕ), nadd_le (nadd_mul (nadd_of_num n) x) k) → nadd_eq x (nadd_of_num (0 : ℕ))

axiom hol_NADD_ARCH_LEMMA :
  ∀ (x y z : nadd),
    (∀ (n : ℕ), nadd_le (nadd_mul (nadd_of_num n) x) (nadd_add (nadd_mul (nadd_of_num n) y) z)) → nadd_le x y

axiom hol_NADD_COMPLETE :
  ∀ (P : Set nadd),
    ((∃ (x : nadd), P x) ∧ ∃ (M : nadd), ∀ (x : nadd), P x → nadd_le x M) →
      ∃ (M : nadd), (∀ (x : nadd), P x → nadd_le x M) ∧ ∀ (M' : nadd), (∀ (x : nadd), P x → nadd_le x M') → nadd_le M M'

axiom hol_NADD_UBOUND :
  ∀ (x : nadd), ∃ (B : ℕ) (N' : ℕ), ∀ (n : ℕ), N' ≤ n → dest_nadd x n ≤ B * n

axiom hol_NADD_NONZERO :
  ∀ (x : nadd), ¬nadd_eq x (nadd_of_num (0 : ℕ)) → ∃ (N' : ℕ), ∀ (n : ℕ), N' ≤ n → ¬dest_nadd x n = (0 : ℕ)

axiom hol_NADD_LBOUND :
  ∀ (x : nadd), ¬nadd_eq x (nadd_of_num (0 : ℕ)) → ∃ (A : ℕ) (N' : ℕ), ∀ (n : ℕ), N' ≤ n → n ≤ A * dest_nadd x n

axiom hol_nadd_rinv :
  ∀ (x : nadd), nadd_rinv x = fun (n : ℕ) ↦ n * n / dest_nadd x n

axiom hol_NADD_MUL_LINV_LEMMA0 :
  ∀ (x : nadd), ¬nadd_eq x (nadd_of_num (0 : ℕ)) → ∃ (A : ℕ) (B : ℕ), ∀ (n : ℕ), nadd_rinv x n ≤ A * n + B

axiom hol_NADD_MUL_LINV_LEMMA1 :
  ∀ (x : nadd) (n : ℕ),
    ¬dest_nadd x n = (0 : ℕ) →
      (dest_nadd x n * nadd_rinv x n, n * n).1 - (dest_nadd x n * nadd_rinv x n, n * n).2 +
          ((dest_nadd x n * nadd_rinv x n, n * n).2 - (dest_nadd x n * nadd_rinv x n, n * n).1) ≤
        dest_nadd x n

axiom hol_NADD_MUL_LINV_LEMMA2 :
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (N' : ℕ),
        ∀ (n : ℕ),
          N' ≤ n →
            (dest_nadd x n * nadd_rinv x n, n * n).1 - (dest_nadd x n * nadd_rinv x n, n * n).2 +
                ((dest_nadd x n * nadd_rinv x n, n * n).2 - (dest_nadd x n * nadd_rinv x n, n * n).1) ≤
              dest_nadd x n

axiom hol_NADD_MUL_LINV_LEMMA3 :
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (N' : ℕ),
        ∀ (m n : ℕ),
          N' ≤ n →
            (m * (dest_nadd x m * (dest_nadd x n * nadd_rinv x n)), m * (dest_nadd x m * (n * n))).1 -
                  (m * (dest_nadd x m * (dest_nadd x n * nadd_rinv x n)), m * (dest_nadd x m * (n * n))).2 +
                ((m * (dest_nadd x m * (dest_nadd x n * nadd_rinv x n)), m * (dest_nadd x m * (n * n))).2 -
                  (m * (dest_nadd x m * (dest_nadd x n * nadd_rinv x n)), m * (dest_nadd x m * (n * n))).1) ≤
              m * (dest_nadd x m * dest_nadd x n)

axiom hol_NADD_MUL_LINV_LEMMA4 :
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (N' : ℕ),
        ∀ (m n : ℕ),
          N' ≤ m ∧ N' ≤ n →
            dest_nadd x m * dest_nadd x n *
                ((m * nadd_rinv x n, n * nadd_rinv x m).1 - (m * nadd_rinv x n, n * nadd_rinv x m).2 +
                  ((m * nadd_rinv x n, n * nadd_rinv x m).2 - (m * nadd_rinv x n, n * nadd_rinv x m).1)) ≤
              m * n *
                  ((m * dest_nadd x n, n * dest_nadd x m).1 - (m * dest_nadd x n, n * dest_nadd x m).2 +
                    ((m * dest_nadd x n, n * dest_nadd x m).2 - (m * dest_nadd x n, n * dest_nadd x m).1)) +
                dest_nadd x m * dest_nadd x n * (m + n)

axiom hol_NADD_MUL_LINV_LEMMA5 :
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (B : ℕ) (N' : ℕ),
        ∀ (m n : ℕ),
          N' ≤ m ∧ N' ≤ n →
            dest_nadd x m * dest_nadd x n *
                ((m * nadd_rinv x n, n * nadd_rinv x m).1 - (m * nadd_rinv x n, n * nadd_rinv x m).2 +
                  ((m * nadd_rinv x n, n * nadd_rinv x m).2 - (m * nadd_rinv x n, n * nadd_rinv x m).1)) ≤
              B * (m * n * (m + n))

axiom hol_NADD_MUL_LINV_LEMMA6 :
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (B : ℕ) (N' : ℕ),
        ∀ (m n : ℕ),
          N' ≤ m ∧ N' ≤ n →
            m * n *
                ((m * nadd_rinv x n, n * nadd_rinv x m).1 - (m * nadd_rinv x n, n * nadd_rinv x m).2 +
                  ((m * nadd_rinv x n, n * nadd_rinv x m).2 - (m * nadd_rinv x n, n * nadd_rinv x m).1)) ≤
              B * (m * n * (m + n))

axiom hol_NADD_MUL_LINV_LEMMA7 :
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (B : ℕ) (N' : ℕ),
        ∀ (m n : ℕ),
          N' ≤ m ∧ N' ≤ n →
            (m * nadd_rinv x n, n * nadd_rinv x m).1 - (m * nadd_rinv x n, n * nadd_rinv x m).2 +
                ((m * nadd_rinv x n, n * nadd_rinv x m).2 - (m * nadd_rinv x n, n * nadd_rinv x m).1) ≤
              B * (m + n)

axiom hol_NADD_MUL_LINV_LEMMA7a :
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∀ (N' : ℕ),
        ∃ (A : ℕ) (B : ℕ),
          ∀ (m n : ℕ),
            m ≤ N' →
              (m * nadd_rinv x n, n * nadd_rinv x m).1 - (m * nadd_rinv x n, n * nadd_rinv x m).2 +
                  ((m * nadd_rinv x n, n * nadd_rinv x m).2 - (m * nadd_rinv x n, n * nadd_rinv x m).1) ≤
                A * n + B

axiom hol_NADD_MUL_LINV_LEMMA8 :
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) →
      ∃ (B : ℕ),
        ∀ (m n : ℕ),
          (m * nadd_rinv x n, n * nadd_rinv x m).1 - (m * nadd_rinv x n, n * nadd_rinv x m).2 +
              ((m * nadd_rinv x n, n * nadd_rinv x m).2 - (m * nadd_rinv x n, n * nadd_rinv x m).1) ≤
            B * (m + n)

axiom hol_nadd_inv :
  ∀ (x : nadd), nadd_inv x = if nadd_eq x (nadd_of_num (0 : ℕ)) then nadd_of_num (0 : ℕ) else mk_nadd (nadd_rinv x)

axiom hol_NADD_INV :
  ∀ (x : nadd), dest_nadd (nadd_inv x) = if nadd_eq x (nadd_of_num (0 : ℕ)) then fun (n : ℕ) ↦ (0 : ℕ) else nadd_rinv x

axiom hol_NADD_MUL_LINV :
  ∀ (x : nadd),
    ¬nadd_eq x (nadd_of_num (0 : ℕ)) → nadd_eq (nadd_mul (nadd_inv x) x) (nadd_of_num ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_NADD_INV_0 :
  nadd_eq (nadd_inv (nadd_of_num (0 : ℕ))) (nadd_of_num (0 : ℕ))

axiom hol_NADD_INV_WELLDEF :
  ∀ (x y : nadd), nadd_eq x y → nadd_eq (nadd_inv x) (nadd_inv y)

axiom hol_HREAL_OF_NUM_EQ :
  ∀ (m n : ℕ), (hreal_of_num m = hreal_of_num n) = (m = n)

axiom hol_HREAL_OF_NUM_LE :
  ∀ (m n : ℕ), hreal_le (hreal_of_num m) (hreal_of_num n) = (m ≤ n)

axiom hol_HREAL_OF_NUM_ADD :
  ∀ (m n : ℕ), hreal_add (hreal_of_num m) (hreal_of_num n) = hreal_of_num (m + n)

axiom hol_HREAL_OF_NUM_MUL :
  ∀ (m n : ℕ), hreal_mul (hreal_of_num m) (hreal_of_num n) = hreal_of_num (m * n)

axiom hol_HREAL_LE_REFL :
  ∀ (x : hreal), hreal_le x x

axiom hol_HREAL_LE_TRANS :
  ∀ (x y z : hreal), hreal_le x y ∧ hreal_le y z → hreal_le x z

axiom hol_HREAL_LE_ANTISYM :
  ∀ (x y : hreal), (hreal_le x y ∧ hreal_le y x) = (x = y)

axiom hol_HREAL_LE_TOTAL :
  ∀ (x y : hreal), hreal_le x y ∨ hreal_le y x

axiom hol_HREAL_LE_ADD :
  ∀ (x y : hreal), hreal_le x (hreal_add x y)

axiom hol_HREAL_LE_EXISTS :
  ∀ (x y : hreal), hreal_le x y → ∃ (d : hreal), y = hreal_add x d

axiom hol_HREAL_ARCH :
  ∀ (x : hreal), ∃ (n : ℕ), hreal_le x (hreal_of_num n)

axiom hol_HREAL_ADD_SYM :
  ∀ (x y : hreal), hreal_add x y = hreal_add y x

axiom hol_HREAL_ADD_ASSOC :
  ∀ (x y z : hreal), hreal_add x (hreal_add y z) = hreal_add (hreal_add x y) z

axiom hol_HREAL_ADD_LID :
  ∀ (x : hreal), hreal_add (hreal_of_num (0 : ℕ)) x = x

axiom hol_HREAL_ADD_LCANCEL :
  ∀ (x y z : hreal), hreal_add x y = hreal_add x z → y = z

axiom hol_HREAL_MUL_SYM :
  ∀ (x y : hreal), hreal_mul x y = hreal_mul y x

axiom hol_HREAL_MUL_ASSOC :
  ∀ (x y z : hreal), hreal_mul x (hreal_mul y z) = hreal_mul (hreal_mul x y) z

axiom hol_HREAL_MUL_LID :
  ∀ (x : hreal), hreal_mul (hreal_of_num ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) x = x

axiom hol_HREAL_ADD_LDISTRIB :
  ∀ (x y z : hreal), hreal_mul x (hreal_add y z) = hreal_add (hreal_mul x y) (hreal_mul x z)

axiom hol_HREAL_MUL_LINV :
  ∀ (x : hreal), ¬x = hreal_of_num (0 : ℕ) → hreal_mul (hreal_inv x) x = hreal_of_num ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_HREAL_INV_0 :
  hreal_inv (hreal_of_num (0 : ℕ)) = hreal_of_num (0 : ℕ)

axiom hol_HREAL_LE_EXISTS_DEF :
  ∀ (m n : hreal), hreal_le m n = ∃ (d : hreal), n = hreal_add m d

axiom hol_HREAL_EQ_ADD_LCANCEL :
  ∀ (m n p : hreal), (hreal_add m n = hreal_add m p) = (n = p)

axiom hol_HREAL_EQ_ADD_RCANCEL :
  ∀ (m n p : hreal), (hreal_add m p = hreal_add n p) = (m = n)

axiom hol_HREAL_LE_ADD_LCANCEL :
  ∀ (m n p : hreal), hreal_le (hreal_add m n) (hreal_add m p) = hreal_le n p

axiom hol_HREAL_LE_ADD_RCANCEL :
  ∀ (m n p : hreal), hreal_le (hreal_add m p) (hreal_add n p) = hreal_le m n

axiom hol_HREAL_ADD_RID :
  ∀ (n : hreal), hreal_add n (hreal_of_num (0 : ℕ)) = n

axiom hol_HREAL_ADD_RDISTRIB :
  ∀ (m n p : hreal), hreal_mul (hreal_add m n) p = hreal_add (hreal_mul m p) (hreal_mul n p)

axiom hol_HREAL_MUL_LZERO :
  ∀ (m : hreal), hreal_mul (hreal_of_num (0 : ℕ)) m = hreal_of_num (0 : ℕ)

axiom hol_HREAL_MUL_RZERO :
  ∀ (m : hreal), hreal_mul m (hreal_of_num (0 : ℕ)) = hreal_of_num (0 : ℕ)

axiom hol_HREAL_ADD_AC :
  ∀ (n m p : hreal),
    hreal_add m n = hreal_add n m ∧
      hreal_add (hreal_add m n) p = hreal_add m (hreal_add n p) ∧
        hreal_add m (hreal_add n p) = hreal_add n (hreal_add m p)

axiom hol_HREAL_LE_ADD2 :
  ∀ (a b c d : hreal), hreal_le a b ∧ hreal_le c d → hreal_le (hreal_add a c) (hreal_add b d)

axiom hol_HREAL_LE_MUL_RCANCEL_IMP :
  ∀ (a b c : hreal), hreal_le a b → hreal_le (hreal_mul a c) (hreal_mul b c)

axiom hol_treal_of_num :
  ∀ (n : ℕ), treal_of_num n = (hreal_of_num n, hreal_of_num (0 : ℕ))

axiom hol_treal_neg :
  ∀ (y x : hreal), treal_neg (x, y) = (y, x)

axiom hol_treal_add :
  ∀ (x1 x2 y1 y2 : hreal), treal_add (x1, y1) (x2, y2) = (hreal_add x1 x2, hreal_add y1 y2)

axiom hol_treal_mul :
  ∀ (x1 y2 y1 x2 : hreal),
    treal_mul (x1, y1) (x2, y2) =
      (hreal_add (hreal_mul x1 x2) (hreal_mul y1 y2), hreal_add (hreal_mul x1 y2) (hreal_mul y1 x2))

axiom hol_treal_le :
  ∀ (x1 y2 x2 y1 : hreal), treal_le (x1, y1) (x2, y2) = hreal_le (hreal_add x1 y2) (hreal_add x2 y1)

axiom hol_treal_inv :
  ∀ (y x : hreal),
    treal_inv (x, y) =
      if x = y then (hreal_of_num (0 : ℕ), hreal_of_num (0 : ℕ))
      else
        if hreal_le y x then (hreal_inv (Classical.epsilon fun (d : hreal) ↦ x = hreal_add y d), hreal_of_num (0 : ℕ))
        else (hreal_of_num (0 : ℕ), hreal_inv (Classical.epsilon fun (d : hreal) ↦ y = hreal_add x d))

axiom hol_treal_eq :
  ∀ (x1 y2 x2 y1 : hreal), treal_eq (x1, y1) (x2, y2) = (hreal_add x1 y2 = hreal_add x2 y1)

axiom hol_TREAL_EQ_REFL :
  ∀ (x : hreal × hreal), treal_eq x x

axiom hol_TREAL_EQ_SYM :
  ∀ (x y : hreal × hreal), treal_eq x y = treal_eq y x

axiom hol_TREAL_EQ_TRANS :
  ∀ (x y z : hreal × hreal), treal_eq x y ∧ treal_eq y z → treal_eq x z

axiom hol_TREAL_EQ_AP :
  ∀ (x y : hreal × hreal), x = y → treal_eq x y

axiom hol_TREAL_OF_NUM_EQ :
  ∀ (m n : ℕ), treal_eq (treal_of_num m) (treal_of_num n) = (m = n)

axiom hol_TREAL_OF_NUM_LE :
  ∀ (m n : ℕ), treal_le (treal_of_num m) (treal_of_num n) = (m ≤ n)

axiom hol_TREAL_OF_NUM_ADD :
  ∀ (m n : ℕ), treal_eq (treal_add (treal_of_num m) (treal_of_num n)) (treal_of_num (m + n))

axiom hol_TREAL_OF_NUM_MUL :
  ∀ (m n : ℕ), treal_eq (treal_mul (treal_of_num m) (treal_of_num n)) (treal_of_num (m * n))

axiom hol_TREAL_ADD_SYM_EQ :
  ∀ (x y : hreal × hreal), treal_add x y = treal_add y x

axiom hol_TREAL_MUL_SYM_EQ :
  ∀ (x y : hreal × hreal), treal_mul x y = treal_mul y x

axiom hol_TREAL_ADD_SYM :
  ∀ (x y : hreal × hreal), treal_eq (treal_add x y) (treal_add y x)

axiom hol_TREAL_ADD_ASSOC :
  ∀ (x y z : hreal × hreal), treal_eq (treal_add x (treal_add y z)) (treal_add (treal_add x y) z)

axiom hol_TREAL_ADD_LID :
  ∀ (x : hreal × hreal), treal_eq (treal_add (treal_of_num (0 : ℕ)) x) x

axiom hol_TREAL_ADD_LINV :
  ∀ (x : hreal × hreal), treal_eq (treal_add (treal_neg x) x) (treal_of_num (0 : ℕ))

axiom hol_TREAL_MUL_SYM :
  ∀ (x y : hreal × hreal), treal_eq (treal_mul x y) (treal_mul y x)

axiom hol_TREAL_MUL_ASSOC :
  ∀ (x y z : hreal × hreal), treal_eq (treal_mul x (treal_mul y z)) (treal_mul (treal_mul x y) z)

axiom hol_TREAL_MUL_LID :
  ∀ (x : hreal × hreal), treal_eq (treal_mul (treal_of_num ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) x) x

axiom hol_TREAL_ADD_LDISTRIB :
  ∀ (x y z : hreal × hreal), treal_eq (treal_mul x (treal_add y z)) (treal_add (treal_mul x y) (treal_mul x z))

axiom hol_TREAL_LE_REFL :
  ∀ (x : hreal × hreal), treal_le x x

axiom hol_TREAL_LE_ANTISYM :
  ∀ (x y : hreal × hreal), (treal_le x y ∧ treal_le y x) = treal_eq x y

axiom hol_TREAL_LE_TRANS :
  ∀ (x y z : hreal × hreal), treal_le x y ∧ treal_le y z → treal_le x z

axiom hol_TREAL_LE_TOTAL :
  ∀ (x y : hreal × hreal), treal_le x y ∨ treal_le y x

axiom hol_TREAL_LE_LADD_IMP :
  ∀ (x y z : hreal × hreal), treal_le y z → treal_le (treal_add x y) (treal_add x z)

axiom hol_TREAL_LE_MUL :
  ∀ (x y : hreal × hreal),
    treal_le (treal_of_num (0 : ℕ)) x ∧ treal_le (treal_of_num (0 : ℕ)) y →
      treal_le (treal_of_num (0 : ℕ)) (treal_mul x y)

axiom hol_TREAL_INV_0 :
  treal_eq (treal_inv (treal_of_num (0 : ℕ))) (treal_of_num (0 : ℕ))

axiom hol_TREAL_MUL_LINV :
  ∀ (x : hreal × hreal),
    ¬treal_eq x (treal_of_num (0 : ℕ)) →
      treal_eq (treal_mul (treal_inv x) x) (treal_of_num ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_TREAL_OF_NUM_WELLDEF :
  ∀ (m n : ℕ), m = n → treal_eq (treal_of_num m) (treal_of_num n)

axiom hol_TREAL_NEG_WELLDEF :
  ∀ (x1 x2 : hreal × hreal), treal_eq x1 x2 → treal_eq (treal_neg x1) (treal_neg x2)

axiom hol_TREAL_ADD_WELLDEFR :
  ∀ (x1 x2 y : hreal × hreal), treal_eq x1 x2 → treal_eq (treal_add x1 y) (treal_add x2 y)

axiom hol_TREAL_ADD_WELLDEF :
  ∀ (x1 x2 y1 y2 : hreal × hreal), treal_eq x1 x2 ∧ treal_eq y1 y2 → treal_eq (treal_add x1 y1) (treal_add x2 y2)

axiom hol_TREAL_MUL_WELLDEFR :
  ∀ (x1 x2 y : hreal × hreal), treal_eq x1 x2 → treal_eq (treal_mul x1 y) (treal_mul x2 y)

axiom hol_TREAL_MUL_WELLDEF :
  ∀ (x1 x2 y1 y2 : hreal × hreal), treal_eq x1 x2 ∧ treal_eq y1 y2 → treal_eq (treal_mul x1 y1) (treal_mul x2 y2)

axiom hol_TREAL_EQ_IMP_LE :
  ∀ (x y : hreal × hreal), treal_eq x y → treal_le x y

axiom hol_TREAL_LE_WELLDEF :
  ∀ (x1 x2 y1 y2 : hreal × hreal), treal_eq x1 x2 ∧ treal_eq y1 y2 → treal_le x1 y1 = treal_le x2 y2

axiom hol_TREAL_INV_WELLDEF :
  ∀ (x y : hreal × hreal), treal_eq x y → treal_eq (treal_inv x) (treal_inv y)

axiom hol_REAL_ADD_SYM :
  ∀ (x y : ℝ), x + y = y + x

axiom hol_REAL_ADD_ASSOC :
  ∀ (x y z : ℝ), x + (y + z) = x + y + z

axiom hol_REAL_ADD_LID :
  ∀ (x : ℝ), ↑(0 : ℕ) + x = x

axiom hol_REAL_ADD_LINV :
  ∀ (x : ℝ), -x + x = ↑(0 : ℕ)

axiom hol_REAL_MUL_SYM :
  ∀ (x y : ℝ), x * y = y * x

axiom hol_REAL_MUL_ASSOC :
  ∀ (x y z : ℝ), x * (y * z) = x * y * z

axiom hol_REAL_MUL_LID :
  ∀ (x : ℝ), ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) * x = x

axiom hol_REAL_ADD_LDISTRIB :
  ∀ (x y z : ℝ), x * (y + z) = x * y + x * z

axiom hol_REAL_LE_REFL :
  ∀ (x : ℝ), x ≤ x

axiom hol_REAL_LE_ANTISYM :
  ∀ (x y : ℝ), (x ≤ y ∧ y ≤ x) = (x = y)

axiom hol_REAL_LE_TRANS :
  ∀ (x y z : ℝ), x ≤ y ∧ y ≤ z → x ≤ z

axiom hol_REAL_LE_TOTAL :
  ∀ (x y : ℝ), x ≤ y ∨ y ≤ x

axiom hol_REAL_LE_LADD_IMP :
  ∀ (x y z : ℝ), y ≤ z → x + y ≤ x + z

axiom hol_REAL_LE_MUL :
  ∀ (x y : ℝ), ↑(0 : ℕ) ≤ x ∧ ↑(0 : ℕ) ≤ y → ↑(0 : ℕ) ≤ x * y

axiom hol_REAL_INV_0 :
  (↑(0 : ℕ) : ℝ)⁻¹ = (↑(0 : ℕ) : ℝ)

axiom hol_REAL_MUL_LINV :
  ∀ (x : ℝ), ¬x = ↑(0 : ℕ) → x⁻¹ * x = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_OF_NUM_EQ :
  ∀ (m n : ℕ), ((↑m : ℝ) = (↑n : ℝ)) = (m = n)

axiom hol_REAL_OF_NUM_LE :
  ∀ (m n : ℕ), ((↑m : ℝ) ≤ (↑n : ℝ)) = (m ≤ n)

axiom hol_REAL_OF_NUM_ADD :
  ∀ (m n : ℕ), (↑m : ℝ) + (↑n : ℝ) = (↑(m + n) : ℝ)

axiom hol_REAL_OF_NUM_MUL :
  ∀ (m n : ℕ), (↑m : ℝ) * (↑n : ℝ) = (↑(m * n) : ℝ)

axiom hol_real_sub :
  ∀ (x y : ℝ), x - y = x + -y

axiom hol_real_lt :
  ∀ (y x : ℝ), (x < y) = ¬y ≤ x

axiom hol_real_ge :
  ∀ (y x : ℝ), (x ≥ y) = (y ≤ x)

axiom hol_real_gt :
  ∀ (y x : ℝ), (x > y) = (y < x)

axiom hol_real_abs :
  ∀ (x : ℝ), |(x)| = if ↑(0 : ℕ) ≤ x then x else -x

axiom hol_real_pow :
  ∀ (x : ℝ), x ^ (0 : ℕ) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ ∀ (n : ℕ), x ^ (n + (1 : ℕ)) = x * x ^ n

axiom hol_real_div :
  ∀ (x y : ℝ), x / y = x * y⁻¹

axiom hol_real_max :
  ∀ (n m : ℝ), max m n = if m ≤ n then n else m

axiom hol_real_min :
  ∀ (m n : ℝ), min m n = if m ≤ n then m else n

axiom hol_REAL_HREAL_LEMMA1 :
  ∃ (r : hreal → ℝ), (∀ (x : ℝ), (↑(0 : ℕ) ≤ x) = ∃ (y : hreal), x = r y) ∧ ∀ (y z : hreal), hreal_le y z = (r y ≤ r z)

axiom hol_REAL_HREAL_LEMMA2 :
  ∃ (h : ℝ → hreal) (r : hreal → ℝ),
    (∀ (x : hreal), h (r x) = x) ∧
      (∀ (x : ℝ), ↑(0 : ℕ) ≤ x → r (h x) = x) ∧
        (∀ (x : hreal), ↑(0 : ℕ) ≤ r x) ∧ ∀ (x y : hreal), hreal_le x y = (r x ≤ r y)

axiom hol_REAL_COMPLETE_SOMEPOS :
  ∀ (P : Set ℝ),
    ((∃ (x : ℝ), P x ∧ ↑(0 : ℕ) ≤ x) ∧ ∃ (M : ℝ), ∀ (x : ℝ), P x → x ≤ M) →
      ∃ (M : ℝ), (∀ (x : ℝ), P x → x ≤ M) ∧ ∀ (M' : ℝ), (∀ (x : ℝ), P x → x ≤ M') → M ≤ M'

axiom hol_REAL_COMPLETE :
  ∀ (P : Set ℝ),
    ((∃ (x : ℝ), P x) ∧ ∃ (M : ℝ), ∀ (x : ℝ), P x → x ≤ M) →
      ∃ (M : ℝ), (∀ (x : ℝ), P x → x ≤ M) ∧ ∀ (M' : ℝ), (∀ (x : ℝ), P x → x ≤ M') → M ≤ M'
