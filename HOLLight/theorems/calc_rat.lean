import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_DECIMAL :
  ∀ (x y : ℕ), (↑x : ℝ) / (↑y : ℝ) = (↑x : ℝ) / (↑y : ℝ)

axiom hol_RAT_LEMMA1 :
  ∀ (x1 x2 y1 y2 : ℝ), ¬y1 = ↑(0 : ℕ) ∧ ¬y2 = ↑(0 : ℕ) → x1 / y1 + x2 / y2 = (x1 * y2 + x2 * y1) * (y1⁻¹ * y2⁻¹)

axiom hol_RAT_LEMMA2 :
  ∀ (x1 x2 y1 y2 : ℝ), ↑(0 : ℕ) < y1 ∧ ↑(0 : ℕ) < y2 → x1 / y1 + x2 / y2 = (x1 * y2 + x2 * y1) * (y1⁻¹ * y2⁻¹)

axiom hol_RAT_LEMMA3 :
  ∀ (x1 x2 y1 y2 : ℝ), ↑(0 : ℕ) < y1 ∧ ↑(0 : ℕ) < y2 → x1 / y1 - x2 / y2 = (x1 * y2 - x2 * y1) * (y1⁻¹ * y2⁻¹)

axiom hol_RAT_LEMMA4 :
  ∀ (x1 y2 x2 y1 : ℝ), ↑(0 : ℕ) < y1 ∧ ↑(0 : ℕ) < y2 → (x1 / y1 ≤ x2 / y2) = (x1 * y2 ≤ x2 * y1)

axiom hol_RAT_LEMMA5 :
  ∀ (x1 y2 x2 y1 : ℝ), ↑(0 : ℕ) < y1 ∧ ↑(0 : ℕ) < y2 → (x1 / y1 = x2 / y2) = (x1 * y2 = x2 * y1)

axiom hol_REAL_LE_TRANS_LE :
  ∀ (x y : ℝ), (x ≤ y) = ∀ (z : ℝ), y ≤ z → x ≤ z

axiom hol_REAL_LE_TRANS_LTE :
  ∀ (x y : ℝ), (x ≤ y) = ∀ (z : ℝ), y < z → x ≤ z

axiom hol_REAL_LE_TRANS_LT :
  ∀ (x y : ℝ), (x ≤ y) = ∀ (z : ℝ), y < z → x < z

axiom hol_REAL_SHRINK_RANGE :
  ∀ (x : ℝ), |(x / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + |(x)|))| < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_REAL_SHRINK_LT :
  ∀ (x y : ℝ), (x / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + |(x)|) < y / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + |(y)|)) = (x < y)

axiom hol_REAL_SHRINK_LE :
  ∀ (x y : ℝ), (x / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + |(x)|) ≤ y / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + |(y)|)) = (x ≤ y)

axiom hol_REAL_SHRINK_EQ :
  ∀ (x y : ℝ), (x / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + |(x)|) = y / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + |(y)|)) = (x = y)

axiom hol_REAL_SHRINK_GALOIS :
  ∀ (x y : ℝ),
    (x / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + |(x)|) = y) =
      (|(y)| < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ y / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) - |(y)|) = x)

axiom hol_REAL_GROW_SHRINK :
  ∀ (x : ℝ),
    x / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + |(x)|) /
        (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) - |(x / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + |(x)|))|) =
      x

axiom hol_REAL_SHRINK_GROW_EQ :
  ∀ (x : ℝ),
    (x / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) - |(x)|) /
          (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + |(x / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) - |(x)|))|) =
        x) =
      (|(x)| < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_REAL_SHRINK_GROW :
  ∀ (x : ℝ),
    |(x)| < ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) →
      x / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) - |(x)|) /
          (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + |(x / (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) - |(x)|))|) =
        x
