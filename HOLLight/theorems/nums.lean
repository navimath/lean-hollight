import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_ONE_ONE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B), Function.Injective f = ∀ (x1 x2 : A), f x1 = f x2 → x1 = x2

axiom hol_ONTO :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B), (∀ (y : B), ∃ (x : A), y = f x) = ∀ (y : B), ∃ (x : A), y = f x

axiom hol_INFINITY_AX :
  ∃ (f : ℕ → ℕ), Function.Injective f ∧ ¬∀ (y : ℕ), ∃ (x : ℕ), y = f x

axiom hol_IND_SUC_0_EXISTS :
  ∃ (f : ℕ → ℕ) (z : ℕ), (∀ (x1 x2 : ℕ), (f x1 = f x2) = (x1 = x2)) ∧ ∀ (x : ℕ), ¬f x = z

axiom hol_NUM_REP_RULES :
  NUM_REP IND_0 ∧ ∀ (i : ℕ), NUM_REP i → NUM_REP (IND_SUC i)

axiom hol_NUM_REP_CASES :
  ∀ (a : ℕ), NUM_REP a = (a = IND_0 ∨ ∃ (i : ℕ), a = IND_SUC i ∧ NUM_REP i)

axiom hol_NUM_REP_INDUCT :
  ∀ (NUM_REP' : Set ℕ),
    (NUM_REP' IND_0 ∧ ∀ (i : ℕ), NUM_REP' i → NUM_REP' (IND_SUC i)) → ∀ (a : ℕ), NUM_REP a → NUM_REP' a

axiom hol_ZERO_DEF :
  (0 : ℕ) = mk_num IND_0

axiom hol_SUC_DEF :
  ∀ (n : ℕ), n + (1 : ℕ) = mk_num (IND_SUC (dest_num n))

axiom hol_SUC_INJ :
  ∀ (m n : ℕ), (m + (1 : ℕ) = n + (1 : ℕ)) = (m = n)

axiom hol_NOT_SUC :
  ∀ (n : ℕ), ¬n + (1 : ℕ) = (0 : ℕ)

axiom hol_num_INDUCTION :
  ∀ (P : Set ℕ), (P (0 : ℕ) ∧ ∀ (n : ℕ), P n → P (n + (1 : ℕ))) → ∀ (n : ℕ), P n

axiom hol_num_Axiom :
  ∀ {A : Type} [Nonempty A] (e : A) (f : A → ℕ → A),
    ∃! fn : ℕ → A, fn (0 : ℕ) = e ∧ ∀ (n : ℕ), fn (n + (1 : ℕ)) = f (fn n) n

axiom hol_num_CASES :
  ∀ (m : ℕ), m = (0 : ℕ) ∨ ∃ (n : ℕ), m = n + (1 : ℕ)
