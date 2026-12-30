import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_dimindex :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A),
    (if Finite A then Nat.card A else (1 : ℕ)) =
      if (Set.univ : Set A).Finite then CARD (Set.univ : Set A) else (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_DIMINDEX_NONZERO :
  ∀ {A : Type} [Nonempty A] (s : Set A), ¬(if Finite A then Nat.card A else (1 : ℕ)) = (0 : ℕ)

axiom hol_DIMINDEX_GE_1 :
  ∀ {A : Type} [Nonempty A] (s : Set A), (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ if Finite A then Nat.card A else (1 : ℕ)

axiom hol_DIMINDEX_UNIV :
  ∀ {A : Type} [Nonempty A] (s : Set A),
    (if Finite A then Nat.card A else (1 : ℕ)) = if Finite A then Nat.card A else (1 : ℕ)

axiom hol_DIMINDEX_UNIQUE :
  ∀ {A : Type} [Nonempty A] (n : ℕ),
    (Set.univ : Set A).Finite ∧ (Set.univ : Set A).ncard = n → (if Finite A then Nat.card A else (1 : ℕ)) = n

axiom hol_UNIV_HAS_SIZE_DIMINDEX :
  ∀ {N' : Type} [Nonempty N'],
    ((Set.univ : Set N').Finite ∧ (Set.univ : Set N').ncard = if Finite N' then Nat.card N' else (1 : ℕ)) =
      (Set.univ : Set N').Finite

axiom hol_HAS_SIZE_1 :
  (Set.univ : Set Unit).Finite ∧ (Set.univ : Set Unit).ncard = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_NUMSEG_LT_DIMINDEX :
  ∀ {N' : Type} [Nonempty N'],
    {GEN_PVAR_354 : ℕ | ∃ (i : ℕ), {x' : ℕ | (i < if Finite N' then Nat.card N' else (1 : ℕ)) ∧ GEN_PVAR_354 = x'} i} =
      Set.Icc (0 : ℕ) ((if Finite N' then Nat.card N' else (1 : ℕ)) - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_FINITE_IMAGE_IMAGE :
  ∀ {A : Type} [inst : Nonempty A],
    (Set.univ : Set (finite_image A)) =
      finite_index '' Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) (if Finite A then Nat.card A else (1 : ℕ))

axiom hol_HAS_SIZE_FINITE_IMAGE :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A),
    (Set.univ : Set (finite_image A)).Finite ∧
      (Set.univ : Set (finite_image A)).ncard = if Finite A then Nat.card A else (1 : ℕ)

axiom hol_CARD_FINITE_IMAGE :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A),
    CARD (Set.univ : Set (finite_image A)) = if Finite A then Nat.card A else (1 : ℕ)

axiom hol_FINITE_FINITE_IMAGE :
  ∀ {A : Type} [inst : Nonempty A], (Set.univ : Set (finite_image A)).Finite

axiom hol_DIMINDEX_FINITE_IMAGE :
  ∀ {A : Type} [inst : Nonempty A] (s : Set (finite_image A)) (t : Set A),
    (if Finite (finite_image A) then Nat.card (finite_image A) else (1 : ℕ)) = if Finite A then Nat.card A else (1 : ℕ)

axiom hol_FINITE_INDEX_WORKS :
  ∀ {A : Type} [inst : Nonempty A] (i : finite_image A),
    ∃! n : ℕ, (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n ∧ (n ≤ if Finite A then Nat.card A else (1 : ℕ)) ∧ finite_index n = i

axiom hol_FINITE_INDEX_INJ :
  ∀ {A : Type} [inst : Nonempty A] (i j : ℕ),
    ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ i ∧
        (i ≤ if Finite A then Nat.card A else (1 : ℕ)) ∧
          (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ j ∧ j ≤ if Finite A then Nat.card A else (1 : ℕ)) →
      Eq (α := finite_image A) (finite_index i) (finite_index j) = (i = j)

axiom hol_FORALL_FINITE_INDEX :
  ∀ {N' : Type} [inst : Nonempty N'] (P : Set (finite_image N')),
    (∀ (k : finite_image N'), P k) =
      ∀ (i : ℕ), ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ i ∧ i ≤ if Finite N' then Nat.card N' else (1 : ℕ)) → P (finite_index i)

axiom hol_finite_index :
  ∀ {A N' : Type} [inst : Nonempty A] [inst_1 : Nonempty N'] (x : cart A N') (i : ℕ), dollar x i = id x (finite_index i)

axiom hol_CART_EQ :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (x y : cart A B),
    (x = y) =
      ∀ (i : ℕ),
        ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ i ∧ i ≤ if Finite B then Nat.card B else (1 : ℕ)) → dollar x i = dollar y i

axiom hol_lambda :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (g : ℕ → A),
    lambda g =
      Classical.epsilon fun (f : cart A B) ↦
        ∀ (i : ℕ), ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ i ∧ i ≤ if Finite B then Nat.card B else (1 : ℕ)) → dollar f i = g i

axiom hol_LAMBDA_BETA :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (g : ℕ → A) (i : ℕ),
    ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ i ∧ i ≤ if Finite B then Nat.card B else (1 : ℕ)) →
      dollar (N' := B) (lambda g) i = g i

axiom hol_LAMBDA_UNIQUE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : cart A B) (g : ℕ → A),
    (∀ (i : ℕ), ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ i ∧ i ≤ if Finite B then Nat.card B else (1 : ℕ)) → dollar f i = g i) =
      (lambda g = f)

axiom hol_LAMBDA_ETA :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (g : cart A B), (lambda fun (i : ℕ) ↦ dollar g i) = g

axiom hol_FINITE_INDEX_INRANGE :
  ∀ {A N' : Type} [inst : Nonempty A] [inst_1 : Nonempty N'] (i : ℕ),
    ∃ (k : ℕ),
      (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ k ∧
        (k ≤ if Finite N' then Nat.card N' else (1 : ℕ)) ∧ ∀ (x : cart A N'), dollar x i = dollar x k

axiom hol_FINITE_INDEX_INRANGE_2 :
  ∀ {A B N' : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty N'] (i : ℕ),
    ∃ (k : ℕ),
      (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ k ∧
        (k ≤ if Finite N' then Nat.card N' else (1 : ℕ)) ∧
          (∀ (x : cart A N'), dollar x i = dollar x k) ∧ ∀ (y : cart B N'), dollar y i = dollar y k

axiom hol_CART_EQ_FULL :
  ∀ {A N' : Type} [inst : Nonempty A] [inst_1 : Nonempty N'] (x y : cart A N'),
    (x = y) = ∀ (i : ℕ), dollar x i = dollar y i

axiom hol_pastecart :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (f : cart A M) (g : cart A N'),
    pastecart f g =
      lambda fun (i : ℕ) ↦
        if i ≤ if Finite M then Nat.card M else (1 : ℕ) then dollar f i
        else dollar g (i - if Finite M then Nat.card M else (1 : ℕ))

axiom hol_fstcart :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (f : cart A (finite_sum M N')),
    fstcart f = lambda fun (i : ℕ) ↦ dollar f i

axiom hol_sndcart :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (f : cart A (finite_sum M N')),
    sndcart f = lambda fun (i : ℕ) ↦ dollar f (i + if Finite M then Nat.card M else (1 : ℕ))

axiom hol_FINITE_SUM_IMAGE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B],
    (Set.univ : Set (finite_sum A B)) =
      mk_finite_sum ''
        Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))
          ((if Finite A then Nat.card A else (1 : ℕ)) + if Finite B then Nat.card B else (1 : ℕ))

axiom hol_DIMINDEX_HAS_SIZE_FINITE_SUM :
  ∀ {M N' : Type} [inst : Nonempty M] [inst_1 : Nonempty N'],
    (Set.univ : Set (finite_sum M N')).Finite ∧
      (Set.univ : Set (finite_sum M N')).ncard =
        (if Finite M then Nat.card M else (1 : ℕ)) + if Finite N' then Nat.card N' else (1 : ℕ)

axiom hol_DIMINDEX_FINITE_SUM :
  ∀ {M N' : Type} [inst : Nonempty M] [inst_1 : Nonempty N'],
    (if Finite (finite_sum M N') then Nat.card (finite_sum M N') else (1 : ℕ)) =
      (if Finite M then Nat.card M else (1 : ℕ)) + if Finite N' then Nat.card N' else (1 : ℕ)

axiom hol_FSTCART_PASTECART :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (x : cart A M) (y : cart A N'),
    fstcart (pastecart x y) = x

axiom hol_SNDCART_PASTECART :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (x : cart A M) (y : cart A N'),
    sndcart (pastecart x y) = y

axiom hol_PASTECART_FST_SND :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (z : cart A (finite_sum M N')),
    pastecart (fstcart z) (sndcart z) = z

axiom hol_PASTECART_EQ :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (x y : cart A (finite_sum M N')),
    (x = y) = (fstcart x = fstcart y ∧ sndcart x = sndcart y)

axiom hol_FORALL_PASTECART :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N']
    (P : Set (cart A (finite_sum M N'))),
    (∀ (p : cart A (finite_sum M N')), P p) = ∀ (x : cart A M) (y : cart A N'), P (pastecart x y)

axiom hol_EXISTS_PASTECART :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N']
    (P : Set (cart A (finite_sum M N'))),
    (∃ (p : cart A (finite_sum M N')), P p) = ∃ (x : cart A M) (y : cart A N'), P (pastecart x y)

axiom hol_PASTECART_INJ :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (x : cart A M) (y : cart A N')
    (w : cart A M) (z : cart A N'), (pastecart x y = pastecart w z) = (x = w ∧ y = z)

axiom hol_FSTCART_COMPONENT :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (x : cart A (finite_sum M N'))
    (i : ℕ),
    ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ i ∧ i ≤ if Finite M then Nat.card M else (1 : ℕ)) → dollar (fstcart x) i = dollar x i

axiom hol_SNDCART_COMPONENT :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (x : cart A (finite_sum M N'))
    (i : ℕ),
    ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ i ∧ i ≤ if Finite N' then Nat.card N' else (1 : ℕ)) →
      dollar (sndcart x) i = dollar x (i + if Finite M then Nat.card M else (1 : ℕ))

axiom hol_PASTECART_COMPONENT :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'],
    (∀ (u : cart A M) (v : cart A N') (i : ℕ),
        ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ i ∧ i ≤ if Finite M then Nat.card M else (1 : ℕ)) →
          dollar (pastecart u v) i = dollar u i) ∧
      ∀ (u : cart A M) (v : cart A N') (i : ℕ),
        ((if Finite M then Nat.card M else (1 : ℕ)) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ≤ i ∧
            i ≤ (if Finite M then Nat.card M else (1 : ℕ)) + if Finite N' then Nat.card N' else (1 : ℕ)) →
          dollar (pastecart u v) i = dollar v (i - if Finite M then Nat.card M else (1 : ℕ))

axiom hol_FINITE_DIFF_IMAGE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B],
    (Set.univ : Set (finite_diff A B)) =
      mk_finite_diff ''
        Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))
          (if (if Finite B then Nat.card B else (1 : ℕ)) < if Finite A then Nat.card A else (1 : ℕ) then
            (if Finite A then Nat.card A else (1 : ℕ)) - if Finite B then Nat.card B else (1 : ℕ)
          else (0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_DIMINDEX_HAS_SIZE_FINITE_DIFF :
  ∀ {M N' : Type} [inst : Nonempty M] [inst_1 : Nonempty N'],
    (Set.univ : Set (finite_diff M N')).Finite ∧
      (Set.univ : Set (finite_diff M N')).ncard =
        if (if Finite N' then Nat.card N' else (1 : ℕ)) < if Finite M then Nat.card M else (1 : ℕ) then
          (if Finite M then Nat.card M else (1 : ℕ)) - if Finite N' then Nat.card N' else (1 : ℕ)
        else (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_DIMINDEX_FINITE_DIFF :
  ∀ {M N' : Type} [inst : Nonempty M] [inst_1 : Nonempty N'],
    (if Finite (finite_diff M N') then Nat.card (finite_diff M N') else (1 : ℕ)) =
      if (if Finite N' then Nat.card N' else (1 : ℕ)) < if Finite M then Nat.card M else (1 : ℕ) then
        (if Finite M then Nat.card M else (1 : ℕ)) - if Finite N' then Nat.card N' else (1 : ℕ)
      else (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_FINITE_PROD_IMAGE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B],
    (Set.univ : Set (finite_prod A B)) =
      mk_finite_prod ''
        Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))
          ((if Finite A then Nat.card A else (1 : ℕ)) * if Finite B then Nat.card B else (1 : ℕ))

axiom hol_DIMINDEX_HAS_SIZE_FINITE_PROD :
  ∀ {M N' : Type} [inst : Nonempty M] [inst_1 : Nonempty N'],
    (Set.univ : Set (finite_prod M N')).Finite ∧
      (Set.univ : Set (finite_prod M N')).ncard =
        (if Finite M then Nat.card M else (1 : ℕ)) * if Finite N' then Nat.card N' else (1 : ℕ)

axiom hol_DIMINDEX_FINITE_PROD :
  ∀ {M N' : Type} [inst : Nonempty M] [inst_1 : Nonempty N'],
    (if Finite (finite_prod M N') then Nat.card (finite_prod M N') else (1 : ℕ)) =
      (if Finite M then Nat.card M else (1 : ℕ)) * if Finite N' then Nat.card N' else (1 : ℕ)

axiom hol_tybit0_INDUCT :
  ∀ {A : Type} [inst : Nonempty A] (P : Set (tybit0 A)),
    (∀ (a : finite_sum A A), P (mktybit0 a)) → ∀ (x : tybit0 A), P x

axiom hol_tybit0_RECURSION :
  ∀ {A Z' : Type} [inst : Nonempty A] [Nonempty Z'] (f : finite_sum A A → Z'),
    ∃ (fn : tybit0 A → Z'), ∀ (a : finite_sum A A), fn (mktybit0 a) = f a

axiom hol_tybit1_INDUCT :
  ∀ {A : Type} [inst : Nonempty A] (P : Set (tybit1 A)),
    (∀ (a : finite_sum (finite_sum A A) Unit), P (mktybit1 a)) → ∀ (x : tybit1 A), P x

axiom hol_tybit1_RECURSION :
  ∀ {A Z' : Type} [inst : Nonempty A] [Nonempty Z'] (f : finite_sum (finite_sum A A) Unit → Z'),
    ∃ (fn : tybit1 A → Z'), ∀ (a : finite_sum (finite_sum A A) Unit), fn (mktybit1 a) = f a

axiom hol_HAS_SIZE_TYBIT0 :
  ∀ {A : Type} [inst : Nonempty A],
    (Set.univ : Set (tybit0 A)).Finite ∧
      (Set.univ : Set (tybit0 A)).ncard =
        ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * if Finite A then Nat.card A else (1 : ℕ)

axiom hol_HAS_SIZE_TYBIT1 :
  ∀ {A : Type} [inst : Nonempty A],
    (Set.univ : Set (tybit1 A)).Finite ∧
      (Set.univ : Set (tybit1 A)).ncard =
        (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * if Finite A then Nat.card A else (1 : ℕ)) +
          ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_DIMINDEX_TYBIT0 :
  ∀ {A : Type} [inst : Nonempty A],
    (if Finite (tybit0 A) then Nat.card (tybit0 A) else (1 : ℕ)) =
      ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * if Finite A then Nat.card A else (1 : ℕ)

axiom hol_DIMINDEX_TYBIT1 :
  ∀ {A : Type} [inst : Nonempty A],
    (if Finite (tybit1 A) then Nat.card (tybit1 A) else (1 : ℕ)) =
      (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * if Finite A then Nat.card A else (1 : ℕ)) +
        ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_DIMINDEX_CLAUSES :
  ∀ {A : Type} [inst : Nonempty A],
    (if Finite Unit then Nat.card Unit else (1 : ℕ)) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ∧
      ((if Finite (tybit0 A) then Nat.card (tybit0 A) else (1 : ℕ)) =
          ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * if Finite A then Nat.card A else (1 : ℕ)) ∧
        (if Finite (tybit1 A) then Nat.card (tybit1 A) else (1 : ℕ)) =
          (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * if Finite A then Nat.card A else (1 : ℕ)) +
            ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_FINITE_1 :
  (Set.univ : Set Unit).Finite

axiom hol_FINITE_TYBIT0 :
  ∀ {A : Type} [inst : Nonempty A], (Set.univ : Set (tybit0 A)).Finite

axiom hol_FINITE_TYBIT1 :
  ∀ {A : Type} [inst : Nonempty A], (Set.univ : Set (tybit1 A)).Finite

axiom hol_FINITE_CLAUSES :
  ∀ {A : Type} [inst : Nonempty A],
    (Set.univ : Set Unit).Finite ∧ (Set.univ : Set (tybit0 A)).Finite ∧ (Set.univ : Set (tybit1 A)).Finite

axiom hol_DIMINDEX_2 :
  (if Finite (tybit0 Unit) then Nat.card (tybit0 Unit) else (1 : ℕ)) =
    (0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_DIMINDEX_3 :
  (if Finite (tybit1 Unit) then Nat.card (tybit1 Unit) else (1 : ℕ)) =
    (0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) + (1 : ℕ)

axiom hol_DIMINDEX_4 :
  (if Finite (tybit0 (tybit0 Unit)) then Nat.card (tybit0 (tybit0 Unit)) else (1 : ℕ)) =
    (0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) +
      ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_FINITE_CART :
  ∀ {A N' : Type} [inst : Nonempty A] [inst_1 : Nonempty N'] (P : ℕ → Set A),
    (∀ (i : ℕ),
        ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ i ∧ i ≤ if Finite N' then Nat.card N' else (1 : ℕ)) →
          {GEN_PVAR_360 : A | ∃ (x : A), {x' : A | P i x ∧ GEN_PVAR_360 = x'} x}.Finite) →
      {GEN_PVAR_361 : cart A N' |
          ∃ (v : cart A N'),
            {x' : cart A N' |
                (∀ (i : ℕ),
                    ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ i ∧ i ≤ if Finite N' then Nat.card N' else (1 : ℕ)) →
                      P i (dollar v i)) ∧
                  GEN_PVAR_361 = x'}
              v}.Finite

axiom hol_HAS_SIZE_CART_UNIV :
  ∀ {A N' : Type} [inst : Nonempty A] [inst_1 : Nonempty N'] (m : ℕ),
    (Set.univ : Set A).Finite ∧ (Set.univ : Set A).ncard = m →
      (Set.univ : Set (cart A N')).Finite ∧
        (Set.univ : Set (cart A N')).ncard = m ^ if Finite N' then Nat.card N' else (1 : ℕ)

axiom hol_CARD_CART_UNIV :
  ∀ {A N' : Type} [inst : Nonempty A] [inst_1 : Nonempty N'],
    (Set.univ : Set A).Finite →
      CARD (Set.univ : Set (cart A N')) = CARD (Set.univ : Set A) ^ if Finite N' then Nat.card N' else (1 : ℕ)

axiom hol_FINITE_CART_UNIV :
  ∀ {A N' : Type} [inst : Nonempty A] [inst_1 : Nonempty N'],
    (Set.univ : Set A).Finite → (Set.univ : Set (cart A N')).Finite

axiom hol_vector :
  ∀ {A N' : Type} [inst : Nonempty A] [inst_1 : Nonempty N'] (l : List A),
    Eq (α := cart A N') (vector l) (lambda fun (i : ℕ) ↦ EL (i - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) l)

axiom hol_IN_ELIM_PASTECART_THM :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (P : cart A M → Set (cart A N'))
    (a : cart A M) (b : cart A N'),
    (pastecart a b ∈
        {GEN_PVAR_362 : cart A (finite_sum M N') |
          ∃ (x : cart A M) (y : cart A N'),
            {x' : cart A (finite_sum M N') | P x y ∧ GEN_PVAR_362 = x'} (pastecart x y)}) =
      P a b

axiom hol_PCROSS :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (s : Set (cart A M))
    (t : Set (cart A N')),
    PCROSS s t =
      {GEN_PVAR_363 : cart A (finite_sum M N') |
        ∃ (x : cart A M) (y : cart A N'),
          {x' : cart A (finite_sum M N') | (x ∈ s ∧ y ∈ t) ∧ GEN_PVAR_363 = x'} (pastecart x y)}

axiom hol_FORALL_IN_PCROSS :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (s : Set (cart A M))
    (t : Set (cart A N')) (P : Set (cart A (finite_sum M N'))),
    (∀ z ∈ PCROSS s t, P z) = ∀ (x : cart A M) (y : cart A N'), x ∈ s ∧ y ∈ t → P (pastecart x y)

axiom hol_EXISTS_IN_PCROSS :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (s : Set (cart A M))
    (t : Set (cart A N')) (P : Set (cart A (finite_sum M N'))),
    (∃ z ∈ PCROSS s t, P z) = ∃ (x : cart A M) (y : cart A N'), x ∈ s ∧ y ∈ t ∧ P (pastecart x y)

axiom hol_PASTECART_IN_PCROSS :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (s : Set (cart A M))
    (t : Set (cart A N')) (x : cart A M) (y : cart A N'), (pastecart x y ∈ PCROSS s t) = (x ∈ s ∧ y ∈ t)

axiom hol_PCROSS_EQ_EMPTY :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (s : Set (cart A M))
    (t : Set (cart A N')),
    (PCROSS s t = (∅ : Set (cart A (finite_sum M N')))) = (s = (∅ : Set (cart A M)) ∨ t = (∅ : Set (cart A N')))

axiom hol_PCROSS_EMPTY :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'],
    (∀ (s : Set (cart A M)), PCROSS s (∅ : Set (cart A N')) = (∅ : Set (cart A (finite_sum M N')))) ∧
      ∀ (t : Set (cart A N')), PCROSS (∅ : Set (cart A M)) t = (∅ : Set (cart A (finite_sum M N')))

axiom hol_PCROSS_SING :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (x : cart A M) (y : cart A N'),
    PCROSS (insert x (∅ : Set (cart A M))) (insert y (∅ : Set (cart A N'))) =
      insert (pastecart x y) (∅ : Set (cart A (finite_sum M N')))

axiom hol_SUBSET_PCROSS :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (s : Set (cart A M))
    (t : Set (cart A N')) (s' : Set (cart A M)) (t' : Set (cart A N')),
    (PCROSS s t ⊆ PCROSS s' t') = (s = (∅ : Set (cart A M)) ∨ t = (∅ : Set (cart A N')) ∨ s ⊆ s' ∧ t ⊆ t')

axiom hol_PCROSS_MONO :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (s : Set (cart A M))
    (t : Set (cart A N')) (s' : Set (cart A M)) (t' : Set (cart A N')), s ⊆ s' ∧ t ⊆ t' → PCROSS s t ⊆ PCROSS s' t'

axiom hol_PCROSS_EQ :
  ∀ {M N' : Type} [inst : Nonempty M] [inst_1 : Nonempty N'] (s s' : Set (cart ℝ M)) (t t' : Set (cart ℝ N')),
    (PCROSS s t = PCROSS s' t') =
      ((s = (∅ : Set (cart ℝ M)) ∨ t = (∅ : Set (cart ℝ N'))) ∧
          (s' = (∅ : Set (cart ℝ M)) ∨ t' = (∅ : Set (cart ℝ N'))) ∨
        s = s' ∧ t = t')

axiom hol_UNIV_PCROSS_UNIV :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'],
    PCROSS (Set.univ : Set (cart A M)) (Set.univ : Set (cart A N')) = (Set.univ : Set (cart A (finite_sum M N')))

axiom hol_HAS_SIZE_PCROSS :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (s : Set (cart A M))
    (t : Set (cart A N')) (m n : ℕ),
    (s.Finite ∧ s.ncard = m) ∧ t.Finite ∧ t.ncard = n → (PCROSS s t).Finite ∧ (PCROSS s t).ncard = m * n

axiom hol_FINITE_PCROSS :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (s : Set (cart A M))
    (t : Set (cart A N')), s.Finite ∧ t.Finite → (PCROSS s t).Finite

axiom hol_FINITE_PCROSS_EQ :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (s : Set (cart A M))
    (t : Set (cart A N')),
    (PCROSS s t).Finite = (s = (∅ : Set (cart A M)) ∨ t = (∅ : Set (cart A N')) ∨ s.Finite ∧ t.Finite)

axiom hol_IMAGE_FSTCART_PCROSS :
  ∀ {M N' : Type} [inst : Nonempty M] [inst_1 : Nonempty N'] (s : Set (cart ℝ M)) (t : Set (cart ℝ N')),
    fstcart '' PCROSS s t = if t = (∅ : Set (cart ℝ N')) then (∅ : Set (cart ℝ M)) else s

axiom hol_IMAGE_SNDCART_PCROSS :
  ∀ {M N' : Type} [inst : Nonempty M] [inst_1 : Nonempty N'] (s : Set (cart ℝ M)) (t : Set (cart ℝ N')),
    sndcart '' PCROSS s t = if s = (∅ : Set (cart ℝ M)) then (∅ : Set (cart ℝ N')) else t

axiom hol_PCROSS_INTER :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'],
    (∀ (s : Set (cart A M)) (t u : Set (cart A N')), PCROSS s (t ∩ u) = PCROSS s t ∩ PCROSS s u) ∧
      ∀ (s t : Set (cart A M)) (u : Set (cart A N')), PCROSS (s ∩ t) u = PCROSS s u ∩ PCROSS t u

axiom hol_PCROSS_UNION :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'],
    (∀ (s : Set (cart A M)) (t u : Set (cart A N')), PCROSS s (t ∪ u) = PCROSS s t ∪ PCROSS s u) ∧
      ∀ (s t : Set (cart A M)) (u : Set (cart A N')), PCROSS (s ∪ t) u = PCROSS s u ∪ PCROSS t u

axiom hol_PCROSS_DIFF :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'],
    (∀ (s : Set (cart A M)) (t u : Set (cart A N')), PCROSS s (t \ u) = PCROSS s t \ PCROSS s u) ∧
      ∀ (s t : Set (cart A M)) (u : Set (cart A N')), PCROSS (s \ t) u = PCROSS s u \ PCROSS t u

axiom hol_INTER_PCROSS :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (s s' : Set (cart A M))
    (t t' : Set (cart A N')), PCROSS s t ∩ PCROSS s' t' = PCROSS (s ∩ s') (t ∩ t')

axiom hol_PCROSS_UNIONS :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'],
    (∀ (s : Set (cart A M)) (f : Set (Set (cart A N'))),
        PCROSS s (⋃₀ f) =
          ⋃₀
            {GEN_PVAR_365 : Set (cart A (finite_sum M N')) |
              ∃ (t : Set (cart A N')),
                {x' : Set (cart A (finite_sum M N')) | t ∈ f ∧ GEN_PVAR_365 = x'} (PCROSS s t)}) ∧
      ∀ (f : Set (Set (cart A M))) (t : Set (cart A N')),
        PCROSS (⋃₀ f) t =
          ⋃₀
            {GEN_PVAR_366 : Set (cart A (finite_sum M N')) |
              ∃ (s : Set (cart A M)), {x' : Set (cart A (finite_sum M N')) | s ∈ f ∧ GEN_PVAR_366 = x'} (PCROSS s t)}

axiom hol_PCROSS_UNIONS_UNIONS :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (f : Set (Set (cart A M)))
    (g : Set (Set (cart A N'))),
    PCROSS (⋃₀ f) (⋃₀ g) =
      ⋃₀
        {GEN_PVAR_364 : Set (cart A (finite_sum M N')) |
          ∃ (s : Set (cart A M)) (t : Set (cart A N')),
            {x' : Set (cart A (finite_sum M N')) | (s ∈ f ∧ t ∈ g) ∧ GEN_PVAR_364 = x'} (PCROSS s t)}

axiom hol_PCROSS_INTERS :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'],
    (∀ (s : Set (cart A M)) (f : Set (Set (cart A N'))),
        PCROSS s (⋂₀ f) =
          if f = (∅ : Set (Set (cart A N'))) then PCROSS s (Set.univ : Set (cart A N'))
          else
            ⋂₀
              {GEN_PVAR_370 : Set (cart A (finite_sum M N')) |
                ∃ (t : Set (cart A N')),
                  {x' : Set (cart A (finite_sum M N')) | t ∈ f ∧ GEN_PVAR_370 = x'} (PCROSS s t)}) ∧
      ∀ (f : Set (Set (cart A M))) (t : Set (cart A N')),
        PCROSS (⋂₀ f) t =
          if f = (∅ : Set (Set (cart A M))) then PCROSS (Set.univ : Set (cart A M)) t
          else
            ⋂₀
              {GEN_PVAR_371 : Set (cart A (finite_sum M N')) |
                ∃ (s : Set (cart A M)), {x' : Set (cart A (finite_sum M N')) | s ∈ f ∧ GEN_PVAR_371 = x'} (PCROSS s t)}

axiom hol_PCROSS_INTERS_INTERS :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (f : Set (Set (cart A M)))
    (g : Set (Set (cart A N'))),
    PCROSS (⋂₀ f) (⋂₀ g) =
      if f = (∅ : Set (Set (cart A M))) then
        ⋂₀
          {GEN_PVAR_367 : Set (cart A (finite_sum M N')) |
            ∃ (t : Set (cart A N')),
              {x' : Set (cart A (finite_sum M N')) | t ∈ g ∧ GEN_PVAR_367 = x'} (PCROSS (Set.univ : Set (cart A M)) t)}
      else
        if g = (∅ : Set (Set (cart A N'))) then
          ⋂₀
            {GEN_PVAR_368 : Set (cart A (finite_sum M N')) |
              ∃ (s : Set (cart A M)),
                {x' : Set (cart A (finite_sum M N')) | s ∈ f ∧ GEN_PVAR_368 = x'}
                  (PCROSS s (Set.univ : Set (cart A N')))}
        else
          ⋂₀
            {GEN_PVAR_369 : Set (cart A (finite_sum M N')) |
              ∃ (s : Set (cart A M)) (t : Set (cart A N')),
                {x' : Set (cart A (finite_sum M N')) | (s ∈ f ∧ t ∈ g) ∧ GEN_PVAR_369 = x'} (PCROSS s t)}

axiom hol_DISJOINT_PCROSS :
  ∀ {A M N' : Type} [inst : Nonempty A] [inst_1 : Nonempty M] [inst_2 : Nonempty N'] (s : Set (cart A M))
    (t : Set (cart A N')) (s' : Set (cart A M)) (t' : Set (cart A N')),
    Disjoint (PCROSS s t) (PCROSS s' t') = (Disjoint s s' ∨ Disjoint t t')
