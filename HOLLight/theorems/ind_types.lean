import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_INJ_INVERSE2 :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : A → B → C),
    (∀ (x1 : A) (y1 : B) (x2 : A) (y2 : B), (P x1 y1 = P x2 y2) = (x1 = x2 ∧ y1 = y2)) →
      ∃ (X : C → A) (Y : C → B), ∀ (x : A) (y : B), X (P x y) = x ∧ Y (P x y) = y

axiom hol_NUMPAIR :
  ∀ (x y : ℕ),
    NUMPAIR x y =
      ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^ x *
        (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * y + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_NUMPAIR_INJ_LEMMA :
  ∀ (x1 y1 x2 y2 : ℕ), NUMPAIR x1 y1 = NUMPAIR x2 y2 → x1 = x2

axiom hol_NUMPAIR_INJ :
  ∀ (x1 y1 x2 y2 : ℕ), (NUMPAIR x1 y1 = NUMPAIR x2 y2) = (x1 = x2 ∧ y1 = y2)

axiom hol_NUMSUM :
  ∀ (b : Prop) (x : ℕ),
    NUMSUM b x =
      if b then ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * x + (1 : ℕ)
      else ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * x

axiom hol_NUMSUM_INJ :
  ∀ (b1 : Prop) (x1 : ℕ) (b2 : Prop) (x2 : ℕ), (NUMSUM b1 x1 = NUMSUM b2 x2) = (b1 = b2 ∧ x1 = x2)

axiom hol_INJN :
  ∀ {A : Type} [inst : Nonempty A] (m : ℕ), INJN m = fun (n : ℕ) (a : A) ↦ n = m

axiom hol_INJN_INJ :
  ∀ {A : Type} [inst : Nonempty A] (n1 n2 : ℕ), Eq (α := ℕ → Set A) (INJN n1) (INJN n2) = (n1 = n2)

axiom hol_INJA :
  ∀ {A : Type} [inst : Nonempty A] (a : A), INJA a = fun (n : ℕ) (b : A) ↦ b = a

axiom hol_INJA_INJ :
  ∀ {A : Type} [inst : Nonempty A] (a1 a2 : A), (INJA a1 = INJA a2) = (a1 = a2)

axiom hol_INJF :
  ∀ {A : Type} [inst : Nonempty A] (f : ℕ → ℕ → Set A), INJF f = fun (n : ℕ) ↦ f (NUMFST n) (NUMSND n)

axiom hol_INJF_INJ :
  ∀ {A : Type} [inst : Nonempty A] (f1 f2 : ℕ → ℕ → Set A), (INJF f1 = INJF f2) = (f1 = f2)

axiom hol_INJP :
  ∀ {A : Type} [inst : Nonempty A] (f1 f2 : ℕ → Set A),
    INJP f1 f2 = fun (n : ℕ) (a : A) ↦ if NUMLEFT n then f1 (NUMRIGHT n) a else f2 (NUMRIGHT n) a

axiom hol_INJP_INJ :
  ∀ {A : Type} [inst : Nonempty A] (f1 f1' f2 f2' : ℕ → Set A), (INJP f1 f2 = INJP f1' f2') = (f1 = f1' ∧ f2 = f2')

axiom hol_ZCONSTR :
  ∀ {A : Type} [inst : Nonempty A] (c : ℕ) (i : A) (r : ℕ → ℕ → Set A),
    ZCONSTR c i r = INJP (INJN (c + (1 : ℕ))) (INJP (INJA i) (INJF r))

axiom hol_ZBOT :
  ∀ {A : Type} [inst : Nonempty A], ZBOT = INJP (INJN (0 : ℕ)) (Classical.epsilon fun (z : ℕ → Set A) ↦ True)

axiom hol_ZCONSTR_ZBOT :
  ∀ {A : Type} [inst : Nonempty A] (c : ℕ) (i : A) (r : ℕ → ℕ → Set A), ¬ZCONSTR c i r = ZBOT

axiom hol_ZRECSPACE_RULES :
  ∀ {A : Type} [inst : Nonempty A],
    ZRECSPACE (α := A) ZBOT ∧
      ∀ (c : ℕ) (i : A) (r : ℕ → ℕ → Set A), (∀ (n : ℕ), ZRECSPACE (r n)) → ZRECSPACE (ZCONSTR c i r)

axiom hol_ZRECSPACE_CASES :
  ∀ {A : Type} [inst : Nonempty A] (a : ℕ → Set A),
    ZRECSPACE a = (a = ZBOT ∨ ∃ (c : ℕ) (i : A) (r : ℕ → ℕ → Set A), a = ZCONSTR c i r ∧ ∀ (n : ℕ), ZRECSPACE (r n))

axiom hol_ZRECSPACE_INDUCT :
  ∀ {A : Type} [inst : Nonempty A] (ZRECSPACE' : Set (ℕ → Set A)),
    (ZRECSPACE' ZBOT ∧
        ∀ (c : ℕ) (i : A) (r : ℕ → ℕ → Set A), (∀ (n : ℕ), ZRECSPACE' (r n)) → ZRECSPACE' (ZCONSTR c i r)) →
      ∀ (a : ℕ → Set A), ZRECSPACE a → ZRECSPACE' a

axiom hol_BOTTOM :
  ∀ {A : Type} [inst : Nonempty A], Eq (α := recspace A) BOTTOM (_mk_rec ZBOT)

axiom hol_CONSTR :
  ∀ {A : Type} [inst : Nonempty A] (c : ℕ) (i : A) (r : ℕ → recspace A),
    CONSTR c i r = _mk_rec (ZCONSTR c i fun (n : ℕ) ↦ _dest_rec (r n))

axiom hol_MK_REC_INJ :
  ∀ {A : Type} [inst : Nonempty A] (x y : ℕ → Set A), _mk_rec x = _mk_rec y → ZRECSPACE x ∧ ZRECSPACE y → x = y

axiom hol_DEST_REC_INJ :
  ∀ {A : Type} [inst : Nonempty A] (x y : recspace A), (_dest_rec x = _dest_rec y) = (x = y)

axiom hol_CONSTR_BOT :
  ∀ {A : Type} [inst : Nonempty A] (c : ℕ) (i : A) (r : ℕ → recspace A), ¬CONSTR c i r = BOTTOM

axiom hol_CONSTR_INJ :
  ∀ {A : Type} [inst : Nonempty A] (c1 : ℕ) (i1 : A) (r1 : ℕ → recspace A) (c2 : ℕ) (i2 : A) (r2 : ℕ → recspace A),
    (CONSTR c1 i1 r1 = CONSTR c2 i2 r2) = (c1 = c2 ∧ i1 = i2 ∧ r1 = r2)

axiom hol_CONSTR_IND :
  ∀ {A : Type} [inst : Nonempty A] (P : Set (recspace A)),
    (P BOTTOM ∧ ∀ (c : ℕ) (i : A) (r : ℕ → recspace A), (∀ (n : ℕ), P (r n)) → P (CONSTR c i r)) →
      ∀ (x : recspace A), P x

axiom hol_CONSTR_REC :
  ∀ {A B : Type} [inst : Nonempty A] [Nonempty B] (Fn : ℕ → A → (ℕ → recspace A) → (ℕ → B) → B),
    ∃ (f : recspace A → B), ∀ (c : ℕ) (i : A) (r : ℕ → recspace A), f (CONSTR c i r) = Fn c i r fun (n : ℕ) ↦ f (r n)

axiom hol_FCONS :
  ∀ {A : Type} [inst : Nonempty A],
    (∀ (a : A) (f : ℕ → A), FCONS a f (0 : ℕ) = a) ∧ ∀ (a : A) (f : ℕ → A) (n : ℕ), FCONS a f (n + (1 : ℕ)) = f n

axiom hol_FCONS_UNDO :
  ∀ {A : Type} [inst : Nonempty A] (f : ℕ → A), f = FCONS (f (0 : ℕ)) (f ∘ fun (x : ℕ) ↦ x + (1 : ℕ))

axiom hol_FNIL :
  ∀ {A : Type} [inst : Nonempty A] (n : ℕ), FNIL n = Classical.epsilon fun (x : A) ↦ True

axiom hol_sum_INDUCT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (A ⊕ B)),
    ((∀ (a : A), P (Sum.inl a)) ∧ ∀ (a : B), P (Sum.inr a)) → ∀ (x : A ⊕ B), P x

axiom hol_sum_RECURSION :
  ∀ {A B Z' : Type} [Nonempty A] [Nonempty B] [Nonempty Z'] (INL' : A → Z') (INR' : B → Z'),
    ∃ (fn : A ⊕ B → Z'), (∀ (a : A), fn (Sum.inl a) = INL' a) ∧ ∀ (a : B), fn (Sum.inr a) = INR' a

axiom hol_OUTL :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (x : A), OUTL (B := B) (Sum.inl x) = x

axiom hol_OUTR :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (y : B), OUTR (A := A) (Sum.inr y) = y

axiom hol_option_INDUCT :
  ∀ {A : Type} [Nonempty A] (P : Set (Option A)), (P none ∧ ∀ (a : A), P (some a)) → ∀ (x : Option A), P x

axiom hol_option_RECURSION :
  ∀ {A Z' : Type} [Nonempty A] [Nonempty Z'] (NONE' : Z') (SOME' : A → Z'),
    ∃ (fn : Option A → Z'), fn none = NONE' ∧ ∀ (a : A), fn (some a) = SOME' a

axiom hol_list_INDUCT :
  ∀ {A : Type} [Nonempty A] (P : Set (List A)),
    (P ([] : List A) ∧ ∀ (a0 : A) (a1 : List A), P a1 → P (a0 :: a1)) → ∀ (x : List A), P x

axiom hol_list_RECURSION :
  ∀ {A Z' : Type} [Nonempty A] [Nonempty Z'] (NIL' : Z') (CONS' : A → List A → Z' → Z'),
    ∃ (fn : List A → Z'), fn ([] : List A) = NIL' ∧ ∀ (a0 : A) (a1 : List A), fn (a0 :: a1) = CONS' a0 a1 (fn a1)

axiom hol_FORALL_OPTION_THM :
  ∀ {A : Type} [Nonempty A] (P : Set (Option A)), (∀ (x : Option A), P x) = (P none ∧ ∀ (a : A), P (some a))

axiom hol_EXISTS_OPTION_THM :
  ∀ {A : Type} [Nonempty A] (P : Set (Option A)), (∃ (x : Option A), P x) = (P none ∨ ∃ (a : A), P (some a))

axiom hol_option_DISTINCT :
  ∀ {A : Type} [Nonempty A] (a : A), ¬some a = none

axiom hol_option_INJ :
  ∀ {A : Type} [Nonempty A] (a b : A), (some a = some b) = (a = b)

axiom hol_ISO :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (g : B → A) (f : A → B),
    ISO f g = ((∀ (x : B), f (g x) = x) ∧ ∀ (y : A), g (f y) = y)

axiom hol_ISO_REFL :
  ∀ {A : Type} [inst : Nonempty A], ISO (fun (x : A) ↦ x) fun (x : A) ↦ x

axiom hol_ISO_FUN :
  ∀ {A A' B B' : Type} [inst : Nonempty A] [inst_1 : Nonempty A'] [inst_2 : Nonempty B] [inst_3 : Nonempty B']
    (g : B → B') (f' : A' → A) (g' : B' → B) (f : A → A'),
    ISO f f' ∧ ISO g g' → ISO (fun (h : A → B) (a' : A') ↦ g (h (f' a'))) fun (h : A' → B') (a : A) ↦ g' (h (f a))

axiom hol_ISO_USAGE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (g : B → A) (f : A → B),
    ISO f g →
      (∀ (P : Set A), (∀ (x : A), P x) = ∀ (x : B), P (g x)) ∧
        (∀ (P : Set A), (∃ (x : A), P x) = ∃ (x : B), P (g x)) ∧ ∀ (a : A) (b : B), (a = g b) = (f a = b)
