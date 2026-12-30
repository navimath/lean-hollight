import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_IN :
  ∀ {A : Type} [Nonempty A] (P : Set A) (x : A), (x ∈ P) = P x

axiom hol_EXTENSION :
  ∀ {A : Type} [Nonempty A] (s t : Set A), (s = t) = ∀ (x : A), (x ∈ s) = (x ∈ t)

axiom hol_GSPEC :
  ∀ {A : Type} [Nonempty A] (p : Set A), setOf p = p

axiom hol_SETSPEC :
  ∀ {A : Type} [Nonempty A] (P : Prop) (v t : A), {x' : A | P ∧ v = x'} t = (P ∧ v = t)

axiom hol_IN_ELIM_THM :
  ∀ {A : Type} [Nonempty A],
    (∀ (P : Set (Prop → Set A)) (x : A),
        Membership.mem (γ := Set A) {v : A | P fun (P : Prop) ↦ {x' : A | P ∧ v = x'}} x =
          P fun (p : Prop) (t : A) ↦ p ∧ x = t) ∧
      (∀ (p : Set A) (x : A), Membership.mem (γ := Set A) {v : A | ∃ (y : A), {x' : A | p y ∧ v = x'} y} x = p x) ∧
        (∀ (P : Set (Prop → Set A)) (x : A),
            {v : A | P fun (P : Prop) ↦ {x' : A | P ∧ v = x'}} x = P fun (p : Prop) (t : A) ↦ p ∧ x = t) ∧
          (∀ (p : Set A) (x : A), {v : A | ∃ (y : A), {x' : A | p y ∧ v = x'} y} x = p x) ∧
            ∀ (p : Set A) (x : A), Membership.mem (γ := Set A) (fun (y : A) ↦ p y) x = p x

axiom hol_EMPTY :
  ∀ {A : Type} [Nonempty A], (∅ : Set A) = fun (x : A) ↦ False

axiom hol_INSERT_DEF :
  ∀ {A : Type} [Nonempty A] (s : Set A) (x : A), insert x s = fun (y : A) ↦ y ∈ s ∨ y = x

axiom hol_UNIV :
  ∀ {A : Type} [Nonempty A], (Set.univ : Set A) = fun (x : A) ↦ True

axiom hol_UNION :
  ∀ {A : Type} [Nonempty A] (s t : Set A),
    s ∪ t = {GEN_PVAR_0 : A | ∃ (x : A), {x' : A | (x ∈ s ∨ x ∈ t) ∧ GEN_PVAR_0 = x'} x}

axiom hol_UNIONS :
  ∀ {A : Type} [Nonempty A] (s : Set (Set A)),
    ⋃₀ s = {GEN_PVAR_1 : A | ∃ (x : A), {x' : A | (∃ u ∈ s, x ∈ u) ∧ GEN_PVAR_1 = x'} x}

axiom hol_INTER :
  ∀ {A : Type} [Nonempty A] (s t : Set A),
    s ∩ t = {GEN_PVAR_2 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ x ∈ t) ∧ GEN_PVAR_2 = x'} x}

axiom hol_INTERS :
  ∀ {A : Type} [Nonempty A] (s : Set (Set A)),
    ⋂₀ s = {GEN_PVAR_3 : A | ∃ (x : A), {x' : A | (∀ u ∈ s, x ∈ u) ∧ GEN_PVAR_3 = x'} x}

axiom hol_DIFF :
  ∀ {A : Type} [Nonempty A] (s t : Set A),
    s \ t = {GEN_PVAR_4 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ x ∉ t) ∧ GEN_PVAR_4 = x'} x}

axiom hol_INSERT :
  ∀ {A : Type} [Nonempty A] (s : Set A) (x : A),
    insert x s = {GEN_PVAR_5 : A | ∃ (y : A), {x' : A | (y ∈ s ∨ y = x) ∧ GEN_PVAR_5 = x'} y}

axiom hol_DELETE :
  ∀ {A : Type} [Nonempty A] (s : Set A) (x : A),
    s \ {x} = {GEN_PVAR_6 : A | ∃ (y : A), {x' : A | (y ∈ s ∧ ¬y = x) ∧ GEN_PVAR_6 = x'} y}

axiom hol_SUBSET :
  ∀ {A : Type} [Nonempty A] (s t : Set A), (s ⊆ t) = ∀ x ∈ s, x ∈ t

axiom hol_PSUBSET :
  ∀ {A : Type} [Nonempty A] (s t : Set A), (s ⊂ t) = (s ⊆ t ∧ ¬s = t)

axiom hol_DISJOINT :
  ∀ {A : Type} [Nonempty A] (s t : Set A), Disjoint s t = (s ∩ t = (∅ : Set A))

axiom hol_SING :
  ∀ {A : Type} [Nonempty A] (s : Set A), (∃ (a : A), s = {a}) = ∃ (x : A), s = insert x (∅ : Set A)

axiom hol_FINITE_RULES :
  ∀ {A : Type} [Nonempty A], (∅ : Set A).Finite ∧ ∀ (x : A) (s : Set A), s.Finite → (insert x s).Finite

axiom hol_FINITE_CASES :
  ∀ {A : Type} [Nonempty A] (a : Set A), a.Finite = (a = (∅ : Set A) ∨ ∃ (x : A) (s : Set A), a = insert x s ∧ s.Finite)

axiom hol_FINITE_INDUCT :
  ∀ {A : Type} [Nonempty A] (FINITE' : Set (Set A)),
    (FINITE' (∅ : Set A) ∧ ∀ (x : A) (s : Set A), FINITE' s → FINITE' (insert x s)) →
      ∀ (a : Set A), a.Finite → FINITE' a

axiom hol_INFINITE :
  ∀ {A : Type} [Nonempty A] (s : Set A), (¬s.Finite) = ¬s.Finite

axiom hol_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (f : A → B),
    f '' s = {GEN_PVAR_7 : B | ∃ (y : B), {x' : B | (∃ x ∈ s, y = f x) ∧ GEN_PVAR_7 = x'} y}

axiom hol_INJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (t : Set B) (s : Set A) (f : A → B),
    (f '' s ⊆ t ∧ Set.InjOn f s) = ((∀ x ∈ s, f x ∈ t) ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y)

axiom hol_SURJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (t : Set B) (s : Set A) (f : A → B),
    (f '' s ⊆ t ∧ Set.SurjOn f s t) = ((∀ x ∈ s, f x ∈ t) ∧ ∀ x ∈ t, ∃ y ∈ s, f y = x)

axiom hol_BIJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A) (t : Set B),
    (f '' s ⊆ t ∧ Set.BijOn f s t) = ((f '' s ⊆ t ∧ Set.InjOn f s) ∧ f '' s ⊆ t ∧ Set.SurjOn f s t)

axiom hol_CHOICE :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A), Classical.epsilon s = Classical.epsilon fun (x : A) ↦ x ∈ s

axiom hol_REST :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A), s \ {Classical.epsilon s} = s \ {Classical.epsilon s}

axiom hol_NOT_IN_EMPTY :
  ∀ {A : Type} [Nonempty A] (x : A), x ∉ (∅ : Set A)

axiom hol_IN_UNIV :
  ∀ {A : Type} [Nonempty A] (x : A), x ∈ (Set.univ : Set A)

axiom hol_IN_UNION :
  ∀ {A : Type} [Nonempty A] (s t : Set A) (x : A), (x ∈ s ∪ t) = (x ∈ s ∨ x ∈ t)

axiom hol_IN_UNIONS :
  ∀ {A : Type} [Nonempty A] (s : Set (Set A)) (x : A), (x ∈ ⋃₀ s) = ∃ t ∈ s, x ∈ t

axiom hol_IN_INTER :
  ∀ {A : Type} [Nonempty A] (s t : Set A) (x : A), (x ∈ s ∩ t) = (x ∈ s ∧ x ∈ t)

axiom hol_IN_INTERS :
  ∀ {A : Type} [Nonempty A] (s : Set (Set A)) (x : A), (x ∈ ⋂₀ s) = ∀ t ∈ s, x ∈ t

axiom hol_IN_DIFF :
  ∀ {A : Type} [Nonempty A] (s t : Set A) (x : A), (x ∈ s \ t) = (x ∈ s ∧ x ∉ t)

axiom hol_IN_INSERT :
  ∀ {A : Type} [Nonempty A] (x y : A) (s : Set A), (x ∈ insert y s) = (x = y ∨ x ∈ s)

axiom hol_IN_DELETE :
  ∀ {A : Type} [Nonempty A] (s : Set A) (x y : A), (x ∈ s \ {y}) = (x ∈ s ∧ ¬x = y)

axiom hol_IN_SING :
  ∀ {A : Type} [Nonempty A] (x y : A), (x ∈ insert y (∅ : Set A)) = (x = y)

axiom hol_IN_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (y : B) (s : Set A) (f : A → B), (y ∈ f '' s) = ∃ (x : A), y = f x ∧ x ∈ s

axiom hol_IN_REST :
  ∀ {A : Type} [inst : Nonempty A] (x : A) (s : Set A),
    (x ∈ s \ {Classical.epsilon s}) = (x ∈ s ∧ ¬x = Classical.epsilon s)

axiom hol_FORALL_IN_INSERT :
  ∀ {A : Type} [Nonempty A] (P : Set A) (a : A) (s : Set A), (∀ x ∈ insert a s, P x) = (P a ∧ ∀ x ∈ s, P x)

axiom hol_EXISTS_IN_INSERT :
  ∀ {A : Type} [Nonempty A] (P : Set A) (a : A) (s : Set A), (∃ x ∈ insert a s, P x) = (P a ∨ ∃ x ∈ s, P x)

axiom hol_FORALL_IN_UNION :
  ∀ {A : Type} [Nonempty A] (P s t : Set A), (∀ x ∈ s ∪ t, P x) = ((∀ x ∈ s, P x) ∧ ∀ x ∈ t, P x)

axiom hol_EXISTS_IN_UNION :
  ∀ {A : Type} [Nonempty A] (P s t : Set A), (∃ x ∈ s ∪ t, P x) = ((∃ x ∈ s, P x) ∨ ∃ x ∈ t, P x)

axiom hol_FORALL_IN_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set B) (f : A → B) (s : Set A), (∀ y ∈ f '' s, P y) = ∀ x ∈ s, P (f x)

axiom hol_EXISTS_IN_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set B) (f : A → B) (s : Set A), (∃ y ∈ f '' s, P y) = ∃ x ∈ s, P (f x)

axiom hol_FORALL_IN_GSPEC :
  ∀ {A B C D E : Type} [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] [Nonempty E],
    (∀ (P : Set A) (Q : Set B) (f : A → B),
        (∀ z ∈ {GEN_PVAR_8 : B | ∃ (x : A), {x' : B | P x ∧ GEN_PVAR_8 = x'} (f x)}, Q z) = ∀ (x : A), P x → Q (f x)) ∧
      (∀ (P : A → Set B) (Q : Set C) (f : A → B → C),
          (∀ z ∈ {GEN_PVAR_9 : C | ∃ (x : A) (y : B), {x' : C | P x y ∧ GEN_PVAR_9 = x'} (f x y)}, Q z) =
            ∀ (x : A) (y : B), P x y → Q (f x y)) ∧
        (∀ (P : A → B → Set C) (Q : Set D) (f : A → B → C → D),
            (∀ z ∈ {GEN_PVAR_10 : D | ∃ (w : A) (x : B) (y : C), {x' : D | P w x y ∧ GEN_PVAR_10 = x'} (f w x y)},
                Q z) =
              ∀ (w : A) (x : B) (y : C), P w x y → Q (f w x y)) ∧
          ∀ (P : A → B → C → Set D) (Q : Set E) (f : A → B → C → D → E),
            (∀
                z ∈
                  {GEN_PVAR_11 : E |
                    ∃ (v : A) (w : B) (x : C) (y : D), {x' : E | P v w x y ∧ GEN_PVAR_11 = x'} (f v w x y)},
                Q z) =
              ∀ (v : A) (w : B) (x : C) (y : D), P v w x y → Q (f v w x y)

axiom hol_EXISTS_IN_GSPEC :
  ∀ {A B C D E : Type} [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] [Nonempty E],
    (∀ (P : Set A) (Q : Set B) (f : A → B),
        (∃ z ∈ {GEN_PVAR_12 : B | ∃ (x : A), {x' : B | P x ∧ GEN_PVAR_12 = x'} (f x)}, Q z) =
          ∃ (x : A), P x ∧ Q (f x)) ∧
      (∀ (P : A → Set B) (Q : Set C) (f : A → B → C),
          (∃ z ∈ {GEN_PVAR_13 : C | ∃ (x : A) (y : B), {x' : C | P x y ∧ GEN_PVAR_13 = x'} (f x y)}, Q z) =
            ∃ (x : A) (y : B), P x y ∧ Q (f x y)) ∧
        (∀ (P : A → B → Set C) (Q : Set D) (f : A → B → C → D),
            (∃ z ∈ {GEN_PVAR_14 : D | ∃ (w : A) (x : B) (y : C), {x' : D | P w x y ∧ GEN_PVAR_14 = x'} (f w x y)},
                Q z) =
              ∃ (w : A) (x : B) (y : C), P w x y ∧ Q (f w x y)) ∧
          ∀ (P : A → B → C → Set D) (Q : Set E) (f : A → B → C → D → E),
            (∃
                z ∈
                  {GEN_PVAR_15 : E |
                    ∃ (v : A) (w : B) (x : C) (y : D), {x' : E | P v w x y ∧ GEN_PVAR_15 = x'} (f v w x y)},
                Q z) =
              ∃ (v : A) (w : B) (x : C) (y : D), P v w x y ∧ Q (f v w x y)

axiom hol_UNIONS_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → Set B) (s : Set A),
    ⋃₀ (f '' s) = {GEN_PVAR_16 : B | ∃ (y : B), {x' : B | (∃ x ∈ s, y ∈ f x) ∧ GEN_PVAR_16 = x'} y}

axiom hol_INTERS_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → Set B) (s : Set A),
    ⋂₀ (f '' s) = {GEN_PVAR_17 : B | ∃ (y : B), {x' : B | (∀ x ∈ s, y ∈ f x) ∧ GEN_PVAR_17 = x'} y}

axiom hol_UNIONS_GSPEC :
  ∀ {A B C D : Type} [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D],
    (∀ (P : Set A) (f : A → Set B),
        ⋃₀ {GEN_PVAR_18 : Set B | ∃ (x : A), {x' : Set B | P x ∧ GEN_PVAR_18 = x'} (f x)} =
          {GEN_PVAR_19 : B | ∃ (a : B), {x' : B | (∃ (x : A), P x ∧ a ∈ f x) ∧ GEN_PVAR_19 = x'} a}) ∧
      (∀ (P : A → Set B) (f : A → B → Set C),
          ⋃₀ {GEN_PVAR_20 : Set C | ∃ (x : A) (y : B), {x' : Set C | P x y ∧ GEN_PVAR_20 = x'} (f x y)} =
            {GEN_PVAR_21 : C | ∃ (a : C), {x' : C | (∃ (x : A) (y : B), P x y ∧ a ∈ f x y) ∧ GEN_PVAR_21 = x'} a}) ∧
        ∀ (P : A → B → Set C) (f : A → B → C → Set D),
          ⋃₀ {GEN_PVAR_22 : Set D | ∃ (x : A) (y : B) (z : C), {x' : Set D | P x y z ∧ GEN_PVAR_22 = x'} (f x y z)} =
            {GEN_PVAR_23 : D |
              ∃ (a : D), {x' : D | (∃ (x : A) (y : B) (z : C), P x y z ∧ a ∈ f x y z) ∧ GEN_PVAR_23 = x'} a}

axiom hol_INTERS_GSPEC :
  ∀ {A B C D : Type} [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D],
    (∀ (P : Set A) (f : A → Set B),
        ⋂₀ {GEN_PVAR_24 : Set B | ∃ (x : A), {x' : Set B | P x ∧ GEN_PVAR_24 = x'} (f x)} =
          {GEN_PVAR_25 : B | ∃ (a : B), {x' : B | (∀ (x : A), P x → a ∈ f x) ∧ GEN_PVAR_25 = x'} a}) ∧
      (∀ (P : A → Set B) (f : A → B → Set C),
          ⋂₀ {GEN_PVAR_26 : Set C | ∃ (x : A) (y : B), {x' : Set C | P x y ∧ GEN_PVAR_26 = x'} (f x y)} =
            {GEN_PVAR_27 : C | ∃ (a : C), {x' : C | (∀ (x : A) (y : B), P x y → a ∈ f x y) ∧ GEN_PVAR_27 = x'} a}) ∧
        ∀ (P : A → B → Set C) (f : A → B → C → Set D),
          ⋂₀ {GEN_PVAR_28 : Set D | ∃ (x : A) (y : B) (z : C), {x' : Set D | P x y z ∧ GEN_PVAR_28 = x'} (f x y z)} =
            {GEN_PVAR_29 : D |
              ∃ (a : D), {x' : D | (∀ (x : A) (y : B) (z : C), P x y z → a ∈ f x y z) ∧ GEN_PVAR_29 = x'} a}

axiom hol_CHOICE_DEF :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A), ¬s = (∅ : Set A) → Classical.epsilon s ∈ s

axiom hol_NOT_EQUAL_SETS :
  ∀ {A : Type} [Nonempty A] (s t : Set A), (¬s = t) = ∃ (x : A), (x ∈ t) = (x ∉ s)

axiom hol_INSERT_RESTRICT :
  ∀ {A : Type} [Nonempty A] (P s : Set A) (a : A),
    {GEN_PVAR_30 : A | ∃ (x : A), {x' : A | (x ∈ insert a s ∧ P x) ∧ GEN_PVAR_30 = x'} x} =
      if P a then insert a {GEN_PVAR_31 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P x) ∧ GEN_PVAR_31 = x'} x}
      else {GEN_PVAR_32 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P x) ∧ GEN_PVAR_32 = x'} x}

axiom hol_UNIV_1 :
  (Set.univ : Set Unit) = insert () (∅ : Set Unit)

axiom hol_MEMBER_NOT_EMPTY :
  ∀ {A : Type} [Nonempty A] (s : Set A), (∃ (x : A), x ∈ s) = ¬s = (∅ : Set A)

axiom hol_UNIV_NOT_EMPTY :
  ∀ {A : Type} [Nonempty A], ¬(Set.univ : Set A) = (∅ : Set A)

axiom hol_EMPTY_NOT_UNIV :
  ∀ {A : Type} [Nonempty A], ¬(∅ : Set A) = (Set.univ : Set A)

axiom hol_EQ_UNIV :
  ∀ {A : Type} [Nonempty A] (s : Set A), (∀ (x : A), x ∈ s) = (s = (Set.univ : Set A))

axiom hol_SUBSET_TRANS :
  ∀ {A : Type} [Nonempty A] (s t u : Set A), s ⊆ t ∧ t ⊆ u → s ⊆ u

axiom hol_SUBSET_REFL :
  ∀ {A : Type} [Nonempty A] (s : Set A), s ⊆ s

axiom hol_SUBSET_ANTISYM :
  ∀ {A : Type} [Nonempty A] (s t : Set A), s ⊆ t ∧ t ⊆ s → s = t

axiom hol_SUBSET_ANTISYM_EQ :
  ∀ {A : Type} [Nonempty A] (s t : Set A), (s ⊆ t ∧ t ⊆ s) = (s = t)

axiom hol_EMPTY_SUBSET :
  ∀ {A : Type} [Nonempty A] (s : Set A), (∅ : Set A) ⊆ s

axiom hol_SUBSET_EMPTY :
  ∀ {A : Type} [Nonempty A] (s : Set A), (s ⊆ (∅ : Set A)) = (s = (∅ : Set A))

axiom hol_SUBSET_UNIV :
  ∀ {A : Type} [Nonempty A] (s : Set A), s ⊆ (Set.univ : Set A)

axiom hol_UNIV_SUBSET :
  ∀ {A : Type} [Nonempty A] (s : Set A), ((Set.univ : Set A) ⊆ s) = (s = (Set.univ : Set A))

axiom hol_SING_SUBSET :
  ∀ {A : Type} [Nonempty A] (s : Set A) (x : A), (insert x (∅ : Set A) ⊆ s) = (x ∈ s)

axiom hol_SUBSET_RESTRICT :
  ∀ {A : Type} [Nonempty A] (s P : Set A),
    {GEN_PVAR_33 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P x) ∧ GEN_PVAR_33 = x'} x} ⊆ s

axiom hol_PSUBSET_TRANS :
  ∀ {A : Type} [Nonempty A] (s t u : Set A), s ⊂ t ∧ t ⊂ u → s ⊂ u

axiom hol_PSUBSET_SUBSET_TRANS :
  ∀ {A : Type} [Nonempty A] (s t u : Set A), s ⊂ t ∧ t ⊆ u → s ⊂ u

axiom hol_SUBSET_PSUBSET_TRANS :
  ∀ {A : Type} [Nonempty A] (s t u : Set A), s ⊆ t ∧ t ⊂ u → s ⊂ u

axiom hol_PSUBSET_IRREFL :
  ∀ {A : Type} [Nonempty A] (s : Set A), ¬s ⊂ s

axiom hol_NOT_PSUBSET_EMPTY :
  ∀ {A : Type} [Nonempty A] (s : Set A), ¬s ⊂ (∅ : Set A)

axiom hol_NOT_UNIV_PSUBSET :
  ∀ {A : Type} [Nonempty A] (s : Set A), ¬(Set.univ : Set A) ⊂ s

axiom hol_PSUBSET_UNIV :
  ∀ {A : Type} [Nonempty A] (s : Set A), (s ⊂ (Set.univ : Set A)) = ∃ (x : A), x ∉ s

axiom hol_PSUBSET_ALT :
  ∀ {A : Type} [Nonempty A] (s t : Set A), (s ⊂ t) = (s ⊆ t ∧ ∃ a ∈ t, a ∉ s)

axiom hol_UNION_ASSOC :
  ∀ {A : Type} [Nonempty A] (s t u : Set A), s ∪ t ∪ u = s ∪ (t ∪ u)

axiom hol_UNION_IDEMPOT :
  ∀ {A : Type} [Nonempty A] (s : Set A), s ∪ s = s

axiom hol_UNION_COMM :
  ∀ {A : Type} [Nonempty A] (s t : Set A), s ∪ t = t ∪ s

axiom hol_SUBSET_UNION :
  ∀ {A : Type} [Nonempty A], (∀ (s t : Set A), s ⊆ s ∪ t) ∧ ∀ (s t : Set A), s ⊆ t ∪ s

axiom hol_SUBSET_UNION_ABSORPTION :
  ∀ {A : Type} [Nonempty A] (s t : Set A), (s ⊆ t) = (s ∪ t = t)

axiom hol_UNION_EMPTY :
  ∀ {A : Type} [Nonempty A], (∀ (s : Set A), (∅ : Set A) ∪ s = s) ∧ ∀ (s : Set A), s ∪ (∅ : Set A) = s

axiom hol_UNION_UNIV :
  ∀ {A : Type} [Nonempty A],
    (∀ (s : Set A), (Set.univ : Set A) ∪ s = (Set.univ : Set A)) ∧
      ∀ (s : Set A), s ∪ (Set.univ : Set A) = (Set.univ : Set A)

axiom hol_EMPTY_UNION :
  ∀ {A : Type} [Nonempty A] (s t : Set A), (s ∪ t = (∅ : Set A)) = (s = (∅ : Set A) ∧ t = (∅ : Set A))

axiom hol_UNION_SUBSET :
  ∀ {A : Type} [Nonempty A] (s t u : Set A), (s ∪ t ⊆ u) = (s ⊆ u ∧ t ⊆ u)

axiom hol_UNION_RESTRICT :
  ∀ {A : Type} [Nonempty A] (P s t : Set A),
    {GEN_PVAR_34 : A | ∃ (x : A), {x' : A | (x ∈ s ∪ t ∧ P x) ∧ GEN_PVAR_34 = x'} x} =
      {GEN_PVAR_35 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P x) ∧ GEN_PVAR_35 = x'} x} ∪
        {GEN_PVAR_36 : A | ∃ (x : A), {x' : A | (x ∈ t ∧ P x) ∧ GEN_PVAR_36 = x'} x}

axiom hol_FORALL_SUBSET_UNION :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (t u : Set A),
    (∀ s ⊆ t ∪ u, P s) = ∀ (t' u' : Set A), t' ⊆ t ∧ u' ⊆ u → P (t' ∪ u')

axiom hol_EXISTS_SUBSET_UNION :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (t u : Set A),
    (∃ s ⊆ t ∪ u, P s) = ∃ (t' : Set A) (u' : Set A), t' ⊆ t ∧ u' ⊆ u ∧ P (t' ∪ u')

axiom hol_FORALL_SUBSET_INSERT :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (a : A) (t : Set A),
    (∀ s ⊆ insert a t, P s) = ∀ s ⊆ t, P s ∧ P (insert a s)

axiom hol_EXISTS_SUBSET_INSERT :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (a : A) (t : Set A),
    (∃ s ⊆ insert a t, P s) = ∃ s ⊆ t, P s ∨ P (insert a s)

axiom hol_INTER_ASSOC :
  ∀ {A : Type} [Nonempty A] (s t u : Set A), s ∩ t ∩ u = s ∩ (t ∩ u)

axiom hol_INTER_IDEMPOT :
  ∀ {A : Type} [Nonempty A] (s : Set A), s ∩ s = s

axiom hol_INTER_COMM :
  ∀ {A : Type} [Nonempty A] (s t : Set A), s ∩ t = t ∩ s

axiom hol_INTER_SUBSET :
  ∀ {A : Type} [Nonempty A], (∀ (s t : Set A), s ∩ t ⊆ s) ∧ ∀ (s t : Set A), t ∩ s ⊆ s

axiom hol_SUBSET_INTER_ABSORPTION :
  ∀ {A : Type} [Nonempty A] (s t : Set A), (s ⊆ t) = (s ∩ t = s)

axiom hol_INTER_EMPTY :
  ∀ {A : Type} [Nonempty A],
    (∀ (s : Set A), (∅ : Set A) ∩ s = (∅ : Set A)) ∧ ∀ (s : Set A), s ∩ (∅ : Set A) = (∅ : Set A)

axiom hol_INTER_UNIV :
  ∀ {A : Type} [Nonempty A], (∀ (s : Set A), (Set.univ : Set A) ∩ s = s) ∧ ∀ (s : Set A), s ∩ (Set.univ : Set A) = s

axiom hol_SUBSET_INTER :
  ∀ {A : Type} [Nonempty A] (s t u : Set A), (s ⊆ t ∩ u) = (s ⊆ t ∧ s ⊆ u)

axiom hol_INTER_RESTRICT :
  ∀ {A : Type} [Nonempty A] (P s t : Set A),
    {GEN_PVAR_37 : A | ∃ (x : A), {x' : A | (x ∈ s ∩ t ∧ P x) ∧ GEN_PVAR_37 = x'} x} =
      {GEN_PVAR_38 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P x) ∧ GEN_PVAR_38 = x'} x} ∩
        {GEN_PVAR_39 : A | ∃ (x : A), {x' : A | (x ∈ t ∧ P x) ∧ GEN_PVAR_39 = x'} x}

axiom hol_UNION_OVER_INTER :
  ∀ {A : Type} [Nonempty A] (s t u : Set A), s ∩ (t ∪ u) = s ∩ t ∪ s ∩ u

axiom hol_INTER_OVER_UNION :
  ∀ {A : Type} [Nonempty A] (s t u : Set A), s ∪ t ∩ u = (s ∪ t) ∩ (s ∪ u)

axiom hol_IN_DISJOINT :
  ∀ {A : Type} [Nonempty A] (s t : Set A), Disjoint s t = ¬∃ x ∈ s, x ∈ t

axiom hol_DISJOINT_SYM :
  ∀ {A : Type} [Nonempty A] (s t : Set A), Disjoint s t = Disjoint t s

axiom hol_DISJOINT_EMPTY :
  ∀ {A : Type} [Nonempty A] (s : Set A), Disjoint (∅ : Set A) s ∧ Disjoint s (∅ : Set A)

axiom hol_DISJOINT_EMPTY_REFL :
  ∀ {A : Type} [Nonempty A] (s : Set A), (s = (∅ : Set A)) = Disjoint s s

axiom hol_DISJOINT_UNION :
  ∀ {A : Type} [Nonempty A] (s t u : Set A), Disjoint (s ∪ t) u = (Disjoint s u ∧ Disjoint t u)

axiom hol_DISJOINT_SING :
  ∀ {A : Type} [Nonempty A],
    (∀ (s : Set A) (a : A), Disjoint s (insert a (∅ : Set A)) = (a ∉ s)) ∧
      ∀ (s : Set A) (a : A), Disjoint (insert a (∅ : Set A)) s = (a ∉ s)

axiom hol_DIFF_EMPTY :
  ∀ {A : Type} [Nonempty A] (s : Set A), s \ (∅ : Set A) = s

axiom hol_EMPTY_DIFF :
  ∀ {A : Type} [Nonempty A] (s : Set A), (∅ : Set A) \ s = (∅ : Set A)

axiom hol_DIFF_UNIV :
  ∀ {A : Type} [Nonempty A] (s : Set A), s \ (Set.univ : Set A) = (∅ : Set A)

axiom hol_DIFF_DIFF :
  ∀ {A : Type} [Nonempty A] (s t : Set A), (s \ t) \ t = s \ t

axiom hol_DIFF_EQ_EMPTY :
  ∀ {A : Type} [Nonempty A] (s : Set A), s \ s = (∅ : Set A)

axiom hol_SUBSET_DIFF :
  ∀ {A : Type} [Nonempty A] (s t : Set A), s \ t ⊆ s

axiom hol_COMPL_COMPL :
  ∀ {A : Type} [Nonempty A] (s : Set A), (Set.univ : Set A) \ ((Set.univ : Set A) \ s) = s

axiom hol_DIFF_RESTRICT :
  ∀ {A : Type} [Nonempty A] (P s t : Set A),
    {GEN_PVAR_40 : A | ∃ (x : A), {x' : A | (x ∈ s \ t ∧ P x) ∧ GEN_PVAR_40 = x'} x} =
      {GEN_PVAR_41 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P x) ∧ GEN_PVAR_41 = x'} x} \
        {GEN_PVAR_42 : A | ∃ (x : A), {x' : A | (x ∈ t ∧ P x) ∧ GEN_PVAR_42 = x'} x}

axiom hol_COMPONENT :
  ∀ {A : Type} [Nonempty A] (x : A) (s : Set A), x ∈ insert x s

axiom hol_DECOMPOSITION :
  ∀ {A : Type} [Nonempty A] (s : Set A) (x : A), (x ∈ s) = ∃ (t : Set A), s = insert x t ∧ x ∉ t

axiom hol_SET_CASES :
  ∀ {A : Type} [Nonempty A] (s : Set A), s = (∅ : Set A) ∨ ∃ (x : A) (t : Set A), s = insert x t ∧ x ∉ t

axiom hol_ABSORPTION :
  ∀ {A : Type} [Nonempty A] (x : A) (s : Set A), (x ∈ s) = (insert x s = s)

axiom hol_INSERT_INSERT :
  ∀ {A : Type} [Nonempty A] (x : A) (s : Set A), insert x (insert x s) = insert x s

axiom hol_INSERT_COMM :
  ∀ {A : Type} [Nonempty A] (x y : A) (s : Set A), insert x (insert y s) = insert y (insert x s)

axiom hol_INSERT_UNIV :
  ∀ {A : Type} [Nonempty A] (x : A), insert x (Set.univ : Set A) = (Set.univ : Set A)

axiom hol_NOT_INSERT_EMPTY :
  ∀ {A : Type} [Nonempty A] (x : A) (s : Set A), ¬insert x s = (∅ : Set A)

axiom hol_NOT_EMPTY_INSERT :
  ∀ {A : Type} [Nonempty A] (x : A) (s : Set A), ¬(∅ : Set A) = insert x s

axiom hol_INSERT_UNION :
  ∀ {A : Type} [Nonempty A] (x : A) (s t : Set A), insert x s ∪ t = if x ∈ t then s ∪ t else insert x (s ∪ t)

axiom hol_INSERT_UNION_EQ :
  ∀ {A : Type} [Nonempty A] (x : A) (s t : Set A), insert x s ∪ t = insert x (s ∪ t)

axiom hol_INSERT_INTER :
  ∀ {A : Type} [Nonempty A] (x : A) (s t : Set A), insert x s ∩ t = if x ∈ t then insert x (s ∩ t) else s ∩ t

axiom hol_DISJOINT_INSERT :
  ∀ {A : Type} [Nonempty A] (x : A) (s t : Set A), Disjoint (insert x s) t = (Disjoint s t ∧ x ∉ t)

axiom hol_INSERT_SUBSET :
  ∀ {A : Type} [Nonempty A] (x : A) (s t : Set A), (insert x s ⊆ t) = (x ∈ t ∧ s ⊆ t)

axiom hol_SUBSET_INSERT :
  ∀ {A : Type} [Nonempty A] (x : A) (s : Set A), x ∉ s → ∀ (t : Set A), (s ⊆ insert x t) = (s ⊆ t)

axiom hol_INSERT_DIFF :
  ∀ {A : Type} [Nonempty A] (s t : Set A) (x : A), insert x s \ t = if x ∈ t then s \ t else insert x (s \ t)

axiom hol_INSERT_AC :
  ∀ {A : Type} [Nonempty A] (y x : A) (s : Set A),
    insert x (insert y s) = insert y (insert x s) ∧ insert x (insert x s) = insert x s

axiom hol_INTER_ACI :
  ∀ {A : Type} [Nonempty A] (r p q : Set A),
    p ∩ q = q ∩ p ∧ p ∩ q ∩ r = p ∩ (q ∩ r) ∧ p ∩ (q ∩ r) = q ∩ (p ∩ r) ∧ p ∩ p = p ∧ p ∩ (p ∩ q) = p ∩ q

axiom hol_UNION_ACI :
  ∀ {A : Type} [Nonempty A] (r p q : Set A),
    p ∪ q = q ∪ p ∧ p ∪ q ∪ r = p ∪ (q ∪ r) ∧ p ∪ (q ∪ r) = q ∪ (p ∪ r) ∧ p ∪ p = p ∧ p ∪ (p ∪ q) = p ∪ q

axiom hol_DELETE_NON_ELEMENT :
  ∀ {A : Type} [Nonempty A] (x : A) (s : Set A), (x ∉ s) = (s \ {x} = s)

axiom hol_IN_DELETE_EQ :
  ∀ {A : Type} [Nonempty A] (s : Set A) (x x' : A), ((x ∈ s) = (x' ∈ s)) = ((x ∈ s \ {x'}) = (x' ∈ s \ {x}))

axiom hol_EMPTY_DELETE :
  ∀ {A : Type} [Nonempty A] (x : A), (∅ : Set A) \ {x} = (∅ : Set A)

axiom hol_DELETE_DELETE :
  ∀ {A : Type} [Nonempty A] (x : A) (s : Set A), (s \ {x}) \ {x} = s \ {x}

axiom hol_DELETE_COMM :
  ∀ {A : Type} [Nonempty A] (x y : A) (s : Set A), (s \ {x}) \ {y} = (s \ {y}) \ {x}

axiom hol_DELETE_SUBSET :
  ∀ {A : Type} [Nonempty A] (x : A) (s : Set A), s \ {x} ⊆ s

axiom hol_SUBSET_DELETE :
  ∀ {A : Type} [Nonempty A] (x : A) (s t : Set A), (s ⊆ t \ {x}) = (x ∉ s ∧ s ⊆ t)

axiom hol_SUBSET_INSERT_DELETE :
  ∀ {A : Type} [Nonempty A] (x : A) (s t : Set A), (s ⊆ insert x t) = (s \ {x} ⊆ t)

axiom hol_DIFF_INSERT :
  ∀ {A : Type} [Nonempty A] (s t : Set A) (x : A), s \ insert x t = (s \ {x}) \ t

axiom hol_PSUBSET_INSERT_SUBSET :
  ∀ {A : Type} [Nonempty A] (s t : Set A), (s ⊂ t) = ∃ x ∉ s, insert x s ⊆ t

axiom hol_DELETE_INSERT :
  ∀ {A : Type} [Nonempty A] (x y : A) (s : Set A), insert x s \ {y} = if x = y then s \ {y} else insert x (s \ {y})

axiom hol_INSERT_DELETE :
  ∀ {A : Type} [Nonempty A] (x : A) (s : Set A), x ∈ s → insert x (s \ {x}) = s

axiom hol_DELETE_INTER :
  ∀ {A : Type} [Nonempty A] (s t : Set A) (x : A), s \ {x} ∩ t = (s ∩ t) \ {x}

axiom hol_DISJOINT_DELETE_SYM :
  ∀ {A : Type} [Nonempty A] (s t : Set A) (x : A), Disjoint (s \ {x}) t = Disjoint (t \ {x}) s

axiom hol_UNIONS_0 :
  ∀ {A : Type} [Nonempty A], ⋃₀ (∅ : Set (Set A)) = (∅ : Set A)

axiom hol_UNIONS_1 :
  ∀ {A : Type} [Nonempty A] (s : Set A), ⋃₀ insert s (∅ : Set (Set A)) = s

axiom hol_UNIONS_2 :
  ∀ {A : Type} [Nonempty A] (s t : Set A), ⋃₀ insert s (insert t (∅ : Set (Set A))) = s ∪ t

axiom hol_UNIONS_INSERT :
  ∀ {A : Type} [Nonempty A] (s : Set A) (u : Set (Set A)), ⋃₀ insert s u = s ∪ ⋃₀ u

axiom hol_FORALL_IN_UNIONS :
  ∀ {A : Type} [Nonempty A] (P : Set A) (s : Set (Set A)),
    (∀ x ∈ ⋃₀ s, P x) = ∀ (t : Set A) (x : A), t ∈ s ∧ x ∈ t → P x

axiom hol_EXISTS_IN_UNIONS :
  ∀ {A : Type} [Nonempty A] (P : Set A) (s : Set (Set A)),
    (∃ x ∈ ⋃₀ s, P x) = ∃ (t : Set A) (x : A), t ∈ s ∧ x ∈ t ∧ P x

axiom hol_EMPTY_UNIONS :
  ∀ {A : Type} [Nonempty A] (s : Set (Set A)), (⋃₀ s = (∅ : Set A)) = ∀ t ∈ s, t = (∅ : Set A)

axiom hol_INTER_UNIONS :
  ∀ {A : Type} [Nonempty A],
    (∀ (s : Set (Set A)) (t : Set A),
        ⋃₀ s ∩ t = ⋃₀ {GEN_PVAR_43 : Set A | ∃ (x : Set A), {x' : Set A | x ∈ s ∧ GEN_PVAR_43 = x'} (x ∩ t)}) ∧
      ∀ (s : Set (Set A)) (t : Set A),
        t ∩ ⋃₀ s = ⋃₀ {GEN_PVAR_44 : Set A | ∃ (x : Set A), {x' : Set A | x ∈ s ∧ GEN_PVAR_44 = x'} (t ∩ x)}

axiom hol_UNIONS_SUBSET :
  ∀ {A : Type} [Nonempty A] (f : Set (Set A)) (t : Set A), (⋃₀ f ⊆ t) = ∀ s ∈ f, s ⊆ t

axiom hol_SUBSET_UNIONS :
  ∀ {A : Type} [Nonempty A] (f g : Set (Set A)), f ⊆ g → ⋃₀ f ⊆ ⋃₀ g

axiom hol_UNIONS_UNION :
  ∀ {A : Type} [Nonempty A] (s t : Set (Set A)), ⋃₀ (s ∪ t) = ⋃₀ s ∪ ⋃₀ t

axiom hol_INTERS_UNION :
  ∀ {A : Type} [Nonempty A] (s t : Set (Set A)), ⋂₀ (s ∪ t) = ⋂₀ s ∩ ⋂₀ t

axiom hol_UNIONS_MONO :
  ∀ {A : Type} [Nonempty A] (s t : Set (Set A)), (∀ x ∈ s, ∃ y ∈ t, x ⊆ y) → ⋃₀ s ⊆ ⋃₀ t

axiom hol_UNIONS_MONO_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f g : A → Set B) (s : Set A),
    (∀ x ∈ s, f x ⊆ g x) → ⋃₀ (f '' s) ⊆ ⋃₀ (g '' s)

axiom hol_UNIONS_UNIV :
  ∀ {A : Type} [Nonempty A], ⋃₀ (Set.univ : Set (Set A)) = (Set.univ : Set A)

axiom hol_UNIONS_INSERT_EMPTY :
  ∀ {A : Type} [Nonempty A] (s : Set (Set A)), ⋃₀ insert (∅ : Set A) s = ⋃₀ s

axiom hol_UNIONS_DELETE_EMPTY :
  ∀ {A : Type} [Nonempty A] (s : Set (Set A)), ⋃₀ (s \ {(∅ : Set A)}) = ⋃₀ s

axiom hol_INTERS_0 :
  ∀ {A : Type} [Nonempty A], ⋂₀ (∅ : Set (Set A)) = (Set.univ : Set A)

axiom hol_INTERS_1 :
  ∀ {A : Type} [Nonempty A] (s : Set A), ⋂₀ insert s (∅ : Set (Set A)) = s

axiom hol_INTERS_2 :
  ∀ {A : Type} [Nonempty A] (s t : Set A), ⋂₀ insert s (insert t (∅ : Set (Set A))) = s ∩ t

axiom hol_INTERS_INSERT :
  ∀ {A : Type} [Nonempty A] (s : Set A) (u : Set (Set A)), ⋂₀ insert s u = s ∩ ⋂₀ u

axiom hol_SUBSET_INTERS :
  ∀ {A : Type} [Nonempty A] (s : Set A) (f : Set (Set A)), (s ⊆ ⋂₀ f) = ∀ t ∈ f, s ⊆ t

axiom hol_INTERS_SUBSET :
  ∀ {A : Type} [Nonempty A] (u : Set (Set A)) (s : Set A), (¬u = (∅ : Set (Set A)) ∧ ∀ t ∈ u, t ⊆ s) → ⋂₀ u ⊆ s

axiom hol_INTERS_SUBSET_STRONG :
  ∀ {A : Type} [Nonempty A] (u : Set (Set A)) (s : Set A), (∃ t ∈ u, t ⊆ s) → ⋂₀ u ⊆ s

axiom hol_INTERS_ANTIMONO :
  ∀ {A : Type} [Nonempty A] (f g : Set (Set A)), g ⊆ f → ⋂₀ f ⊆ ⋂₀ g

axiom hol_INTERS_EQ_UNIV :
  ∀ {A : Type} [Nonempty A] (f : Set (Set A)), (⋂₀ f = (Set.univ : Set A)) = ∀ s ∈ f, s = (Set.univ : Set A)

axiom hol_INTERS_ANTIMONO_GEN :
  ∀ {A : Type} [Nonempty A] (s t : Set (Set A)), (∀ y ∈ t, ∃ x ∈ s, x ⊆ y) → ⋂₀ s ⊆ ⋂₀ t

axiom hol_IMAGE_CLAUSES :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (x : A) (f : A → B) (s : Set A),
    f '' (∅ : Set A) = (∅ : Set B) ∧ f '' insert x s = insert (f x) (f '' s)

axiom hol_IMAGE_UNION :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s t : Set A), f '' (s ∪ t) = f '' s ∪ f '' t

axiom hol_IMAGE_ID :
  ∀ {A : Type} [Nonempty A] (s : Set A), (fun (x : A) ↦ x) '' s = s

axiom hol_IMAGE_I :
  ∀ {A : Type} [Nonempty A] (s : Set A), id '' s = s

axiom hol_IMAGE_o :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : B → C) (g : A → B) (s : Set A), f ∘ g '' s = f '' g '' s

axiom hol_IMAGE_SUBSET :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s t : Set A), s ⊆ t → f '' s ⊆ f '' t

axiom hol_IMAGE_INTER_INJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s t : Set A),
    (∀ (x y : A), f x = f y → x = y) → f '' (s ∩ t) = f '' s ∩ f '' t

axiom hol_IMAGE_DIFF_INJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s t : Set A),
    (∀ (x y : A), x ∈ s ∧ y ∈ t ∧ f x = f y → x = y) → f '' (s \ t) = f '' s \ f '' t

axiom hol_IMAGE_DIFF_INJ_ALT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s t : Set A),
    (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) ∧ t ⊆ s → f '' (s \ t) = f '' s \ f '' t

axiom hol_IMAGE_DELETE_INJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A) (a : A),
    (∀ (x : A), x ∈ s ∧ f x = f a → x = a) → f '' (s \ {a}) = f '' s \ {f a}

axiom hol_IMAGE_DELETE_INJ_ALT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A) (a : A),
    (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) ∧ a ∈ s → f '' (s \ {a}) = f '' s \ {f a}

axiom hol_IMAGE_EQ_EMPTY :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A), (f '' s = (∅ : Set B)) = (s = (∅ : Set A))

axiom hol_FORALL_IN_IMAGE_2 :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (P : B → Set B) (s : Set A),
    (∀ (x y : B), x ∈ f '' s ∧ y ∈ f '' s → P x y) = ∀ (x y : A), x ∈ s ∧ y ∈ s → P (f x) (f y)

axiom hol_IMAGE_CONST :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (c : B),
    (fun (x : A) ↦ c) '' s = if s = (∅ : Set A) then (∅ : Set B) else insert c (∅ : Set B)

axiom hol_SIMPLE_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A),
    {GEN_PVAR_45 : B | ∃ (x : A), {x' : B | x ∈ s ∧ GEN_PVAR_45 = x'} (f x)} = f '' s

axiom hol_SIMPLE_IMAGE_GEN :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (P : Set A),
    {GEN_PVAR_46 : B | ∃ (x : A), {x' : B | P x ∧ GEN_PVAR_46 = x'} (f x)} =
      f '' {GEN_PVAR_47 : A | ∃ (x : A), {x' : A | P x ∧ GEN_PVAR_47 = x'} x}

axiom hol_IMAGE_UNIONS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set (Set A)), f '' ⋃₀ s = ⋃₀ (Set.image f '' s)

axiom hol_FUN_IN_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A), ∀ x ∈ s, f x ∈ f '' s

axiom hol_SURJECTIVE_IMAGE_EQ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A) (t : Set B),
    ((∀ y ∈ t, ∃ (x : A), f x = y) ∧ ∀ (x : A), (f x ∈ t) = (x ∈ s)) → f '' s = t

axiom hol_IMAGE_EQ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f g : A → B) (s : Set A), (∀ x ∈ s, f x = g x) → f '' s = g '' s

axiom hol_EMPTY_GSPEC :
  ∀ {A : Type} [Nonempty A], {GEN_PVAR_48 : A | ∃ (x : A), {x' : A | False ∧ GEN_PVAR_48 = x'} x} = (∅ : Set A)

axiom hol_UNIV_GSPEC :
  ∀ {A : Type} [Nonempty A], {GEN_PVAR_49 : A | ∃ (x : A), {x' : A | True ∧ GEN_PVAR_49 = x'} x} = (Set.univ : Set A)

axiom hol_SING_GSPEC :
  ∀ {A : Type} [Nonempty A],
    (∀ (a : A), {GEN_PVAR_50 : A | ∃ (x : A), {x' : A | x = a ∧ GEN_PVAR_50 = x'} x} = insert a (∅ : Set A)) ∧
      ∀ (a : A), {GEN_PVAR_51 : A | ∃ (x : A), {x' : A | a = x ∧ GEN_PVAR_51 = x'} x} = insert a (∅ : Set A)

axiom hol_SING_ALT :
  ∀ {A : Type} [Nonempty A] (s : Set A), (∃ (x : A), s = insert x (∅ : Set A)) = ∃! x : A, x ∈ s

axiom hol_IN_GSPEC :
  ∀ {A : Type} [Nonempty A] (s : Set A), {GEN_PVAR_52 : A | ∃ (x : A), {x' : A | x ∈ s ∧ GEN_PVAR_52 = x'} x} = s

axiom hol_IN_ELIM_PAIR_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B) (a : A) (b : B),
    ((a, b) ∈ {GEN_PVAR_53 : A × B | ∃ (x : A) (y : B), {x' : A × B | P x y ∧ GEN_PVAR_53 = x'} (x, y)}) = P a b

axiom hol_IN_ELIM_TRIPLE_THM :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C],
    (∀ (P : A → B → Set C) (a : A) (b : B) (c : C),
        ((a, b, c) ∈
            {GEN_PVAR_54 : A × B × C |
              ∃ (x : A) (y : B) (z : C), {x' : A × B × C | P x y z ∧ GEN_PVAR_54 = x'} (x, y, z)}) =
          P a b c) ∧
      ∀ (P : A → B → Set C) (a : A) (b : B) (c : C),
        (((a, b), c) ∈
            {GEN_PVAR_55 : (A × B) × C |
              ∃ (x : A) (y : B) (z : C), {x' : (A × B) × C | P x y z ∧ GEN_PVAR_55 = x'} ((x, y), z)}) =
          P a b c

axiom hol_IN_ELIM_QUAD_THM :
  ∀ {A B C D : Type} [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D],
    (∀ (P : A → B → C → Set D) (a : A) (b : B) (c : C) (d : D),
        ((a, b, c, d) ∈
            {GEN_PVAR_56 : A × B × C × D |
              ∃ (w : A) (x : B) (y : C) (z : D), {x' : A × B × C × D | P w x y z ∧ GEN_PVAR_56 = x'} (w, x, y, z)}) =
          P a b c d) ∧
      (∀ (P : A → B → C → Set D) (a : A) (b : B) (c : C) (d : D),
          (((a, b), c, d) ∈
              {GEN_PVAR_57 : (A × B) × C × D |
                ∃ (w : A) (x : B) (y : C) (z : D),
                  {x' : (A × B) × C × D | P w x y z ∧ GEN_PVAR_57 = x'} ((w, x), y, z)}) =
            P a b c d) ∧
        ∀ (P : A → B → C → Set D) (a : A) (b : B) (c : C) (d : D),
          ((((a, b), c), d) ∈
              {GEN_PVAR_58 : ((A × B) × C) × D |
                ∃ (w : A) (x : B) (y : C) (z : D),
                  {x' : ((A × B) × C) × D | P w x y z ∧ GEN_PVAR_58 = x'} (((w, x), y), z)}) =
            P a b c d

axiom hol_SET_PAIR_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (A × B)),
    {GEN_PVAR_59 : A × B | ∃ (p : A × B), {x' : A × B | P p ∧ GEN_PVAR_59 = x'} p} =
      {GEN_PVAR_60 : A × B | ∃ (a : A) (b : B), {x' : A × B | P (a, b) ∧ GEN_PVAR_60 = x'} (a, b)}

axiom hol_SET_PROVE_CASES :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    (P (∅ : Set A) ∧ ∀ (a : A) (s : Set A), a ∉ s → P (insert a s)) → ∀ (s : Set A), P s

axiom hol_UNIONS_SINGS_GEN :
  ∀ {A : Type} [Nonempty A] (P : Set A),
    ⋃₀ {GEN_PVAR_61 : Set A | ∃ (x : A), {x' : Set A | P x ∧ GEN_PVAR_61 = x'} (insert x (∅ : Set A))} =
      {GEN_PVAR_62 : A | ∃ (x : A), {x' : A | P x ∧ GEN_PVAR_62 = x'} x}

axiom hol_UNIONS_SINGS :
  ∀ {A : Type} [Nonempty A] (s : Set A),
    ⋃₀ {GEN_PVAR_63 : Set A | ∃ (x : A), {x' : Set A | x ∈ s ∧ GEN_PVAR_63 = x'} (insert x (∅ : Set A))} = s

axiom hol_IMAGE_INTERS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set (Set A)),
    (¬s = (∅ : Set (Set A)) ∧ ∀ (x y : A), x ∈ ⋃₀ s ∧ y ∈ ⋃₀ s ∧ f x = f y → x = y) → f '' ⋂₀ s = ⋂₀ (Set.image f '' s)

axiom hol_DIFF_INTERS :
  ∀ {A : Type} [Nonempty A] (u : Set A) (s : Set (Set A)),
    u \ ⋂₀ s = ⋃₀ {GEN_PVAR_64 : Set A | ∃ (t : Set A), {x' : Set A | t ∈ s ∧ GEN_PVAR_64 = x'} (u \ t)}

axiom hol_INTERS_UNIONS :
  ∀ {A : Type} [Nonempty A] (s : Set (Set A)),
    ⋂₀ s =
      (Set.univ : Set A) \
        ⋃₀ {GEN_PVAR_65 : Set A | ∃ (t : Set A), {x' : Set A | t ∈ s ∧ GEN_PVAR_65 = x'} ((Set.univ : Set A) \ t)}

axiom hol_UNIONS_INTERS :
  ∀ {A : Type} [Nonempty A] (s : Set (Set A)),
    ⋃₀ s =
      (Set.univ : Set A) \
        ⋂₀ {GEN_PVAR_66 : Set A | ∃ (t : Set A), {x' : Set A | t ∈ s ∧ GEN_PVAR_66 = x'} ((Set.univ : Set A) \ t)}

axiom hol_UNIONS_DIFF :
  ∀ {A : Type} [Nonempty A] (s : Set (Set A)) (t : Set A),
    ⋃₀ s \ t = ⋃₀ {GEN_PVAR_67 : Set A | ∃ (x : Set A), {x' : Set A | x ∈ s ∧ GEN_PVAR_67 = x'} (x \ t)}

axiom hol_DIFF_UNIONS :
  ∀ {A : Type} [Nonempty A] (u : Set A) (s : Set (Set A)),
    u \ ⋃₀ s = u ∩ ⋂₀ {GEN_PVAR_68 : Set A | ∃ (t : Set A), {x' : Set A | t ∈ s ∧ GEN_PVAR_68 = x'} (u \ t)}

axiom hol_DIFF_UNIONS_NONEMPTY :
  ∀ {A : Type} [Nonempty A] (u : Set A) (s : Set (Set A)),
    ¬s = (∅ : Set (Set A)) →
      u \ ⋃₀ s = ⋂₀ {GEN_PVAR_69 : Set A | ∃ (t : Set A), {x' : Set A | t ∈ s ∧ GEN_PVAR_69 = x'} (u \ t)}

axiom hol_INTERS_OVER_UNIONS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → Set (Set B)) (s : Set A),
    ⋂₀ {GEN_PVAR_70 : Set B | ∃ (x : A), {x' : Set B | x ∈ s ∧ GEN_PVAR_70 = x'} (⋃₀ f x)} =
      ⋃₀
        {GEN_PVAR_74 : Set B |
          ∃ (g : A → Set B),
            {x' : Set B | (∀ x ∈ s, g x ∈ f x) ∧ GEN_PVAR_74 = x'}
              (⋂₀ {GEN_PVAR_73 : Set B | ∃ (x : A), {x' : Set B | x ∈ s ∧ GEN_PVAR_73 = x'} (g x)})}

axiom hol_INTER_INTERS :
  ∀ {A : Type} [Nonempty A],
    (∀ (f : Set (Set A)) (s : Set A),
        s ∩ ⋂₀ f =
          if f = (∅ : Set (Set A)) then s
          else ⋂₀ {GEN_PVAR_75 : Set A | ∃ (t : Set A), {x' : Set A | t ∈ f ∧ GEN_PVAR_75 = x'} (s ∩ t)}) ∧
      ∀ (f : Set (Set A)) (s : Set A),
        ⋂₀ f ∩ s =
          if f = (∅ : Set (Set A)) then s
          else ⋂₀ {GEN_PVAR_76 : Set A | ∃ (t : Set A), {x' : Set A | t ∈ f ∧ GEN_PVAR_76 = x'} (t ∩ s)}

axiom hol_UNIONS_OVER_INTERS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → Set (Set B)) (s : Set A),
    ⋃₀ {GEN_PVAR_77 : Set B | ∃ (x : A), {x' : Set B | x ∈ s ∧ GEN_PVAR_77 = x'} (⋂₀ f x)} =
      ⋂₀
        {GEN_PVAR_81 : Set B |
          ∃ (g : A → Set B),
            {x' : Set B | (∀ x ∈ s, g x ∈ f x) ∧ GEN_PVAR_81 = x'}
              (⋃₀ {GEN_PVAR_80 : Set B | ∃ (x : A), {x' : Set B | x ∈ s ∧ GEN_PVAR_80 = x'} (g x)})}

axiom hol_UNIONS_EQ_INTERS :
  ∀ {A : Type} [Nonempty A] (f : Set (Set A)), (⋃₀ f = ⋂₀ f) = ∃ (s : Set A), f = insert s (∅ : Set (Set A))

axiom hol_EXISTS_UNIQUE_UNIONS_INTERS :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    (∃! s : Set A, P s) =
      (⋃₀ {GEN_PVAR_82 : Set A | ∃ (s : Set A), {x' : Set A | P s ∧ GEN_PVAR_82 = x'} s} =
        ⋂₀ {GEN_PVAR_83 : Set A | ∃ (s : Set A), {x' : Set A | P s ∧ GEN_PVAR_83 = x'} s})

axiom hol_IMAGE_INTERS_SUBSET :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (g : Set (Set A)), f '' ⋂₀ g ⊆ ⋂₀ (Set.image f '' g)

axiom hol_IMAGE_INTER_SUBSET :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s t : Set A), f '' (s ∩ t) ⊆ f '' s ∩ f '' t

axiom hol_IMAGE_INTER_SATURATED_GEN :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s t u : Set A),
    {GEN_PVAR_84 : A | ∃ (x : A), {x' : A | (x ∈ u ∧ f x ∈ f '' s) ∧ GEN_PVAR_84 = x'} x} ⊆ s ∧ t ⊆ u ∨
        {GEN_PVAR_85 : A | ∃ (x : A), {x' : A | (x ∈ u ∧ f x ∈ f '' t) ∧ GEN_PVAR_85 = x'} x} ⊆ t ∧ s ⊆ u →
      f '' (s ∩ t) = f '' s ∩ f '' t

axiom hol_IMAGE_INTERS_SATURATED_GEN :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (g : Set (Set A)) (s u : Set A),
    (¬g = (∅ : Set (Set A)) ∧
        (∀ t ∈ g, t ⊆ u) ∧
          ∀ t ∈ g \ {s}, {GEN_PVAR_87 : A | ∃ (x : A), {x' : A | (x ∈ u ∧ f x ∈ f '' t) ∧ GEN_PVAR_87 = x'} x} ⊆ t) →
      f '' ⋂₀ g = ⋂₀ (Set.image f '' g)

axiom hol_IMAGE_INTER_SATURATED :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s t : Set A),
    {GEN_PVAR_88 : A | ∃ (x : A), {x' : A | f x ∈ f '' s ∧ GEN_PVAR_88 = x'} x} ⊆ s ∨
        {GEN_PVAR_89 : A | ∃ (x : A), {x' : A | f x ∈ f '' t ∧ GEN_PVAR_89 = x'} x} ⊆ t →
      f '' (s ∩ t) = f '' s ∩ f '' t

axiom hol_IMAGE_INTERS_SATURATED :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (g : Set (Set A)) (s : Set A),
    (¬g = (∅ : Set (Set A)) ∧
        ∀ t ∈ g \ {s}, {GEN_PVAR_90 : A | ∃ (x : A), {x' : A | f x ∈ f '' t ∧ GEN_PVAR_90 = x'} x} ⊆ t) →
      f '' ⋂₀ g = ⋂₀ (Set.image f '' g)

axiom hol_FINITE_INDUCT_STRONG :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    (P (∅ : Set A) ∧ ∀ (x : A) (s : Set A), P s ∧ x ∉ s ∧ s.Finite → P (insert x s)) → ∀ (s : Set A), s.Finite → P s

axiom hol_INJECTIVE_ON_ALT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set A) (f : A → B),
    (∀ (x y : A), P x ∧ P y ∧ f x = f y → x = y) = ∀ (x y : A), P x ∧ P y → (f x = f y) = (x = y)

axiom hol_INJECTIVE_ALT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (x y : A), f x = f y → x = y) = ∀ (x y : A), (f x = f y) = (x = y)

axiom hol_SURJECTIVE_ON_RIGHT_INVERSE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (f : A → B) (t : Set B),
    (∀ y ∈ t, ∃ x ∈ s, f x = y) = ∃ (g : B → A), ∀ y ∈ t, g y ∈ s ∧ f (g y) = y

axiom hol_INJECTIVE_ON_LEFT_INVERSE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A),
    (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) = ∃ (g : B → A), ∀ x ∈ s, g (f x) = x

axiom hol_BIJECTIVE_ON_LEFT_RIGHT_INVERSE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A) (t : Set B),
    (∀ x ∈ s, f x ∈ t) →
      ((∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) ∧ ∀ y ∈ t, ∃ x ∈ s, f x = y) =
        ∃ (g : B → A), (∀ y ∈ t, g y ∈ s) ∧ (∀ y ∈ t, f (g y) = y) ∧ ∀ x ∈ s, g (f x) = x

axiom hol_SURJECTIVE_RIGHT_INVERSE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (y : B), ∃ (x : A), f x = y) = ∃ (g : B → A), ∀ (y : B), f (g y) = y

axiom hol_INJECTIVE_LEFT_INVERSE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (x y : A), f x = f y → x = y) = ∃ (g : B → A), ∀ (x : A), g (f x) = x

axiom hol_BIJECTIVE_LEFT_RIGHT_INVERSE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    ((∀ (x y : A), f x = f y → x = y) ∧ ∀ (y : B), ∃ (x : A), f x = y) =
      ∃ (g : B → A), (∀ (y : B), f (g y) = y) ∧ ∀ (x : A), g (f x) = x

axiom hol_FUNCTION_FACTORS_LEFT_GEN :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : Set A) (f : A → B) (g : A → C),
    (∀ (x y : A), P x ∧ P y ∧ g x = g y → f x = f y) = ∃ (h : C → B), ∀ (x : A), P x → f x = h (g x)

axiom hol_FUNCTION_FACTORS_LEFT :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : A → B) (g : A → C),
    (∀ (x y : A), g x = g y → f x = f y) = ∃ (h : C → B), f = h ∘ g

axiom hol_FUNCTION_FACTORS_RIGHT_GEN :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : Set A) (f : A → C) (g : B → C),
    (∀ (x : A), P x → ∃ (y : B), g y = f x) = ∃ (h : A → B), ∀ (x : A), P x → f x = g (h x)

axiom hol_FUNCTION_FACTORS_RIGHT :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : A → C) (g : B → C),
    (∀ (x : A), ∃ (y : B), g y = f x) = ∃ (h : A → B), f = g ∘ h

axiom hol_SURJECTIVE_FORALL_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (y : B), ∃ (x : A), f x = y) = ∀ (P : Set B), (∀ (x : A), P (f x)) = ∀ (y : B), P y

axiom hol_SURJECTIVE_EXISTS_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (y : B), ∃ (x : A), f x = y) = ∀ (P : Set B), (∃ (x : A), P (f x)) = ∃ (y : B), P y

axiom hol_SURJECTIVE_IMAGE_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (y : B), ∃ (x : A), f x = y) =
      ∀ (P : Set B),
        f '' {GEN_PVAR_91 : A | ∃ (x : A), {x' : A | P (f x) ∧ GEN_PVAR_91 = x'} x} =
          {GEN_PVAR_92 : B | ∃ (x : B), {x' : B | P x ∧ GEN_PVAR_92 = x'} x}

axiom hol_IMAGE_INJECTIVE_IMAGE_OF_SUBSET :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A),
    ∃ t ⊆ s, f '' s = f '' t ∧ ∀ (x y : A), x ∈ t ∧ y ∈ t ∧ f x = f y → x = y

axiom hol_FINITE_EMPTY :
  ∀ {A : Type} [Nonempty A], (∅ : Set A).Finite

axiom hol_FINITE_SUBSET :
  ∀ {A : Type} [Nonempty A] (s t : Set A), t.Finite ∧ s ⊆ t → s.Finite

axiom hol_FINITE_RESTRICT :
  ∀ {A : Type} [Nonempty A] (s P : Set A),
    s.Finite → {GEN_PVAR_93 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P x) ∧ GEN_PVAR_93 = x'} x}.Finite

axiom hol_FINITE_UNION_IMP :
  ∀ {A : Type} [Nonempty A] (s t : Set A), s.Finite ∧ t.Finite → (s ∪ t).Finite

axiom hol_FINITE_UNION :
  ∀ {A : Type} [Nonempty A] (s t : Set A), (s ∪ t).Finite = (s.Finite ∧ t.Finite)

axiom hol_FINITE_INTER :
  ∀ {A : Type} [Nonempty A] (s t : Set A), s.Finite ∨ t.Finite → (s ∩ t).Finite

axiom hol_FINITE_INSERT :
  ∀ {A : Type} [Nonempty A] (s : Set A) (x : A), (insert x s).Finite = s.Finite

axiom hol_FINITE_SING :
  ∀ {A : Type} [Nonempty A] (a : A), (insert a (∅ : Set A)).Finite

axiom hol_FINITE_DELETE_IMP :
  ∀ {A : Type} [Nonempty A] (s : Set A) (x : A), s.Finite → (s \ {x}).Finite

axiom hol_FINITE_DELETE :
  ∀ {A : Type} [Nonempty A] (s : Set A) (x : A), (s \ {x}).Finite = s.Finite

axiom hol_FINITE_FINITE_UNIONS :
  ∀ {A : Type} [Nonempty A] (s : Set (Set A)), s.Finite → (⋃₀ s).Finite = ∀ t ∈ s, t.Finite

axiom hol_FINITE_IMAGE_EXPAND :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A),
    s.Finite → {GEN_PVAR_96 : B | ∃ (y : B), {x' : B | (∃ x ∈ s, y = f x) ∧ GEN_PVAR_96 = x'} y}.Finite

axiom hol_FINITE_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A), s.Finite → (f '' s).Finite

axiom hol_FINITE_IMAGE_INJ_GENERAL :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (A' : Set B) (s : Set A),
    (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) ∧ A'.Finite →
      {GEN_PVAR_97 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ f x ∈ A') ∧ GEN_PVAR_97 = x'} x}.Finite

axiom hol_FINITE_FINITE_PREIMAGE_GENERAL :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A) (t : Set B),
    (t.Finite ∧ ∀ y ∈ t, {GEN_PVAR_100 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ f x = y) ∧ GEN_PVAR_100 = x'} x}.Finite) →
      {GEN_PVAR_101 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ f x ∈ t) ∧ GEN_PVAR_101 = x'} x}.Finite

axiom hol_FINITE_FINITE_PREIMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (t : Set B),
    (t.Finite ∧ ∀ y ∈ t, {GEN_PVAR_102 : A | ∃ (x : A), {x' : A | f x = y ∧ GEN_PVAR_102 = x'} x}.Finite) →
      {GEN_PVAR_103 : A | ∃ (x : A), {x' : A | f x ∈ t ∧ GEN_PVAR_103 = x'} x}.Finite

axiom hol_FINITE_IMAGE_INJ_EQ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A),
    (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) → (f '' s).Finite = s.Finite

axiom hol_FINITE_IMAGE_INJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (A' : Set B),
    (∀ (x y : A), f x = f y → x = y) ∧ A'.Finite →
      {GEN_PVAR_104 : A | ∃ (x : A), {x' : A | f x ∈ A' ∧ GEN_PVAR_104 = x'} x}.Finite

axiom hol_FINITE_IMAGE_GEN :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : A → B) (g : A → C) (s : Set A) (t : Set B),
    (f '' s ⊆ t ∧ t.Finite ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → g x = g y) → (g '' s).Finite

axiom hol_INFINITE_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A),
    (¬s.Finite ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) → ¬(f '' s).Finite

axiom hol_INFINITE_IMAGE_INJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (x y : A), f x = f y → x = y) → ∀ (s : Set A), ¬s.Finite → ¬(f '' s).Finite

axiom hol_INFINITE_NONEMPTY :
  ∀ {A : Type} [Nonempty A] (s : Set A), ¬s.Finite → ¬s = (∅ : Set A)

axiom hol_INFINITE_DIFF_FINITE :
  ∀ {A : Type} [Nonempty A] (s t : Set A), ¬s.Finite ∧ t.Finite → ¬(s \ t).Finite

axiom hol_SUBSET_IMAGE_INJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set B) (t : Set A),
    (s ⊆ f '' t) = ∃ u ⊆ t, (∀ (x y : A), x ∈ u ∧ y ∈ u → (f x = f y) = (x = y)) ∧ s = f '' u

axiom hol_SUBSET_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set B) (t : Set A), (s ⊆ f '' t) = ∃ u ⊆ t, s = f '' u

axiom hol_EXISTS_SUBSET_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (Set B)) (f : A → B) (s : Set A),
    (∃ t ⊆ f '' s, P t) = ∃ t ⊆ s, P (f '' t)

axiom hol_FORALL_SUBSET_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (Set B)) (f : A → B) (s : Set A),
    (∀ t ⊆ f '' s, P t) = ∀ t ⊆ s, P (f '' t)

axiom hol_EXISTS_SUBSET_IMAGE_INJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (Set B)) (f : A → B) (s : Set A),
    (∃ t ⊆ f '' s, P t) = ∃ t ⊆ s, (∀ (x y : A), x ∈ t ∧ y ∈ t → (f x = f y) = (x = y)) ∧ P (f '' t)

axiom hol_FORALL_SUBSET_IMAGE_INJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (Set B)) (f : A → B) (s : Set A),
    (∀ t ⊆ f '' s, P t) = ∀ (t : Set A), (t ⊆ s ∧ ∀ (x y : A), x ∈ t ∧ y ∈ t → (f x = f y) = (x = y)) → P (f '' t)

axiom hol_EXISTS_FINITE_SUBSET_IMAGE_INJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (Set B)) (f : A → B) (s : Set A),
    (∃ (t : Set B), t.Finite ∧ t ⊆ f '' s ∧ P t) =
      ∃ (t : Set A), t.Finite ∧ t ⊆ s ∧ (∀ (x y : A), x ∈ t ∧ y ∈ t → (f x = f y) = (x = y)) ∧ P (f '' t)

axiom hol_FORALL_FINITE_SUBSET_IMAGE_INJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (Set B)) (f : A → B) (s : Set A),
    (∀ (t : Set B), t.Finite ∧ t ⊆ f '' s → P t) =
      ∀ (t : Set A), (t.Finite ∧ t ⊆ s ∧ ∀ (x y : A), x ∈ t ∧ y ∈ t → (f x = f y) = (x = y)) → P (f '' t)

axiom hol_EXISTS_FINITE_SUBSET_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (Set B)) (f : A → B) (s : Set A),
    (∃ (t : Set B), t.Finite ∧ t ⊆ f '' s ∧ P t) = ∃ (t : Set A), t.Finite ∧ t ⊆ s ∧ P (f '' t)

axiom hol_FORALL_FINITE_SUBSET_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (Set B)) (f : A → B) (s : Set A),
    (∀ (t : Set B), t.Finite ∧ t ⊆ f '' s → P t) = ∀ (t : Set A), t.Finite ∧ t ⊆ s → P (f '' t)

axiom hol_FINITE_SUBSET_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A) (t : Set B),
    (t.Finite ∧ t ⊆ f '' s) = ∃ (s' : Set A), s'.Finite ∧ s' ⊆ s ∧ t = f '' s'

axiom hol_FINITE_SUBSET_IMAGE_IMP :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A) (t : Set B),
    t.Finite ∧ t ⊆ f '' s → ∃ (s' : Set A), s'.Finite ∧ s' ⊆ s ∧ t ⊆ f '' s'

axiom hol_FINITE_IMAGE_EQ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A),
    (f '' s).Finite = ∃ (t : Set A), t.Finite ∧ t ⊆ s ∧ f '' s = f '' t

axiom hol_FINITE_IMAGE_EQ_INJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A),
    (f '' s).Finite =
      ∃ (t : Set A), t.Finite ∧ t ⊆ s ∧ f '' s = f '' t ∧ ∀ (x y : A), x ∈ t ∧ y ∈ t → (f x = f y) = (x = y)

axiom hol_FINITE_DIFF :
  ∀ {A : Type} [Nonempty A] (s t : Set A), s.Finite → (s \ t).Finite

axiom hol_INFINITE_SUPERSET :
  ∀ {A : Type} [Nonempty A] (s t : Set A), ¬s.Finite ∧ s ⊆ t → ¬t.Finite

axiom hol_FINITE_TRANSITIVITY_CHAIN :
  ∀ {A : Type} [Nonempty A] (R' : A → Set A) (s : Set A),
    (s.Finite ∧ (∀ (x : A), ¬R' x x) ∧ (∀ (x y z : A), R' x y ∧ R' y z → R' x z) ∧ ∀ x ∈ s, ∃ y ∈ s, R' x y) →
      s = (∅ : Set A)

axiom hol_UNIONS_MAXIMAL_SETS :
  ∀ {A : Type} [Nonempty A] (f : Set (Set A)),
    f.Finite →
      ⋃₀ {GEN_PVAR_106 : Set A | ∃ (t : Set A), {x' : Set A | (t ∈ f ∧ ∀ u ∈ f, ¬t ⊂ u) ∧ GEN_PVAR_106 = x'} t} = ⋃₀ f

axiom hol_FINITE_SUBSET_UNIONS :
  ∀ {A : Type} [Nonempty A] (f : Set (Set A)) (s : Set A),
    s.Finite ∧ s ⊆ ⋃₀ f → ∃ (f' : Set (Set A)), f'.Finite ∧ f' ⊆ f ∧ s ⊆ ⋃₀ f'

axiom hol_UNIONS_IN_CHAIN :
  ∀ {A : Type} [Nonempty A] (f : Set (Set A)),
    (f.Finite ∧ ¬f = (∅ : Set (Set A)) ∧ ∀ (s t : Set A), s ∈ f ∧ t ∈ f → s ⊆ t ∨ t ⊆ s) → ⋃₀ f ∈ f

axiom hol_INTERS_IN_CHAIN :
  ∀ {A : Type} [Nonempty A] (f : Set (Set A)),
    (f.Finite ∧ ¬f = (∅ : Set (Set A)) ∧ ∀ (s t : Set A), s ∈ f ∧ t ∈ f → s ⊆ t ∨ t ⊆ s) → ⋂₀ f ∈ f

axiom hol_FINITE_SUBSET_UNIONS_DIRECTED_EQ :
  ∀ {A : Type} [Nonempty A] (f : Set (Set A)) (s : Set A),
    ¬f = (∅ : Set (Set A)) ∧ (∀ (t u : Set A), t ∈ f ∧ u ∈ f → ∃ v ∈ f, t ⊆ v ∧ u ⊆ v) ∧ s.Finite →
      (s ⊆ ⋃₀ f) = ∃ t ∈ f, s ⊆ t

axiom hol_FINITE_SUBSET_UNIONS_CHAIN :
  ∀ {A : Type} [Nonempty A] (f : Set (Set A)) (s : Set A),
    (s.Finite ∧ s ⊆ ⋃₀ f ∧ ¬f = (∅ : Set (Set A)) ∧ ∀ (t u : Set A), t ∈ f ∧ u ∈ f → t ⊆ u ∨ u ⊆ t) → ∃ t ∈ f, s ⊆ t

axiom hol_FINREC :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (b : B) (s : Set A) (n : ℕ) (a : B) (f : A → B → B),
    FINREC f b s a (0 : ℕ) = (s = (∅ : Set A) ∧ a = b) ∧
      FINREC f b s a (n + (1 : ℕ)) = ∃ (x : A) (c : B), x ∈ s ∧ FINREC f b (s \ {x}) c n ∧ a = f x c

axiom hol_FINREC_1_LEMMA :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B → B) (b : B) (s : Set A) (a : B),
    FINREC f b s a ((0 : ℕ) + (1 : ℕ)) = ∃ (x : A), s = insert x (∅ : Set A) ∧ a = f x b

axiom hol_FINREC_SUC_LEMMA :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B → B) (b : B),
    (∀ (x y : A) (s : B), ¬x = y → f x (f y s) = f y (f x s)) →
      ∀ (n : ℕ) (s : Set A) (z : B),
        FINREC f b s z (n + (1 : ℕ)) → ∀ x ∈ s, ∃ (w : B), FINREC f b (s \ {x}) w n ∧ z = f x w

axiom hol_FINREC_UNIQUE_LEMMA :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B → B) (b : B),
    (∀ (x y : A) (s : B), ¬x = y → f x (f y s) = f y (f x s)) →
      ∀ (n1 n2 : ℕ) (s : Set A) (a1 a2 : B), FINREC f b s a1 n1 ∧ FINREC f b s a2 n2 → a1 = a2 ∧ n1 = n2

axiom hol_FINREC_EXISTS_LEMMA :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B → B) (b : B) (s : Set A),
    s.Finite → ∃ (a : B) (n : ℕ), FINREC f b s a n

axiom hol_FINREC_FUN_LEMMA :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : Set A) (R' : A → B → Set C),
    ((∀ (s : A), P s → ∃ (a : B) (n : C), R' s a n) ∧
        ∀ (n1 n2 : C) (s : A) (a1 a2 : B), R' s a1 n1 ∧ R' s a2 n2 → a1 = a2 ∧ n1 = n2) →
      ∃ (f : A → B), ∀ (s : A) (a : B), P s → (∃ (n : C), R' s a n) = (f s = a)

axiom hol_FINREC_FUN :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B → B) (b : B),
    (∀ (x y : A) (s : B), ¬x = y → f x (f y s) = f y (f x s)) →
      ∃ (g : Set A → B), g (∅ : Set A) = b ∧ ∀ (s : Set A) (x : A), s.Finite ∧ x ∈ s → g s = f x (g (s \ {x}))

axiom hol_SET_RECURSION_LEMMA :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B → B) (b : B),
    (∀ (x y : A) (s : B), ¬x = y → f x (f y s) = f y (f x s)) →
      ∃ (g : Set A → B),
        g (∅ : Set A) = b ∧ ∀ (x : A) (s : Set A), s.Finite → g (insert x s) = if x ∈ s then g s else f x (g s)

axiom hol_ITSET :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (b : B) (f : A → B → B) (s : Set A),
    ITSET f s b =
      Classical.epsilon
        (fun (g : Set A → B) ↦
          g (∅ : Set A) = b ∧ ∀ (x : A) (s' : Set A), s'.Finite → g (insert x s') = if x ∈ s' then g s' else f x (g s'))
        s

axiom hol_FINITE_RECURSION :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B → B) (b : B),
    (∀ (x y : A) (s : B), ¬x = y → f x (f y s) = f y (f x s)) →
      ITSET f (∅ : Set A) b = b ∧
        ∀ (x : A) (s : Set A), s.Finite → ITSET f (insert x s) b = if x ∈ s then ITSET f s b else f x (ITSET f s b)

axiom hol_FINITE_RECURSION_DELETE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B → B) (b : B),
    (∀ (x y : A) (s : B), ¬x = y → f x (f y s) = f y (f x s)) →
      ITSET f (∅ : Set A) b = b ∧
        ∀ (x : A) (s : Set A), s.Finite → ITSET f s b = if x ∈ s then f x (ITSET f (s \ {x}) b) else ITSET f (s \ {x}) b

axiom hol_ITSET_EQ :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f g : A → B → B) (b : B),
    (s.Finite ∧
        (∀ x ∈ s, f x = g x) ∧
          (∀ (x y : A) (s' : B), ¬x = y → f x (f y s') = f y (f x s')) ∧
            ∀ (x y : A) (s' : B), ¬x = y → g x (g y s') = g y (g x s')) →
      ITSET f s b = ITSET g s b

axiom hol_CARD :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A), CARD s = ITSET (fun (x : A) (n : ℕ) ↦ n + (1 : ℕ)) s (0 : ℕ)

axiom hol_CARD_CLAUSES :
  ∀ {A : Type} [inst : Nonempty A],
    CARD (∅ : Set A) = (0 : ℕ) ∧
      ∀ (x : A) (s : Set A), s.Finite → CARD (insert x s) = if x ∈ s then CARD s else CARD s + (1 : ℕ)

axiom hol_CARD_UNION :
  ∀ {A : Type} [inst : Nonempty A] (s t : Set A),
    s.Finite ∧ t.Finite ∧ s ∩ t = (∅ : Set A) → CARD (s ∪ t) = CARD s + CARD t

axiom hol_CARD_DELETE :
  ∀ {A : Type} [inst : Nonempty A] (x : A) (s : Set A),
    s.Finite → CARD (s \ {x}) = if x ∈ s then CARD s - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) else CARD s

axiom hol_CARD_UNION_EQ :
  ∀ {A : Type} [inst : Nonempty A] (s t u : Set A),
    u.Finite ∧ s ∩ t = (∅ : Set A) ∧ s ∪ t = u → CARD s + CARD t = CARD u

axiom hol_CARD_DIFF :
  ∀ {A : Type} [inst : Nonempty A] (s t : Set A), s.Finite ∧ t ⊆ s → CARD (s \ t) = CARD s - CARD t

axiom hol_CARD_EQ_0 :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A), s.Finite → (CARD s = (0 : ℕ)) = (s = (∅ : Set A))

axiom hol_CARD_SING :
  ∀ {A : Type} [inst : Nonempty A] (a : A), CARD (insert a (∅ : Set A)) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_FINITE_INDUCT_DELETE :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    (P (∅ : Set A) ∧ ∀ (s : Set A), s.Finite ∧ ¬s = (∅ : Set A) → ∃ x ∈ s, P (s \ {x}) → P s) →
      ∀ (s : Set A), s.Finite → P s

axiom hol_HAS_SIZE :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A) (n : ℕ), (s.Finite ∧ s.ncard = n) = (s.Finite ∧ CARD s = n)

axiom hol_HAS_SIZE_CARD :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A) (n : ℕ), s.Finite ∧ s.ncard = n → CARD s = n

axiom hol_HAS_SIZE_0 :
  ∀ {A : Type} [Nonempty A] (s : Set A), (s.Finite ∧ s.ncard = (0 : ℕ)) = (s = (∅ : Set A))

axiom hol_HAS_SIZE_SUC :
  ∀ {A : Type} [Nonempty A] (s : Set A) (n : ℕ),
    (s.Finite ∧ s.ncard = n + (1 : ℕ)) = (¬s = (∅ : Set A) ∧ ∀ a ∈ s, (s \ {a}).Finite ∧ (s \ {a}).ncard = n)

axiom hol_HAS_SIZE_UNION :
  ∀ {A : Type} [Nonempty A] (s t : Set A) (m n : ℕ),
    (s.Finite ∧ s.ncard = m) ∧ (t.Finite ∧ t.ncard = n) ∧ Disjoint s t → (s ∪ t).Finite ∧ (s ∪ t).ncard = m + n

axiom hol_HAS_SIZE_DIFF :
  ∀ {A : Type} [Nonempty A] (s t : Set A) (m n : ℕ),
    (s.Finite ∧ s.ncard = m) ∧ (t.Finite ∧ t.ncard = n) ∧ t ⊆ s → (s \ t).Finite ∧ (s \ t).ncard = m - n

axiom hol_HAS_SIZE_UNIONS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : A → Set B) (m n : ℕ),
    ((s.Finite ∧ s.ncard = m) ∧
        (∀ x ∈ s, (t x).Finite ∧ (t x).ncard = n) ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → Disjoint (t x) (t y)) →
      (⋃₀ {GEN_PVAR_109 : Set B | ∃ (x : A), {x' : Set B | x ∈ s ∧ GEN_PVAR_109 = x'} (t x)}).Finite ∧
        (⋃₀ {GEN_PVAR_109 : Set B | ∃ (x : A), {x' : Set B | x ∈ s ∧ GEN_PVAR_109 = x'} (t x)}).ncard = m * n

axiom hol_FINITE_HAS_SIZE :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A), s.Finite = (s.Finite ∧ s.ncard = CARD s)

axiom hol_HAS_SIZE_CLAUSES :
  ∀ {A : Type} [Nonempty A] (n : ℕ) (s : Set A),
    (s.Finite ∧ s.ncard = (0 : ℕ)) = (s = (∅ : Set A)) ∧
      (s.Finite ∧ s.ncard = n + (1 : ℕ)) = ∃ (a : A) (t : Set A), (t.Finite ∧ t.ncard = n) ∧ a ∉ t ∧ s = insert a t

axiom hol_CARD_SUBSET_EQ :
  ∀ {A : Type} [inst : Nonempty A] (a b : Set A), b.Finite ∧ a ⊆ b ∧ CARD a = CARD b → a = b

axiom hol_CARD_SUBSET :
  ∀ {A : Type} [inst : Nonempty A] (a b : Set A), a ⊆ b ∧ b.Finite → CARD a ≤ CARD b

axiom hol_CARD_SUBSET_LE :
  ∀ {A : Type} [inst : Nonempty A] (a b : Set A), b.Finite ∧ a ⊆ b ∧ CARD b ≤ CARD a → a = b

axiom hol_SUBSET_CARD_EQ :
  ∀ {A : Type} [inst : Nonempty A] (s t : Set A), t.Finite ∧ s ⊆ t → (CARD s = CARD t) = (s = t)

axiom hol_FINITE_CARD_LE_SUBSET :
  ∀ {A : Type} [inst : Nonempty A] (s t : Set A) (n : ℕ), s ⊆ t ∧ t.Finite ∧ CARD t ≤ n → s.Finite ∧ CARD s ≤ n

axiom hol_CARD_PSUBSET :
  ∀ {A : Type} [inst : Nonempty A] (a b : Set A), a ⊂ b ∧ b.Finite → CARD a < CARD b

axiom hol_CARD_PSUBSET_IMP :
  ∀ {A : Type} [inst : Nonempty A] (a b : Set A), a ⊆ b ∧ ¬CARD a = CARD b → a ⊂ b

axiom hol_CARD_PSUBSET_EQ :
  ∀ {A : Type} [inst : Nonempty A] (a b : Set A), b.Finite ∧ a ⊆ b → (a ⊂ b) = (CARD a < CARD b)

axiom hol_CARD_UNION_LE :
  ∀ {A : Type} [inst : Nonempty A] (s t : Set A), s.Finite ∧ t.Finite → CARD (s ∪ t) ≤ CARD s + CARD t

axiom hol_FINITE_CARD_LE_UNION :
  ∀ {A : Type} [inst : Nonempty A] (s t : Set A) (m n : ℕ),
    (s.Finite ∧ CARD s ≤ m) ∧ t.Finite ∧ CARD t ≤ n → (s ∪ t).Finite ∧ CARD (s ∪ t) ≤ m + n

axiom hol_CARD_UNIONS_LE :
  ∀ {A B : Type} [Nonempty A] [inst : Nonempty B] (s : Set A) (t : A → Set B) (m n : ℕ),
    ((s.Finite ∧ s.ncard = m) ∧ ∀ x ∈ s, (t x).Finite ∧ CARD (t x) ≤ n) →
      CARD (⋃₀ {GEN_PVAR_115 : Set B | ∃ (x : A), {x' : Set B | x ∈ s ∧ GEN_PVAR_115 = x'} (t x)}) ≤ m * n

axiom hol_CARD_UNION_GEN :
  ∀ {A : Type} [inst : Nonempty A] (s t : Set A), s.Finite ∧ t.Finite → CARD (s ∪ t) = CARD s + CARD t - CARD (s ∩ t)

axiom hol_CARD_UNION_OVERLAP_EQ :
  ∀ {A : Type} [inst : Nonempty A] (s t : Set A),
    s.Finite ∧ t.Finite → (CARD (s ∪ t) = CARD s + CARD t) = (s ∩ t = (∅ : Set A))

axiom hol_CARD_UNION_OVERLAP :
  ∀ {A : Type} [inst : Nonempty A] (s t : Set A),
    s.Finite ∧ t.Finite ∧ CARD (s ∪ t) < CARD s + CARD t → ¬s ∩ t = (∅ : Set A)

axiom hol_CARD_IMAGE_INJ :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B) (s : Set A),
    (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) ∧ s.Finite → CARD (f '' s) = CARD s

axiom hol_HAS_SIZE_IMAGE_INJ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A) (n : ℕ),
    (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) ∧ s.Finite ∧ s.ncard = n → (f '' s).Finite ∧ (f '' s).ncard = n

axiom hol_CARD_IMAGE_LE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B) (s : Set A), s.Finite → CARD (f '' s) ≤ CARD s

axiom hol_FINITE_CARD_LE_IMAGE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B) (s : Set A) (n : ℕ),
    s.Finite ∧ CARD s ≤ n → (f '' s).Finite ∧ CARD (f '' s) ≤ n

axiom hol_CARD_IMAGE_INJ_EQ :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B) (s : Set A) (t : Set B),
    (s.Finite ∧ (∀ x ∈ s, f x ∈ t) ∧ ∀ y ∈ t, ∃! x : A, x ∈ s ∧ f x = y) → CARD t = CARD s

axiom hol_CARD_SUBSET_IMAGE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B) (s : Set B) (t : Set A),
    t.Finite ∧ s ⊆ f '' t → CARD s ≤ CARD t

axiom hol_HAS_SIZE_IMAGE_INJ_EQ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A) (n : ℕ),
    (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) → ((f '' s).Finite ∧ (f '' s).ncard = n) = (s.Finite ∧ s.ncard = n)

axiom hol_CARD_IMAGE_EQ_INJ :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B) (s : Set A),
    s.Finite → (CARD (f '' s) = CARD s) = ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y

axiom hol_EXISTS_SMALL_SUBSET_IMAGE_INJ :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : Set (Set B)) (f : A → B) (s : Set A) (n : ℕ),
    (∃ (t : Set B), t.Finite ∧ CARD t < n ∧ t ⊆ f '' s ∧ P t) =
      ∃ (t : Set A), t.Finite ∧ CARD t < n ∧ t ⊆ s ∧ (∀ (x y : A), x ∈ t ∧ y ∈ t → (f x = f y) = (x = y)) ∧ P (f '' t)

axiom hol_FORALL_SMALL_SUBSET_IMAGE_INJ :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : Set (Set B)) (f : A → B) (s : Set A) (n : ℕ),
    (∀ (t : Set B), t.Finite ∧ CARD t < n ∧ t ⊆ f '' s → P t) =
      ∀ (t : Set A), (t.Finite ∧ CARD t < n ∧ t ⊆ s ∧ ∀ (x y : A), x ∈ t ∧ y ∈ t → (f x = f y) = (x = y)) → P (f '' t)

axiom hol_EXISTS_SMALL_SUBSET_IMAGE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : Set (Set B)) (f : A → B) (s : Set A) (n : ℕ),
    (∃ (t : Set B), t.Finite ∧ CARD t < n ∧ t ⊆ f '' s ∧ P t) =
      ∃ (t : Set A), t.Finite ∧ CARD t < n ∧ t ⊆ s ∧ P (f '' t)

axiom hol_FORALL_SMALL_SUBSET_IMAGE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : Set (Set B)) (f : A → B) (s : Set A) (n : ℕ),
    (∀ (t : Set B), t.Finite ∧ CARD t < n ∧ t ⊆ f '' s → P t) =
      ∀ (t : Set A), t.Finite ∧ CARD t < n ∧ t ⊆ s → P (f '' t)

axiom hol_CARD_IMAGE_LE2 :
  ∀ {A B C : Type} [Nonempty A] [inst : Nonempty B] [inst_1 : Nonempty C] (f : A → B) (g : A → C) (s : Set A),
    (s.Finite ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ g x = g y → f x = f y) → CARD (f '' s) ≤ CARD (g '' s)

axiom hol_CARD_IMAGE_LT2 :
  ∀ {A B C : Type} [Nonempty A] [inst : Nonempty B] [inst_1 : Nonempty C] (f : A → B) (g : A → C) (s : Set A),
    (s.Finite ∧
        (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ g x = g y → f x = f y) ∧ ¬∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → g x = g y) →
      CARD (f '' s) < CARD (g '' s)

axiom hol_CHOOSE_SUBSET_STRONG :
  ∀ {A : Type} [inst : Nonempty A] (n : ℕ) (s : Set A), (s.Finite → n ≤ CARD s) → ∃ t ⊆ s, t.Finite ∧ t.ncard = n

axiom hol_CHOOSE_SUBSET_EQ :
  ∀ {A : Type} [inst : Nonempty A] (n : ℕ) (s : Set A), (s.Finite → n ≤ CARD s) = ∃ t ⊆ s, t.Finite ∧ t.ncard = n

axiom hol_CHOOSE_SUBSET :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A), s.Finite → ∀ n ≤ CARD s, ∃ t ⊆ s, t.Finite ∧ t.ncard = n

axiom hol_CHOOSE_SUBSET_BETWEEN :
  ∀ {A : Type} [inst : Nonempty A] (n : ℕ) (s u : Set A),
    s ⊆ u ∧ s.Finite ∧ CARD s ≤ n ∧ (u.Finite → n ≤ CARD u) → ∃ (t : Set A), s ⊆ t ∧ t ⊆ u ∧ t.Finite ∧ t.ncard = n

axiom hol_CARD_LE_UNIONS_CHAIN :
  ∀ {A : Type} [inst : Nonempty A] (f : Set (Set A)) (n : ℕ),
    ((∀ (t u : Set A), t ∈ f ∧ u ∈ f → t ⊆ u ∨ u ⊆ t) ∧ ∀ t ∈ f, t.Finite ∧ CARD t ≤ n) →
      (⋃₀ f).Finite ∧ CARD (⋃₀ f) ≤ n

axiom hol_CARD_LE_1 :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A),
    (s.Finite ∧ CARD s ≤ (0 : ℕ) + (0 : ℕ) + (1 : ℕ)) = ∃ (a : A), s ⊆ insert a (∅ : Set A)

axiom hol_INVOLUTION_EVEN_NOFIXPOINTS :
  ∀ {A : Type} [inst : Nonempty A] (f : A → A) (s : Set A),
    (s.Finite ∧ ∀ x ∈ s, f x ∈ s ∧ ¬f x = x ∧ f (f x) = x) → Even (CARD s)

axiom hol_INVOLUTION_EVEN_FIXPOINTS :
  ∀ {A : Type} [inst : Nonempty A] (f : A → A) (s : Set A),
    (s.Finite ∧ ∀ x ∈ s, f x ∈ s ∧ f (f x) = x) →
      Even (CARD {GEN_PVAR_120 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ f x = x) ∧ GEN_PVAR_120 = x'} x}) = Even (CARD s)

axiom hol_HAS_SIZE_PRODUCT_DEPENDENT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (m : ℕ) (t : A → Set B) (n : ℕ),
    ((s.Finite ∧ s.ncard = m) ∧ ∀ x ∈ s, (t x).Finite ∧ (t x).ncard = n) →
      {GEN_PVAR_123 : A × B | ∃ (x : A) (y : B), {x' : A × B | (x ∈ s ∧ y ∈ t x) ∧ GEN_PVAR_123 = x'} (x, y)}.Finite ∧
        {GEN_PVAR_123 : A × B | ∃ (x : A) (y : B), {x' : A × B | (x ∈ s ∧ y ∈ t x) ∧ GEN_PVAR_123 = x'} (x, y)}.ncard =
          m * n

axiom hol_FINITE_PRODUCT_DEPENDENT :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : A → B → C) (s : Set A) (t : A → Set B),
    (s.Finite ∧ ∀ x ∈ s, (t x).Finite) →
      {GEN_PVAR_128 : C | ∃ (x : A) (y : B), {x' : C | (x ∈ s ∧ y ∈ t x) ∧ GEN_PVAR_128 = x'} (f x y)}.Finite

axiom hol_FINITE_PRODUCT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B),
    s.Finite ∧ t.Finite →
      {GEN_PVAR_129 : A × B | ∃ (x : A) (y : B), {x' : A × B | (x ∈ s ∧ y ∈ t) ∧ GEN_PVAR_129 = x'} (x, y)}.Finite

axiom hol_CARD_PRODUCT :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (t : Set B),
    s.Finite ∧ t.Finite →
      CARD {GEN_PVAR_130 : A × B | ∃ (x : A) (y : B), {x' : A × B | (x ∈ s ∧ y ∈ t) ∧ GEN_PVAR_130 = x'} (x, y)} =
        CARD s * CARD t

axiom hol_HAS_SIZE_PRODUCT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (m : ℕ) (t : Set B) (n : ℕ),
    (s.Finite ∧ s.ncard = m) ∧ t.Finite ∧ t.ncard = n →
      {GEN_PVAR_131 : A × B | ∃ (x : A) (y : B), {x' : A × B | (x ∈ s ∧ y ∈ t) ∧ GEN_PVAR_131 = x'} (x, y)}.Finite ∧
        {GEN_PVAR_131 : A × B | ∃ (x : A) (y : B), {x' : A × B | (x ∈ s ∧ y ∈ t) ∧ GEN_PVAR_131 = x'} (x, y)}.ncard =
          m * n

axiom hol_CROSS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B),
    s.prod t = {GEN_PVAR_132 : A × B | ∃ (x : A) (y : B), {x' : A × B | (x ∈ s ∧ y ∈ t) ∧ GEN_PVAR_132 = x'} (x, y)}

axiom hol_IN_CROSS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (x : A) (y : B) (s : Set A) (t : Set B),
    ((x, y) ∈ s.prod t) = (x ∈ s ∧ y ∈ t)

axiom hol_HAS_SIZE_CROSS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B) (m n : ℕ),
    (s.Finite ∧ s.ncard = m) ∧ t.Finite ∧ t.ncard = n → (s.prod t).Finite ∧ (s.prod t).ncard = m * n

axiom hol_FINITE_CROSS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B), s.Finite ∧ t.Finite → (s.prod t).Finite

axiom hol_CARD_CROSS :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (t : Set B),
    s.Finite ∧ t.Finite → CARD (s.prod t) = CARD s * CARD t

axiom hol_CROSS_EQ_EMPTY :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B),
    (s.prod t = (∅ : Set (A × B))) = (s = (∅ : Set A) ∨ t = (∅ : Set B))

axiom hol_CROSS_EMPTY :
  ∀ {_98772 _98785 A B : Type} [Nonempty _98772] [Nonempty _98785] [Nonempty A] [Nonempty B],
    (∀ (s : Set A), s.prod (∅ : Set _98772) = (∅ : Set (A × _98772))) ∧
      ∀ (t : Set B), (∅ : Set _98785).prod t = (∅ : Set (_98785 × B))

axiom hol_CROSS_SING :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (x : A) (y : B),
    (insert x (∅ : Set A)).prod (insert y (∅ : Set B)) = insert (x, y) (∅ : Set (A × B))

axiom hol_CROSS_UNIV :
  ∀ {A B : Type} [Nonempty A] [Nonempty B], (Set.univ : Set A).prod (Set.univ : Set B) = (Set.univ : Set (A × B))

axiom hol_FINITE_CROSS_EQ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B),
    (s.prod t).Finite = (s = (∅ : Set A) ∨ t = (∅ : Set B) ∨ s.Finite ∧ t.Finite)

axiom hol_INFINITE_CROSS_EQ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B),
    (¬(s.prod t).Finite) = (¬s = (∅ : Set A) ∧ ¬t.Finite ∨ ¬s.Finite ∧ ¬t = (∅ : Set B))

axiom hol_FINITE_CROSS_UNIV :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (Set.univ : Set (A × B)).Finite = ((Set.univ : Set A).Finite ∧ (Set.univ : Set B).Finite)

axiom hol_INFINITE_CROSS_UNIV :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (¬(Set.univ : Set (A × B)).Finite) = (¬(Set.univ : Set A).Finite ∨ ¬(Set.univ : Set B).Finite)

axiom hol_FINITE_UNIV_PAIR :
  ∀ {A : Type} [Nonempty A], (Set.univ : Set (A × A)).Finite = (Set.univ : Set A).Finite

axiom hol_INFINITE_UNIV_PAIR :
  ∀ {A : Type} [Nonempty A], (¬(Set.univ : Set (A × A)).Finite) = ¬(Set.univ : Set A).Finite

axiom hol_FORALL_IN_CROSS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (A × B)) (s : Set A) (t : Set B),
    (∀ z ∈ s.prod t, P z) = ∀ (x : A) (y : B), x ∈ s ∧ y ∈ t → P (x, y)

axiom hol_EXISTS_IN_CROSS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (A × B)) (s : Set A) (t : Set B),
    (∃ z ∈ s.prod t, P z) = ∃ (x : A) (y : B), x ∈ s ∧ y ∈ t ∧ P (x, y)

axiom hol_SUBSET_CROSS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B) (s' : Set A) (t' : Set B),
    (s.prod t ⊆ s'.prod t') = (s = (∅ : Set A) ∨ t = (∅ : Set B) ∨ s ⊆ s' ∧ t ⊆ t')

axiom hol_CROSS_MONO :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B) (s' : Set A) (t' : Set B),
    s ⊆ s' ∧ t ⊆ t' → s.prod t ⊆ s'.prod t'

axiom hol_CROSS_EQ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s s' : Set A) (t t' : Set B),
    (s.prod t = s'.prod t') =
      ((s = (∅ : Set A) ∨ t = (∅ : Set B)) ∧ (s' = (∅ : Set A) ∨ t' = (∅ : Set B)) ∨ s = s' ∧ t = t')

axiom hol_IMAGE_FST_CROSS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B),
    Prod.fst '' s.prod t = if t = (∅ : Set B) then (∅ : Set A) else s

axiom hol_IMAGE_SND_CROSS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B),
    Prod.snd '' s.prod t = if s = (∅ : Set A) then (∅ : Set B) else t

axiom hol_IMAGE_PAIRED_CROSS :
  ∀ {A B C D : Type} [Nonempty A] [inst : Nonempty B] [Nonempty C] [inst_2 : Nonempty D] (f : A → B) (g : C → D)
    (s : Set A) (t : Set C),
    (Classical.epsilon fun (f' : A × C → B × D) ↦ ∀ (x : A) (y : C), f' (x, y) = (f x, g y)) '' s.prod t =
      (f '' s).prod (g '' t)

axiom hol_CROSS_INTER :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (∀ (s : Set A) (t u : Set B), s.prod (t ∩ u) = s.prod t ∩ s.prod u) ∧
      ∀ (s t : Set A) (u : Set B), (s ∩ t).prod u = s.prod u ∩ t.prod u

axiom hol_CROSS_UNION :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (∀ (s : Set A) (t u : Set B), s.prod (t ∪ u) = s.prod t ∪ s.prod u) ∧
      ∀ (s t : Set A) (u : Set B), (s ∪ t).prod u = s.prod u ∪ t.prod u

axiom hol_CROSS_DIFF :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (∀ (s : Set A) (t u : Set B), s.prod (t \ u) = s.prod t \ s.prod u) ∧
      ∀ (s t : Set A) (u : Set B), (s \ t).prod u = s.prod u \ t.prod u

axiom hol_INTER_CROSS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s s' : Set A) (t t' : Set B), s.prod t ∩ s'.prod t' = (s ∩ s').prod (t ∩ t')

axiom hol_CROSS_UNIONS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (∀ (s : Set A) (f : Set (Set A)),
        s.prod (⋃₀ f) =
          ⋃₀ {GEN_PVAR_134 : Set (A × A) | ∃ (t : Set A), {x' : Set (A × A) | t ∈ f ∧ GEN_PVAR_134 = x'} (s.prod t)}) ∧
      ∀ (f : Set (Set A)) (t : Set B),
        (⋃₀ f).prod t =
          ⋃₀ {GEN_PVAR_135 : Set (A × B) | ∃ (s : Set A), {x' : Set (A × B) | s ∈ f ∧ GEN_PVAR_135 = x'} (s.prod t)}

axiom hol_CROSS_UNIONS_UNIONS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : Set (Set A)) (g : Set (Set B)),
    (⋃₀ f).prod (⋃₀ g) =
      ⋃₀
        {GEN_PVAR_133 : Set (A × B) |
          ∃ (s : Set A) (t : Set B), {x' : Set (A × B) | (s ∈ f ∧ t ∈ g) ∧ GEN_PVAR_133 = x'} (s.prod t)}

axiom hol_CROSS_INTERS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (∀ (s : Set A) (f : Set (Set A)),
        s.prod (⋂₀ f) =
          if f = (∅ : Set (Set A)) then s.prod (Set.univ : Set A)
          else
            ⋂₀
              {GEN_PVAR_139 : Set (A × A) | ∃ (t : Set A), {x' : Set (A × A) | t ∈ f ∧ GEN_PVAR_139 = x'} (s.prod t)}) ∧
      ∀ (f : Set (Set A)) (t : Set B),
        (⋂₀ f).prod t =
          if f = (∅ : Set (Set A)) then (Set.univ : Set A).prod t
          else
            ⋂₀ {GEN_PVAR_140 : Set (A × B) | ∃ (s : Set A), {x' : Set (A × B) | s ∈ f ∧ GEN_PVAR_140 = x'} (s.prod t)}

axiom hol_CROSS_INTERS_INTERS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : Set (Set A)) (g : Set (Set B)),
    (⋂₀ f).prod (⋂₀ g) =
      if f = (∅ : Set (Set A)) then
        ⋂₀
          {GEN_PVAR_136 : Set (A × B) |
            ∃ (t : Set B), {x' : Set (A × B) | t ∈ g ∧ GEN_PVAR_136 = x'} ((Set.univ : Set A).prod t)}
      else
        if g = (∅ : Set (Set B)) then
          ⋂₀
            {GEN_PVAR_137 : Set (A × B) |
              ∃ (s : Set A), {x' : Set (A × B) | s ∈ f ∧ GEN_PVAR_137 = x'} (s.prod (Set.univ : Set B))}
        else
          ⋂₀
            {GEN_PVAR_138 : Set (A × B) |
              ∃ (s : Set A) (t : Set B), {x' : Set (A × B) | (s ∈ f ∧ t ∈ g) ∧ GEN_PVAR_138 = x'} (s.prod t)}

axiom hol_DISJOINT_CROSS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B) (s' : Set A) (t' : Set B),
    Disjoint (s.prod t) (s'.prod t') = (Disjoint s s' ∨ Disjoint t t')

axiom hol_ARB :
  ∀ {A : Type} [inst : Nonempty A], ARB = Classical.epsilon fun (x : A) ↦ False

axiom hol_EXTENSIONAL :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A),
    EXTENSIONAL s = {GEN_PVAR_141 : A → B | ∃ (f : A → B), {x' : A → B | (∀ x ∉ s, f x = ARB) ∧ GEN_PVAR_141 = x'} f}

axiom hol_IN_EXTENSIONAL :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f : A → B),
    (f ∈ EXTENSIONAL s) = ∀ x ∉ s, f x = ARB

axiom hol_IN_EXTENSIONAL_UNDEFINED :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f : A → B) (x : A),
    f ∈ EXTENSIONAL s ∧ x ∉ s → f x = ARB

axiom hol_EXTENSIONAL_EMPTY :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B],
    EXTENSIONAL (∅ : Set A) = insert (fun (x : A) ↦ ARB) (∅ : Set (A → B))

axiom hol_EXTENSIONAL_UNIV :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B), EXTENSIONAL (Set.univ : Set A) f

axiom hol_EXTENSIONAL_EQ :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f g : A → B),
    (f ∈ EXTENSIONAL s ∧ g ∈ EXTENSIONAL s ∧ ∀ x ∈ s, f x = g x) → f = g

axiom hol_RESTRICTION :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f : A → B) (x : A),
    RESTRICTION s f x = if x ∈ s then f x else ARB

axiom hol_RESTRICTION_THM :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f : A → B),
    RESTRICTION s f = fun (x : A) ↦ if x ∈ s then f x else ARB

axiom hol_RESTRICTION_DEFINED :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f : A → B), ∀ x ∈ s, RESTRICTION s f x = f x

axiom hol_RESTRICTION_UNDEFINED :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f : A → B), ∀ x ∉ s, RESTRICTION s f x = ARB

axiom hol_RESTRICTION_EQ :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f : A → B) (x : A) (y : B),
    x ∈ s ∧ f x = y → RESTRICTION s f x = y

axiom hol_RESTRICTION_IN_EXTENSIONAL :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f : A → B), RESTRICTION s f ∈ EXTENSIONAL s

axiom hol_RESTRICTION_EXTENSION :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f g : A → B),
    (RESTRICTION s f = RESTRICTION s g) = ∀ x ∈ s, f x = g x

axiom hol_RESTRICTION_FIXPOINT :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f : A → B),
    (RESTRICTION s f = f) = (f ∈ EXTENSIONAL s)

axiom hol_RESTRICTION_UNIV :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B), RESTRICTION (Set.univ : Set A) f = f

axiom hol_RESTRICTION_RESTRICTION :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s t : Set A) (f : A → B),
    s ⊆ t → RESTRICTION s (RESTRICTION t f) = RESTRICTION s f

axiom hol_RESTRICTION_IDEMP :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f : A → B),
    RESTRICTION s (RESTRICTION s f) = RESTRICTION s f

axiom hol_IMAGE_RESTRICTION :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B) (s t : Set A),
    s ⊆ t → RESTRICTION t f '' s = f '' s

axiom hol_RESTRICTION_COMPOSE_RIGHT :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (f : A → B) (g : B → C) (s : Set A),
    RESTRICTION s (g ∘ RESTRICTION s f) = RESTRICTION s (g ∘ f)

axiom hol_RESTRICTION_COMPOSE_LEFT :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (f : A → B) (g : B → C) (s : Set A)
    (t : Set B), f '' s ⊆ t → RESTRICTION s (RESTRICTION t g ∘ f) = RESTRICTION s (g ∘ f)

axiom hol_RESTRICTION_COMPOSE :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (f : A → B) (g : B → C) (s : Set A)
    (t : Set B), f '' s ⊆ t → RESTRICTION s (RESTRICTION t g ∘ RESTRICTION s f) = RESTRICTION s (g ∘ f)

axiom hol_RESTRICTION_UNIQUE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f g : A → B),
    (RESTRICTION s f = g) = (EXTENSIONAL s g ∧ ∀ x ∈ s, f x = g x)

axiom hol_RESTRICTION_UNIQUE_ALT :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f g : A → B),
    (f = RESTRICTION s g) = (EXTENSIONAL s f ∧ ∀ x ∈ s, f x = g x)

axiom hol_cartesian_product :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (s : K → Set A),
    cartesian_product k s =
      {GEN_PVAR_142 : K → A |
        ∃ (f : K → A), {x' : K → A | (EXTENSIONAL k f ∧ ∀ i ∈ k, f i ∈ s i) ∧ GEN_PVAR_142 = x'} f}

axiom hol_IN_CARTESIAN_PRODUCT :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (s : K → Set A) (x : K → A),
    (x ∈ cartesian_product k s) = (EXTENSIONAL k x ∧ ∀ i ∈ k, x i ∈ s i)

axiom hol_CARTESIAN_PRODUCT :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (s : K → Set A),
    cartesian_product k s =
      {GEN_PVAR_143 : K → A |
        ∃ (f : K → A),
          {x' : K → A | (∀ (i : K), f i ∈ if i ∈ k then s i else insert ARB (∅ : Set A)) ∧ GEN_PVAR_143 = x'} f}

axiom hol_RESTRICTION_IN_CARTESIAN_PRODUCT :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (s : K → Set A) (f : K → A),
    (RESTRICTION k f ∈ cartesian_product k s) = ∀ i ∈ k, f i ∈ s i

axiom hol_CARTESIAN_PRODUCT_AS_RESTRICTIONS :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (s : K → Set A),
    cartesian_product k s =
      {GEN_PVAR_144 : K → A | ∃ (f : K → A), {x' : K → A | (∀ i ∈ k, f i ∈ s i) ∧ GEN_PVAR_144 = x'} (RESTRICTION k f)}

axiom hol_CARTESIAN_PRODUCT_EQ_EMPTY :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (s : K → Set A),
    (cartesian_product k s = (∅ : Set (K → A))) = ∃ i ∈ k, s i = (∅ : Set A)

axiom hol_CARTESIAN_PRODUCT_EMPTY :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (s : K → Set A),
    cartesian_product (∅ : Set K) s = insert (fun (i : K) ↦ ARB) (∅ : Set (K → A))

axiom hol_CARTESIAN_PRODUCT_EQ_MEMBERS :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (s : K → Set A) (x y : K → A),
    (x ∈ cartesian_product k s ∧ y ∈ cartesian_product k s ∧ ∀ i ∈ k, x i = y i) → x = y

axiom hol_CARTESIAN_PRODUCT_EQ_MEMBERS_EQ :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (s : K → Set A) (x y : K → A),
    x ∈ cartesian_product k s ∧ y ∈ cartesian_product k s → (x = y) = ∀ i ∈ k, x i = y i

axiom hol_SUBSET_CARTESIAN_PRODUCT :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (s t : K → Set A),
    (cartesian_product k s ⊆ cartesian_product k t) = (cartesian_product k s = (∅ : Set (K → A)) ∨ ∀ i ∈ k, s i ⊆ t i)

axiom hol_CARTESIAN_PRODUCT_EQ :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (s t : K → Set A),
    (cartesian_product k s = cartesian_product k t) =
      (cartesian_product k s = (∅ : Set (K → A)) ∧ cartesian_product k t = (∅ : Set (K → A)) ∨ ∀ i ∈ k, s i = t i)

axiom hol_INTER_CARTESIAN_PRODUCT :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (s t : K → Set A),
    cartesian_product k s ∩ cartesian_product k t = cartesian_product k fun (i : K) ↦ s i ∩ t i

axiom hol_CARTESIAN_PRODUCT_UNIV :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K],
    (cartesian_product (Set.univ : Set K) fun (i : K) ↦ (Set.univ : Set A)) = (Set.univ : Set (K → A))

axiom hol_CARTESIAN_PRODUCT_SINGS :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (x : K → A),
    EXTENSIONAL k x → (cartesian_product k fun (i : K) ↦ insert (x i) (∅ : Set A)) = insert x (∅ : Set (K → A))

axiom hol_CARTESIAN_PRODUCT_SINGS_GEN :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (x : K → A),
    (cartesian_product k fun (i : K) ↦ insert (x i) (∅ : Set A)) = insert (RESTRICTION k x) (∅ : Set (K → A))

axiom hol_IMAGE_PROJECTION_CARTESIAN_PRODUCT :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (k : Set K) (s : K → Set A) (i : K),
    (fun (x : K → A) ↦ x i) '' cartesian_product k s =
      if cartesian_product k s = (∅ : Set (K → A)) then (∅ : Set A) else if i ∈ k then s i else insert ARB (∅ : Set A)

axiom hol_FORALL_CARTESIAN_PRODUCT_ELEMENTS :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (P : K → Set A) (k : Set K) (s : K → Set A),
    (∀ (z : K → A) (i : K), z ∈ cartesian_product k s ∧ i ∈ k → P i (z i)) =
      (cartesian_product k s = (∅ : Set (K → A)) ∨ ∀ (i : K) (x : A), i ∈ k ∧ x ∈ s i → P i x)

axiom hol_FORALL_CARTESIAN_PRODUCT_ELEMENTS_EQ :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (P : K → Set A) (k : Set K) (s : K → Set A),
    ¬cartesian_product k s = (∅ : Set (K → A)) →
      (∀ (i : K) (x : A), i ∈ k ∧ x ∈ s i → P i x) =
        ∀ (z : K → A) (i : K), z ∈ cartesian_product k s ∧ i ∈ k → P i (z i)

axiom hol_EXISTS_CARTESIAN_PRODUCT_ELEMENT :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (P : K → Set A) (k : Set K) (s : K → Set A),
    (∃ z ∈ cartesian_product k s, ∀ i ∈ k, P i (z i)) = ∀ i ∈ k, ∃ x ∈ s i, P i x

axiom hol_product_map :
  ∀ {A B K : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty K] (k : Set K) (f : K → A → B),
    product_map k f = fun (x : K → A) ↦ RESTRICTION k fun (i : K) ↦ f i (x i)

axiom hol_PRODUCT_MAP_RESTRICTION :
  ∀ {A B K : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty K] (f : K → A → B) (k : Set K)
    (x : K → A), product_map k f (RESTRICTION k x) = RESTRICTION k fun (i : K) ↦ f i (x i)

axiom hol_IMAGE_PRODUCT_MAP :
  ∀ {A B K : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty K] (f : K → A → B) (k : Set K)
    (s : K → Set A), product_map k f '' cartesian_product k s = cartesian_product k fun (i : K) ↦ f i '' s i

axiom hol_disjoint_union :
  ∀ {A K : Type} [Nonempty A] [Nonempty K] (k : Set K) (s : K → Set A),
    {(i, x) : K × A | k i ∧ s i x} =
      {GEN_PVAR_145 : K × A | ∃ (i : K) (x : A), {x' : K × A | (i ∈ k ∧ x ∈ s i) ∧ GEN_PVAR_145 = x'} (i, x)}

axiom hol_SUBSET_DISJOINT_UNION :
  ∀ {A K : Type} [Nonempty A] [Nonempty K] (k : Set K) (s t : K → Set A),
    ({(i, x) : K × A | k i ∧ s i x} ⊆ {(i, x) : K × A | k i ∧ t i x}) = ∀ i ∈ k, s i ⊆ t i

axiom hol_DISJOINT_UNION_EQ :
  ∀ {A K : Type} [Nonempty A] [Nonempty K] (k : Set K) (s t : K → Set A),
    ({(i, x) : K × A | k i ∧ s i x} = {(i, x) : K × A | k i ∧ t i x}) = ∀ i ∈ k, s i = t i

axiom hol_SUBSET_DISJOINT_UNION_EXISTS :
  ∀ {A K : Type} [Nonempty A] [Nonempty K] (k : Set K) (s : K → Set A) (u : Set (K × A)),
    (u ⊆ {(i, x) : K × A | k i ∧ s i x}) = ∃ (t : K → Set A), u = {(i, x) : K × A | k i ∧ t i x} ∧ ∀ i ∈ k, t i ⊆ s i

axiom hol_INTER_DISJOINT_UNION :
  ∀ {A K : Type} [Nonempty A] [Nonempty K] (k : Set K) (s t : K → Set A),
    {(i, x) : K × A | k i ∧ s i x} ∩ {(i, x) : K × A | k i ∧ t i x} =
      {(i, x) : K × A | k i ∧ (fun (i : K) ↦ s i ∩ t i) i x}

axiom hol_UNION_DISJOINT_UNION :
  ∀ {A K : Type} [Nonempty A] [Nonempty K] (k : Set K) (s t : K → Set A),
    {(i, x) : K × A | k i ∧ s i x} ∪ {(i, x) : K × A | k i ∧ t i x} =
      {(i, x) : K × A | k i ∧ (fun (i : K) ↦ s i ∪ t i) i x}

axiom hol_DISJOINT_UNION_EQ_EMPTY :
  ∀ {A K : Type} [Nonempty A] [Nonempty K] (k : Set K) (s : K → Set A),
    ({(i, x) : K × A | k i ∧ s i x} = (∅ : Set (K × A))) = ∀ i ∈ k, s i = (∅ : Set A)

axiom hol_DISJOINT_DISJOINT_UNION :
  ∀ {A K : Type} [Nonempty A] [Nonempty K] (k : Set K) (s t : K → Set A),
    Disjoint {(i, x) : K × A | k i ∧ s i x} {(i, x) : K × A | k i ∧ t i x} = ∀ i ∈ k, Disjoint (s i) (t i)

axiom hol_HAS_SIZE_FUNSPACE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (d : B) (n : ℕ) (t : Set B) (m : ℕ) (s : Set A),
    (s.Finite ∧ s.ncard = m) ∧ t.Finite ∧ t.ncard = n →
      {GEN_PVAR_150 : A → B |
            ∃ (f : A → B), {x' : A → B | ((∀ x ∈ s, f x ∈ t) ∧ ∀ x ∉ s, f x = d) ∧ GEN_PVAR_150 = x'} f}.Finite ∧
        {GEN_PVAR_150 : A → B |
              ∃ (f : A → B), {x' : A → B | ((∀ x ∈ s, f x ∈ t) ∧ ∀ x ∉ s, f x = d) ∧ GEN_PVAR_150 = x'} f}.ncard =
          n ^ m

axiom hol_CARD_FUNSPACE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (d : B) (s : Set A) (t : Set B),
    s.Finite ∧ t.Finite →
      CARD
          {GEN_PVAR_151 : A → B |
            ∃ (f : A → B), {x' : A → B | ((∀ x ∈ s, f x ∈ t) ∧ ∀ x ∉ s, f x = d) ∧ GEN_PVAR_151 = x'} f} =
        CARD t ^ CARD s

axiom hol_FINITE_FUNSPACE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (d : B) (s : Set A) (t : Set B),
    s.Finite ∧ t.Finite →
      {GEN_PVAR_152 : A → B |
          ∃ (f : A → B), {x' : A → B | ((∀ x ∈ s, f x ∈ t) ∧ ∀ x ∉ s, f x = d) ∧ GEN_PVAR_152 = x'} f}.Finite

axiom hol_HAS_SIZE_FUNSPACE_UNIV :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (m n : ℕ),
    ((Set.univ : Set A).Finite ∧ (Set.univ : Set A).ncard = m) ∧
        (Set.univ : Set B).Finite ∧ (Set.univ : Set B).ncard = n →
      (Set.univ : Set (A → B)).Finite ∧ (Set.univ : Set (A → B)).ncard = n ^ m

axiom hol_CARD_FUNSPACE_UNIV :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B],
    (Set.univ : Set A).Finite ∧ (Set.univ : Set B).Finite →
      CARD (Set.univ : Set (A → B)) = CARD (Set.univ : Set B) ^ CARD (Set.univ : Set A)

axiom hol_FINITE_FUNSPACE_UNIV :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (Set.univ : Set A).Finite ∧ (Set.univ : Set B).Finite → (Set.univ : Set (A → B)).Finite

axiom hol_HAS_SIZE_BOOL :
  (Set.univ : Set Prop).Finite ∧
    (Set.univ : Set Prop).ncard = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_CARD_BOOL :
  CARD (Set.univ : Set Prop) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_FINITE_BOOL :
  (Set.univ : Set Prop).Finite

axiom hol_HAS_SIZE_POWERSET :
  ∀ {A : Type} [Nonempty A] (s : Set A) (n : ℕ),
    s.Finite ∧ s.ncard = n →
      {GEN_PVAR_155 : Set A | ∃ (t : Set A), {x' : Set A | t ⊆ s ∧ GEN_PVAR_155 = x'} t}.Finite ∧
        {GEN_PVAR_155 : Set A | ∃ (t : Set A), {x' : Set A | t ⊆ s ∧ GEN_PVAR_155 = x'} t}.ncard =
          ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^ n

axiom hol_CARD_POWERSET :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A),
    s.Finite →
      CARD {GEN_PVAR_156 : Set A | ∃ (t : Set A), {x' : Set A | t ⊆ s ∧ GEN_PVAR_156 = x'} t} =
        ((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ^ CARD s

axiom hol_FINITE_POWERSET :
  ∀ {A : Type} [Nonempty A] (s : Set A),
    s.Finite → {GEN_PVAR_157 : Set A | ∃ (t : Set A), {x' : Set A | t ⊆ s ∧ GEN_PVAR_157 = x'} t}.Finite

axiom hol_FINITE_POWERSET_EQ :
  ∀ {A : Type} [Nonempty A] (s : Set A),
    {GEN_PVAR_158 : Set A | ∃ (t : Set A), {x' : Set A | t ⊆ s ∧ GEN_PVAR_158 = x'} t}.Finite = s.Finite

axiom hol_FINITE_RESTRICTED_SUBSETS :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (s : Set A),
    s.Finite → {GEN_PVAR_160 : Set A | ∃ (t : Set A), {x' : Set A | (t ⊆ s ∧ P t) ∧ GEN_PVAR_160 = x'} t}.Finite

axiom hol_FINITE_UNIONS :
  ∀ {A : Type} [Nonempty A] (s : Set (Set A)), (⋃₀ s).Finite = (s.Finite ∧ ∀ t ∈ s, t.Finite)

axiom hol_FINITE_CARD_LE_UNIONS :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (t : A → Set B) (m n : ℕ),
    (∀ x ∈ s, (t x).Finite ∧ CARD (t x) ≤ n) ∧ s.Finite ∧ CARD s ≤ m →
      (⋃₀ {GEN_PVAR_161 : Set B | ∃ (x : A), {x' : Set B | x ∈ s ∧ GEN_PVAR_161 = x'} (t x)}).Finite ∧
        CARD (⋃₀ {GEN_PVAR_162 : Set B | ∃ (x : A), {x' : Set B | x ∈ s ∧ GEN_PVAR_162 = x'} (t x)}) ≤ m * n

axiom hol_POWERSET_CLAUSES :
  ∀ {A : Type} [Nonempty A],
    {GEN_PVAR_163 : Set A | ∃ (s : Set A), {x' : Set A | s ⊆ (∅ : Set A) ∧ GEN_PVAR_163 = x'} s} =
        insert (∅ : Set A) (∅ : Set (Set A)) ∧
      ∀ (a : A) (t : Set A),
        {GEN_PVAR_164 : Set A | ∃ (s : Set A), {x' : Set A | s ⊆ insert a t ∧ GEN_PVAR_164 = x'} s} =
          {GEN_PVAR_165 : Set A | ∃ (s : Set A), {x' : Set A | s ⊆ t ∧ GEN_PVAR_165 = x'} s} ∪
            (fun (s : Set A) ↦ insert a s) ''
              {GEN_PVAR_166 : Set A | ∃ (s : Set A), {x' : Set A | s ⊆ t ∧ GEN_PVAR_166 = x'} s}

axiom hol_FINITE_IMAGE_INFINITE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A),
    ¬s.Finite ∧ (f '' s).Finite →
      ∃ a ∈ s, ¬{GEN_PVAR_171 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ f x = f a) ∧ GEN_PVAR_171 = x'} x}.Finite

axiom hol_FINITE_RESTRICTED_POWERSET :
  ∀ {A : Type} [Nonempty A] (s : Set A) (n : ℕ),
    {GEN_PVAR_176 : Set A |
          ∃ (t : Set A), {x' : Set A | (t ⊆ s ∧ t.Finite ∧ t.ncard = n) ∧ GEN_PVAR_176 = x'} t}.Finite =
      (s.Finite ∨ n = (0 : ℕ))

axiom hol_FINITE_RESTRICTED_FUNSPACE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B) (k : A → B),
    s.Finite ∧ t.Finite →
      {GEN_PVAR_180 : A → B |
          ∃ (f : A → B),
            {x' : A → B |
                (f '' s ⊆ t ∧ {GEN_PVAR_179 : A | ∃ (x : A), {x' : A | ¬f x = k x ∧ GEN_PVAR_179 = x'} x} ⊆ s) ∧
                  GEN_PVAR_180 = x'}
              f}.Finite

axiom hol_NUMSEG_CLAUSES_LT :
  {GEN_PVAR_181 : ℕ | ∃ (i : ℕ), {x' : ℕ | i < (0 : ℕ) ∧ GEN_PVAR_181 = x'} i} = (∅ : Set ℕ) ∧
    ∀ (k : ℕ),
      {GEN_PVAR_182 : ℕ | ∃ (i : ℕ), {x' : ℕ | i < k + (1 : ℕ) ∧ GEN_PVAR_182 = x'} i} =
        insert k {GEN_PVAR_183 : ℕ | ∃ (i : ℕ), {x' : ℕ | i < k ∧ GEN_PVAR_183 = x'} i}

axiom hol_HAS_SIZE_NUMSEG_LT :
  ∀ (n : ℕ),
    {GEN_PVAR_184 : ℕ | ∃ (m : ℕ), {x' : ℕ | m < n ∧ GEN_PVAR_184 = x'} m}.Finite ∧
      {GEN_PVAR_184 : ℕ | ∃ (m : ℕ), {x' : ℕ | m < n ∧ GEN_PVAR_184 = x'} m}.ncard = n

axiom hol_CARD_NUMSEG_LT :
  ∀ (n : ℕ), CARD {GEN_PVAR_185 : ℕ | ∃ (m : ℕ), {x' : ℕ | m < n ∧ GEN_PVAR_185 = x'} m} = n

axiom hol_FINITE_NUMSEG_LT :
  ∀ (n : ℕ), {GEN_PVAR_186 : ℕ | ∃ (m : ℕ), {x' : ℕ | m < n ∧ GEN_PVAR_186 = x'} m}.Finite

axiom hol_NUMSEG_CLAUSES_LE :
  {GEN_PVAR_187 : ℕ | ∃ (i : ℕ), {x' : ℕ | i ≤ (0 : ℕ) ∧ GEN_PVAR_187 = x'} i} = insert (0 : ℕ) (∅ : Set ℕ) ∧
    ∀ (k : ℕ),
      {GEN_PVAR_188 : ℕ | ∃ (i : ℕ), {x' : ℕ | i ≤ k + (1 : ℕ) ∧ GEN_PVAR_188 = x'} i} =
        insert (k + (1 : ℕ)) {GEN_PVAR_189 : ℕ | ∃ (i : ℕ), {x' : ℕ | i ≤ k ∧ GEN_PVAR_189 = x'} i}

axiom hol_HAS_SIZE_NUMSEG_LE :
  ∀ (n : ℕ),
    {GEN_PVAR_190 : ℕ | ∃ (m : ℕ), {x' : ℕ | m ≤ n ∧ GEN_PVAR_190 = x'} m}.Finite ∧
      {GEN_PVAR_190 : ℕ | ∃ (m : ℕ), {x' : ℕ | m ≤ n ∧ GEN_PVAR_190 = x'} m}.ncard = n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_FINITE_NUMSEG_LE :
  ∀ (n : ℕ), {GEN_PVAR_191 : ℕ | ∃ (m : ℕ), {x' : ℕ | m ≤ n ∧ GEN_PVAR_191 = x'} m}.Finite

axiom hol_CARD_NUMSEG_LE :
  ∀ (n : ℕ),
    CARD {GEN_PVAR_192 : ℕ | ∃ (m : ℕ), {x' : ℕ | m ≤ n ∧ GEN_PVAR_192 = x'} m} = n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_num_FINITE :
  ∀ (s : Set ℕ), s.Finite = ∃ (a : ℕ), ∀ x ∈ s, x ≤ a

axiom hol_num_FINITE_AVOID :
  ∀ (s : Set ℕ), s.Finite → ∃ (a : ℕ), a ∉ s

axiom hol_num_INFINITE_EQ :
  ∀ (s : Set ℕ), (¬s.Finite) = ∀ (N' : ℕ), ∃ (n : ℕ), N' ≤ n ∧ n ∈ s

axiom hol_num_INFINITE :
  ¬(Set.univ : Set ℕ).Finite

axiom hol_string_INFINITE :
  ¬(Set.univ : Set (List CHAR)).Finite

axiom hol_FINITE_REAL_INTERVAL :
  (∀ (a : ℝ), ¬{GEN_PVAR_202 : ℝ | ∃ (x : ℝ), {x' : ℝ | a < x ∧ GEN_PVAR_202 = x'} x}.Finite) ∧
    (∀ (a : ℝ), ¬{GEN_PVAR_203 : ℝ | ∃ (x : ℝ), {x' : ℝ | a ≤ x ∧ GEN_PVAR_203 = x'} x}.Finite) ∧
      (∀ (b : ℝ), ¬{GEN_PVAR_204 : ℝ | ∃ (x : ℝ), {x' : ℝ | x < b ∧ GEN_PVAR_204 = x'} x}.Finite) ∧
        (∀ (b : ℝ), ¬{GEN_PVAR_205 : ℝ | ∃ (x : ℝ), {x' : ℝ | x ≤ b ∧ GEN_PVAR_205 = x'} x}.Finite) ∧
          (∀ (a b : ℝ),
              {GEN_PVAR_206 : ℝ | ∃ (x : ℝ), {x' : ℝ | (a < x ∧ x < b) ∧ GEN_PVAR_206 = x'} x}.Finite = (b ≤ a)) ∧
            (∀ (a b : ℝ),
                {GEN_PVAR_207 : ℝ | ∃ (x : ℝ), {x' : ℝ | (a ≤ x ∧ x < b) ∧ GEN_PVAR_207 = x'} x}.Finite = (b ≤ a)) ∧
              (∀ (a b : ℝ),
                  {GEN_PVAR_208 : ℝ | ∃ (x : ℝ), {x' : ℝ | (a < x ∧ x ≤ b) ∧ GEN_PVAR_208 = x'} x}.Finite = (b ≤ a)) ∧
                ∀ (a b : ℝ),
                  {GEN_PVAR_209 : ℝ | ∃ (x : ℝ), {x' : ℝ | (a ≤ x ∧ x ≤ b) ∧ GEN_PVAR_209 = x'} x}.Finite = (b ≤ a)

axiom hol_real_INFINITE :
  ¬(Set.univ : Set ℝ).Finite

axiom hol_HAS_SIZE_INDEX :
  ∀ {A : Type} [Nonempty A] (s : Set A) (n : ℕ),
    s.Finite ∧ s.ncard = n → ∃ (f : ℕ → A), (∀ m < n, f m ∈ s) ∧ ∀ x ∈ s, ∃! m : ℕ, m < n ∧ f m = x

axiom hol_INFINITE_ENUMERATE :
  ∀ (s : Set ℕ), ¬s.Finite → ∃ (r : ℕ → ℕ), (∀ (m n : ℕ), m < n → r m < r n) ∧ r '' (Set.univ : Set ℕ) = s

axiom hol_INFINITE_ENUMERATE_EQ :
  ∀ (s : Set ℕ), (¬s.Finite) = ∃ (r : ℕ → ℕ), (∀ (m n : ℕ), m < n → r m < r n) ∧ r '' (Set.univ : Set ℕ) = s

axiom hol_INFINITE_ENUMERATE_SUBSET :
  ∀ {A : Type} [Nonempty A] (s : Set A),
    (¬s.Finite) = ∃ (f : ℕ → A), (∀ (x : ℕ), f x ∈ s) ∧ ∀ (x y : ℕ), f x = f y → x = y

axiom hol_set_of_list :
  ∀ {A : Type} [Nonempty A] (h : A) (t : List A),
    {x : A | x ∈ ([] : List A)} = (∅ : Set A) ∧ {x : A | x ∈ h :: t} = insert h {x : A | x ∈ t}

axiom hol_list_of_set :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A),
    list_of_set s = Classical.epsilon fun (l : List A) ↦ {x : A | x ∈ l} = s ∧ l.length = CARD s

axiom hol_LIST_OF_SET_PROPERTIES :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A),
    s.Finite → {x : A | x ∈ list_of_set s} = s ∧ (list_of_set s).length = CARD s

axiom hol_SET_OF_LIST_OF_SET :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A), s.Finite → {x : A | x ∈ list_of_set s} = s

axiom hol_LENGTH_LIST_OF_SET :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A), s.Finite → (list_of_set s).length = CARD s

axiom hol_MEM_LIST_OF_SET :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A), s.Finite → ∀ (x : A), (x ∈ list_of_set s) = (x ∈ s)

axiom hol_FINITE_SET_OF_LIST :
  ∀ {A : Type} [Nonempty A] (l : List A), {x : A | x ∈ l}.Finite

axiom hol_IN_SET_OF_LIST :
  ∀ {A : Type} [Nonempty A] (x : A) (l : List A), (x ∈ {x : A | x ∈ l}) = (x ∈ l)

axiom hol_SET_OF_LIST_APPEND :
  ∀ {A : Type} [Nonempty A] (l1 l2 : List A), {x : A | x ∈ l1.append l2} = {x : A | x ∈ l1} ∪ {x : A | x ∈ l2}

axiom hol_SET_OF_LIST_MAP :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (l : List A), {x : B | x ∈ List.map f l} = f '' {x : A | x ∈ l}

axiom hol_SET_OF_LIST_EQ_EMPTY :
  ∀ {A : Type} [Nonempty A] (l : List A), ({x : A | x ∈ l} = (∅ : Set A)) = (l = ([] : List A))

axiom hol_LIST_OF_SET_EMPTY :
  ∀ {A : Type} [inst : Nonempty A], list_of_set (∅ : Set A) = ([] : List A)

axiom hol_LIST_OF_SET_SING :
  ∀ {A : Type} [inst : Nonempty A] (a : A), list_of_set (insert a (∅ : Set A)) = a :: ([] : List A)

axiom hol_pairwise :
  ∀ {A : Type} [Nonempty A] (s : Set A) (r : A → Set A),
    (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → r x y) = ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → r x y

axiom hol_PAIRWISE_EMPTY :
  ∀ {A : Type} [Nonempty A] (r : A → Set A), (∀ (x y : A), x ∈ (∅ : Set A) ∧ y ∈ (∅ : Set A) ∧ ¬x = y → r x y) = True

axiom hol_PAIRWISE_SING :
  ∀ {A : Type} [Nonempty A] (r : A → Set A) (x : A),
    (∀ (x_1 y : A), x_1 ∈ insert x (∅ : Set A) ∧ y ∈ insert x (∅ : Set A) ∧ ¬x_1 = y → r x_1 y) = True

axiom hol_PAIRWISE_IMP :
  ∀ {A : Type} [Nonempty A] (P Q : A → Set A) (s : Set A),
    ((∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → P x y) ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ P x y ∧ ¬x = y → Q x y) →
      ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → Q x y

axiom hol_PAIRWISE_MONO :
  ∀ {A : Type} [Nonempty A] (r : A → Set A) (s t : Set A),
    (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → r x y) ∧ t ⊆ s → ∀ (x y : A), x ∈ t ∧ y ∈ t ∧ ¬x = y → r x y

axiom hol_PAIRWISE_AND :
  ∀ {A : Type} [Nonempty A] (R' R'' : A → Set A) (s : Set A),
    ((∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → R' x y) ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → R'' x y) =
      ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → (fun (x y : A) ↦ R' x y ∧ R'' x y) x y

axiom hol_PAIRWISE_INSERT :
  ∀ {A : Type} [Nonempty A] (r : A → Set A) (x : A) (s : Set A),
    (∀ (x_1 y : A), x_1 ∈ insert x s ∧ y ∈ insert x s ∧ ¬x_1 = y → r x_1 y) =
      ((∀ (y : A), y ∈ s ∧ ¬y = x → r x y ∧ r y x) ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → r x y)

axiom hol_PAIRWISE_INSERT_SYMMETRIC :
  ∀ {A : Type} [Nonempty A] (r : A → Set A) (x : A) (s : Set A),
    (∀ y ∈ s, r x y = r y x) →
      (∀ (x_1 y : A), x_1 ∈ insert x s ∧ y ∈ insert x s ∧ ¬x_1 = y → r x_1 y) =
        ((∀ (y : A), y ∈ s ∧ ¬y = x → r x y) ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → r x y)

axiom hol_PAIRWISE_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (r : B → Set B) (f : A → B),
    (∀ (x y : B), x ∈ f '' s ∧ y ∈ f '' s ∧ ¬x = y → r x y) =
      ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → (fun (x y : A) ↦ ¬f x = f y → r (f x) (f y)) x y

axiom hol_PAIRWISE_UNION :
  ∀ {A : Type} [Nonempty A] (R' : A → Set A) (s t : Set A),
    (∀ (x y : A), x ∈ s ∪ t ∧ y ∈ s ∪ t ∧ ¬x = y → R' x y) =
      ((∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → R' x y) ∧
        (∀ (x y : A), x ∈ t ∧ y ∈ t ∧ ¬x = y → R' x y) ∧ ∀ (x y : A), x ∈ s \ t ∧ y ∈ t \ s → R' x y ∧ R' y x)

axiom hol_PAIRWISE_CHAIN_UNIONS :
  ∀ {A : Type} [Nonempty A] (R' : A → Set A) (c : Set (Set A)),
    ((∀ s ∈ c, ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y → R' x y) ∧ ∀ (s t : Set A), s ∈ c ∧ t ∈ c → s ⊆ t ∨ t ⊆ s) →
      ∀ (x y : A), x ∈ ⋃₀ c ∧ y ∈ ⋃₀ c ∧ ¬x = y → R' x y

axiom hol_DIFF_UNIONS_PAIRWISE_DISJOINT :
  ∀ {A : Type} [Nonempty A] (s t : Set (Set A)),
    (∀ (x y : Set A), x ∈ s ∧ y ∈ s ∧ ¬x = y → Disjoint x y) ∧ t ⊆ s → ⋃₀ s \ ⋃₀ t = ⋃₀ (s \ t)

axiom hol_INTER_UNIONS_PAIRWISE_DISJOINT :
  ∀ {A : Type} [Nonempty A] (s t : Set (Set A)),
    (∀ (x y : Set A), x ∈ s ∪ t ∧ y ∈ s ∪ t ∧ ¬x = y → Disjoint x y) → ⋃₀ s ∩ ⋃₀ t = ⋃₀ (s ∩ t)

axiom hol_PSUBSET_UNIONS_PAIRWISE_DISJOINT :
  ∀ {A : Type} [Nonempty A] (u v : Set (Set A)),
    (∀ (x y : Set A), x ∈ v ∧ y ∈ v ∧ ¬x = y → Disjoint x y) ∧ u ⊂ v \ {(∅ : Set A)} → ⋃₀ u ⊂ ⋃₀ v

axiom hol_UNION_OF :
  ∀ {A : Type} [Nonempty A] (P : Set (Set (Set A))) (Q : Set (Set A)),
    {s : Set A | ∃ u ∈ P, u ⊆ Q ∧ ⋃₀ u = s} = fun (s : Set A) ↦ ∃ (u : Set (Set A)), P u ∧ (∀ c ∈ u, Q c) ∧ ⋃₀ u = s

axiom hol_INTERSECTION_OF :
  ∀ {A : Type} [Nonempty A] (P : Set (Set (Set A))) (Q : Set (Set A)),
    {s : Set A | ∃ u ∈ P, u ⊆ Q ∧ ⋂₀ u = s} = fun (s : Set A) ↦ ∃ (u : Set (Set A)), P u ∧ (∀ c ∈ u, Q c) ∧ ⋂₀ u = s

axiom hol_UNION_OF_INC :
  ∀ {A : Type} [Nonempty A] (P : Set (Set (Set A))) (Q : Set (Set A)) (s : Set A),
    P (insert s (∅ : Set (Set A))) ∧ Q s → {s : Set A | ∃ u ∈ P, u ⊆ Q ∧ ⋃₀ u = s} s

axiom hol_INTERSECTION_OF_INC :
  ∀ {A : Type} [Nonempty A] (P : Set (Set (Set A))) (Q : Set (Set A)) (s : Set A),
    P (insert s (∅ : Set (Set A))) ∧ Q s → {s : Set A | ∃ u ∈ P, u ⊆ Q ∧ ⋂₀ u = s} s

axiom hol_UNION_OF_MONO :
  ∀ {A : Type} [Nonempty A] (P : Set (Set (Set A))) (Q Q' : Set (Set A)) (s : Set A),
    ({s : Set A | ∃ u ∈ P, u ⊆ Q ∧ ⋃₀ u = s} s ∧ ∀ (x : Set A), Q x → Q' x) → {s : Set A | ∃ u ∈ P, u ⊆ Q' ∧ ⋃₀ u = s} s

axiom hol_INTERSECTION_OF_MONO :
  ∀ {A : Type} [Nonempty A] (P : Set (Set (Set A))) (Q Q' : Set (Set A)) (s : Set A),
    ({s : Set A | ∃ u ∈ P, u ⊆ Q ∧ ⋂₀ u = s} s ∧ ∀ (x : Set A), Q x → Q' x) → {s : Set A | ∃ u ∈ P, u ⊆ Q' ∧ ⋂₀ u = s} s

axiom hol_FORALL_UNION_OF :
  ∀ {A : Type} [Nonempty A] (P : Set (Set (Set A))) (Q R' : Set (Set A)),
    (∀ (s : Set A), {s : Set A | ∃ u ∈ P, u ⊆ Q ∧ ⋃₀ u = s} s → R' s) =
      ∀ (t : Set (Set A)), (P t ∧ ∀ c ∈ t, Q c) → R' (⋃₀ t)

axiom hol_FORALL_INTERSECTION_OF :
  ∀ {A : Type} [Nonempty A] (P : Set (Set (Set A))) (Q R' : Set (Set A)),
    (∀ (s : Set A), {s : Set A | ∃ u ∈ P, u ⊆ Q ∧ ⋂₀ u = s} s → R' s) =
      ∀ (t : Set (Set A)), (P t ∧ ∀ c ∈ t, Q c) → R' (⋂₀ t)

axiom hol_UNION_OF_EMPTY :
  ∀ {A : Type} [Nonempty A] (P : Set (Set (Set A))) (Q : Set (Set A)),
    P (∅ : Set (Set A)) → {s : Set A | ∃ u ∈ P, u ⊆ Q ∧ ⋃₀ u = s} (∅ : Set A)

axiom hol_INTERSECTION_OF_EMPTY :
  ∀ {A : Type} [Nonempty A] (P : Set (Set (Set A))) (Q : Set (Set A)),
    P (∅ : Set (Set A)) → {s : Set A | ∃ u ∈ P, u ⊆ Q ∧ ⋂₀ u = s} (Set.univ : Set A)

axiom hol_ARBITRARY :
  ∀ {A : Type} [Nonempty A] (s : Set (Set A)), True = True

axiom hol_ARBITRARY_UNION_OF_ALT :
  ∀ {A : Type} [Nonempty A] (B : Set (Set A)) (s : Set A),
    {s : Set A |
          ∃ (u : Set (Set A)),
            Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ B ∧ ⋃₀ u = s}
        s =
      ∀ x ∈ s, ∃ u ∈ B, x ∈ u ∧ u ⊆ s

axiom hol_ARBITRARY_UNION_OF_EMPTY :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    {s : Set A |
        ∃ (u : Set (Set A)),
          Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
      (∅ : Set A)

axiom hol_ARBITRARY_INTERSECTION_OF_EMPTY :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    {s : Set A |
        ∃ (u : Set (Set A)),
          Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
      (Set.univ : Set A)

axiom hol_ARBITRARY_UNION_OF_INC :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (s : Set A),
    P s →
      {s : Set A |
          ∃ (u : Set (Set A)),
            Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
        s

axiom hol_ARBITRARY_INTERSECTION_OF_INC :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (s : Set A),
    P s →
      {s : Set A |
          ∃ (u : Set (Set A)),
            Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
        s

axiom hol_ARBITRARY_UNION_OF_COMPLEMENT :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (s : Set A),
    {s : Set A |
          ∃ (u : Set (Set A)),
            Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
        s =
      {s : Set A |
          ∃ (u : Set (Set A)),
            Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧
              (u ⊆ fun (s' : Set A) ↦ P ((Set.univ : Set A) \ s')) ∧ ⋂₀ u = s}
        ((Set.univ : Set A) \ s)

axiom hol_ARBITRARY_INTERSECTION_OF_COMPLEMENT :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (s : Set A),
    {s : Set A |
          ∃ (u : Set (Set A)),
            Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
        s =
      {s : Set A |
          ∃ (u : Set (Set A)),
            Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧
              (u ⊆ fun (s' : Set A) ↦ P ((Set.univ : Set A) \ s')) ∧ ⋃₀ u = s}
        ((Set.univ : Set A) \ s)

axiom hol_ARBITRARY_UNION_OF_IDEMPOT :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    Eq (α := Set (Set A))
      {s : Set A |
        ∃ (u : Set (Set A)),
          Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧
            u ⊆
                {s : Set A |
                  ∃ (u : Set (Set A)),
                    Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s} ∧
              ⋃₀ u = s}
      {s : Set A |
        ∃ (u : Set (Set A)),
          Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}

axiom hol_ARBITRARY_INTERSECTION_OF_IDEMPOT :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    Eq (α := Set (Set A))
      {s : Set A |
        ∃ (u : Set (Set A)),
          Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧
            u ⊆
                {s : Set A |
                  ∃ (u : Set (Set A)),
                    Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s} ∧
              ⋂₀ u = s}
      {s : Set A |
        ∃ (u : Set (Set A)),
          Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}

axiom hol_ARBITRARY_UNION_OF_UNIONS :
  ∀ {A : Type} [Nonempty A] (P u : Set (Set A)),
    (∀ s ∈ u,
        {s : Set A |
            ∃ (u : Set (Set A)),
              Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
          s) →
      {s : Set A |
          ∃ (u : Set (Set A)),
            Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
        (⋃₀ u)

axiom hol_ARBITRARY_UNION_OF_UNION :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (s t : Set A),
    {s : Set A |
            ∃ (u : Set (Set A)),
              Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
          s ∧
        {s : Set A |
            ∃ (u : Set (Set A)),
              Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
          t →
      {s : Set A |
          ∃ (u : Set (Set A)),
            Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
        (s ∪ t)

axiom hol_ARBITRARY_INTERSECTION_OF_INTERS :
  ∀ {A : Type} [Nonempty A] (P u : Set (Set A)),
    (∀ s ∈ u,
        {s : Set A |
            ∃ (u : Set (Set A)),
              Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
          s) →
      {s : Set A |
          ∃ (u : Set (Set A)),
            Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
        (⋂₀ u)

axiom hol_ARBITRARY_INTERSECTION_OF_INTER :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (s t : Set A),
    {s : Set A |
            ∃ (u : Set (Set A)),
              Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
          s ∧
        {s : Set A |
            ∃ (u : Set (Set A)),
              Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
          t →
      {s : Set A |
          ∃ (u : Set (Set A)),
            Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
        (s ∩ t)

axiom hol_ARBITRARY_UNION_OF_INTER_EQ :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    Eq (α := Prop)
      (∀ (s t : Set A),
        {s : Set A |
                ∃ (u : Set (Set A)),
                  Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
              s ∧
            {s : Set A |
                ∃ (u : Set (Set A)),
                  Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
              t →
          {s : Set A |
              ∃ (u : Set (Set A)),
                Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
            (s ∩ t))
      (∀ (s t : Set A),
        P s ∧ P t →
          {s : Set A |
              ∃ (u : Set (Set A)),
                Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
            (s ∩ t))

axiom hol_ARBITRARY_UNION_OF_INTER :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    (∀ (s t : Set A), P s ∧ P t → P (s ∩ t)) →
      ∀ (s t : Set A),
        {s : Set A |
                ∃ (u : Set (Set A)),
                  Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
              s ∧
            {s : Set A |
                ∃ (u : Set (Set A)),
                  Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
              t →
          {s : Set A |
              ∃ (u : Set (Set A)),
                Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋃₀ u = s}
            (s ∩ t)

axiom hol_ARBITRARY_INTERSECTION_OF_UNION_EQ :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    Eq (α := Prop)
      (∀ (s t : Set A),
        {s : Set A |
                ∃ (u : Set (Set A)),
                  Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
              s ∧
            {s : Set A |
                ∃ (u : Set (Set A)),
                  Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
              t →
          {s : Set A |
              ∃ (u : Set (Set A)),
                Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
            (s ∪ t))
      (∀ (s t : Set A),
        P s ∧ P t →
          {s : Set A |
              ∃ (u : Set (Set A)),
                Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
            (s ∪ t))

axiom hol_ARBITRARY_INTERSECTION_OF_UNION :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    (∀ (s t : Set A), P s ∧ P t → P (s ∪ t)) →
      ∀ (s t : Set A),
        {s : Set A |
                ∃ (u : Set (Set A)),
                  Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
              s ∧
            {s : Set A |
                ∃ (u : Set (Set A)),
                  Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
              t →
          {s : Set A |
              ∃ (u : Set (Set A)),
                Membership.mem (γ := Set (Set (Set A))) (fun (x : Set (Set A)) ↦ True) u ∧ u ⊆ P ∧ ⋂₀ u = s}
            (s ∪ t)

axiom hol_FINITE_UNION_OF_EMPTY :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s}
      (∅ : Set A)

axiom hol_FINITE_INTERSECTION_OF_EMPTY :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s}
      (Set.univ : Set A)

axiom hol_FINITE_UNION_OF_INC :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (s : Set A),
    P s → {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s} s

axiom hol_FINITE_INTERSECTION_OF_INC :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (s : Set A),
    P s → {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s} s

axiom hol_FINITE_UNION_OF_COMPLEMENT :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (s : Set A),
    {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s} s =
      {s : Set A |
          ∃ (u : Set (Set A)),
            Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧
              (u ⊆ fun (s' : Set A) ↦ P ((Set.univ : Set A) \ s')) ∧ ⋂₀ u = s}
        ((Set.univ : Set A) \ s)

axiom hol_FINITE_INTERSECTION_OF_COMPLEMENT :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (s : Set A),
    {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s} s =
      {s : Set A |
          ∃ (u : Set (Set A)),
            Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧
              (u ⊆ fun (s' : Set A) ↦ P ((Set.univ : Set A) \ s')) ∧ ⋃₀ u = s}
        ((Set.univ : Set A) \ s)

axiom hol_FINITE_UNION_OF_IDEMPOT :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    Eq (α := Set (Set A))
      {s : Set A |
        ∃ (u : Set (Set A)),
          Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧
            u ⊆
                {s : Set A |
                  ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s} ∧
              ⋃₀ u = s}
      {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s}

axiom hol_FINITE_INTERSECTION_OF_IDEMPOT :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    Eq (α := Set (Set A))
      {s : Set A |
        ∃ (u : Set (Set A)),
          Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧
            u ⊆
                {s : Set A |
                  ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s} ∧
              ⋂₀ u = s}
      {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s}

axiom hol_FINITE_UNION_OF_UNIONS :
  ∀ {A : Type} [Nonempty A] (P u : Set (Set A)),
    (u.Finite ∧
        ∀ s ∈ u,
          {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s}
            s) →
      {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s} (⋃₀ u)

axiom hol_FINITE_UNION_OF_UNION :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (s t : Set A),
    {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s} s ∧
        {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s} t →
      {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s} (s ∪ t)

axiom hol_FINITE_INTERSECTION_OF_INTERS :
  ∀ {A : Type} [Nonempty A] (P u : Set (Set A)),
    (u.Finite ∧
        ∀ s ∈ u,
          {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s}
            s) →
      {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s} (⋂₀ u)

axiom hol_FINITE_INTERSECTION_OF_INTER :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)) (s t : Set A),
    {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s} s ∧
        {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s} t →
      {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s} (s ∩ t)

axiom hol_FINITE_UNION_OF_INTER_EQ :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    Eq (α := Prop)
      (∀ (s t : Set A),
        {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s} s ∧
            {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s}
              t →
          {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s}
            (s ∩ t))
      (∀ (s t : Set A),
        P s ∧ P t →
          {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s}
            (s ∩ t))

axiom hol_FINITE_UNION_OF_INTER :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    (∀ (s t : Set A), P s ∧ P t → P (s ∩ t)) →
      ∀ (s t : Set A),
        {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s} s ∧
            {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s}
              t →
          {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋃₀ u = s}
            (s ∩ t)

axiom hol_FINITE_INTERSECTION_OF_UNION_EQ :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    Eq (α := Prop)
      (∀ (s t : Set A),
        {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s} s ∧
            {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s}
              t →
          {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s}
            (s ∪ t))
      (∀ (s t : Set A),
        P s ∧ P t →
          {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s}
            (s ∪ t))

axiom hol_FINITE_INTERSECTION_OF_UNION :
  ∀ {A : Type} [Nonempty A] (P : Set (Set A)),
    (∀ (s t : Set A), P s ∧ P t → P (s ∪ t)) →
      ∀ (s t : Set A),
        {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s} s ∧
            {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s}
              t →
          {s : Set A | ∃ (u : Set (Set A)), Membership.mem (γ := Set (Set (Set A))) Set.Finite u ∧ u ⊆ P ∧ ⋂₀ u = s}
            (s ∪ t)

axiom hol_CARD_SET_OF_LIST_LE :
  ∀ {A : Type} [inst : Nonempty A] (l : List A), CARD {x : A | x ∈ l} ≤ l.length

axiom hol_HAS_SIZE_SET_OF_LIST :
  ∀ {A : Type} [Nonempty A] (l : List A),
    ({x : A | x ∈ l}.Finite ∧ {x : A | x ∈ l}.ncard = l.length) = List.Pairwise (fun (x y : A) ↦ ¬x = y) l

axiom hol_SURJECTIVE_IFF_INJECTIVE_GEN :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (t : Set B) (f : A → B),
    s.Finite ∧ t.Finite ∧ CARD s = CARD t ∧ f '' s ⊆ t →
      (∀ y ∈ t, ∃ x ∈ s, f x = y) = ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y

axiom hol_SURJECTIVE_IFF_INJECTIVE :
  ∀ {A : Type} [Nonempty A] (s : Set A) (f : A → A),
    s.Finite ∧ f '' s ⊆ s → (∀ y ∈ s, ∃ x ∈ s, f x = y) = ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y

axiom hol_IMAGE_IMP_INJECTIVE_GEN :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (t : Set B) (f : A → B),
    s.Finite ∧ CARD s = CARD t ∧ f '' s = t → ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y

axiom hol_IMAGE_IMP_INJECTIVE :
  ∀ {A : Type} [Nonempty A] (s : Set A) (f : A → A),
    s.Finite ∧ f '' s = s → ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y

axiom hol_HAS_SIZE_IMAGE_INJ_RESTRICT :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B) (s : Set A) (t P : Set B) (n : ℕ),
    s.Finite ∧
        t.Finite ∧
          CARD s = CARD t ∧
            f '' s ⊆ t ∧
              (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) ∧
                {GEN_PVAR_219 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P (f x)) ∧ GEN_PVAR_219 = x'} x}.Finite ∧
                  {GEN_PVAR_219 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P (f x)) ∧ GEN_PVAR_219 = x'} x}.ncard = n →
      {GEN_PVAR_220 : B | ∃ (x : B), {x' : B | (x ∈ t ∧ P x) ∧ GEN_PVAR_220 = x'} x}.Finite ∧
        {GEN_PVAR_220 : B | ∃ (x : B), {x' : B | (x ∈ t ∧ P x) ∧ GEN_PVAR_220 = x'} x}.ncard = n

axiom hol_CARD_LE_INJ :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (t : Set B),
    s.Finite ∧ t.Finite ∧ CARD s ≤ CARD t → ∃ (f : A → B), f '' s ⊆ t ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y

axiom hol_FORALL_IN_CLAUSES :
  ∀ {A : Type} [Nonempty A],
    (∀ (P : Set A), (∀ x ∈ (∅ : Set A), P x) = True) ∧
      ∀ (P : Set A) (a : A) (s : Set A), (∀ x ∈ insert a s, P x) = (P a ∧ ∀ x ∈ s, P x)

axiom hol_EXISTS_IN_CLAUSES :
  ∀ {A : Type} [Nonempty A],
    (∀ (P : Set A), (∃ x ∈ (∅ : Set A), P x) = False) ∧
      ∀ (P : Set A) (a : A) (s : Set A), (∃ x ∈ insert a s, P x) = (P a ∨ ∃ x ∈ s, P x)

axiom hol_INJECTIVE_ON_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (u : Set A),
    (∀ (s t : Set A), s ⊆ u ∧ t ⊆ u ∧ f '' s = f '' t → s = t) = ∀ (x y : A), x ∈ u ∧ y ∈ u ∧ f x = f y → x = y

axiom hol_INJECTIVE_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (s t : Set A), f '' s = f '' t → s = t) = ∀ (x y : A), f x = f y → x = y

axiom hol_SURJECTIVE_ON_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (u : Set A) (v : Set B),
    (∀ t ⊆ v, ∃ s ⊆ u, f '' s = t) = ∀ y ∈ v, ∃ x ∈ u, f x = y

axiom hol_SURJECTIVE_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (t : Set B), ∃ (s : Set A), f '' s = t) = ∀ (y : B), ∃ (x : A), f x = y

axiom hol_INJECTIVE_ON_PREIMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A) (u : Set B),
    (∀ (t t' : Set B),
        t ⊆ u ∧
            t' ⊆ u ∧
              {GEN_PVAR_222 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ f x ∈ t) ∧ GEN_PVAR_222 = x'} x} =
                {GEN_PVAR_223 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ f x ∈ t') ∧ GEN_PVAR_223 = x'} x} →
          t = t') =
      (u ⊆ f '' s)

axiom hol_SURJECTIVE_ON_PREIMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (s : Set A) (u : Set B),
    (∀ k ⊆ s, ∃ t ⊆ u, {GEN_PVAR_224 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ f x ∈ t) ∧ GEN_PVAR_224 = x'} x} = k) =
      (f '' s ⊆ u ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y)

axiom hol_INJECTIVE_PREIMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (t t' : Set B),
        {GEN_PVAR_225 : A | ∃ (x : A), {x' : A | f x ∈ t ∧ GEN_PVAR_225 = x'} x} =
            {GEN_PVAR_226 : A | ∃ (x : A), {x' : A | f x ∈ t' ∧ GEN_PVAR_226 = x'} x} →
          t = t') =
      (f '' (Set.univ : Set A) = (Set.univ : Set B))

axiom hol_SURJECTIVE_PREIMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (k : Set A), ∃ (t : Set B), {GEN_PVAR_227 : A | ∃ (x : A), {x' : A | f x ∈ t ∧ GEN_PVAR_227 = x'} x} = k) =
      ∀ (x y : A), f x = f y → x = y

axiom hol_CARD_EQ_BIJECTION :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (t : Set B),
    s.Finite ∧ t.Finite ∧ CARD s = CARD t →
      ∃ (f : A → B), (∀ x ∈ s, f x ∈ t) ∧ (∀ y ∈ t, ∃ x ∈ s, f x = y) ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y

axiom hol_CARD_EQ_BIJECTIONS :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (t : Set B),
    s.Finite ∧ t.Finite ∧ CARD s = CARD t →
      ∃ (f : A → B) (g : B → A), (∀ x ∈ s, f x ∈ t ∧ g (f x) = x) ∧ ∀ y ∈ t, g y ∈ s ∧ f (g y) = y

axiom hol_CARD_EQ_BIJECTIONS_SPECIAL :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (t : Set B) (a : A) (b : B),
    s.Finite ∧ t.Finite ∧ CARD s = CARD t ∧ a ∈ s ∧ b ∈ t →
      ∃ (f : A → B) (g : B → A), f a = b ∧ g b = a ∧ (∀ x ∈ s, f x ∈ t ∧ g (f x) = x) ∧ ∀ y ∈ t, g y ∈ s ∧ f (g y) = y

axiom hol_BIJECTIONS_HAS_SIZE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (n : ℕ) (s : Set A) (t : Set B) (f : A → B) (g : B → A),
    (∀ x ∈ s, f x ∈ t ∧ g (f x) = x) ∧ (∀ y ∈ t, g y ∈ s ∧ f (g y) = y) ∧ s.Finite ∧ s.ncard = n →
      t.Finite ∧ t.ncard = n

axiom hol_BIJECTIONS_HAS_SIZE_EQ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B) (f : A → B) (g : B → A),
    ((∀ x ∈ s, f x ∈ t ∧ g (f x) = x) ∧ ∀ y ∈ t, g y ∈ s ∧ f (g y) = y) →
      ∀ (n : ℕ), (s.Finite ∧ s.ncard = n) = (t.Finite ∧ t.ncard = n)

axiom hol_BIJECTIONS_CARD_EQ :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (t : Set B) (f : A → B) (g : B → A),
    ((s.Finite ∨ t.Finite) ∧ (∀ x ∈ s, f x ∈ t ∧ g (f x) = x) ∧ ∀ y ∈ t, g y ∈ s ∧ f (g y) = y) → CARD s = CARD t

axiom hol_WF_FINITE :
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    ((∀ (x : A), ¬lt2 x x) ∧
        (∀ (x y z : A), lt2 x y ∧ lt2 y z → lt2 x z) ∧
          ∀ (x : A), {GEN_PVAR_229 : A | ∃ (y : A), {x' : A | lt2 y x ∧ GEN_PVAR_229 = x'} y}.Finite) →
      WellFounded lt2

axiom hol_WF_PSUBSET :
  ∀ {A : Type} [Nonempty A] (s : Set A), s.Finite → WellFounded fun (t1 t2 : Set A) ↦ t1 ⊂ t2 ∧ t2 ⊆ s

axiom hol_le_c :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (t : Set B) (s : Set A),
    (Cardinal.lift.{0, 0} (Cardinal.mk ↑s) ≤ Cardinal.lift.{0, 0} (Cardinal.mk ↑t)) =
      ∃ (f : A → B), (∀ x ∈ s, f x ∈ t) ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y

axiom hol_lt_c :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (t : Set B) (s : Set A),
    (Cardinal.lift.{0, 0} (Cardinal.mk ↑s) < Cardinal.lift.{0, 0} (Cardinal.mk ↑t)) =
      (Cardinal.lift.{0, 0} (Cardinal.mk ↑s) ≤ Cardinal.lift.{0, 0} (Cardinal.mk ↑t) ∧
        ¬Cardinal.lift.{0, 0} (Cardinal.mk ↑t) ≤ Cardinal.lift.{0, 0} (Cardinal.mk ↑s))

axiom hol_eq_c :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (t : Set B) (s : Set A),
    (Cardinal.lift.{0, 0} (Cardinal.mk ↑s) = Cardinal.lift.{0, 0} (Cardinal.mk ↑t)) =
      ∃ (f : A → B), (∀ x ∈ s, f x ∈ t) ∧ ∀ y ∈ t, ∃! x : A, x ∈ s ∧ f x = y

axiom hol_ge_c :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (t : Set B) (s : Set A),
    (Cardinal.lift.{0, 0} (Cardinal.mk ↑t) ≤ Cardinal.lift.{0, 0} (Cardinal.mk ↑s)) =
      (Cardinal.lift.{0, 0} (Cardinal.mk ↑t) ≤ Cardinal.lift.{0, 0} (Cardinal.mk ↑s))

axiom hol_gt_c :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (t : Set B) (s : Set A),
    (Cardinal.lift.{0, 0} (Cardinal.mk ↑t) < Cardinal.lift.{0, 0} (Cardinal.mk ↑s)) =
      (Cardinal.lift.{0, 0} (Cardinal.mk ↑t) < Cardinal.lift.{0, 0} (Cardinal.mk ↑s))

axiom hol_LE_C :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set B) (t : Set A),
    (Cardinal.lift.{0, 0} (Cardinal.mk ↑s) ≤ Cardinal.lift.{0, 0} (Cardinal.mk ↑t)) =
      ∃ (g : A → B), ∀ x ∈ s, ∃ y ∈ t, g y = x

axiom hol_GE_C :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B),
    (Cardinal.lift.{0, 0} (Cardinal.mk ↑t) ≤ Cardinal.lift.{0, 0} (Cardinal.mk ↑s)) =
      ∃ (f : A → B), ∀ y ∈ t, ∃ x ∈ s, y = f x

axiom hol_COUNTABLE :
  ∀ {A : Type} [Nonempty A] (t : Set A),
    t.Countable = (Cardinal.lift.{0, 0} (Cardinal.mk ↑t) ≤ Cardinal.lift.{0, 0} (Cardinal.mk ↑(Set.univ : Set ℕ)))

axiom hol_sup :
  ∀ (s : Set ℝ), sup s = Classical.epsilon fun (a : ℝ) ↦ (∀ x ∈ s, x ≤ a) ∧ ∀ (b : ℝ), (∀ x ∈ s, x ≤ b) → a ≤ b

axiom hol_SUP_EQ :
  ∀ (s t : Set ℝ), (∀ (b : ℝ), (∀ x ∈ s, x ≤ b) = ∀ x ∈ t, x ≤ b) → sup s = sup t

axiom hol_SUP :
  ∀ (s : Set ℝ),
    (¬s = (∅ : Set ℝ) ∧ ∃ (b : ℝ), ∀ x ∈ s, x ≤ b) → (∀ x ∈ s, x ≤ sup s) ∧ ∀ (b : ℝ), (∀ x ∈ s, x ≤ b) → sup s ≤ b

axiom hol_SUP_FINITE_LEMMA :
  ∀ (s : Set ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → ∃ b ∈ s, ∀ x ∈ s, x ≤ b

axiom hol_SUP_FINITE :
  ∀ (s : Set ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → sup s ∈ s ∧ ∀ x ∈ s, x ≤ sup s

axiom hol_REAL_LE_SUP_FINITE :
  ∀ (s : Set ℝ) (a : ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → (a ≤ sup s) = ∃ x ∈ s, a ≤ x

axiom hol_REAL_SUP_LE_FINITE :
  ∀ (s : Set ℝ) (a : ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → (sup s ≤ a) = ∀ x ∈ s, x ≤ a

axiom hol_REAL_LT_SUP_FINITE :
  ∀ (s : Set ℝ) (a : ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → (a < sup s) = ∃ x ∈ s, a < x

axiom hol_REAL_SUP_LT_FINITE :
  ∀ (s : Set ℝ) (a : ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → (sup s < a) = ∀ x ∈ s, x < a

axiom hol_REAL_SUP_UNIQUE :
  ∀ (s : Set ℝ) (b : ℝ), ((∀ x ∈ s, x ≤ b) ∧ ∀ b' < b, ∃ x ∈ s, b' < x) → sup s = b

axiom hol_REAL_SUP_LE :
  ∀ (s : Set ℝ) (b : ℝ), (¬s = (∅ : Set ℝ) ∧ ∀ x ∈ s, x ≤ b) → sup s ≤ b

axiom hol_REAL_SUP_LE_SUBSET :
  ∀ (s t : Set ℝ), (¬s = (∅ : Set ℝ) ∧ s ⊆ t ∧ ∃ (b : ℝ), ∀ x ∈ t, x ≤ b) → sup s ≤ sup t

axiom hol_REAL_SUP_BOUNDS :
  ∀ (s : Set ℝ) (a b : ℝ), (¬s = (∅ : Set ℝ) ∧ ∀ x ∈ s, a ≤ x ∧ x ≤ b) → a ≤ sup s ∧ sup s ≤ b

axiom hol_REAL_ABS_SUP_LE :
  ∀ (s : Set ℝ) (a : ℝ), (¬s = (∅ : Set ℝ) ∧ ∀ x ∈ s, |(x)| ≤ a) → |(sup s)| ≤ a

axiom hol_REAL_SUP_ASCLOSE :
  ∀ (s : Set ℝ) (l e : ℝ), (¬s = (∅ : Set ℝ) ∧ ∀ x ∈ s, |(x - l)| ≤ e) → |(sup s - l)| ≤ e

axiom hol_SUP_UNIQUE_FINITE :
  ∀ (a : ℝ) (s : Set ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → (sup s = a) = (a ∈ s ∧ ∀ y ∈ s, y ≤ a)

axiom hol_SUP_INSERT_FINITE :
  ∀ (x : ℝ) (s : Set ℝ), s.Finite → sup (insert x s) = if s = (∅ : Set ℝ) then x else max x (sup s)

axiom hol_SUP_SING :
  ∀ (a : ℝ), sup (insert a (∅ : Set ℝ)) = a

axiom hol_SUP_INSERT_INSERT :
  ∀ (a b : ℝ) (s : Set ℝ), sup (insert b (insert a s)) = sup (insert (max a b) s)

axiom hol_REAL_LE_SUP :
  ∀ (s : Set ℝ) (a b y : ℝ), (y ∈ s ∧ a ≤ y ∧ ∀ x ∈ s, x ≤ b) → a ≤ sup s

axiom hol_REAL_SUP_LE_EQ :
  ∀ (s : Set ℝ) (y : ℝ), (¬s = (∅ : Set ℝ) ∧ ∃ (b : ℝ), ∀ x ∈ s, x ≤ b) → (sup s ≤ y) = ∀ x ∈ s, x ≤ y

axiom hol_SUP_UNIQUE :
  ∀ (s : Set ℝ) (b : ℝ), (∀ (c : ℝ), (∀ x ∈ s, x ≤ c) = (b ≤ c)) → sup s = b

axiom hol_SUP_UNION :
  ∀ (s t : Set ℝ),
    (¬s = (∅ : Set ℝ) ∧ ¬t = (∅ : Set ℝ) ∧ (∃ (b : ℝ), ∀ x ∈ s, x ≤ b) ∧ ∃ (c : ℝ), ∀ x ∈ t, x ≤ c) →
      sup (s ∪ t) = max (sup s) (sup t)

axiom hol_ELEMENT_LE_SUP :
  ∀ (s : Set ℝ) (a : ℝ), (∃ (b : ℝ), ∀ x ∈ s, x ≤ b) ∧ a ∈ s → a ≤ sup s

axiom hol_SUP_APPROACH :
  ∀ (s : Set ℝ) (c : ℝ), ¬s = (∅ : Set ℝ) ∧ (∃ (b : ℝ), ∀ x ∈ s, x ≤ b) ∧ c < sup s → ∃ x ∈ s, c < x

axiom hol_REAL_MAX_SUP :
  ∀ (x y : ℝ), max x y = sup (insert x (insert y (∅ : Set ℝ)))

axiom hol_inf :
  ∀ (s : Set ℝ), inf s = Classical.epsilon fun (a : ℝ) ↦ (∀ x ∈ s, a ≤ x) ∧ ∀ (b : ℝ), (∀ x ∈ s, b ≤ x) → b ≤ a

axiom hol_INF_EQ :
  ∀ (s t : Set ℝ), (∀ (a : ℝ), (∀ x ∈ s, a ≤ x) = ∀ x ∈ t, a ≤ x) → inf s = inf t

axiom hol_INF :
  ∀ (s : Set ℝ),
    (¬s = (∅ : Set ℝ) ∧ ∃ (b : ℝ), ∀ x ∈ s, b ≤ x) → (∀ x ∈ s, inf s ≤ x) ∧ ∀ (b : ℝ), (∀ x ∈ s, b ≤ x) → b ≤ inf s

axiom hol_INF_FINITE_LEMMA :
  ∀ (s : Set ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → ∃ b ∈ s, ∀ x ∈ s, b ≤ x

axiom hol_INF_FINITE :
  ∀ (s : Set ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → inf s ∈ s ∧ ∀ x ∈ s, inf s ≤ x

axiom hol_REAL_LE_INF_FINITE :
  ∀ (s : Set ℝ) (a : ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → (a ≤ inf s) = ∀ x ∈ s, a ≤ x

axiom hol_REAL_INF_LE_FINITE :
  ∀ (s : Set ℝ) (a : ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → (inf s ≤ a) = ∃ x ∈ s, x ≤ a

axiom hol_REAL_LT_INF_FINITE :
  ∀ (s : Set ℝ) (a : ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → (a < inf s) = ∀ x ∈ s, a < x

axiom hol_REAL_INF_LT_FINITE :
  ∀ (s : Set ℝ) (a : ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → (inf s < a) = ∃ x ∈ s, x < a

axiom hol_REAL_INF_UNIQUE :
  ∀ (s : Set ℝ) (b : ℝ), ((∀ x ∈ s, b ≤ x) ∧ ∀ (b' : ℝ), b < b' → ∃ x ∈ s, x < b') → inf s = b

axiom hol_REAL_LE_INF :
  ∀ (s : Set ℝ) (b : ℝ), (¬s = (∅ : Set ℝ) ∧ ∀ x ∈ s, b ≤ x) → b ≤ inf s

axiom hol_REAL_LE_INF_SUBSET :
  ∀ (s t : Set ℝ), (¬t = (∅ : Set ℝ) ∧ t ⊆ s ∧ ∃ (b : ℝ), ∀ x ∈ s, b ≤ x) → inf s ≤ inf t

axiom hol_REAL_INF_BOUNDS :
  ∀ (s : Set ℝ) (a b : ℝ), (¬s = (∅ : Set ℝ) ∧ ∀ x ∈ s, a ≤ x ∧ x ≤ b) → a ≤ inf s ∧ inf s ≤ b

axiom hol_REAL_ABS_INF_LE :
  ∀ (s : Set ℝ) (a : ℝ), (¬s = (∅ : Set ℝ) ∧ ∀ x ∈ s, |(x)| ≤ a) → |(inf s)| ≤ a

axiom hol_REAL_INF_ASCLOSE :
  ∀ (s : Set ℝ) (l e : ℝ), (¬s = (∅ : Set ℝ) ∧ ∀ x ∈ s, |(x - l)| ≤ e) → |(inf s - l)| ≤ e

axiom hol_INF_UNIQUE_FINITE :
  ∀ (a : ℝ) (s : Set ℝ), s.Finite ∧ ¬s = (∅ : Set ℝ) → (inf s = a) = (a ∈ s ∧ ∀ y ∈ s, a ≤ y)

axiom hol_INF_INSERT_FINITE :
  ∀ (x : ℝ) (s : Set ℝ), s.Finite → inf (insert x s) = if s = (∅ : Set ℝ) then x else min x (inf s)

axiom hol_INF_SING :
  ∀ (a : ℝ), inf (insert a (∅ : Set ℝ)) = a

axiom hol_INF_INSERT_INSERT :
  ∀ (a b : ℝ) (s : Set ℝ), inf (insert b (insert a s)) = inf (insert (min a b) s)

axiom hol_REAL_SUP_EQ_INF :
  ∀ (s : Set ℝ),
    (¬s = (∅ : Set ℝ) ∧ ∃ (B : ℝ), ∀ x ∈ s, |(x)| ≤ B) → (sup s = inf s) = ∃ (a : ℝ), s = insert a (∅ : Set ℝ)

axiom hol_REAL_INF_LE :
  ∀ (s : Set ℝ) (a b y : ℝ), (y ∈ s ∧ y ≤ b ∧ ∀ x ∈ s, a ≤ x) → inf s ≤ b

axiom hol_REAL_LE_INF_EQ :
  ∀ (s : Set ℝ) (y : ℝ), (¬s = (∅ : Set ℝ) ∧ ∃ (b : ℝ), ∀ x ∈ s, b ≤ x) → (y ≤ inf s) = ∀ x ∈ s, y ≤ x

axiom hol_INF_UNIQUE :
  ∀ (s : Set ℝ) (b : ℝ), (∀ (c : ℝ), (∀ x ∈ s, c ≤ x) = (c ≤ b)) → inf s = b

axiom hol_INF_UNION :
  ∀ (s t : Set ℝ),
    (¬s = (∅ : Set ℝ) ∧ ¬t = (∅ : Set ℝ) ∧ (∃ (b : ℝ), ∀ x ∈ s, b ≤ x) ∧ ∃ (c : ℝ), ∀ x ∈ t, c ≤ x) →
      inf (s ∪ t) = min (inf s) (inf t)

axiom hol_INF_LE_ELEMENT :
  ∀ (s : Set ℝ) (a : ℝ), (∃ (b : ℝ), ∀ x ∈ s, b ≤ x) ∧ a ∈ s → inf s ≤ a

axiom hol_INF_APPROACH :
  ∀ (s : Set ℝ) (c : ℝ), ¬s = (∅ : Set ℝ) ∧ (∃ (b : ℝ), ∀ x ∈ s, b ≤ x) ∧ inf s < c → ∃ x ∈ s, x < c

axiom hol_REAL_MIN_INF :
  ∀ (x y : ℝ), min x y = inf (insert x (insert y (∅ : Set ℝ)))

axiom hol_has_inf :
  ∀ (s : Set ℝ) (b : ℝ), IsGLB s b = ∀ (c : ℝ), (∀ x ∈ s, c ≤ x) = (c ≤ b)

axiom hol_has_sup :
  ∀ (s : Set ℝ) (b : ℝ), IsLUB s b = ∀ (c : ℝ), (∀ x ∈ s, x ≤ c) = (b ≤ c)

axiom hol_HAS_INF_LBOUND :
  ∀ (s : Set ℝ) (b x : ℝ), IsGLB s b ∧ x ∈ s → b ≤ x

axiom hol_HAS_SUP_UBOUND :
  ∀ (s : Set ℝ) (b x : ℝ), IsLUB s b ∧ x ∈ s → x ≤ b

axiom hol_HAS_INF_INF :
  ∀ (s : Set ℝ) (l : ℝ), IsGLB s l = (¬s = (∅ : Set ℝ) ∧ (∃ (b : ℝ), ∀ x ∈ s, b ≤ x) ∧ inf s = l)

axiom hol_HAS_SUP_SUP :
  ∀ (s : Set ℝ) (l : ℝ), IsLUB s l = (¬s = (∅ : Set ℝ) ∧ (∃ (b : ℝ), ∀ x ∈ s, x ≤ b) ∧ sup s = l)

axiom hol_INF_EXISTS :
  ∀ (s : Set ℝ), (∃ (l : ℝ), IsGLB s l) = (¬s = (∅ : Set ℝ) ∧ ∃ (b : ℝ), ∀ x ∈ s, b ≤ x)

axiom hol_SUP_EXISTS :
  ∀ (s : Set ℝ), (∃ (l : ℝ), IsLUB s l) = (¬s = (∅ : Set ℝ) ∧ ∃ (b : ℝ), ∀ x ∈ s, x ≤ b)

axiom hol_HAS_INF_APPROACH :
  ∀ (s : Set ℝ) (l c : ℝ), IsGLB s l ∧ l < c → ∃ x ∈ s, x < c

axiom hol_HAS_SUP_APPROACH :
  ∀ (s : Set ℝ) (l c : ℝ), IsLUB s l ∧ c < l → ∃ x ∈ s, c < x

axiom hol_HAS_INF :
  ∀ (s : Set ℝ) (l : ℝ), IsGLB s l = (¬s = (∅ : Set ℝ) ∧ (∀ x ∈ s, l ≤ x) ∧ ∀ (c : ℝ), l < c → ∃ x ∈ s, x < c)

axiom hol_HAS_SUP :
  ∀ (s : Set ℝ) (l : ℝ), IsLUB s l = (¬s = (∅ : Set ℝ) ∧ (∀ x ∈ s, x ≤ l) ∧ ∀ c < l, ∃ x ∈ s, c < x)

axiom hol_HAS_INF_LE :
  ∀ (s t : Set ℝ) (l m : ℝ), (IsGLB s l ∧ IsGLB t m ∧ ∀ y ∈ t, ∃ x ∈ s, x ≤ y) → l ≤ m

axiom hol_HAS_SUP_LE :
  ∀ (s t : Set ℝ) (l m : ℝ), (IsLUB s l ∧ IsLUB t m ∧ ∀ y ∈ t, ∃ x ∈ s, y ≤ x) → m ≤ l
