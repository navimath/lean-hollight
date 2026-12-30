import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_numseg :
  ∀ (m n : ℕ), Set.Icc m n = {GEN_PVAR_231 : ℕ | ∃ (x : ℕ), {x' : ℕ | (m ≤ x ∧ x ≤ n) ∧ GEN_PVAR_231 = x'} x}

axiom hol_FINITE_NUMSEG :
  ∀ (m n : ℕ), (Set.Icc m n).Finite

axiom hol_NUMSEG_COMBINE_R :
  ∀ (m p n : ℕ),
    m ≤ p + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ p ≤ n →
      Set.Icc m p ∪ Set.Icc (p + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) n = Set.Icc m n

axiom hol_NUMSEG_COMBINE_L :
  ∀ (m p n : ℕ),
    m ≤ p ∧ p ≤ n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) →
      Set.Icc m (p - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∪ Set.Icc p n = Set.Icc m n

axiom hol_NUMSEG_LREC :
  ∀ (m n : ℕ), m ≤ n → insert m (Set.Icc (m + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) n) = Set.Icc m n

axiom hol_NUMSEG_RREC :
  ∀ (m n : ℕ), m ≤ n → insert n (Set.Icc m (n - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) = Set.Icc m n

axiom hol_NUMSEG_REC :
  ∀ (m n : ℕ), m ≤ n + (1 : ℕ) → Set.Icc m (n + (1 : ℕ)) = insert (n + (1 : ℕ)) (Set.Icc m n)

axiom hol_IN_NUMSEG :
  ∀ (m n p : ℕ), (p ∈ Set.Icc m n) = (m ≤ p ∧ p ≤ n)

axiom hol_IN_NUMSEG_0 :
  ∀ (m n : ℕ), (m ∈ Set.Icc (0 : ℕ) n) = (m ≤ n)

axiom hol_NUMSEG_SING :
  ∀ (n : ℕ), Set.Icc n n = insert n (∅ : Set ℕ)

axiom hol_NUMSEG_EMPTY :
  ∀ (m n : ℕ), (Set.Icc m n = (∅ : Set ℕ)) = (n < m)

axiom hol_EMPTY_NUMSEG :
  ∀ (m n : ℕ), n < m → Set.Icc m n = (∅ : Set ℕ)

axiom hol_FINITE_SUBSET_NUMSEG :
  ∀ (s : Set ℕ), s.Finite = ∃ (n : ℕ), s ⊆ Set.Icc (0 : ℕ) n

axiom hol_CARD_NUMSEG_LEMMA :
  ∀ (m d : ℕ), CARD (Set.Icc m (m + d)) = d + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_CARD_NUMSEG :
  ∀ (m n : ℕ), CARD (Set.Icc m n) = n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) - m

axiom hol_HAS_SIZE_NUMSEG :
  ∀ (m n : ℕ), (Set.Icc m n).Finite ∧ (Set.Icc m n).ncard = n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) - m

axiom hol_CARD_NUMSEG_1 :
  ∀ (n : ℕ), CARD (Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) n) = n

axiom hol_HAS_SIZE_NUMSEG_1 :
  ∀ (n : ℕ), (Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) n).Finite ∧ (Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) n).ncard = n

axiom hol_NUMSEG_CLAUSES :
  (∀ (m : ℕ), Set.Icc m (0 : ℕ) = if m = (0 : ℕ) then insert (0 : ℕ) (∅ : Set ℕ) else (∅ : Set ℕ)) ∧
    ∀ (m n : ℕ), Set.Icc m (n + (1 : ℕ)) = if m ≤ n + (1 : ℕ) then insert (n + (1 : ℕ)) (Set.Icc m n) else Set.Icc m n

axiom hol_FINITE_INDEX_NUMSEG :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A),
    s.Finite =
      ∃ (f : ℕ → A),
        (∀ (i j : ℕ),
            i ∈ Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) (CARD s) ∧
                j ∈ Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) (CARD s) ∧ f i = f j →
              i = j) ∧
          s = f '' Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) (CARD s)

axiom hol_FINITE_INDEX_NUMBERS :
  ∀ {A : Type} [Nonempty A] (s : Set A),
    s.Finite = ∃ (k : Set ℕ) (f : ℕ → A), (∀ (i j : ℕ), i ∈ k ∧ j ∈ k ∧ f i = f j → i = j) ∧ k.Finite ∧ s = f '' k

axiom hol_INTER_NUMSEG :
  ∀ (m n p q : ℕ), Set.Icc m n ∩ Set.Icc p q = Set.Icc (max m p) (min n q)

axiom hol_DISJOINT_NUMSEG :
  ∀ (m n p q : ℕ), Disjoint (Set.Icc m n) (Set.Icc p q) = (n < p ∨ q < m ∨ n < m ∨ q < p)

axiom hol_NUMSEG_ADD_SPLIT :
  ∀ (m n p : ℕ),
    m ≤ n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) →
      Set.Icc m (n + p) = Set.Icc m n ∪ Set.Icc (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) (n + p)

axiom hol_NUMSEG_OFFSET_IMAGE :
  ∀ (m n p : ℕ), Set.Icc (m + p) (n + p) = (fun (i : ℕ) ↦ i + p) '' Set.Icc m n

axiom hol_SUBSET_NUMSEG :
  ∀ (m n p q : ℕ), (Set.Icc m n ⊆ Set.Icc p q) = (n < m ∨ p ≤ m ∧ n ≤ q)

axiom hol_NUMSEG_LE :
  ∀ (n : ℕ), {GEN_PVAR_233 : ℕ | ∃ (x : ℕ), {x' : ℕ | x ≤ n ∧ GEN_PVAR_233 = x'} x} = Set.Icc (0 : ℕ) n

axiom hol_NUMSEG_LT :
  ∀ (n : ℕ),
    {GEN_PVAR_234 : ℕ | ∃ (x : ℕ), {x' : ℕ | x < n ∧ GEN_PVAR_234 = x'} x} =
      if n = (0 : ℕ) then (∅ : Set ℕ) else Set.Icc (0 : ℕ) (n - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))

axiom hol_TOPOLOGICAL_SORT :
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    ((∀ (x y : A), lt2 x y ∧ lt2 y x → x = y) ∧ ∀ (x y z : A), lt2 x y ∧ lt2 y z → lt2 x z) →
      ∀ (n : ℕ) (s : Set A),
        s.Finite ∧ s.ncard = n →
          ∃ (f : ℕ → A),
            s = f '' Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) n ∧
              ∀ (j k : ℕ),
                j ∈ Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) n ∧ k ∈ Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) n ∧ j < k →
                  ¬lt2 (f k) (f j)

axiom hol_FINITE_INT_SEG :
  (∀ (l r : ℤ), {GEN_PVAR_235 : ℤ | ∃ (x : ℤ), {x' : ℤ | (l ≤ x ∧ x ≤ r) ∧ GEN_PVAR_235 = x'} x}.Finite) ∧
    (∀ (l r : ℤ), {GEN_PVAR_236 : ℤ | ∃ (x : ℤ), {x' : ℤ | (l ≤ x ∧ x < r) ∧ GEN_PVAR_236 = x'} x}.Finite) ∧
      (∀ (l r : ℤ), {GEN_PVAR_237 : ℤ | ∃ (x : ℤ), {x' : ℤ | (l < x ∧ x ≤ r) ∧ GEN_PVAR_237 = x'} x}.Finite) ∧
        ∀ (l r : ℤ), {GEN_PVAR_238 : ℤ | ∃ (x : ℤ), {x' : ℤ | (l < x ∧ x < r) ∧ GEN_PVAR_238 = x'} x}.Finite

axiom hol_neutral :
  ∀ {A : Type} [inst : Nonempty A] (op : A → A → A),
    neutral op = Classical.epsilon fun (x : A) ↦ ∀ (y : A), op x y = y ∧ op y x = y

axiom hol_monoidal :
  ∀ {A : Type} [inst : Nonempty A] (op : A → A → A),
    monoidal op =
      ((∀ (x y : A), op x y = op y x) ∧
        (∀ (x y z : A), op x (op y z) = op (op x y) z) ∧ ∀ (x : A), op (neutral op) x = x)

axiom hol_MONOIDAL_AC :
  ∀ {A : Type} [inst : Nonempty A] (op : A → A → A),
    monoidal op →
      (∀ (a : A), op (neutral op) a = a) ∧
        (∀ (a : A), op a (neutral op) = a) ∧
          (∀ (a b : A), op a b = op b a) ∧
            (∀ (a b c : A), op (op a b) c = op a (op b c)) ∧ ∀ (a b c : A), op a (op b c) = op b (op a c)

axiom hol_support :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (f : A → B) (op : B → B → B),
    support op f s = {GEN_PVAR_239 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ ¬f x = neutral op) ∧ GEN_PVAR_239 = x'} x}

axiom hol_iterate :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B) (s : Set A) (op : B → B → B),
    iterate op s f =
      if (support op f s).Finite then ITSET (fun (x : A) (a : B) ↦ op (f x) a) (support op f s) (neutral op)
      else neutral op

axiom hol_IN_SUPPORT :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B) (f : A → B) (x : A) (s : Set A),
    (x ∈ support op f s) = (x ∈ s ∧ ¬f x = neutral op)

axiom hol_SUPPORT_SUPPORT :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B) (f : A → B) (s : Set A),
    support op f (support op f s) = support op f s

axiom hol_SUPPORT_EMPTY :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B) (f : A → B) (s : Set A),
    (∀ x ∈ s, f x = neutral op) = (support op f s = (∅ : Set A))

axiom hol_SUPPORT_SUBSET :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B) (f : A → B) (s : Set A), support op f s ⊆ s

axiom hol_FINITE_SUPPORT :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B) (f : A → B) (s : Set A),
    s.Finite → (support op f s).Finite

axiom hol_SUPPORT_CLAUSES :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (op : C → C → C),
    (∀ (f : A → C), support op f (∅ : Set A) = (∅ : Set A)) ∧
      (∀ (f : A → C) (x : A) (s : Set A),
          support op f (insert x s) = if f x = neutral op then support op f s else insert x (support op f s)) ∧
        (∀ (f : A → C) (x : A) (s : Set A), support op f (s \ {x}) = support op f s \ {x}) ∧
          (∀ (f : A → C) (s t : Set A), support op f (s ∪ t) = support op f s ∪ support op f t) ∧
            (∀ (f : A → C) (s t : Set A), support op f (s ∩ t) = support op f s ∩ support op f t) ∧
              (∀ (f : A → C) (s t : Set A), support op f (s \ t) = support op f s \ support op f t) ∧
                ∀ (f : A → B) (g : B → C) (s : Set A), support op g (f '' s) = f '' support op (g ∘ f) s

axiom hol_SUPPORT_DELTA :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B) (s : Set A) (f : A → B) (a : A),
    support op (fun (x : A) ↦ if x = a then f x else neutral op) s =
      if a ∈ s then support op f (insert a (∅ : Set A)) else (∅ : Set A)

axiom hol_FINITE_SUPPORT_DELTA :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (s : Set A) (op : B → B → B) (f : A → B) (a : A),
    (support op (fun (x : A) ↦ if x = a then f x else neutral op) s).Finite

axiom hol_ITERATE_SUPPORT :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B) (f : A → B) (s : Set A),
    iterate op (support op f s) f = iterate op s f

axiom hol_ITERATE_EXPAND_CASES :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B) (f : A → B) (s : Set A),
    iterate op s f = if (support op f s).Finite then iterate op (support op f s) f else neutral op

axiom hol_ITERATE_CLAUSES_GEN :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      (∀ (f : A → B), iterate op (∅ : Set A) f = neutral op) ∧
        ∀ (f : A → B) (x : A) (s : Set A),
          (support op f s).Finite →
            iterate op (insert x s) f = if x ∈ s then iterate op s f else op (f x) (iterate op s f)

axiom hol_ITERATE_CLAUSES :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (op : C → C → C),
    monoidal op →
      (∀ (f : A → C), iterate op (∅ : Set A) f = neutral op) ∧
        ∀ (f : B → C) (x : B) (s : Set B),
          s.Finite → iterate op (insert x s) f = if x ∈ s then iterate op s f else op (f x) (iterate op s f)

axiom hol_ITERATE_UNION :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (f : A → B) (s t : Set A),
        s.Finite ∧ t.Finite ∧ Disjoint s t → iterate op (s ∪ t) f = op (iterate op s f) (iterate op t f)

axiom hol_ITERATE_UNION_GEN :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (f : A → B) (s t : Set A),
        (support op f s).Finite ∧ (support op f t).Finite ∧ Disjoint (support op f s) (support op f t) →
          iterate op (s ∪ t) f = op (iterate op s f) (iterate op t f)

axiom hol_ITERATE_DIFF :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (f : A → B) (s t : Set A), s.Finite ∧ t ⊆ s → op (iterate op (s \ t) f) (iterate op t f) = iterate op s f

axiom hol_ITERATE_DIFF_GEN :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (f : A → B) (s t : Set A),
        (support op f s).Finite ∧ support op f t ⊆ support op f s →
          op (iterate op (s \ t) f) (iterate op t f) = iterate op s f

axiom hol_ITERATE_INCL_EXCL :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (s t : Set A) (f : A → B),
        s.Finite ∧ t.Finite → op (iterate op s f) (iterate op t f) = op (iterate op (s ∪ t) f) (iterate op (s ∩ t) f)

axiom hol_ITERATE_CLOSED :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (P : Set B),
        (P (neutral op) ∧ ∀ (x y : B), P x ∧ P y → P (op x y)) →
          ∀ (f : A → B) (s : Set A), (∀ (x : A), x ∈ s ∧ ¬f x = neutral op → P (f x)) → P (iterate op s f)

axiom hol_ITERATE_RELATED :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (R' : B → Set B),
        (R' (neutral op) (neutral op) ∧ ∀ (x1 y1 x2 y2 : B), R' x1 x2 ∧ R' y1 y2 → R' (op x1 y1) (op x2 y2)) →
          ∀ (f g : A → B) (s : Set A), (s.Finite ∧ ∀ x ∈ s, R' (f x) (g x)) → R' (iterate op s f) (iterate op s g)

axiom hol_ITERATE_EQ_NEUTRAL :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op → ∀ (f : A → B) (s : Set A), (∀ x ∈ s, f x = neutral op) → iterate op s f = neutral op

axiom hol_ITERATE_SING :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op → ∀ (f : A → B) (x : A), iterate op (insert x (∅ : Set A)) f = f x

axiom hol_ITERATE_CLOSED_NONEMPTY :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (P : Set B),
        (∀ (x y : B), P x ∧ P y → P (op x y)) →
          ∀ (f : A → B) (s : Set A), (s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ x ∈ s, P (f x)) → P (iterate op s f)

axiom hol_ITERATE_RELATED_NONEMPTY :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (R' : B → Set B),
        (∀ (x1 y1 x2 y2 : B), R' x1 x2 ∧ R' y1 y2 → R' (op x1 y1) (op x2 y2)) →
          ∀ (f g : A → B) (s : Set A),
            (s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ x ∈ s, R' (f x) (g x)) → R' (iterate op s f) (iterate op s g)

axiom hol_ITERATE_DELETE :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (f : A → B) (s : Set A) (a : A), s.Finite ∧ a ∈ s → op (f a) (iterate op (s \ {a}) f) = iterate op s f

axiom hol_ITERATE_DELTA :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (f : A → B) (a : A) (s : Set A),
        (iterate op s fun (x : A) ↦ if x = a then f x else neutral op) = if a ∈ s then f a else neutral op

axiom hol_ITERATE_IMAGE :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (op : C → C → C),
    monoidal op →
      ∀ (f : A → B) (g : B → C) (s : Set A),
        (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) → iterate op (f '' s) g = iterate op s (g ∘ f)

axiom hol_ITERATE_BIJECTION :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (f : A → B) (p : A → A) (s : Set A),
        ((∀ x ∈ s, p x ∈ s) ∧ ∀ y ∈ s, ∃! x : A, x ∈ s ∧ p x = y) → iterate op s f = iterate op s (f ∘ p)

axiom hol_ITERATE_ITERATE_PRODUCT :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (op : C → C → C),
    monoidal op →
      ∀ (s : Set A) (t : A → Set B) (x : A → B → C),
        (s.Finite ∧ ∀ i ∈ s, (t i).Finite) →
          (iterate op s fun (i : A) ↦ iterate op (t i) (x i)) =
            iterate op
              {GEN_PVAR_243 : A × B | ∃ (i : A) (j : B), {x' : A × B | (i ∈ s ∧ j ∈ t i) ∧ GEN_PVAR_243 = x'} (i, j)}
              (Classical.epsilon fun (f : A × B → C) ↦ ∀ (i : A) (j : B), f (i, j) = x i j)

axiom hol_ITERATE_EQ :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op → ∀ (f g : A → B) (s : Set A), (∀ x ∈ s, f x = g x) → iterate op s f = iterate op s g

axiom hol_ITERATE_RESTRICT_SET :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (P s : Set A) (f : A → B),
        iterate op {GEN_PVAR_244 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P x) ∧ GEN_PVAR_244 = x'} x} f =
          iterate op s fun (x : A) ↦ if P x then f x else neutral op

axiom hol_ITERATE_EQ_GENERAL :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (op : C → C → C),
    monoidal op →
      ∀ (s : Set A) (t : Set B) (f : A → C) (g : B → C) (h : A → B),
        ((∀ y ∈ t, ∃! x : A, x ∈ s ∧ h x = y) ∧ ∀ x ∈ s, h x ∈ t ∧ g (h x) = f x) → iterate op s f = iterate op t g

axiom hol_ITERATE_EQ_GENERAL_INVERSES :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (op : C → C → C),
    monoidal op →
      ∀ (s : Set A) (t : Set B) (f : A → C) (g : B → C) (h : A → B) (k : B → A),
        ((∀ y ∈ t, k y ∈ s ∧ h (k y) = y) ∧ ∀ x ∈ s, h x ∈ t ∧ k (h x) = x ∧ g (h x) = f x) →
          iterate op s f = iterate op t g

axiom hol_ITERATE_INJECTION :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (f : A → B) (p : A → A) (s : Set A),
        (s.Finite ∧ (∀ x ∈ s, p x ∈ s) ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ p x = p y → x = y) →
          iterate op s (f ∘ p) = iterate op s f

axiom hol_ITERATE_UNION_NONZERO :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (f : A → B) (s t : Set A),
        (s.Finite ∧ t.Finite ∧ ∀ x ∈ s ∩ t, f x = neutral op) →
          iterate op (s ∪ t) f = op (iterate op s f) (iterate op t f)

axiom hol_ITERATE_OP :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (f g : A → B) (s : Set A),
        s.Finite → (iterate op s fun (x : A) ↦ op (f x) (g x)) = op (iterate op s f) (iterate op s g)

axiom hol_ITERATE_SUPERSET :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (f : A → B) (u v : Set A),
        (u ⊆ v ∧ ∀ (x : A), x ∈ v ∧ x ∉ u → f x = neutral op) → iterate op v f = iterate op u f

axiom hol_ITERATE_UNIV :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (f : A → B) (s : Set A), support op f (Set.univ : Set A) ⊆ s → iterate op s f = iterate op (Set.univ : Set A) f

axiom hol_ITERATE_SWAP :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (op : C → C → C),
    monoidal op →
      ∀ (f : A → B → C) (s : Set A) (t : Set B),
        s.Finite ∧ t.Finite →
          (iterate op s fun (i : A) ↦ iterate op t (f i)) = iterate op t fun (j : B) ↦ iterate op s fun (i : A) ↦ f i j

axiom hol_ITERATE_IMAGE_NONZERO :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (op : C → C → C),
    monoidal op →
      ∀ (g : B → C) (f : A → B) (s : Set A),
        (s.Finite ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y ∧ f x = f y → g (f x) = neutral op) →
          iterate op (f '' s) g = iterate op s (g ∘ f)

axiom hol_ITERATE_IMAGE_GEN :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (op : C → C → C),
    monoidal op →
      ∀ (f : A → B) (g : A → C) (s : Set A),
        s.Finite →
          iterate op s g =
            iterate op (f '' s) fun (y : B) ↦
              iterate op {GEN_PVAR_247 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ f x = y) ∧ GEN_PVAR_247 = x'} x} g

axiom hol_ITERATE_CASES :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (s P : Set A) (f g : A → B),
        s.Finite →
          (iterate op s fun (x : A) ↦ if P x then f x else g x) =
            op (iterate op {GEN_PVAR_250 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P x) ∧ GEN_PVAR_250 = x'} x} f)
              (iterate op {GEN_PVAR_251 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ ¬P x) ∧ GEN_PVAR_251 = x'} x} g)

axiom hol_ITERATE_OP_GEN :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (op : B → B → B),
    monoidal op →
      ∀ (f g : A → B) (s : Set A),
        (support op f s).Finite ∧ (support op g s).Finite →
          (iterate op s fun (x : A) ↦ op (f x) (g x)) = op (iterate op s f) (iterate op s g)

axiom hol_ITERATE_CLAUSES_NUMSEG :
  ∀ {A : Type} [inst : Nonempty A] (f : ℕ → A) (op : A → A → A),
    monoidal op →
      (∀ (m : ℕ), iterate op (Set.Icc m (0 : ℕ)) f = if m = (0 : ℕ) then f (0 : ℕ) else neutral op) ∧
        ∀ (m n : ℕ),
          iterate op (Set.Icc m (n + (1 : ℕ))) f =
            if m ≤ n + (1 : ℕ) then op (iterate op (Set.Icc m n) f) (f (n + (1 : ℕ))) else iterate op (Set.Icc m n) f

axiom hol_ITERATE_CLAUSES_NUMSEG_LT :
  ∀ {A : Type} [inst : Nonempty A] (f : ℕ → A) (op : A → A → A),
    monoidal op →
      iterate op {GEN_PVAR_256 : ℕ | ∃ (i : ℕ), {x' : ℕ | i < (0 : ℕ) ∧ GEN_PVAR_256 = x'} i} f = neutral op ∧
        ∀ (k : ℕ),
          iterate op {GEN_PVAR_257 : ℕ | ∃ (i : ℕ), {x' : ℕ | i < k + (1 : ℕ) ∧ GEN_PVAR_257 = x'} i} f =
            op (iterate op {GEN_PVAR_258 : ℕ | ∃ (i : ℕ), {x' : ℕ | i < k ∧ GEN_PVAR_258 = x'} i} f) (f k)

axiom hol_ITERATE_CLAUSES_NUMSEG_LE :
  ∀ {A : Type} [inst : Nonempty A] (f : ℕ → A) (op : A → A → A),
    monoidal op →
      iterate op {GEN_PVAR_259 : ℕ | ∃ (i : ℕ), {x' : ℕ | i ≤ (0 : ℕ) ∧ GEN_PVAR_259 = x'} i} f = f (0 : ℕ) ∧
        ∀ (k : ℕ),
          iterate op {GEN_PVAR_260 : ℕ | ∃ (i : ℕ), {x' : ℕ | i ≤ k + (1 : ℕ) ∧ GEN_PVAR_260 = x'} i} f =
            op (iterate op {GEN_PVAR_261 : ℕ | ∃ (i : ℕ), {x' : ℕ | i ≤ k ∧ GEN_PVAR_261 = x'} i} f) (f (k + (1 : ℕ)))

axiom hol_ITERATE_PAIR :
  ∀ {A : Type} [inst : Nonempty A] (op : A → A → A),
    monoidal op →
      ∀ (f : ℕ → A) (m n : ℕ),
        iterate op
            (Set.Icc (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * m)
              (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))
            f =
          iterate op (Set.Icc m n) fun (i : ℕ) ↦
            op (f (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * i))
              (f (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * i + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))

axiom hol_ITERATE_REFLECT :
  ∀ {A : Type} [inst : Nonempty A] (op : A → A → A),
    monoidal op →
      ∀ (x : ℕ → A) (m n : ℕ),
        iterate op (Set.Icc m n) x =
          if n < m then neutral op else iterate op (Set.Icc (0 : ℕ) (n - m)) fun (i : ℕ) ↦ x (n - i)

axiom hol_ITERATO_SUPPORT :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (dom : Set A) (neut : A) (op : A → A → A) (ltle : K → Set K)
    (k : Set K) (f : K → A),
    iterato dom neut op ltle
        {GEN_PVAR_270 : K | ∃ (i : K), {x' : K | (i ∈ k ∧ f i ∈ dom \ insert neut (∅ : Set A)) ∧ GEN_PVAR_270 = x'} i}
        f =
      iterato dom neut op ltle k f

axiom hol_ITERATO_EXPAND_CASES :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (dom : Set A) (neut : A) (op : A → A → A) (ltle : K → Set K)
    (k : Set K) (f : K → A),
    iterato dom neut op ltle k f =
      if
          {GEN_PVAR_271 : K |
              ∃ (i : K), {x' : K | (i ∈ k ∧ f i ∈ dom \ insert neut (∅ : Set A)) ∧ GEN_PVAR_271 = x'} i}.Finite then
        iterato dom neut op ltle
          {GEN_PVAR_272 : K | ∃ (i : K), {x' : K | (i ∈ k ∧ f i ∈ dom \ insert neut (∅ : Set A)) ∧ GEN_PVAR_272 = x'} i}
          f
      else neut

axiom hol_ITERATO_CLAUSES_GEN :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (dom : Set A) (neut : A) (op : A → A → A) (ltle : K → Set K)
    (f : K → A),
    iterato dom neut op ltle (∅ : Set K) f = neut ∧
      ∀ (i : K) (k : Set K),
        ({GEN_PVAR_274 : K |
                ∃ (j : K), {x' : K | (j ∈ k ∧ f j ∈ dom \ insert neut (∅ : Set A)) ∧ GEN_PVAR_274 = x'} j}.Finite ∧
            (∀ j ∈ k, i = j ∨ ltle i j ∨ ltle j i) ∧
              ∀ (j : K), ltle j i ∧ j ∈ k ∧ f j ∈ dom \ insert neut (∅ : Set A) → j = i) →
          iterato dom neut op ltle (insert i k) f =
            if f i ∈ dom → f i = neut ∨ i ∈ k then iterato dom neut op ltle k f
            else op (f i) (iterato dom neut op ltle k f)

axiom hol_ITERATO_CLAUSES :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (dom : Set A) (neut : A) (op : A → A → A) (ltle : K → Set K)
    (f : K → A),
    iterato dom neut op ltle (∅ : Set K) f = neut ∧
      ∀ (i : K) (k : Set K),
        ({GEN_PVAR_275 : K |
                ∃ (i' : K), {x' : K | (i' ∈ k ∧ f i' ∈ dom \ insert neut (∅ : Set A)) ∧ GEN_PVAR_275 = x'} i'}.Finite ∧
            ∀ j ∈ k, ltle i j ∧ ¬ltle j i) →
          iterato dom neut op ltle (insert i k) f =
            if f i ∈ dom → f i = neut ∨ i ∈ k then iterato dom neut op ltle k f
            else op (f i) (iterato dom neut op ltle k f)

axiom hol_ITERATO_CLAUSES_EXISTS :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (dom : Set A) (neut : A) (op : A → A → A) (ltle : K → Set K)
    (f : K → A),
    iterato dom neut op ltle (∅ : Set K) f = neut ∧
      ∀ (k : Set K),
        {GEN_PVAR_276 : K |
                ∃ (i : K), {x' : K | (i ∈ k ∧ f i ∈ dom \ insert neut (∅ : Set A)) ∧ GEN_PVAR_276 = x'} i}.Finite ∧
            ¬{GEN_PVAR_277 : K |
                  ∃ (i : K), {x' : K | (i ∈ k ∧ f i ∈ dom \ insert neut (∅ : Set A)) ∧ GEN_PVAR_277 = x'} i} =
                (∅ : Set K) →
          ∃ i ∈ k,
            f i ∈ dom \ insert neut (∅ : Set A) ∧
              iterato dom neut op ltle k f = op (f i) (iterato dom neut op ltle (k \ {i}) f)

axiom hol_ITERATO_EQ :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (dom : Set A) (neut : A) (op : A → A → A) (ltle : K → Set K)
    (k : Set K) (f g : K → A), (∀ i ∈ k, f i = g i) → iterato dom neut op ltle k f = iterato dom neut op ltle k g

axiom hol_ITERATO_INDUCT :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (dom : Set A) (neut : A) (op : A → A → A) (ltle : K → Set K)
    (k : Set K) (f : K → A) (P : Set A),
    (P neut ∧ ∀ (i : K) (x : A), i ∈ k ∧ f i ∈ dom ∧ ¬f i = neut ∧ P x → P (op (f i) x)) →
      P (iterato dom neut op ltle k f)

axiom hol_ITERATO_CLOSED :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (dom : Set A) (neut : A) (op : A → A → A) (ltle : K → Set K)
    (k : Set K) (f : K → A) (P : Set A),
    (P neut ∧ (∀ (x y : A), P x ∧ P y → P (op x y)) ∧ ∀ (i : K), i ∈ k ∧ f i ∈ dom ∧ ¬f i = neut → P (f i)) →
      P (iterato dom neut op ltle k f)

axiom hol_ITERATO_ITERATE :
  ∀ {A K : Type} [inst : Nonempty A] [inst_1 : Nonempty K] (op : A → A → A) (ltle : K → Set K),
    monoidal op → iterato (Set.univ : Set A) (neutral op) op ltle = iterate op

axiom hol_ITERATO_CLAUSES_NUMSEG_LEFT :
  ∀ {A : Type} [inst : Nonempty A] (dom : Set A) (neut : A) (op : A → A → A) (f : ℕ → A) (m n : ℕ),
    iterato dom neut op (fun (x1 x2 : ℕ) ↦ x1 ≤ x2) (Set.Icc m n) f =
      if m ≤ n then
        if f m ∈ dom → f m = neut then
          iterato dom neut op (fun (x1 x2 : ℕ) ↦ x1 ≤ x2) (Set.Icc (m + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) n) f
        else
          op (f m) (iterato dom neut op (fun (x1 x2 : ℕ) ↦ x1 ≤ x2) (Set.Icc (m + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) n) f)
      else neut

axiom hol_nproduct :
  ∀ {A : Type} [inst : Nonempty A],
    (fun (s : Set A) (f : A → ℕ) ↦ ∏ᶠ (i : A) (_ : i ∈ s), f i) = iterate fun (x1 x2 : ℕ) ↦ x1 * x2

axiom hol_NEUTRAL_MUL :
  (neutral fun (x1 x2 : ℕ) ↦ x1 * x2) = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)

axiom hol_MONOIDAL_MUL :
  monoidal fun (x1 x2 : ℕ) ↦ x1 * x2

axiom hol_NPRODUCT_CLAUSES :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (∀ (f : A → ℕ), ∏ᶠ (i : A) (_ : i ∈ (∅ : Set A)), f i = (0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧
      ∀ (x : B) (f : B → ℕ) (s : Set B),
        s.Finite →
          ∏ᶠ (i : B) (_ : i ∈ insert x s), f i =
            if x ∈ s then ∏ᶠ (i : B) (_ : i ∈ s), f i else f x * ∏ᶠ (i : B) (_ : i ∈ s), f i

axiom hol_iproduct :
  ∀ {A : Type} [inst : Nonempty A],
    (fun (s : Set A) (f : A → ℤ) ↦ ∏ᶠ (i : A) (_ : i ∈ s), f i) = iterate fun (x1 x2 : ℤ) ↦ x1 * x2

axiom hol_NEUTRAL_INT_MUL :
  (neutral fun (x1 x2 : ℤ) ↦ x1 * x2) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_MONOIDAL_INT_MUL :
  monoidal fun (x1 x2 : ℤ) ↦ x1 * x2

axiom hol_IPRODUCT_CLAUSES :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (∀ (f : A → ℤ), ∏ᶠ (i : A) (_ : i ∈ (∅ : Set A)), f i = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∧
      ∀ (x : B) (f : B → ℤ) (s : Set B),
        s.Finite →
          ∏ᶠ (i : B) (_ : i ∈ insert x s), f i =
            if x ∈ s then ∏ᶠ (i : B) (_ : i ∈ s), f i else f x * ∏ᶠ (i : B) (_ : i ∈ s), f i

axiom hol_product :
  ∀ {A : Type} [inst : Nonempty A],
    (fun (s : Set A) (f : A → ℝ) ↦ ∏ᶠ (i : A) (_ : i ∈ s), f i) = iterate fun (x1 x2 : ℝ) ↦ x1 * x2

axiom hol_NEUTRAL_REAL_MUL :
  (neutral fun (x1 x2 : ℝ) ↦ x1 * x2) = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_MONOIDAL_REAL_MUL :
  monoidal fun (x1 x2 : ℝ) ↦ x1 * x2

axiom hol_PRODUCT_CLAUSES :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (∀ (f : A → ℝ), ∏ᶠ (i : A) (_ : i ∈ (∅ : Set A)), f i = ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) ∧
      ∀ (x : B) (f : B → ℝ) (s : Set B),
        s.Finite →
          ∏ᶠ (i : B) (_ : i ∈ insert x s), f i =
            if x ∈ s then ∏ᶠ (i : B) (_ : i ∈ s), f i else f x * ∏ᶠ (i : B) (_ : i ∈ s), f i

axiom hol_isum :
  ∀ {A : Type} [inst : Nonempty A],
    (fun (s : Set A) (f : A → ℤ) ↦ ∑ᶠ (i : A) (_ : i ∈ s), f i) = iterate fun (x1 x2 : ℤ) ↦ x1 + x2

axiom hol_NEUTRAL_INT_ADD :
  (neutral fun (x1 x2 : ℤ) ↦ x1 + x2) = ↑(0 : ℕ)

axiom hol_MONOIDAL_INT_ADD :
  monoidal fun (x1 x2 : ℤ) ↦ x1 + x2

axiom hol_ISUM_CLAUSES :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (∀ (f : A → ℤ), ∑ᶠ (i : A) (_ : i ∈ (∅ : Set A)), f i = ↑(0 : ℕ)) ∧
      ∀ (x : B) (f : B → ℤ) (s : Set B),
        s.Finite →
          ∑ᶠ (i : B) (_ : i ∈ insert x s), f i =
            if x ∈ s then ∑ᶠ (i : B) (_ : i ∈ s), f i else f x + ∑ᶠ (i : B) (_ : i ∈ s), f i

axiom hol_nsum :
  ∀ {A : Type} [inst : Nonempty A],
    (fun (s : Set A) (f : A → ℕ) ↦ ∑ᶠ (i : A) (_ : i ∈ s), f i) = iterate fun (x1 x2 : ℕ) ↦ x1 + x2

axiom hol_NEUTRAL_ADD :
  (neutral fun (x1 x2 : ℕ) ↦ x1 + x2) = (0 : ℕ)

axiom hol_MONOIDAL_ADD :
  monoidal fun (x1 x2 : ℕ) ↦ x1 + x2

axiom hol_NSUM_DEGENERATE :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (s : Set A),
    ¬{GEN_PVAR_286 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ ¬f x = (0 : ℕ)) ∧ GEN_PVAR_286 = x'} x}.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), f i = (0 : ℕ)

axiom hol_NSUM_CLAUSES :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (∀ (f : A → ℕ), ∑ᶠ (i : A) (_ : i ∈ (∅ : Set A)), f i = (0 : ℕ)) ∧
      ∀ (x : B) (f : B → ℕ) (s : Set B),
        s.Finite →
          ∑ᶠ (i : B) (_ : i ∈ insert x s), f i =
            if x ∈ s then ∑ᶠ (i : B) (_ : i ∈ s), f i else f x + ∑ᶠ (i : B) (_ : i ∈ s), f i

axiom hol_NSUM_UNION :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (s t : Set A),
    s.Finite ∧ t.Finite ∧ Disjoint s t →
      ∑ᶠ (i : A) (_ : i ∈ s ∪ t), f i = ∑ᶠ (i : A) (_ : i ∈ s), f i + ∑ᶠ (i : A) (_ : i ∈ t), f i

axiom hol_NSUM_DIFF :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (s t : Set A),
    s.Finite ∧ t ⊆ s → ∑ᶠ (i : A) (_ : i ∈ s \ t), f i = ∑ᶠ (i : A) (_ : i ∈ s), f i - ∑ᶠ (i : A) (_ : i ∈ t), f i

axiom hol_NSUM_INCL_EXCL :
  ∀ {A : Type} [Nonempty A] (s t : Set A) (f : A → ℕ),
    s.Finite ∧ t.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), f i + ∑ᶠ (i : A) (_ : i ∈ t), f i =
        ∑ᶠ (i : A) (_ : i ∈ s ∪ t), f i + ∑ᶠ (i : A) (_ : i ∈ s ∩ t), f i

axiom hol_NSUM_SUPPORT :
  ∀ {A : Type} [inst : Nonempty A] (f : A → ℕ) (s : Set A),
    ∑ᶠ (i : A) (_ : i ∈ support (fun (x1 x2 : ℕ) ↦ x1 + x2) f s), f i = ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_NSUM_ADD :
  ∀ {A : Type} [Nonempty A] (f g : A → ℕ) (s : Set A),
    s.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ f x + g x) i = ∑ᶠ (i : A) (_ : i ∈ s), f i + ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_NSUM_ADD_GEN :
  ∀ {A : Type} [Nonempty A] (f g : A → ℕ) (s : Set A),
    {GEN_PVAR_287 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ ¬f x = (0 : ℕ)) ∧ GEN_PVAR_287 = x'} x}.Finite ∧
        {GEN_PVAR_288 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ ¬g x = (0 : ℕ)) ∧ GEN_PVAR_288 = x'} x}.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ f x + g x) i = ∑ᶠ (i : A) (_ : i ∈ s), f i + ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_NSUM_EQ_0 :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (s : Set A), (∀ x ∈ s, f x = (0 : ℕ)) → ∑ᶠ (i : A) (_ : i ∈ s), f i = (0 : ℕ)

axiom hol_NSUM_0 :
  ∀ {A : Type} [Nonempty A] (s : Set A), ∑ᶠ (i : A) (_ : i ∈ s), (fun (n : A) ↦ (0 : ℕ)) i = (0 : ℕ)

axiom hol_NSUM_LMUL :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (c : ℕ) (s : Set A),
    ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ c * f x) i = c * ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_NSUM_RMUL :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (c : ℕ) (s : Set A),
    ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ f x * c) i = (∑ᶠ (i : A) (_ : i ∈ s), f i) * c

axiom hol_NSUM_LE :
  ∀ {A : Type} [Nonempty A] (f g : A → ℕ) (s : Set A),
    (s.Finite ∧ ∀ x ∈ s, f x ≤ g x) → ∑ᶠ (i : A) (_ : i ∈ s), f i ≤ ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_NSUM_LT :
  ∀ {A : Type} [Nonempty A] (f g : A → ℕ) (s : Set A),
    (s.Finite ∧ (∀ x ∈ s, f x ≤ g x) ∧ ∃ x ∈ s, f x < g x) → ∑ᶠ (i : A) (_ : i ∈ s), f i < ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_NSUM_LT_ALL :
  ∀ {A : Type} [Nonempty A] (f g : A → ℕ) (s : Set A),
    (s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ x ∈ s, f x < g x) → ∑ᶠ (i : A) (_ : i ∈ s), f i < ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_NSUM_EQ :
  ∀ {A : Type} [Nonempty A] (f g : A → ℕ) (s : Set A),
    (∀ x ∈ s, f x = g x) → ∑ᶠ (i : A) (_ : i ∈ s), f i = ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_NSUM_CONST :
  ∀ {A : Type} [inst : Nonempty A] (c : ℕ) (s : Set A),
    s.Finite → ∑ᶠ (i : A) (_ : i ∈ s), (fun (n : A) ↦ c) i = CARD s * c

axiom hol_NSUM_POS_BOUND :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (b : ℕ) (s : Set A),
    s.Finite ∧ ∑ᶠ (i : A) (_ : i ∈ s), f i ≤ b → ∀ x ∈ s, f x ≤ b

axiom hol_NSUM_EQ_0_IFF :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (s : Set A),
    s.Finite → (∑ᶠ (i : A) (_ : i ∈ s), f i = (0 : ℕ)) = ∀ x ∈ s, f x = (0 : ℕ)

axiom hol_NSUM_POS_LT :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (s : Set A),
    (s.Finite ∧ ∃ x ∈ s, (0 : ℕ) < f x) → (0 : ℕ) < ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_NSUM_POS_LT_ALL :
  ∀ {A : Type} [Nonempty A] (s : Set A) (f : A → ℕ),
    (s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ i ∈ s, (0 : ℕ) < f i) → (0 : ℕ) < ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_NSUM_DELETE :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (s : Set A) (a : A),
    s.Finite ∧ a ∈ s → f a + ∑ᶠ (i : A) (_ : i ∈ s \ {a}), f i = ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_NSUM_SING :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (x : A), ∑ᶠ (i : A) (_ : i ∈ insert x (∅ : Set A)), f i = f x

axiom hol_NSUM_DELTA :
  ∀ {A : Type} [Nonempty A] (b : ℕ) (s : Set A) (a : A),
    ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ if x = a then b else (0 : ℕ)) i = if a ∈ s then b else (0 : ℕ)

axiom hol_NSUM_SWAP :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B → ℕ) (s : Set A) (t : Set B),
    s.Finite ∧ t.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (i : A) ↦ ∑ᶠ (i_1 : B) (_ : i_1 ∈ t), f i i_1) i =
        ∑ᶠ (i : B) (_ : i ∈ t), (fun (j : B) ↦ ∑ᶠ (i : A) (_ : i ∈ s), (fun (i : A) ↦ f i j) i) i

axiom hol_NSUM_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (g : B → ℕ) (s : Set A),
    (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) →
      ∑ᶠ (i : B) (_ : i ∈ f '' s), g i = ∑ᶠ (i : A) (_ : i ∈ s), (g ∘ f) i

axiom hol_NSUM_SUPERSET :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (u v : Set A),
    (u ⊆ v ∧ ∀ (x : A), x ∈ v ∧ x ∉ u → f x = (0 : ℕ)) → ∑ᶠ (i : A) (_ : i ∈ v), f i = ∑ᶠ (i : A) (_ : i ∈ u), f i

axiom hol_NSUM_UNIV :
  ∀ {A : Type} [inst : Nonempty A] (f : A → ℕ) (s : Set A),
    support (fun (x1 x2 : ℕ) ↦ x1 + x2) f (Set.univ : Set A) ⊆ s →
      ∑ᶠ (i : A) (_ : i ∈ s), f i = ∑ᶠ (i : A) (_ : i ∈ (Set.univ : Set A)), f i

axiom hol_NSUM_UNION_RZERO :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (u v : Set A),
    (u.Finite ∧ ∀ (x : A), x ∈ v ∧ x ∉ u → f x = (0 : ℕ)) →
      ∑ᶠ (i : A) (_ : i ∈ u ∪ v), f i = ∑ᶠ (i : A) (_ : i ∈ u), f i

axiom hol_NSUM_UNION_LZERO :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (u v : Set A),
    (v.Finite ∧ ∀ (x : A), x ∈ u ∧ x ∉ v → f x = (0 : ℕ)) →
      ∑ᶠ (i : A) (_ : i ∈ u ∪ v), f i = ∑ᶠ (i : A) (_ : i ∈ v), f i

axiom hol_NSUM_RESTRICT :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (s : Set A),
    s.Finite → ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ if x ∈ s then f x else (0 : ℕ)) i = ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_NSUM_BOUND :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A) (f : A → ℕ) (b : ℕ),
    (s.Finite ∧ ∀ x ∈ s, f x ≤ b) → ∑ᶠ (i : A) (_ : i ∈ s), f i ≤ CARD s * b

axiom hol_NSUM_BOUND_GEN :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A) (f : A → ℕ) (b : ℕ),
    (s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ x ∈ s, f x ≤ b / CARD s) → ∑ᶠ (i : A) (_ : i ∈ s), f i ≤ b

axiom hol_NSUM_BOUND_LT :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A) (f : A → ℕ) (b : ℕ),
    (s.Finite ∧ (∀ x ∈ s, f x ≤ b) ∧ ∃ x ∈ s, f x < b) → ∑ᶠ (i : A) (_ : i ∈ s), f i < CARD s * b

axiom hol_NSUM_BOUND_LT_ALL :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A) (f : A → ℕ) (b : ℕ),
    (s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ x ∈ s, f x < b) → ∑ᶠ (i : A) (_ : i ∈ s), f i < CARD s * b

axiom hol_NSUM_BOUND_LT_GEN :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A) (f : A → ℕ) (b : ℕ),
    (s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ x ∈ s, f x < b / CARD s) → ∑ᶠ (i : A) (_ : i ∈ s), f i < b

axiom hol_NSUM_UNION_EQ :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (s t u : Set A),
    u.Finite ∧ s ∩ t = (∅ : Set A) ∧ s ∪ t = u →
      ∑ᶠ (i : A) (_ : i ∈ s), f i + ∑ᶠ (i : A) (_ : i ∈ t), f i = ∑ᶠ (i : A) (_ : i ∈ u), f i

axiom hol_NSUM_EQ_SUPERSET :
  ∀ {A : Type} [Nonempty A] (g f : A → ℕ) (s t : Set A),
    (t.Finite ∧ t ⊆ s ∧ (∀ x ∈ t, f x = g x) ∧ ∀ (x : A), x ∈ s ∧ x ∉ t → f x = (0 : ℕ)) →
      ∑ᶠ (i : A) (_ : i ∈ s), f i = ∑ᶠ (i : A) (_ : i ∈ t), g i

axiom hol_NSUM_RESTRICT_SET :
  ∀ {A : Type} [Nonempty A] (P s : Set A) (f : A → ℕ),
    ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_289 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P x) ∧ GEN_PVAR_289 = x'} x}), f i =
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ if P x then f x else (0 : ℕ)) i

axiom hol_NSUM_NSUM_RESTRICT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (R' : A → Set B) (f : A → B → ℕ) (s : Set A) (t : Set B),
    s.Finite ∧ t.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s),
          (fun (x : A) ↦
              ∑ᶠ (i : B) (_ : i ∈ {GEN_PVAR_290 : B | ∃ (y : B), {x' : B | (y ∈ t ∧ R' x y) ∧ GEN_PVAR_290 = x'} y}),
                (fun (y : B) ↦ f x y) i)
            i =
        ∑ᶠ (i : B) (_ : i ∈ t),
          (fun (y : B) ↦
              ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_291 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ R' x y) ∧ GEN_PVAR_291 = x'} x}),
                (fun (x : A) ↦ f x y) i)
            i

axiom hol_CARD_EQ_NSUM :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A),
    s.Finite → CARD s = ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ (0 : ℕ) + (0 : ℕ) + (1 : ℕ)) i

axiom hol_NSUM_MULTICOUNT_GEN :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (R' : A → Set B) (s : Set A) (t : Set B) (k : B → ℕ),
    (s.Finite ∧
        t.Finite ∧
          ∀ j ∈ t, CARD {GEN_PVAR_293 : A | ∃ (i : A), {x' : A | (i ∈ s ∧ R' i j) ∧ GEN_PVAR_293 = x'} i} = k j) →
      ∑ᶠ (i : A) (_ : i ∈ s),
          (fun (i : A) ↦ CARD {GEN_PVAR_294 : B | ∃ (j : B), {x' : B | (j ∈ t ∧ R' i j) ∧ GEN_PVAR_294 = x'} j}) i =
        ∑ᶠ (i : B) (_ : i ∈ t), (fun (i : B) ↦ k i) i

axiom hol_NSUM_MULTICOUNT :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (R' : A → Set B) (s : Set A) (t : Set B) (k : ℕ),
    (s.Finite ∧
        t.Finite ∧
          ∀ j ∈ t, CARD {GEN_PVAR_295 : A | ∃ (i : A), {x' : A | (i ∈ s ∧ R' i j) ∧ GEN_PVAR_295 = x'} i} = k) →
      ∑ᶠ (i : A) (_ : i ∈ s),
          (fun (i : A) ↦ CARD {GEN_PVAR_296 : B | ∃ (j : B), {x' : B | (j ∈ t ∧ R' i j) ∧ GEN_PVAR_296 = x'} j}) i =
        k * CARD t

axiom hol_NSUM_IMAGE_GEN :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (g : A → ℕ) (s : Set A),
    s.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), g i =
        ∑ᶠ (i : B) (_ : i ∈ f '' s),
          (fun (y : B) ↦
              ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_297 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ f x = y) ∧ GEN_PVAR_297 = x'} x}),
                g i)
            i

axiom hol_NSUM_GROUP :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (g : A → ℕ) (s : Set A) (t : Set B),
    s.Finite ∧ f '' s ⊆ t →
      ∑ᶠ (i : B) (_ : i ∈ t),
          (fun (y : B) ↦
              ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_298 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ f x = y) ∧ GEN_PVAR_298 = x'} x}),
                g i)
            i =
        ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_NSUM_GROUP_RELATION :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (R' : A → Set B) (g : A → ℕ) (s : Set A) (t : Set B),
    (s.Finite ∧ ∀ x ∈ s, ∃! y : B, y ∈ t ∧ R' x y) →
      ∑ᶠ (i : B) (_ : i ∈ t),
          (fun (y : B) ↦
              ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_299 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ R' x y) ∧ GEN_PVAR_299 = x'} x}),
                g i)
            i =
        ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_NSUM_SUBSET :
  ∀ {A : Type} [Nonempty A] (u v : Set A) (f : A → ℕ),
    (u.Finite ∧ v.Finite ∧ ∀ x ∈ u \ v, f x = (0 : ℕ)) → ∑ᶠ (i : A) (_ : i ∈ u), f i ≤ ∑ᶠ (i : A) (_ : i ∈ v), f i

axiom hol_NSUM_SUBSET_SIMPLE :
  ∀ {A : Type} [Nonempty A] (u v : Set A) (f : A → ℕ),
    v.Finite ∧ u ⊆ v → ∑ᶠ (i : A) (_ : i ∈ u), f i ≤ ∑ᶠ (i : A) (_ : i ∈ v), f i

axiom hol_NSUM_LE_GEN :
  ∀ {A : Type} [Nonempty A] (f g : A → ℕ) (s : Set A),
    (∀ x ∈ s, f x ≤ g x) ∧
        {GEN_PVAR_301 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ ¬g x = (0 : ℕ)) ∧ GEN_PVAR_301 = x'} x}.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), f i ≤ ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_NSUM_MUL_BOUND :
  ∀ {A : Type} [Nonempty A] (a b : A → ℕ) (s : Set A),
    s.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (i : A) ↦ a i * b i) i ≤ (∑ᶠ (i : A) (_ : i ∈ s), a i) * ∑ᶠ (i : A) (_ : i ∈ s), b i

axiom hol_NSUM_IMAGE_NONZERO :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (d : B → ℕ) (i : A → B) (s : Set A),
    (s.Finite ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y ∧ i x = i y → d (i x) = (0 : ℕ)) →
      ∑ᶠ (i_1 : B) (_ : i_1 ∈ i '' s), d i_1 = ∑ᶠ (i_1 : A) (_ : i_1 ∈ s), (d ∘ i) i_1

axiom hol_NSUM_BIJECTION :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (p : A → A) (s : Set A),
    ((∀ x ∈ s, p x ∈ s) ∧ ∀ y ∈ s, ∃! x : A, x ∈ s ∧ p x = y) →
      ∑ᶠ (i : A) (_ : i ∈ s), f i = ∑ᶠ (i : A) (_ : i ∈ s), (f ∘ p) i

axiom hol_NSUM_NSUM_PRODUCT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : A → Set B) (x : A → B → ℕ),
    (s.Finite ∧ ∀ i ∈ s, (t i).Finite) →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (i : A) ↦ ∑ᶠ (i_1 : B) (_ : i_1 ∈ t i), x i i_1) i =
        ∑ᶠ (i : A × B) (_ :
          i ∈ {GEN_PVAR_302 : A × B | ∃ (i : A) (j : B), {x' : A × B | (i ∈ s ∧ j ∈ t i) ∧ GEN_PVAR_302 = x'} (i, j)}),
          Classical.epsilon (fun (f : A × B → ℕ) ↦ ∀ (i : A) (j : B), f (i, j) = x i j) i

axiom hol_NSUM_EQ_GENERAL :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B) (f : A → ℕ) (g : B → ℕ) (h : A → B),
    ((∀ y ∈ t, ∃! x : A, x ∈ s ∧ h x = y) ∧ ∀ x ∈ s, h x ∈ t ∧ g (h x) = f x) →
      ∑ᶠ (i : A) (_ : i ∈ s), f i = ∑ᶠ (i : B) (_ : i ∈ t), g i

axiom hol_NSUM_EQ_GENERAL_INVERSES :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B) (f : A → ℕ) (g : B → ℕ) (h : A → B) (k : B → A),
    ((∀ y ∈ t, k y ∈ s ∧ h (k y) = y) ∧ ∀ x ∈ s, h x ∈ t ∧ k (h x) = x ∧ g (h x) = f x) →
      ∑ᶠ (i : A) (_ : i ∈ s), f i = ∑ᶠ (i : B) (_ : i ∈ t), g i

axiom hol_NSUM_INJECTION :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (p : A → A) (s : Set A),
    (s.Finite ∧ (∀ x ∈ s, p x ∈ s) ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ p x = p y → x = y) →
      ∑ᶠ (i : A) (_ : i ∈ s), (f ∘ p) i = ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_NSUM_UNION_NONZERO :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (s t : Set A),
    (s.Finite ∧ t.Finite ∧ ∀ x ∈ s ∩ t, f x = (0 : ℕ)) →
      ∑ᶠ (i : A) (_ : i ∈ s ∪ t), f i = ∑ᶠ (i : A) (_ : i ∈ s), f i + ∑ᶠ (i : A) (_ : i ∈ t), f i

axiom hol_NSUM_UNIONS_NONZERO :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (s : Set (Set A)),
    (s.Finite ∧
        (∀ t ∈ s, t.Finite) ∧ ∀ (t1 t2 : Set A) (x : A), t1 ∈ s ∧ t2 ∈ s ∧ ¬t1 = t2 ∧ x ∈ t1 ∧ x ∈ t2 → f x = (0 : ℕ)) →
      ∑ᶠ (i : A) (_ : i ∈ ⋃₀ s), f i = ∑ᶠ (i : Set A) (_ : i ∈ s), (fun (t : Set A) ↦ ∑ᶠ (i : A) (_ : i ∈ t), f i) i

axiom hol_NSUM_CASES :
  ∀ {A : Type} [Nonempty A] (s P : Set A) (f g : A → ℕ),
    s.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ if P x then f x else g x) i =
        ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_303 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P x) ∧ GEN_PVAR_303 = x'} x}), f i +
          ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_304 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ ¬P x) ∧ GEN_PVAR_304 = x'} x}), g i

axiom hol_NSUM_CLOSED :
  ∀ {A : Type} [Nonempty A] (P : Set ℕ) (f : A → ℕ) (s : Set A),
    (P (0 : ℕ) ∧ (∀ (x y : ℕ), P x ∧ P y → P (x + y)) ∧ ∀ a ∈ s, P (f a)) → P (∑ᶠ (i : A) (_ : i ∈ s), f i)

axiom hol_NSUM_RELATED :
  ∀ {A : Type} [Nonempty A] (R' : ℕ → Set ℕ) (f g : A → ℕ) (s : Set A),
    (R' (0 : ℕ) (0 : ℕ) ∧
        (∀ (m n m' n' : ℕ), R' m n ∧ R' m' n' → R' (m + m') (n + n')) ∧ s.Finite ∧ ∀ x ∈ s, R' (f x) (g x)) →
      R' (∑ᶠ (i : A) (_ : i ∈ s), f i) (∑ᶠ (i : A) (_ : i ∈ s), g i)

axiom hol_NSUM_CLOSED_NONEMPTY :
  ∀ {A : Type} [Nonempty A] (P : Set ℕ) (f : A → ℕ) (s : Set A),
    (s.Finite ∧ ¬s = (∅ : Set A) ∧ (∀ (x y : ℕ), P x ∧ P y → P (x + y)) ∧ ∀ a ∈ s, P (f a)) →
      P (∑ᶠ (i : A) (_ : i ∈ s), f i)

axiom hol_NSUM_RELATED_NONEMPTY :
  ∀ {A : Type} [Nonempty A] (R' : ℕ → Set ℕ) (f g : A → ℕ) (s : Set A),
    ((∀ (m n m' n' : ℕ), R' m n ∧ R' m' n' → R' (m + m') (n + n')) ∧
        s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ x ∈ s, R' (f x) (g x)) →
      R' (∑ᶠ (i : A) (_ : i ∈ s), f i) (∑ᶠ (i : A) (_ : i ∈ s), g i)

axiom hol_NSUM_ADD_NUMSEG :
  ∀ (f g : ℕ → ℕ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (i : ℕ) ↦ f i + g i) i =
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i + ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), g i

axiom hol_NSUM_LE_NUMSEG :
  ∀ (f g : ℕ → ℕ) (m n : ℕ),
    (∀ (i : ℕ), m ≤ i ∧ i ≤ n → f i ≤ g i) →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i ≤ ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), g i

axiom hol_NSUM_EQ_NUMSEG :
  ∀ (f g : ℕ → ℕ) (m n : ℕ),
    (∀ (i : ℕ), m ≤ i ∧ i ≤ n → f i = g i) →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i = ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), g i

axiom hol_NSUM_CONST_NUMSEG :
  ∀ (c m n : ℕ), ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (n' : ℕ) ↦ c) i = (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) - m) * c

axiom hol_NSUM_EQ_0_NUMSEG :
  ∀ (f : ℕ → ℕ) (m n : ℕ), (∀ (i : ℕ), m ≤ i ∧ i ≤ n → f i = (0 : ℕ)) → ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i = (0 : ℕ)

axiom hol_NSUM_EQ_0_IFF_NUMSEG :
  ∀ (f : ℕ → ℕ) (m n : ℕ), (∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i = (0 : ℕ)) = ∀ (i : ℕ), m ≤ i ∧ i ≤ n → f i = (0 : ℕ)

axiom hol_NSUM_TRIV_NUMSEG :
  ∀ (f : ℕ → ℕ) (m n : ℕ), n < m → ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i = (0 : ℕ)

axiom hol_NSUM_SING_NUMSEG :
  ∀ (f : ℕ → ℕ) (n : ℕ), ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc n n), f i = f n

axiom hol_NSUM_CLAUSES_NUMSEG :
  ∀ (f : ℕ → ℕ),
    (∀ (m : ℕ), ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m (0 : ℕ)), f i = if m = (0 : ℕ) then f (0 : ℕ) else (0 : ℕ)) ∧
      ∀ (m n : ℕ),
        ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m (n + (1 : ℕ))), f i =
          if m ≤ n + (1 : ℕ) then ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i + f (n + (1 : ℕ))
          else ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i

axiom hol_NSUM_CLAUSES_NUMSEG_LT :
  ∀ (f : ℕ → ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ {GEN_PVAR_305 : ℕ | ∃ (i : ℕ), {x' : ℕ | i < (0 : ℕ) ∧ GEN_PVAR_305 = x'} i}), f i = (0 : ℕ) ∧
      ∀ (k : ℕ),
        ∑ᶠ (i : ℕ) (_ : i ∈ {GEN_PVAR_306 : ℕ | ∃ (i : ℕ), {x' : ℕ | i < k + (1 : ℕ) ∧ GEN_PVAR_306 = x'} i}), f i =
          ∑ᶠ (i : ℕ) (_ : i ∈ {GEN_PVAR_307 : ℕ | ∃ (i : ℕ), {x' : ℕ | i < k ∧ GEN_PVAR_307 = x'} i}), f i + f k

axiom hol_NSUM_CLAUSES_NUMSEG_LE :
  ∀ (f : ℕ → ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ {GEN_PVAR_308 : ℕ | ∃ (i : ℕ), {x' : ℕ | i ≤ (0 : ℕ) ∧ GEN_PVAR_308 = x'} i}), f i = f (0 : ℕ) ∧
      ∀ (k : ℕ),
        ∑ᶠ (i : ℕ) (_ : i ∈ {GEN_PVAR_309 : ℕ | ∃ (i : ℕ), {x' : ℕ | i ≤ k + (1 : ℕ) ∧ GEN_PVAR_309 = x'} i}), f i =
          ∑ᶠ (i : ℕ) (_ : i ∈ {GEN_PVAR_310 : ℕ | ∃ (i : ℕ), {x' : ℕ | i ≤ k ∧ GEN_PVAR_310 = x'} i}), f i +
            f (k + (1 : ℕ))

axiom hol_NSUM_SWAP_NUMSEG :
  ∀ (a b c d : ℕ) (f : ℕ → ℕ → ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc a b), (fun (i : ℕ) ↦ ∑ᶠ (i_1 : ℕ) (_ : i_1 ∈ Set.Icc c d), f i i_1) i =
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc c d), (fun (j : ℕ) ↦ ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc a b), (fun (i : ℕ) ↦ f i j) i) i

axiom hol_NSUM_ADD_SPLIT :
  ∀ (f : ℕ → ℕ) (m n p : ℕ),
    m ≤ n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m (n + p)), f i =
        ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i +
          ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) (n + p)), f i

axiom hol_NSUM_OFFSET :
  ∀ (p : ℕ) (f : ℕ → ℕ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (m + p) (n + p)), f i = ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (i : ℕ) ↦ f (i + p)) i

axiom hol_NSUM_OFFSET_0 :
  ∀ (f : ℕ → ℕ) (m n : ℕ),
    m ≤ n →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i = ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) (n - m)), (fun (i : ℕ) ↦ f (i + m)) i

axiom hol_NSUM_CLAUSES_LEFT :
  ∀ (f : ℕ → ℕ) (m n : ℕ),
    m ≤ n →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i =
        f m + ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (m + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) n), f i

axiom hol_NSUM_CLAUSES_RIGHT :
  ∀ (f : ℕ → ℕ) (m n : ℕ),
    (0 : ℕ) < n ∧ m ≤ n →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i =
        ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m (n - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))), f i + f n

axiom hol_NSUM_PAIR :
  ∀ (f : ℕ → ℕ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ :
        i ∈
          Set.Icc (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * m)
            (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))),
        f i =
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n),
        (fun (i : ℕ) ↦
            f (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * i) +
              f (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * i + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))
          i

axiom hol_NSUM_REFLECT :
  ∀ (x : ℕ → ℕ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), x i =
      if n < m then (0 : ℕ) else ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) (n - m)), (fun (i : ℕ) ↦ x (n - i)) i

axiom hol_MOD_NSUM_MOD :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (n : ℕ) (s : Set A),
    s.Finite → (∑ᶠ (i : A) (_ : i ∈ s), f i) % n = (∑ᶠ (i : A) (_ : i ∈ s), (fun (i : A) ↦ f i % n) i) % n

axiom hol_MOD_NSUM_MOD_NUMSEG :
  ∀ (f : ℕ → ℕ) (a b n : ℕ),
    (∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc a b), f i) % n = (∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc a b), (fun (i : ℕ) ↦ f i % n) i) % n

axiom hol_CONG_NSUM :
  ∀ {A : Type} [Nonempty A] (n : ℕ) (f g : A → ℕ) (s : Set A),
    (s.Finite ∧ ∀ x ∈ s, num_mod n (f x) (g x)) → num_mod n (∑ᶠ (i : A) (_ : i ∈ s), f i) (∑ᶠ (i : A) (_ : i ∈ s), g i)

axiom hol_CARD_UNIONS :
  ∀ {A : Type} [inst : Nonempty A] (s : Set (Set A)),
    (s.Finite ∧ (∀ t ∈ s, t.Finite) ∧ ∀ (t u : Set A), t ∈ s ∧ u ∈ s ∧ ¬t = u → t ∩ u = (∅ : Set A)) →
      CARD (⋃₀ s) = ∑ᶠ (i : Set A) (_ : i ∈ s), CARD i

axiom hol_sum :
  ∀ {A : Type} [inst : Nonempty A],
    (fun (s : Set A) (f : A → ℝ) ↦ ∑ᶠ (i : A) (_ : i ∈ s), f i) = iterate fun (x1 x2 : ℝ) ↦ x1 + x2

axiom hol_NEUTRAL_REAL_ADD :
  (neutral fun (x1 x2 : ℝ) ↦ x1 + x2) = ↑(0 : ℕ)

axiom hol_MONOIDAL_REAL_ADD :
  monoidal fun (x1 x2 : ℝ) ↦ x1 + x2

axiom hol_SUM_DEGENERATE :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s : Set A),
    ¬{GEN_PVAR_313 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ ¬f x = ↑(0 : ℕ)) ∧ GEN_PVAR_313 = x'} x}.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), f i = ↑(0 : ℕ)

axiom hol_SUM_CLAUSES :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (∀ (f : A → ℝ), ∑ᶠ (i : A) (_ : i ∈ (∅ : Set A)), f i = ↑(0 : ℕ)) ∧
      ∀ (x : B) (f : B → ℝ) (s : Set B),
        s.Finite →
          ∑ᶠ (i : B) (_ : i ∈ insert x s), f i =
            if x ∈ s then ∑ᶠ (i : B) (_ : i ∈ s), f i else f x + ∑ᶠ (i : B) (_ : i ∈ s), f i

axiom hol_SUM_UNION :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s t : Set A),
    s.Finite ∧ t.Finite ∧ Disjoint s t →
      ∑ᶠ (i : A) (_ : i ∈ s ∪ t), f i = ∑ᶠ (i : A) (_ : i ∈ s), f i + ∑ᶠ (i : A) (_ : i ∈ t), f i

axiom hol_SUM_DIFF :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s t : Set A),
    s.Finite ∧ t ⊆ s → ∑ᶠ (i : A) (_ : i ∈ s \ t), f i = ∑ᶠ (i : A) (_ : i ∈ s), f i - ∑ᶠ (i : A) (_ : i ∈ t), f i

axiom hol_SUM_INCL_EXCL :
  ∀ {A : Type} [Nonempty A] (s t : Set A) (f : A → ℝ),
    s.Finite ∧ t.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), f i + ∑ᶠ (i : A) (_ : i ∈ t), f i =
        ∑ᶠ (i : A) (_ : i ∈ s ∪ t), f i + ∑ᶠ (i : A) (_ : i ∈ s ∩ t), f i

axiom hol_SUM_SUPPORT :
  ∀ {A : Type} [inst : Nonempty A] (f : A → ℝ) (s : Set A),
    ∑ᶠ (i : A) (_ : i ∈ support (fun (x1 x2 : ℝ) ↦ x1 + x2) f s), f i = ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_SUM_ADD :
  ∀ {A : Type} [Nonempty A] (f g : A → ℝ) (s : Set A),
    s.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ f x + g x) i = ∑ᶠ (i : A) (_ : i ∈ s), f i + ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_SUM_ADD_GEN :
  ∀ {A : Type} [Nonempty A] (f g : A → ℝ) (s : Set A),
    {GEN_PVAR_314 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ ¬f x = ↑(0 : ℕ)) ∧ GEN_PVAR_314 = x'} x}.Finite ∧
        {GEN_PVAR_315 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ ¬g x = ↑(0 : ℕ)) ∧ GEN_PVAR_315 = x'} x}.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ f x + g x) i = ∑ᶠ (i : A) (_ : i ∈ s), f i + ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_SUM_EQ_0 :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s : Set A), (∀ x ∈ s, f x = ↑(0 : ℕ)) → ∑ᶠ (i : A) (_ : i ∈ s), f i = ↑(0 : ℕ)

axiom hol_SUM_0 :
  ∀ {A : Type} [Nonempty A] (s : Set A), ∑ᶠ (i : A) (_ : i ∈ s), (fun (n : A) ↦ (↑(0 : ℕ) : ℝ)) i = (↑(0 : ℕ) : ℝ)

axiom hol_SUM_LMUL :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (c : ℝ) (s : Set A),
    ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ c * f x) i = c * ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_SUM_RMUL :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (c : ℝ) (s : Set A),
    ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ f x * c) i = (∑ᶠ (i : A) (_ : i ∈ s), f i) * c

axiom hol_SUM_NEG :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s : Set A),
    ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ -f x) i = -∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_SUM_SUB :
  ∀ {A : Type} [Nonempty A] (f g : A → ℝ) (s : Set A),
    s.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ f x - g x) i = ∑ᶠ (i : A) (_ : i ∈ s), f i - ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_SUM_LE :
  ∀ {A : Type} [Nonempty A] (f g : A → ℝ) (s : Set A),
    (s.Finite ∧ ∀ x ∈ s, f x ≤ g x) → ∑ᶠ (i : A) (_ : i ∈ s), f i ≤ ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_SUM_LT :
  ∀ {A : Type} [Nonempty A] (f g : A → ℝ) (s : Set A),
    (s.Finite ∧ (∀ x ∈ s, f x ≤ g x) ∧ ∃ x ∈ s, f x < g x) → ∑ᶠ (i : A) (_ : i ∈ s), f i < ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_SUM_LT_ALL :
  ∀ {A : Type} [Nonempty A] (f g : A → ℝ) (s : Set A),
    (s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ x ∈ s, f x < g x) → ∑ᶠ (i : A) (_ : i ∈ s), f i < ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_SUM_POS_LT :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s : Set A),
    (s.Finite ∧ (∀ x ∈ s, ↑(0 : ℕ) ≤ f x) ∧ ∃ x ∈ s, ↑(0 : ℕ) < f x) → ↑(0 : ℕ) < ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_SUM_POS_LT_ALL :
  ∀ {A : Type} [Nonempty A] (s : Set A) (f : A → ℝ),
    (s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ i ∈ s, ↑(0 : ℕ) < f i) → ↑(0 : ℕ) < ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_SUM_EQ :
  ∀ {A : Type} [Nonempty A] (f g : A → ℝ) (s : Set A),
    (∀ x ∈ s, f x = g x) → ∑ᶠ (i : A) (_ : i ∈ s), f i = ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_SUM_ABS :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s : Set A),
    s.Finite → |(∑ᶠ (i : A) (_ : i ∈ s), f i)| ≤ ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ |(f x)|) i

axiom hol_SUM_ABS_LE :
  ∀ {A : Type} [Nonempty A] (f g : A → ℝ) (s : Set A),
    (s.Finite ∧ ∀ x ∈ s, |(f x)| ≤ g x) → |(∑ᶠ (i : A) (_ : i ∈ s), f i)| ≤ ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_SUM_CONST :
  ∀ {A : Type} [inst : Nonempty A] (c : ℝ) (s : Set A),
    s.Finite → ∑ᶠ (i : A) (_ : i ∈ s), (fun (n : A) ↦ c) i = ↑(CARD s) * c

axiom hol_SUM_POS_LE :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s : Set A), (∀ x ∈ s, ↑(0 : ℕ) ≤ f x) → ↑(0 : ℕ) ≤ ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_SUM_POS_BOUND :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (b : ℝ) (s : Set A),
    s.Finite ∧ (∀ x ∈ s, ↑(0 : ℕ) ≤ f x) ∧ ∑ᶠ (i : A) (_ : i ∈ s), f i ≤ b → ∀ x ∈ s, f x ≤ b

axiom hol_SUM_POS_EQ_0 :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s : Set A),
    s.Finite ∧ (∀ x ∈ s, ↑(0 : ℕ) ≤ f x) ∧ ∑ᶠ (i : A) (_ : i ∈ s), f i = ↑(0 : ℕ) → ∀ x ∈ s, f x = ↑(0 : ℕ)

axiom hol_SUM_ZERO_EXISTS :
  ∀ {A : Type} [Nonempty A] (u : A → ℝ) (s : Set A),
    s.Finite ∧ ∑ᶠ (i : A) (_ : i ∈ s), u i = ↑(0 : ℕ) →
      (∀ i ∈ s, u i = ↑(0 : ℕ)) ∨ ∃ (j : A) (k : A), j ∈ s ∧ u j < ↑(0 : ℕ) ∧ k ∈ s ∧ u k > ↑(0 : ℕ)

axiom hol_SUM_DELETE :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s : Set A) (a : A),
    s.Finite ∧ a ∈ s → ∑ᶠ (i : A) (_ : i ∈ s \ {a}), f i = ∑ᶠ (i : A) (_ : i ∈ s), f i - f a

axiom hol_SUM_DELETE_CASES :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s : Set A) (a : A),
    s.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s \ {a}), f i =
        if a ∈ s then ∑ᶠ (i : A) (_ : i ∈ s), f i - f a else ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_SUM_SING :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (x : A), ∑ᶠ (i : A) (_ : i ∈ insert x (∅ : Set A)), f i = f x

axiom hol_SUM_DELTA :
  ∀ {A : Type} [Nonempty A] (b : ℝ) (s : Set A) (a : A),
    ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ if x = a then b else ↑(0 : ℕ)) i = if a ∈ s then b else ↑(0 : ℕ)

axiom hol_SUM_SWAP :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B → ℝ) (s : Set A) (t : Set B),
    s.Finite ∧ t.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (i : A) ↦ ∑ᶠ (i_1 : B) (_ : i_1 ∈ t), f i i_1) i =
        ∑ᶠ (i : B) (_ : i ∈ t), (fun (j : B) ↦ ∑ᶠ (i : A) (_ : i ∈ s), (fun (i : A) ↦ f i j) i) i

axiom hol_SUM_IMAGE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (g : B → ℝ) (s : Set A),
    (∀ (x y : A), x ∈ s ∧ y ∈ s ∧ f x = f y → x = y) →
      ∑ᶠ (i : B) (_ : i ∈ f '' s), g i = ∑ᶠ (i : A) (_ : i ∈ s), (g ∘ f) i

axiom hol_SUM_SUPERSET :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (u v : Set A),
    (u ⊆ v ∧ ∀ (x : A), x ∈ v ∧ x ∉ u → f x = ↑(0 : ℕ)) → ∑ᶠ (i : A) (_ : i ∈ v), f i = ∑ᶠ (i : A) (_ : i ∈ u), f i

axiom hol_SUM_UNIV :
  ∀ {A : Type} [inst : Nonempty A] (f : A → ℝ) (s : Set A),
    support (fun (x1 x2 : ℝ) ↦ x1 + x2) f (Set.univ : Set A) ⊆ s →
      ∑ᶠ (i : A) (_ : i ∈ s), f i = ∑ᶠ (i : A) (_ : i ∈ (Set.univ : Set A)), f i

axiom hol_SUM_UNION_RZERO :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (u v : Set A),
    (u.Finite ∧ ∀ (x : A), x ∈ v ∧ x ∉ u → f x = ↑(0 : ℕ)) →
      ∑ᶠ (i : A) (_ : i ∈ u ∪ v), f i = ∑ᶠ (i : A) (_ : i ∈ u), f i

axiom hol_SUM_UNION_LZERO :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (u v : Set A),
    (v.Finite ∧ ∀ (x : A), x ∈ u ∧ x ∉ v → f x = ↑(0 : ℕ)) →
      ∑ᶠ (i : A) (_ : i ∈ u ∪ v), f i = ∑ᶠ (i : A) (_ : i ∈ v), f i

axiom hol_SUM_RESTRICT :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s : Set A),
    s.Finite → ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ if x ∈ s then f x else ↑(0 : ℕ)) i = ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_SUM_BOUND :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A) (f : A → ℝ) (b : ℝ),
    (s.Finite ∧ ∀ x ∈ s, f x ≤ b) → ∑ᶠ (i : A) (_ : i ∈ s), f i ≤ ↑(CARD s) * b

axiom hol_SUM_BOUND_GEN :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A) (f : A → ℝ) (b : ℝ),
    (s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ x ∈ s, f x ≤ b / ↑(CARD s)) → ∑ᶠ (i : A) (_ : i ∈ s), f i ≤ b

axiom hol_SUM_ABS_BOUND :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A) (f : A → ℝ) (b : ℝ),
    (s.Finite ∧ ∀ x ∈ s, |(f x)| ≤ b) → |(∑ᶠ (i : A) (_ : i ∈ s), f i)| ≤ ↑(CARD s) * b

axiom hol_SUM_BOUND_LT :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A) (f : A → ℝ) (b : ℝ),
    (s.Finite ∧ (∀ x ∈ s, f x ≤ b) ∧ ∃ x ∈ s, f x < b) → ∑ᶠ (i : A) (_ : i ∈ s), f i < ↑(CARD s) * b

axiom hol_SUM_BOUND_LT_ALL :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A) (f : A → ℝ) (b : ℝ),
    (s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ x ∈ s, f x < b) → ∑ᶠ (i : A) (_ : i ∈ s), f i < ↑(CARD s) * b

axiom hol_SUM_BOUND_LT_GEN :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A) (f : A → ℝ) (b : ℝ),
    (s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ x ∈ s, f x < b / ↑(CARD s)) → ∑ᶠ (i : A) (_ : i ∈ s), f i < b

axiom hol_SUM_UNION_EQ :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s t u : Set A),
    u.Finite ∧ s ∩ t = (∅ : Set A) ∧ s ∪ t = u →
      ∑ᶠ (i : A) (_ : i ∈ s), f i + ∑ᶠ (i : A) (_ : i ∈ t), f i = ∑ᶠ (i : A) (_ : i ∈ u), f i

axiom hol_SUM_EQ_SUPERSET :
  ∀ {A : Type} [Nonempty A] (g f : A → ℝ) (s t : Set A),
    (t.Finite ∧ t ⊆ s ∧ (∀ x ∈ t, f x = g x) ∧ ∀ (x : A), x ∈ s ∧ x ∉ t → f x = ↑(0 : ℕ)) →
      ∑ᶠ (i : A) (_ : i ∈ s), f i = ∑ᶠ (i : A) (_ : i ∈ t), g i

axiom hol_SUM_RESTRICT_SET :
  ∀ {A : Type} [Nonempty A] (P s : Set A) (f : A → ℝ),
    ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_318 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P x) ∧ GEN_PVAR_318 = x'} x}), f i =
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ if P x then f x else ↑(0 : ℕ)) i

axiom hol_SUM_SUM_RESTRICT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (R' : A → Set B) (f : A → B → ℝ) (s : Set A) (t : Set B),
    s.Finite ∧ t.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s),
          (fun (x : A) ↦
              ∑ᶠ (i : B) (_ : i ∈ {GEN_PVAR_319 : B | ∃ (y : B), {x' : B | (y ∈ t ∧ R' x y) ∧ GEN_PVAR_319 = x'} y}),
                (fun (y : B) ↦ f x y) i)
            i =
        ∑ᶠ (i : B) (_ : i ∈ t),
          (fun (y : B) ↦
              ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_320 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ R' x y) ∧ GEN_PVAR_320 = x'} x}),
                (fun (x : A) ↦ f x y) i)
            i

axiom hol_CARD_EQ_SUM :
  ∀ {A : Type} [inst : Nonempty A] (s : Set A),
    s.Finite → (↑(CARD s) : ℝ) = ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) : ℝ)) i

axiom hol_SUM_MULTICOUNT_GEN :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (R' : A → Set B) (s : Set A) (t : Set B) (k : B → ℕ),
    (s.Finite ∧
        t.Finite ∧
          ∀ j ∈ t, CARD {GEN_PVAR_322 : A | ∃ (i : A), {x' : A | (i ∈ s ∧ R' i j) ∧ GEN_PVAR_322 = x'} i} = k j) →
      ∑ᶠ (i : A) (_ : i ∈ s),
          (fun (i : A) ↦
              (↑(CARD {GEN_PVAR_323 : B | ∃ (j : B), {x' : B | (j ∈ t ∧ R' i j) ∧ GEN_PVAR_323 = x'} j}) : ℝ))
            i =
        ∑ᶠ (i : B) (_ : i ∈ t), (fun (i : B) ↦ (↑(k i) : ℝ)) i

axiom hol_SUM_MULTICOUNT :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (R' : A → Set B) (s : Set A) (t : Set B) (k : ℕ),
    (s.Finite ∧
        t.Finite ∧
          ∀ j ∈ t, CARD {GEN_PVAR_324 : A | ∃ (i : A), {x' : A | (i ∈ s ∧ R' i j) ∧ GEN_PVAR_324 = x'} i} = k) →
      ∑ᶠ (i : A) (_ : i ∈ s),
          (fun (i : A) ↦
              (↑(CARD {GEN_PVAR_325 : B | ∃ (j : B), {x' : B | (j ∈ t ∧ R' i j) ∧ GEN_PVAR_325 = x'} j}) : ℝ))
            i =
        (↑(k * CARD t) : ℝ)

axiom hol_SUM_IMAGE_GEN :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (g : A → ℝ) (s : Set A),
    s.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), g i =
        ∑ᶠ (i : B) (_ : i ∈ f '' s),
          (fun (y : B) ↦
              ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_326 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ f x = y) ∧ GEN_PVAR_326 = x'} x}),
                g i)
            i

axiom hol_SUM_GROUP :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (g : A → ℝ) (s : Set A) (t : Set B),
    s.Finite ∧ f '' s ⊆ t →
      ∑ᶠ (i : B) (_ : i ∈ t),
          (fun (y : B) ↦
              ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_327 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ f x = y) ∧ GEN_PVAR_327 = x'} x}),
                g i)
            i =
        ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_SUM_GROUP_RELATION :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (R' : A → Set B) (g : A → ℝ) (s : Set A) (t : Set B),
    (s.Finite ∧ ∀ x ∈ s, ∃! y : B, y ∈ t ∧ R' x y) →
      ∑ᶠ (i : B) (_ : i ∈ t),
          (fun (y : B) ↦
              ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_328 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ R' x y) ∧ GEN_PVAR_328 = x'} x}),
                g i)
            i =
        ∑ᶠ (i : A) (_ : i ∈ s), g i

axiom hol_REAL_OF_NUM_SUM :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (s : Set A),
    s.Finite → (↑(∑ᶠ (i : A) (_ : i ∈ s), f i) : ℝ) = ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ (↑(f x) : ℝ)) i

axiom hol_SUM_SUBSET :
  ∀ {A : Type} [Nonempty A] (u v : Set A) (f : A → ℝ),
    (u.Finite ∧ v.Finite ∧ (∀ x ∈ u \ v, f x ≤ ↑(0 : ℕ)) ∧ ∀ x ∈ v \ u, ↑(0 : ℕ) ≤ f x) →
      ∑ᶠ (i : A) (_ : i ∈ u), f i ≤ ∑ᶠ (i : A) (_ : i ∈ v), f i

axiom hol_SUM_SUBSET_SIMPLE :
  ∀ {A : Type} [Nonempty A] (u v : Set A) (f : A → ℝ),
    (v.Finite ∧ u ⊆ v ∧ ∀ x ∈ v \ u, ↑(0 : ℕ) ≤ f x) → ∑ᶠ (i : A) (_ : i ∈ u), f i ≤ ∑ᶠ (i : A) (_ : i ∈ v), f i

axiom hol_SUM_MUL_BOUND :
  ∀ {A : Type} [Nonempty A] (a b : A → ℝ) (s : Set A),
    (s.Finite ∧ ∀ i ∈ s, ↑(0 : ℕ) ≤ a i ∧ ↑(0 : ℕ) ≤ b i) →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (i : A) ↦ a i * b i) i ≤ (∑ᶠ (i : A) (_ : i ∈ s), a i) * ∑ᶠ (i : A) (_ : i ∈ s), b i

axiom hol_SUM_IMAGE_NONZERO :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (d : B → ℝ) (i : A → B) (s : Set A),
    (s.Finite ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ ¬x = y ∧ i x = i y → d (i x) = ↑(0 : ℕ)) →
      ∑ᶠ (i_1 : B) (_ : i_1 ∈ i '' s), d i_1 = ∑ᶠ (i_1 : A) (_ : i_1 ∈ s), (d ∘ i) i_1

axiom hol_SUM_BIJECTION :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (p : A → A) (s : Set A),
    ((∀ x ∈ s, p x ∈ s) ∧ ∀ y ∈ s, ∃! x : A, x ∈ s ∧ p x = y) →
      ∑ᶠ (i : A) (_ : i ∈ s), f i = ∑ᶠ (i : A) (_ : i ∈ s), (f ∘ p) i

axiom hol_SUM_SUM_PRODUCT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : A → Set B) (x : A → B → ℝ),
    (s.Finite ∧ ∀ i ∈ s, (t i).Finite) →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (i : A) ↦ ∑ᶠ (i_1 : B) (_ : i_1 ∈ t i), x i i_1) i =
        ∑ᶠ (i : A × B) (_ :
          i ∈ {GEN_PVAR_329 : A × B | ∃ (i : A) (j : B), {x' : A × B | (i ∈ s ∧ j ∈ t i) ∧ GEN_PVAR_329 = x'} (i, j)}),
          Classical.epsilon (fun (f : A × B → ℝ) ↦ ∀ (i : A) (j : B), f (i, j) = x i j) i

axiom hol_SUM_EQ_GENERAL :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B) (f : A → ℝ) (g : B → ℝ) (h : A → B),
    ((∀ y ∈ t, ∃! x : A, x ∈ s ∧ h x = y) ∧ ∀ x ∈ s, h x ∈ t ∧ g (h x) = f x) →
      ∑ᶠ (i : A) (_ : i ∈ s), f i = ∑ᶠ (i : B) (_ : i ∈ t), g i

axiom hol_SUM_EQ_GENERAL_INVERSES :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (s : Set A) (t : Set B) (f : A → ℝ) (g : B → ℝ) (h : A → B) (k : B → A),
    ((∀ y ∈ t, k y ∈ s ∧ h (k y) = y) ∧ ∀ x ∈ s, h x ∈ t ∧ k (h x) = x ∧ g (h x) = f x) →
      ∑ᶠ (i : A) (_ : i ∈ s), f i = ∑ᶠ (i : B) (_ : i ∈ t), g i

axiom hol_SUM_INJECTION :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (p : A → A) (s : Set A),
    (s.Finite ∧ (∀ x ∈ s, p x ∈ s) ∧ ∀ (x y : A), x ∈ s ∧ y ∈ s ∧ p x = p y → x = y) →
      ∑ᶠ (i : A) (_ : i ∈ s), (f ∘ p) i = ∑ᶠ (i : A) (_ : i ∈ s), f i

axiom hol_SUM_UNION_NONZERO :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s t : Set A),
    (s.Finite ∧ t.Finite ∧ ∀ x ∈ s ∩ t, f x = ↑(0 : ℕ)) →
      ∑ᶠ (i : A) (_ : i ∈ s ∪ t), f i = ∑ᶠ (i : A) (_ : i ∈ s), f i + ∑ᶠ (i : A) (_ : i ∈ t), f i

axiom hol_SUM_UNIONS_NONZERO :
  ∀ {A : Type} [Nonempty A] (f : A → ℝ) (s : Set (Set A)),
    (s.Finite ∧
        (∀ t ∈ s, t.Finite) ∧
          ∀ (t1 t2 : Set A) (x : A), t1 ∈ s ∧ t2 ∈ s ∧ ¬t1 = t2 ∧ x ∈ t1 ∧ x ∈ t2 → f x = ↑(0 : ℕ)) →
      ∑ᶠ (i : A) (_ : i ∈ ⋃₀ s), f i = ∑ᶠ (i : Set A) (_ : i ∈ s), (fun (t : Set A) ↦ ∑ᶠ (i : A) (_ : i ∈ t), f i) i

axiom hol_SUM_CASES :
  ∀ {A : Type} [Nonempty A] (s P : Set A) (f g : A → ℝ),
    s.Finite →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ if P x then f x else g x) i =
        ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_330 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ P x) ∧ GEN_PVAR_330 = x'} x}), f i +
          ∑ᶠ (i : A) (_ : i ∈ {GEN_PVAR_331 : A | ∃ (x : A), {x' : A | (x ∈ s ∧ ¬P x) ∧ GEN_PVAR_331 = x'} x}), g i

axiom hol_SUM_CASES_1 :
  ∀ {A : Type} [Nonempty A] (y : ℝ) (f : A → ℝ) (s : Set A) (a : A),
    s.Finite ∧ a ∈ s →
      ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ if x = a then y else f x) i = ∑ᶠ (i : A) (_ : i ∈ s), f i + (y - f a)

axiom hol_SUM_LE_INCLUDED :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → ℝ) (g : B → ℝ) (s : Set A) (t : Set B) (i : B → A),
    (s.Finite ∧ t.Finite ∧ (∀ y ∈ t, ↑(0 : ℕ) ≤ g y) ∧ ∀ x ∈ s, ∃ y ∈ t, i y = x ∧ f x ≤ g y) →
      ∑ᶠ (i : A) (_ : i ∈ s), f i ≤ ∑ᶠ (i : B) (_ : i ∈ t), g i

axiom hol_SUM_IMAGE_LE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (g : B → ℝ) (s : Set A),
    (s.Finite ∧ ∀ x ∈ s, ↑(0 : ℕ) ≤ g (f x)) → ∑ᶠ (i : B) (_ : i ∈ f '' s), g i ≤ ∑ᶠ (i : A) (_ : i ∈ s), (g ∘ f) i

axiom hol_SUM_CLOSED :
  ∀ {A : Type} [Nonempty A] (P : Set ℝ) (f : A → ℝ) (s : Set A),
    (P ↑(0 : ℕ) ∧ (∀ (x y : ℝ), P x ∧ P y → P (x + y)) ∧ ∀ a ∈ s, P (f a)) → P (∑ᶠ (i : A) (_ : i ∈ s), f i)

axiom hol_SUM_RELATED :
  ∀ {A : Type} [Nonempty A] (R' : ℝ → Set ℝ) (f g : A → ℝ) (s : Set A),
    (R' ↑(0 : ℕ) ↑(0 : ℕ) ∧
        (∀ (m n m' n' : ℝ), R' m n ∧ R' m' n' → R' (m + m') (n + n')) ∧ s.Finite ∧ ∀ x ∈ s, R' (f x) (g x)) →
      R' (∑ᶠ (i : A) (_ : i ∈ s), f i) (∑ᶠ (i : A) (_ : i ∈ s), g i)

axiom hol_SUM_CLOSED_NONEMPTY :
  ∀ {A : Type} [Nonempty A] (P : Set ℝ) (f : A → ℝ) (s : Set A),
    (s.Finite ∧ ¬s = (∅ : Set A) ∧ (∀ (x y : ℝ), P x ∧ P y → P (x + y)) ∧ ∀ a ∈ s, P (f a)) →
      P (∑ᶠ (i : A) (_ : i ∈ s), f i)

axiom hol_SUM_RELATED_NONEMPTY :
  ∀ {A : Type} [Nonempty A] (R' : ℝ → Set ℝ) (f g : A → ℝ) (s : Set A),
    ((∀ (m n m' n' : ℝ), R' m n ∧ R' m' n' → R' (m + m') (n + n')) ∧
        s.Finite ∧ ¬s = (∅ : Set A) ∧ ∀ x ∈ s, R' (f x) (g x)) →
      R' (∑ᶠ (i : A) (_ : i ∈ s), f i) (∑ᶠ (i : A) (_ : i ∈ s), g i)

axiom hol_REAL_OF_NUM_SUM_GEN :
  ∀ {A : Type} [Nonempty A] (f : A → ℕ) (s : Set A),
    {GEN_PVAR_335 : A | ∃ (i : A), {x' : A | (i ∈ s ∧ ¬f i = (0 : ℕ)) ∧ GEN_PVAR_335 = x'} i}.Finite →
      (↑(∑ᶠ (i : A) (_ : i ∈ s), f i) : ℝ) = ∑ᶠ (i : A) (_ : i ∈ s), (fun (x : A) ↦ (↑(f x) : ℝ)) i

axiom hol_SUM_ADD_NUMSEG :
  ∀ (f g : ℕ → ℝ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (i : ℕ) ↦ f i + g i) i =
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i + ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), g i

axiom hol_SUM_SUB_NUMSEG :
  ∀ (f g : ℕ → ℝ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (i : ℕ) ↦ f i - g i) i =
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i - ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), g i

axiom hol_SUM_LE_NUMSEG :
  ∀ (f g : ℕ → ℝ) (m n : ℕ),
    (∀ (i : ℕ), m ≤ i ∧ i ≤ n → f i ≤ g i) →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i ≤ ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), g i

axiom hol_SUM_EQ_NUMSEG :
  ∀ (f g : ℕ → ℝ) (m n : ℕ),
    (∀ (i : ℕ), m ≤ i ∧ i ≤ n → f i = g i) →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i = ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), g i

axiom hol_SUM_ABS_NUMSEG :
  ∀ (f : ℕ → ℝ) (m n : ℕ),
    |(∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i)| ≤ ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (i : ℕ) ↦ |(f i)|) i

axiom hol_SUM_CONST_NUMSEG :
  ∀ (c : ℝ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (n' : ℕ) ↦ c) i = ↑(n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) - m) * c

axiom hol_SUM_EQ_0_NUMSEG :
  ∀ (f : ℕ → ℝ) (m n : ℕ),
    (∀ (i : ℕ), m ≤ i ∧ i ≤ n → f i = ↑(0 : ℕ)) → ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i = ↑(0 : ℕ)

axiom hol_SUM_TRIV_NUMSEG :
  ∀ (f : ℕ → ℝ) (m n : ℕ), n < m → ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i = ↑(0 : ℕ)

axiom hol_SUM_POS_LE_NUMSEG :
  ∀ (m n : ℕ) (f : ℕ → ℝ),
    (∀ (p : ℕ), m ≤ p ∧ p ≤ n → ↑(0 : ℕ) ≤ f p) → ↑(0 : ℕ) ≤ ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i

axiom hol_SUM_POS_EQ_0_NUMSEG :
  ∀ (f : ℕ → ℝ) (m n : ℕ),
    (∀ (p : ℕ), m ≤ p ∧ p ≤ n → ↑(0 : ℕ) ≤ f p) ∧ ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i = ↑(0 : ℕ) →
      ∀ (p : ℕ), m ≤ p ∧ p ≤ n → f p = ↑(0 : ℕ)

axiom hol_SUM_SING_NUMSEG :
  ∀ (f : ℕ → ℝ) (n : ℕ), ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc n n), f i = f n

axiom hol_SUM_CLAUSES_NUMSEG :
  ∀ (f : ℕ → ℝ),
    (∀ (m : ℕ), ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m (0 : ℕ)), f i = if m = (0 : ℕ) then f (0 : ℕ) else ↑(0 : ℕ)) ∧
      ∀ (m n : ℕ),
        ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m (n + (1 : ℕ))), f i =
          if m ≤ n + (1 : ℕ) then ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i + f (n + (1 : ℕ))
          else ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i

axiom hol_SUM_CLAUSES_NUMSEG_LT :
  ∀ (f : ℕ → ℝ),
    ∑ᶠ (i : ℕ) (_ : i ∈ {GEN_PVAR_336 : ℕ | ∃ (i : ℕ), {x' : ℕ | i < (0 : ℕ) ∧ GEN_PVAR_336 = x'} i}), f i = ↑(0 : ℕ) ∧
      ∀ (k : ℕ),
        ∑ᶠ (i : ℕ) (_ : i ∈ {GEN_PVAR_337 : ℕ | ∃ (i : ℕ), {x' : ℕ | i < k + (1 : ℕ) ∧ GEN_PVAR_337 = x'} i}), f i =
          ∑ᶠ (i : ℕ) (_ : i ∈ {GEN_PVAR_338 : ℕ | ∃ (i : ℕ), {x' : ℕ | i < k ∧ GEN_PVAR_338 = x'} i}), f i + f k

axiom hol_SUM_CLAUSES_NUMSEG_LE :
  ∀ (f : ℕ → ℝ),
    ∑ᶠ (i : ℕ) (_ : i ∈ {GEN_PVAR_339 : ℕ | ∃ (i : ℕ), {x' : ℕ | i ≤ (0 : ℕ) ∧ GEN_PVAR_339 = x'} i}), f i = f (0 : ℕ) ∧
      ∀ (k : ℕ),
        ∑ᶠ (i : ℕ) (_ : i ∈ {GEN_PVAR_340 : ℕ | ∃ (i : ℕ), {x' : ℕ | i ≤ k + (1 : ℕ) ∧ GEN_PVAR_340 = x'} i}), f i =
          ∑ᶠ (i : ℕ) (_ : i ∈ {GEN_PVAR_341 : ℕ | ∃ (i : ℕ), {x' : ℕ | i ≤ k ∧ GEN_PVAR_341 = x'} i}), f i +
            f (k + (1 : ℕ))

axiom hol_SUM_SWAP_NUMSEG :
  ∀ (a b c d : ℕ) (f : ℕ → ℕ → ℝ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc a b), (fun (i : ℕ) ↦ ∑ᶠ (i_1 : ℕ) (_ : i_1 ∈ Set.Icc c d), f i i_1) i =
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc c d), (fun (j : ℕ) ↦ ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc a b), (fun (i : ℕ) ↦ f i j) i) i

axiom hol_SUM_ADD_SPLIT :
  ∀ (f : ℕ → ℝ) (m n p : ℕ),
    m ≤ n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m (n + p)), f i =
        ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i +
          ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) (n + p)), f i

axiom hol_SUM_OFFSET :
  ∀ (p : ℕ) (f : ℕ → ℝ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (m + p) (n + p)), f i = ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (i : ℕ) ↦ f (i + p)) i

axiom hol_SUM_OFFSET_0 :
  ∀ (f : ℕ → ℝ) (m n : ℕ),
    m ≤ n →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i = ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) (n - m)), (fun (i : ℕ) ↦ f (i + m)) i

axiom hol_SUM_CLAUSES_LEFT :
  ∀ (f : ℕ → ℝ) (m n : ℕ),
    m ≤ n →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i =
        f m + ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (m + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) n), f i

axiom hol_SUM_CLAUSES_RIGHT :
  ∀ (f : ℕ → ℝ) (m n : ℕ),
    (0 : ℕ) < n ∧ m ≤ n →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i =
        ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m (n - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))), f i + f n

axiom hol_SUM_PAIR :
  ∀ (f : ℕ → ℝ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ :
        i ∈
          Set.Icc (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * m)
            (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))),
        f i =
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n),
        (fun (i : ℕ) ↦
            f (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * i) +
              f (((0 : ℕ) + (0 : ℕ) + (1 : ℕ) + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * i + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))
          i

axiom hol_SUM_REFLECT :
  ∀ (x : ℕ → ℝ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), x i =
      if n < m then ↑(0 : ℕ) else ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) (n - m)), (fun (i : ℕ) ↦ x (n - i)) i

axiom hol_REAL_OF_NUM_SUM_NUMSEG :
  ∀ (f : ℕ → ℕ) (m n : ℕ),
    (↑(∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i) : ℝ) = ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (i : ℕ) ↦ (↑(f i) : ℝ)) i

axiom hol_SUM_PARTIAL_SUC :
  ∀ (f g : ℕ → ℝ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (k : ℕ) ↦ f k * (g (k + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) - g k)) i =
      if m ≤ n then
        f (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * g (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) - f m * g m -
          ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n),
            (fun (k : ℕ) ↦ g (k + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * (f (k + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) - f k)) i
      else ↑(0 : ℕ)

axiom hol_SUM_PARTIAL_PRE :
  ∀ (f g : ℕ → ℝ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (k : ℕ) ↦ f k * (g k - g (k - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))))) i =
      if m ≤ n then
        f (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) * g n - f m * g (m - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) -
          ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (k : ℕ) ↦ g k * (f (k + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) - f k)) i
      else ↑(0 : ℕ)

axiom hol_SUM_DIFFS :
  ∀ (f : ℕ → ℝ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (k : ℕ) ↦ f k - f (k + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) i =
      if m ≤ n then f m - f (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) else ↑(0 : ℕ)

axiom hol_SUM_DIFFS_ALT :
  ∀ (f : ℕ → ℝ) (m n : ℕ),
    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), (fun (k : ℕ) ↦ f (k + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) - f k) i =
      if m ≤ n then f (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) - f m else ↑(0 : ℕ)

axiom hol_SUM_COMBINE_R :
  ∀ (f : ℕ → ℝ) (m n p : ℕ),
    m ≤ n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) ∧ n ≤ p →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m n), f i + ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) p), f i =
        ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m p), f i

axiom hol_SUM_COMBINE_L :
  ∀ (f : ℕ → ℝ) (m n p : ℕ),
    (0 : ℕ) < n ∧ m ≤ n ∧ n ≤ p + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m (n - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))), f i + ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc n p), f i =
        ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc m p), f i

axiom hol_REAL_SUB_POW :
  ∀ (x y : ℝ) (n : ℕ),
    (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n →
      x ^ n - y ^ n =
        (x - y) *
          ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) (n - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))),
            (fun (i : ℕ) ↦ x ^ i * y ^ (n - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) - i)) i

axiom hol_REAL_SUB_POW_R1 :
  ∀ (x : ℝ) (n : ℕ),
    (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n →
      x ^ n - ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) =
        (x - ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) *
          ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) (n - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))), (fun (i : ℕ) ↦ x ^ i) i

axiom hol_REAL_SUB_POW_L1 :
  ∀ (x : ℝ) (n : ℕ),
    (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n →
      ↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) - x ^ n =
        (↑((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) - x) *
          ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) (n - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))), (fun (i : ℕ) ↦ x ^ i) i

axiom hol_REAL_SUB_POLYFUN :
  ∀ (a : ℕ → ℝ) (x y : ℝ) (n : ℕ),
    (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) n), (fun (i : ℕ) ↦ a i * x ^ i) i -
          ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) n), (fun (i : ℕ) ↦ a i * y ^ i) i =
        (x - y) *
          ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) (n - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))),
            (fun (j : ℕ) ↦
                (∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (j + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) n),
                    (fun (i : ℕ) ↦ a i * y ^ (i - j - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) i) *
                  x ^ j)
              i

axiom hol_REAL_SUB_POLYFUN_ALT :
  ∀ (a : ℕ → ℝ) (x y : ℝ) (n : ℕ),
    (0 : ℕ) + (0 : ℕ) + (1 : ℕ) ≤ n →
      ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) n), (fun (i : ℕ) ↦ a i * x ^ i) i -
          ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) n), (fun (i : ℕ) ↦ a i * y ^ i) i =
        (x - y) *
          ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) (n - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))),
            (fun (j : ℕ) ↦
                (∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) (n - j - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))),
                    (fun (k : ℕ) ↦ a (j + (k + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)))) * y ^ k) i) *
                  x ^ j)
              i

axiom hol_REAL_POLYFUN_ROOTBOUND :
  ∀ (n : ℕ) (c : ℕ → ℝ),
    (¬∀ i ∈ Set.Icc (0 : ℕ) n, c i = ↑(0 : ℕ)) →
      {GEN_PVAR_347 : ℝ |
            ∃ (x : ℝ),
              {x' : ℝ |
                  ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) n), (fun (i : ℕ) ↦ c i * x ^ i) i = ↑(0 : ℕ) ∧ GEN_PVAR_347 = x'}
                x}.Finite ∧
        CARD
            {GEN_PVAR_348 : ℝ |
              ∃ (x : ℝ),
                {x' : ℝ |
                    ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) n), (fun (i : ℕ) ↦ c i * x ^ i) i = ↑(0 : ℕ) ∧
                      GEN_PVAR_348 = x'}
                  x} ≤
          n

axiom hol_REAL_POLYFUN_FINITE_ROOTS :
  ∀ (n : ℕ) (c : ℕ → ℝ),
    {GEN_PVAR_350 : ℝ |
          ∃ (x : ℝ),
            {x' : ℝ |
                ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) n), (fun (i : ℕ) ↦ c i * x ^ i) i = ↑(0 : ℕ) ∧ GEN_PVAR_350 = x'}
              x}.Finite =
      ∃ i ∈ Set.Icc (0 : ℕ) n, ¬c i = ↑(0 : ℕ)

axiom hol_REAL_POLYFUN_EQ_0 :
  ∀ (n : ℕ) (c : ℕ → ℝ),
    (∀ (x : ℝ), ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) n), (fun (i : ℕ) ↦ c i * x ^ i) i = ↑(0 : ℕ)) =
      ∀ i ∈ Set.Icc (0 : ℕ) n, c i = ↑(0 : ℕ)

axiom hol_REAL_POLYFUN_EQ_CONST :
  ∀ (n : ℕ) (c : ℕ → ℝ) (k : ℝ),
    (∀ (x : ℝ), ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) n), (fun (i : ℕ) ↦ c i * x ^ i) i = k) =
      (c (0 : ℕ) = k ∧ ∀ i ∈ Set.Icc ((0 : ℕ) + (0 : ℕ) + (1 : ℕ)) n, c i = ↑(0 : ℕ))

axiom hol_polynomial_function :
  ∀ (p : ℝ → ℝ),
    (∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), p x = Polynomial.eval x p_1) =
      ∃ (m : ℕ) (c : ℕ → ℝ), ∀ (x : ℝ), p x = ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (0 : ℕ) m), (fun (i : ℕ) ↦ c i * x ^ i) i

axiom hol_POLYNOMIAL_FUNCTION_CONST :
  ∀ (c : ℝ), ∃ (p : Polynomial ℝ), ∀ (x : ℝ), (fun (x : ℝ) ↦ c) x = Polynomial.eval x p

axiom hol_POLYNOMIAL_FUNCTION_ID :
  ∃ (p : Polynomial ℝ), ∀ (x : ℝ), (fun (x : ℝ) ↦ x) x = Polynomial.eval x p

axiom hol_POLYNOMIAL_FUNCTION_I :
  ∃ (p : Polynomial ℝ), ∀ (x : ℝ), id x = Polynomial.eval x p

axiom hol_POLYNOMIAL_FUNCTION_ADD :
  ∀ (p q : ℝ → ℝ),
    ((∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), p x = Polynomial.eval x p_1) ∧
        ∃ (p : Polynomial ℝ), ∀ (x : ℝ), q x = Polynomial.eval x p) →
      ∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), (fun (x : ℝ) ↦ p x + q x) x = Polynomial.eval x p_1

axiom hol_POLYNOMIAL_FUNCTION_LMUL :
  ∀ (p : ℝ → ℝ) (c : ℝ),
    (∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), p x = Polynomial.eval x p_1) →
      ∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), (fun (x : ℝ) ↦ c * p x) x = Polynomial.eval x p_1

axiom hol_POLYNOMIAL_FUNCTION_RMUL :
  ∀ (p : ℝ → ℝ) (c : ℝ),
    (∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), p x = Polynomial.eval x p_1) →
      ∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), (fun (x : ℝ) ↦ p x * c) x = Polynomial.eval x p_1

axiom hol_POLYNOMIAL_FUNCTION_NEG :
  ∀ (p : ℝ → ℝ),
    (∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), (fun (x : ℝ) ↦ -p x) x = Polynomial.eval x p_1) =
      ∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), p x = Polynomial.eval x p_1

axiom hol_POLYNOMIAL_FUNCTION_SUB :
  ∀ (p q : ℝ → ℝ),
    ((∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), p x = Polynomial.eval x p_1) ∧
        ∃ (p : Polynomial ℝ), ∀ (x : ℝ), q x = Polynomial.eval x p) →
      ∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), (fun (x : ℝ) ↦ p x - q x) x = Polynomial.eval x p_1

axiom hol_POLYNOMIAL_FUNCTION_MUL :
  ∀ (p q : ℝ → ℝ),
    ((∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), p x = Polynomial.eval x p_1) ∧
        ∃ (p : Polynomial ℝ), ∀ (x : ℝ), q x = Polynomial.eval x p) →
      ∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), (fun (x : ℝ) ↦ p x * q x) x = Polynomial.eval x p_1

axiom hol_POLYNOMIAL_FUNCTION_SUM :
  ∀ {A : Type} [Nonempty A] (s : Set A) (p : ℝ → A → ℝ),
    (s.Finite ∧ ∀ i ∈ s, ∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), (fun (x : ℝ) ↦ p x i) x = Polynomial.eval x p_1) →
      ∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), (fun (x : ℝ) ↦ ∑ᶠ (i : A) (_ : i ∈ s), p x i) x = Polynomial.eval x p_1

axiom hol_POLYNOMIAL_FUNCTION_POW :
  ∀ (p : ℝ → ℝ) (n : ℕ),
    (∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), p x = Polynomial.eval x p_1) →
      ∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), (fun (x : ℝ) ↦ p x ^ n) x = Polynomial.eval x p_1

axiom hol_POLYNOMIAL_FUNCTION_INDUCT :
  ∀ (P : Set (ℝ → ℝ)),
    ((P fun (x : ℝ) ↦ x) ∧
        (∀ (c : ℝ), P fun (x : ℝ) ↦ c) ∧
          (∀ (p q : ℝ → ℝ), P p ∧ P q → P fun (x : ℝ) ↦ p x + q x) ∧
            ∀ (p q : ℝ → ℝ), P p ∧ P q → P fun (x : ℝ) ↦ p x * q x) →
      ∀ (p : ℝ → ℝ), (∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), p x = Polynomial.eval x p_1) → P p

axiom hol_POLYNOMIAL_FUNCTION_o :
  ∀ (p q : ℝ → ℝ),
    ((∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), p x = Polynomial.eval x p_1) ∧
        ∃ (p : Polynomial ℝ), ∀ (x : ℝ), q x = Polynomial.eval x p) →
      ∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), (p ∘ q) x = Polynomial.eval x p_1

axiom hol_POLYNOMIAL_FUNCTION_FINITE_ROOTS :
  ∀ (p : ℝ → ℝ) (a : ℝ),
    (∃ (p_1 : Polynomial ℝ), ∀ (x : ℝ), p x = Polynomial.eval x p_1) →
      {GEN_PVAR_353 : ℝ | ∃ (x : ℝ), {x' : ℝ | p x = a ∧ GEN_PVAR_353 = x'} x}.Finite = ¬∀ (x : ℝ), p x = a
