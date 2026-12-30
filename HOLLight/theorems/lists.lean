import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_HD :
  ∀ {A : Type} [inst : Nonempty A] (t : List A) (h : A), HD (h :: t) = h

axiom hol_TL :
  ∀ {A : Type} [inst : Nonempty A] (h : A) (t : List A), TL (h :: t) = t

axiom hol_APPEND :
  ∀ {A : Type} [Nonempty A],
    (∀ (l : List A), ([] : List A).append l = l) ∧ ∀ (h : A) (t l : List A), (h :: t).append l = h :: t.append l

axiom hol_REVERSE :
  ∀ {A : Type} [Nonempty A] (l : List A) (x : A),
    ([] : List A).reverse = ([] : List A) ∧ (x :: l).reverse = l.reverse.append (x :: ([] : List A))

axiom hol_LENGTH :
  ∀ {A : Type} [Nonempty A],
    ([] : List A).length = (0 : ℕ) ∧ ∀ (h : A) (t : List A), (h :: t).length = t.length + (1 : ℕ)

axiom hol_MAP :
  ∀ {A B : Type} [Nonempty A] [Nonempty B],
    (∀ (f : A → B), List.map f ([] : List A) = ([] : List B)) ∧
      ∀ (f : A → B) (h : A) (t : List A), List.map f (h :: t) = f h :: List.map f t

axiom hol_LAST :
  ∀ {A : Type} [inst : Nonempty A] (h : A) (t : List A), LAST (h :: t) = if t = ([] : List A) then h else LAST t

axiom hol_BUTLAST :
  ∀ {A : Type} [Nonempty A] (h : A) (t : List A),
    ([] : List A).dropLast = ([] : List A) ∧
      (h :: t).dropLast = if t = ([] : List A) then ([] : List A) else h :: t.dropLast

axiom hol_REPLICATE :
  ∀ {A : Type} [Nonempty A] (n : ℕ) (x : A),
    List.replicate (0 : ℕ) x = ([] : List A) ∧ List.replicate (n + (1 : ℕ)) x = x :: List.replicate n x

axiom hol_NULL :
  ∀ {A : Type} [Nonempty A] (h : A) (t : List A),
    (([] : List A).isEmpty = true) = True ∧ ((h :: t).isEmpty = true) = False

axiom hol_ALL :
  ∀ {A : Type} [inst : Nonempty A] (h : A) (P : Set A) (t : List A),
    ALL P ([] : List A) = True ∧ ALL P (h :: t) = (P h ∧ ALL P t)

axiom hol_EX :
  ∀ {A : Type} [inst : Nonempty A] (h : A) (P : Set A) (t : List A),
    EX P ([] : List A) = False ∧ EX P (h :: t) = (P h ∨ EX P t)

axiom hol_ITLIST :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (h : A) (f : A → B → B) (t : List A) (b : B),
    List.foldr f b ([] : List A) = b ∧ List.foldr f b (h :: t) = f h (List.foldr f b t)

axiom hol_MEM :
  ∀ {A : Type} [Nonempty A] (h x : A) (t : List A), (x ∈ ([] : List A)) = False ∧ (x ∈ h :: t) = (x = h ∨ x ∈ t)

axiom hol_ALL2_DEF :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (h1' : A) (P : A → Set B) (t1 : List A) (l2 : List B),
    ALL2 P ([] : List A) l2 = (l2 = ([] : List B)) ∧
      ALL2 P (h1' :: t1) l2 = if l2 = ([] : List B) then False else P h1' (HD l2) ∧ ALL2 P t1 (TL l2)

axiom hol_ALL2 :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (h1' : A) (h2' : B) (P : A → Set B) (t1 : List A)
    (t2 : List B),
    ALL2 P ([] : List A) ([] : List B) = True ∧
      ALL2 P (h1' :: t1) ([] : List B) = False ∧
        ALL2 P ([] : List A) (h2' :: t2) = False ∧ ALL2 P (h1' :: t1) (h2' :: t2) = (P h1' h2' ∧ ALL2 P t1 t2)

axiom hol_MAP2_DEF :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (h1' : A) (f : A → B → C)
    (t1 : List A) (l : List B),
    MAP2 f ([] : List A) l = ([] : List C) ∧ MAP2 f (h1' :: t1) l = f h1' (HD l) :: MAP2 f t1 (TL l)

axiom hol_MAP2 :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (h1' : A) (h2' : B) (f : A → B → C)
    (t1 : List A) (t2 : List B),
    MAP2 f ([] : List A) ([] : List B) = ([] : List C) ∧ MAP2 f (h1' :: t1) (h2' :: t2) = f h1' h2' :: MAP2 f t1 t2

axiom hol_EL :
  ∀ {A : Type} [inst : Nonempty A] (n : ℕ) (l : List A), EL (0 : ℕ) l = HD l ∧ EL (n + (1 : ℕ)) l = EL n (TL l)

axiom hol_FILTER :
  ∀ {A : Type} [inst : Nonempty A] (h : A) (P : Set A) (t : List A),
    FILTER P ([] : List A) = ([] : List A) ∧ FILTER P (h :: t) = if P h then h :: FILTER P t else FILTER P t

axiom hol_ASSOC :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (h : A × B) (a : A) (t : List (A × B)),
    ASSOC a (h :: t) = if h.1 = a then h.2 else ASSOC a t

axiom hol_ITLIST2_DEF :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (h1' : A) (f : A → B → C → C)
    (t1 : List A) (l2 : List B) (b : C),
    ITLIST2 f ([] : List A) l2 b = b ∧ ITLIST2 f (h1' :: t1) l2 b = f h1' (HD l2) (ITLIST2 f t1 (TL l2) b)

axiom hol_ITLIST2 :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (h1' : A) (h2' : B)
    (f : A → B → C → C) (t1 : List A) (t2 : List B) (b : C),
    ITLIST2 f ([] : List A) ([] : List B) b = b ∧ ITLIST2 f (h1' :: t1) (h2' :: t2) b = f h1' h2' (ITLIST2 f t1 t2 b)

axiom hol_ZIP_DEF :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (h1' : A) (t1 : List A) (l2 : List B),
    ZIP ([] : List A) l2 = ([] : List (A × B)) ∧ ZIP (h1' :: t1) l2 = (h1', HD l2) :: ZIP t1 (TL l2)

axiom hol_ZIP :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (h1' : A) (h2' : B) (t1 : List A) (t2 : List B),
    ZIP ([] : List A) ([] : List B) = ([] : List (A × B)) ∧ ZIP (h1' :: t1) (h2' :: t2) = (h1', h2') :: ZIP t1 t2

axiom hol_ALLPAIRS :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (h : A) (f : A → Set B) (t : List A) (l : List B),
    ALLPAIRS f ([] : List A) l = True ∧ ALLPAIRS f (h :: t) l = (ALL (f h) l ∧ ALLPAIRS f t l)

axiom hol_PAIRWISE :
  ∀ {A : Type} [inst : Nonempty A] (h : A) (r : A → Set A) (t : List A),
    List.Pairwise r ([] : List A) = True ∧ List.Pairwise r (h :: t) = (ALL (r h) t ∧ List.Pairwise r t)

axiom hol_list_of_seq :
  ∀ {A : Type} [Nonempty A] (s : ℕ → A) (n : ℕ),
    (List.ofFn fun (i : Fin (0 : ℕ)) ↦ s ↑i) = ([] : List A) ∧
      (List.ofFn fun (i : Fin (n + (1 : ℕ))) ↦ s ↑i) = (List.ofFn fun (i : Fin n) ↦ s ↑i).append (s n :: ([] : List A))

axiom hol_NOT_CONS_NIL :
  ∀ {A : Type} [Nonempty A] (h : A) (t : List A), ¬h :: t = ([] : List A)

axiom hol_LAST_CLAUSES :
  ∀ {A : Type} [inst : Nonempty A] (h k : A) (t : List A),
    LAST (h :: ([] : List A)) = h ∧ LAST (h :: k :: t) = LAST (k :: t)

axiom hol_APPEND_NIL :
  ∀ {A : Type} [Nonempty A] (l : List A), l.append ([] : List A) = l

axiom hol_APPEND_ASSOC :
  ∀ {A : Type} [Nonempty A] (l m n : List A), l.append (m.append n) = (l.append m).append n

axiom hol_REVERSE_APPEND :
  ∀ {A : Type} [Nonempty A] (l m : List A), (l.append m).reverse = m.reverse.append l.reverse

axiom hol_REVERSE_REVERSE :
  ∀ {A : Type} [Nonempty A] (l : List A), l.reverse.reverse = l

axiom hol_REVERSE_EQ_EMPTY :
  ∀ {A : Type} [Nonempty A] (l : List A), (l.reverse = ([] : List A)) = (l = ([] : List A))

axiom hol_CONS_11 :
  ∀ {A : Type} [Nonempty A] (h1' h2' : A) (t1 t2 : List A), (h1' :: t1 = h2' :: t2) = (h1' = h2' ∧ t1 = t2)

axiom hol_list_CASES :
  ∀ {A : Type} [Nonempty A] (l : List A), l = ([] : List A) ∨ ∃ (h : A) (t : List A), l = h :: t

axiom hol_LIST_EQ :
  ∀ {A : Type} [inst : Nonempty A] (l1 l2 : List A),
    (l1 = l2) = (l1.length = l2.length ∧ ∀ n < l2.length, EL n l1 = EL n l2)

axiom hol_LENGTH_APPEND :
  ∀ {A : Type} [Nonempty A] (l m : List A), (l.append m).length = l.length + m.length

axiom hol_MAP_APPEND :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (l1 l2 : List A),
    List.map f (l1.append l2) = (List.map f l1).append (List.map f l2)

axiom hol_LENGTH_MAP :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (l : List A) (f : A → B), (List.map f l).length = l.length

axiom hol_LENGTH_EQ_NIL :
  ∀ {A : Type} [Nonempty A] (l : List A), (l.length = (0 : ℕ)) = (l = ([] : List A))

axiom hol_LENGTH_EQ_CONS :
  ∀ {A : Type} [Nonempty A] (l : List A) (n : ℕ),
    (l.length = n + (1 : ℕ)) = ∃ (h : A) (t : List A), l = h :: t ∧ t.length = n

axiom hol_LENGTH_REVERSE :
  ∀ {A : Type} [Nonempty A] (l : List A), l.reverse.length = l.length

axiom hol_MAP_o :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : A → B) (g : B → C) (l : List A),
    List.map (g ∘ f) l = List.map g (List.map f l)

axiom hol_MAP_EQ :
  ∀ {A B : Type} [inst : Nonempty A] [Nonempty B] (f g : A → B) (l : List A),
    ALL (fun (x : A) ↦ f x = g x) l → List.map f l = List.map g l

axiom hol_ALL_IMP :
  ∀ {A : Type} [inst : Nonempty A] (P Q : Set A) (l : List A), (∀ (x : A), x ∈ l ∧ P x → Q x) ∧ ALL P l → ALL Q l

axiom hol_NOT_EX :
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A), (¬EX P l) = ALL (fun (x : A) ↦ ¬P x) l

axiom hol_NOT_ALL :
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A), (¬ALL P l) = EX (fun (x : A) ↦ ¬P x) l

axiom hol_ALL_MAP :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : Set B) (f : A → B) (l : List A),
    ALL P (List.map f l) = ALL (P ∘ f) l

axiom hol_ALL_EQ :
  ∀ {A : Type} [inst : Nonempty A] (R' P Q : Set A) (l : List A),
    (ALL R' l ∧ ∀ (x : A), R' x → P x = Q x) → ALL P l = ALL Q l

axiom hol_ALL_T :
  ∀ {A : Type} [inst : Nonempty A] (l : List A), ALL (fun (x : A) ↦ True) l

axiom hol_MAP_EQ_ALL2 :
  ∀ {A B : Type} [inst : Nonempty A] [Nonempty B] (f : A → B) (l m : List A),
    ALL2 (fun (x y : A) ↦ f x = f y) l m → List.map f l = List.map f m

axiom hol_ALL2_MAP :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : B → Set A) (f : A → B) (l : List A),
    ALL2 P (List.map f l) l = ALL (fun (a : A) ↦ P (f a) a) l

axiom hol_MAP_EQ_DEGEN :
  ∀ {A : Type} [inst : Nonempty A] (l : List A) (f : A → A), ALL (fun (x : A) ↦ f x = x) l → List.map f l = l

axiom hol_ALL2_AND_RIGHT :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (l : List A) (m : List B) (P : Set A) (Q : A → Set B),
    ALL2 (fun (x : A) (y : B) ↦ P x ∧ Q x y) l m = (ALL P l ∧ ALL2 Q l m)

axiom hol_ITLIST_APPEND :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B → B) (a : B) (l1 l2 : List A),
    List.foldr f a (l1.append l2) = List.foldr f (List.foldr f a l2) l1

axiom hol_ITLIST_EXTRA :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (a : A) (b : B) (f : A → B → B) (l : List A),
    List.foldr f b (l.append (a :: ([] : List A))) = List.foldr f (f a b) l

axiom hol_ALL_MP :
  ∀ {A : Type} [inst : Nonempty A] (P Q : Set A) (l : List A), ALL (fun (x : A) ↦ P x → Q x) l ∧ ALL P l → ALL Q l

axiom hol_AND_ALL :
  ∀ {A : Type} [inst : Nonempty A] (P Q : Set A) (l : List A), (ALL P l ∧ ALL Q l) = ALL (fun (x : A) ↦ P x ∧ Q x) l

axiom hol_EX_IMP :
  ∀ {A : Type} [inst : Nonempty A] (P Q : Set A) (l : List A), (∀ (x : A), x ∈ l ∧ P x → Q x) ∧ EX P l → EX Q l

axiom hol_ALL_MEM :
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A), (∀ x ∈ l, P x) = ALL P l

axiom hol_LENGTH_REPLICATE :
  ∀ {A : Type} [Nonempty A] (n : ℕ) (x : A), (List.replicate n x).length = n

axiom hol_MEM_REPLICATE :
  ∀ {A : Type} [Nonempty A] (n : ℕ) (x y : A), (x ∈ List.replicate n y) = (x = y ∧ ¬n = (0 : ℕ))

axiom hol_EX_MAP :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : Set B) (f : A → B) (l : List A),
    EX P (List.map f l) = EX (P ∘ f) l

axiom hol_EXISTS_EX :
  ∀ {A B : Type} [Nonempty A] [inst : Nonempty B] (P : A → Set B) (l : List B),
    (∃ (x : A), EX (P x) l) = EX (fun (s : B) ↦ ∃ (x : A), P x s) l

axiom hol_FORALL_ALL :
  ∀ {A B : Type} [Nonempty A] [inst : Nonempty B] (P : A → Set B) (l : List B),
    (∀ (x : A), ALL (P x) l) = ALL (fun (s : B) ↦ ∀ (x : A), P x s) l

axiom hol_MEM_APPEND :
  ∀ {A : Type} [Nonempty A] (x : A) (l1 l2 : List A), (x ∈ l1.append l2) = (x ∈ l1 ∨ x ∈ l2)

axiom hol_MEM_MAP :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (y : B) (l : List A), (y ∈ List.map f l) = ∃ x ∈ l, y = f x

axiom hol_FILTER_APPEND :
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l1 l2 : List A),
    FILTER P (l1.append l2) = (FILTER P l1).append (FILTER P l2)

axiom hol_FILTER_MAP :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : Set B) (f : A → B) (l : List A),
    FILTER P (List.map f l) = List.map f (FILTER (P ∘ f) l)

axiom hol_MEM_FILTER :
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A) (x : A), (x ∈ FILTER P l) = (P x ∧ x ∈ l)

axiom hol_LENGTH_FILTER :
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A), (FILTER P l).length ≤ l.length

axiom hol_EX_MEM :
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A), (∃ (x : A), P x ∧ x ∈ l) = EX P l

axiom hol_MAP_FST_ZIP :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (l1 : List A) (l2 : List B),
    l1.length = l2.length → List.map Prod.fst (ZIP l1 l2) = l1

axiom hol_MAP_SND_ZIP :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (l1 : List A) (l2 : List B),
    l1.length = l2.length → List.map Prod.snd (ZIP l1 l2) = l2

axiom hol_LENGTH_ZIP :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (l1 : List A) (l2 : List B),
    l1.length = l2.length → (ZIP l1 l2).length = l2.length

axiom hol_MEM_ASSOC :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (l : List (A × B)) (x : A),
    ((x, ASSOC x l) ∈ l) = (x ∈ List.map Prod.fst l)

axiom hol_ALL_APPEND :
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l1 l2 : List A), ALL P (l1.append l2) = (ALL P l1 ∧ ALL P l2)

axiom hol_MEM_EL :
  ∀ {A : Type} [inst : Nonempty A] (l : List A), ∀ n < l.length, EL n l ∈ l

axiom hol_MEM_EXISTS_EL :
  ∀ {A : Type} [inst : Nonempty A] (l : List A) (x : A), (x ∈ l) = ∃ i < l.length, x = EL i l

axiom hol_ALL_EL :
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (l : List A), (∀ i < l.length, P (EL i l)) = ALL P l

axiom hol_ALL2_MAP2 :
  ∀ {A B C D : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] [inst_3 : Nonempty D]
    (P : B → Set D) (f : A → B) (g : C → D) (l : List A) (m : List C),
    ALL2 P (List.map f l) (List.map g m) = ALL2 (fun (x : A) (y : C) ↦ P (f x) (g y)) l m

axiom hol_AND_ALL2 :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P Q : A → Set B) (l : List A) (m : List B),
    (ALL2 P l m ∧ ALL2 Q l m) = ALL2 (fun (x : A) (y : B) ↦ P x y ∧ Q x y) l m

axiom hol_ALLPAIRS_SYM :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : A → Set B) (l : List A) (m : List B),
    ALLPAIRS P l m = ALLPAIRS (fun (x : B) (y : A) ↦ P y x) m l

axiom hol_ALLPAIRS_MEM :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : A → Set B) (l : List A) (m : List B),
    (∀ (x : A) (y : B), x ∈ l ∧ y ∈ m → P x y) = ALLPAIRS P l m

axiom hol_ALLPAIRS_MAP :
  ∀ {A B C D : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] [inst_3 : Nonempty D]
    (P : B → Set D) (f : A → B) (g : C → D) (l : List A) (m : List C),
    ALLPAIRS P (List.map f l) (List.map g m) = ALLPAIRS (fun (x : A) (y : C) ↦ P (f x) (g y)) l m

axiom hol_ALLPAIRS_EQ :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (R' R'' : A → Set B) (l : List A) (m : List B) (P : Set A)
    (Q : Set B),
    (ALL P l ∧ ALL Q m ∧ ∀ (p : A) (q : B), P p ∧ Q q → R' p q = R'' p q) → ALLPAIRS R' l m = ALLPAIRS R'' l m

axiom hol_ALL2_ALL :
  ∀ {A : Type} [inst : Nonempty A] (P : A → Set A) (l : List A), ALL2 P l l = ALL (fun (x : A) ↦ P x x) l

axiom hol_APPEND_EQ_NIL :
  ∀ {A : Type} [Nonempty A] (l m : List A), (l.append m = ([] : List A)) = (l = ([] : List A) ∧ m = ([] : List A))

axiom hol_APPEND_LCANCEL :
  ∀ {A : Type} [Nonempty A] (l1 l2 l3 : List A), (l1.append l2 = l1.append l3) = (l2 = l3)

axiom hol_APPEND_RCANCEL :
  ∀ {A : Type} [Nonempty A] (l1 l2 l3 : List A), (l1.append l3 = l2.append l3) = (l1 = l2)

axiom hol_LENGTH_MAP2 :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (f : A → B → C) (l : List A)
    (m : List B), l.length = m.length → (MAP2 f l m).length = m.length

axiom hol_EL_MAP2 :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (f : A → B → C) (l : List A)
    (m : List B) (k : ℕ), k < l.length ∧ k < m.length → EL k (MAP2 f l m) = f (EL k l) (EL k m)

axiom hol_MAP_EQ_NIL :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (l : List A),
    (List.map f l = ([] : List B)) = (l = ([] : List A))

axiom hol_INJECTIVE_MAP :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (l m : List A), List.map f l = List.map f m → l = m) = ∀ (x y : A), f x = f y → x = y

axiom hol_SURJECTIVE_MAP :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B),
    (∀ (m : List B), ∃ (l : List A), List.map f l = m) = ∀ (y : B), ∃ (x : A), f x = y

axiom hol_MAP_ID :
  ∀ {A : Type} [Nonempty A] (l : List A), List.map (fun (x : A) ↦ x) l = l

axiom hol_MAP_I :
  ∀ {A : Type} [Nonempty A], Eq (α := List A → List A) (List.map id) id

axiom hol_BUTLAST_CLAUSES :
  ∀ {A : Type} [Nonempty A],
    ([] : List A).dropLast = ([] : List A) ∧
      (∀ (a : A), (a :: ([] : List A)).dropLast = ([] : List A)) ∧
        ∀ (a h : A) (t : List A), (a :: h :: t).dropLast = a :: (h :: t).dropLast

axiom hol_BUTLAST_APPEND :
  ∀ {A : Type} [Nonempty A] (l m : List A),
    (l.append m).dropLast = if m = ([] : List A) then l.dropLast else l.append m.dropLast

axiom hol_APPEND_BUTLAST_LAST :
  ∀ {A : Type} [inst : Nonempty A] (l : List A), ¬l = ([] : List A) → l.dropLast.append (LAST l :: ([] : List A)) = l

axiom hol_LAST_APPEND :
  ∀ {A : Type} [inst : Nonempty A] (p q : List A), LAST (p.append q) = if q = ([] : List A) then LAST p else LAST q

axiom hol_LENGTH_TL :
  ∀ {A : Type} [inst : Nonempty A] (l : List A),
    ¬l = ([] : List A) → (TL l).length = l.length - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))

axiom hol_LAST_REVERSE :
  ∀ {A : Type} [inst : Nonempty A] (l : List A), ¬l = ([] : List A) → LAST l.reverse = HD l

axiom hol_HD_REVERSE :
  ∀ {A : Type} [inst : Nonempty A] (l : List A), ¬l = ([] : List A) → HD l.reverse = LAST l

axiom hol_EL_APPEND :
  ∀ {A : Type} [inst : Nonempty A] (k : ℕ) (l m : List A),
    EL k (l.append m) = if k < l.length then EL k l else EL (k - l.length) m

axiom hol_EL_TL :
  ∀ {A : Type} [inst : Nonempty A] (l : List A) (n : ℕ), EL n (TL l) = EL (n + ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) l

axiom hol_EL_CONS :
  ∀ {A : Type} [inst : Nonempty A] (n : ℕ) (h : A) (t : List A),
    EL n (h :: t) = if n = (0 : ℕ) then h else EL (n - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) t

axiom hol_LAST_EL :
  ∀ {A : Type} [inst : Nonempty A] (l : List A),
    ¬l = ([] : List A) → LAST l = EL (l.length - ((0 : ℕ) + (0 : ℕ) + (1 : ℕ))) l

axiom hol_HD_APPEND :
  ∀ {A : Type} [inst : Nonempty A] (l m : List A), HD (l.append m) = if l = ([] : List A) then HD m else HD l

axiom hol_CONS_HD_TL :
  ∀ {A : Type} [inst : Nonempty A] (l : List A), ¬l = ([] : List A) → l = HD l :: TL l

axiom hol_EL_MAP :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (f : A → B) (n : ℕ) (l : List A),
    n < l.length → EL n (List.map f l) = f (EL n l)

axiom hol_MAP_REVERSE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (l : List A), (List.map f l).reverse = List.map f l.reverse

axiom hol_ALL_FILTER :
  ∀ {A : Type} [inst : Nonempty A] (P Q : Set A) (l : List A), ALL P (FILTER Q l) = ALL (fun (x : A) ↦ Q x → P x) l

axiom hol_APPEND_SING :
  ∀ {A : Type} [Nonempty A] (h : A) (t : List A), (h :: ([] : List A)).append t = h :: t

axiom hol_MEM_APPEND_DECOMPOSE_LEFT :
  ∀ {A : Type} [Nonempty A] (x : A) (l : List A),
    (x ∈ l) = ∃ (l1 : List A) (l2 : List A), x ∉ l1 ∧ l = l1.append (x :: l2)

axiom hol_MEM_APPEND_DECOMPOSE :
  ∀ {A : Type} [Nonempty A] (x : A) (l : List A), (x ∈ l) = ∃ (l1 : List A) (l2 : List A), l = l1.append (x :: l2)

axiom hol_PAIRWISE_APPEND :
  ∀ {A : Type} [Nonempty A] (R' : A → Set A) (l m : List A),
    List.Pairwise R' (l.append m) = (List.Pairwise R' l ∧ List.Pairwise R' m ∧ ∀ (x y : A), x ∈ l ∧ y ∈ m → R' x y)

axiom hol_PAIRWISE_MAP :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (R' : B → Set B) (f : A → B) (l : List A),
    List.Pairwise R' (List.map f l) = List.Pairwise (fun (x y : A) ↦ R' (f x) (f y)) l

axiom hol_PAIRWISE_IMPLIES :
  ∀ {A : Type} [Nonempty A] (R' R'' : A → Set A) (l : List A),
    (List.Pairwise R' l ∧ ∀ (x y : A), x ∈ l ∧ y ∈ l ∧ R' x y → R'' x y) → List.Pairwise R'' l

axiom hol_PAIRWISE_TRANSITIVE :
  ∀ {A : Type} [Nonempty A] (R' : A → Set A) (x y : A) (l : List A),
    (∀ (x' y' z : A), R' x' y' ∧ R' y' z → R' x' z) →
      List.Pairwise R' (x :: y :: l) = (R' x y ∧ List.Pairwise R' (y :: l))

axiom hol_LENGTH_LIST_OF_SEQ :
  ∀ {A : Type} [Nonempty A] (s : ℕ → A) (n : ℕ), (List.ofFn fun (i : Fin n) ↦ s ↑i).length = n

axiom hol_EL_LIST_OF_SEQ :
  ∀ {A : Type} [inst : Nonempty A] (s : ℕ → A) (m n : ℕ), m < n → EL m (List.ofFn fun (i : Fin n) ↦ s ↑i) = s m

axiom hol_LIST_OF_SEQ_EQ_NIL :
  ∀ {A : Type} [Nonempty A] (s : ℕ → A) (n : ℕ), ((List.ofFn fun (i : Fin n) ↦ s ↑i) = ([] : List A)) = (n = (0 : ℕ))

axiom hol_LIST_OF_SEQ_EQ_SELF :
  ∀ {A : Type} [inst : Nonempty A] (l : List A), (List.ofFn fun (i : Fin l.length) ↦ (fun (i : ℕ) ↦ EL i l) ↑i) = l

axiom hol_LENGTH_EQ_LIST_OF_SEQ :
  ∀ {A : Type} [inst : Nonempty A] (l : List A) (n : ℕ),
    (l.length = n) = (l = List.ofFn fun (i : Fin n) ↦ (fun (i : ℕ) ↦ EL i l) ↑i)

axiom hol_MAP_LIST_OF_SEQ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : ℕ → A) (g : A → B) (n : ℕ),
    List.map g (List.ofFn fun (i : Fin n) ↦ f ↑i) = List.ofFn fun (i : Fin n) ↦ (g ∘ f) ↑i

axiom hol_LIST_OF_SEQ :
  ∀ {A : Type} [Nonempty A],
    (∀ (f : ℕ → A), (List.ofFn fun (i : Fin (0 : ℕ)) ↦ f ↑i) = ([] : List A)) ∧
      ∀ (f : ℕ → A) (n : ℕ),
        (List.ofFn fun (i : Fin (n + (1 : ℕ))) ↦ f ↑i) =
          f (0 : ℕ) :: List.ofFn fun (i : Fin n) ↦ (f ∘ fun (x : ℕ) ↦ x + (1 : ℕ)) ↑i

axiom hol_MONO_ALL :
  ∀ {A : Type} [inst : Nonempty A] (P Q : Set A) (l : List A), (∀ (x : A), P x → Q x) → ALL P l → ALL Q l

axiom hol_MONO_ALL2 :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P Q : A → Set B) (l : List A) (l' : List B),
    (∀ (x : A) (y : B), P x y → Q x y) → ALL2 P l l' → ALL2 Q l l'

axiom hol_char_INDUCT :
  ∀ (P : Set CHAR),
    (∀ (a0 a1 a2 a3 a4 a5 a6 a7 : Prop),
        P
          (_mk_char
            ((fun (a0' a1' a2' a3' a4' a5' a6' a7' : Prop) ↦
                CONSTR (NUMERAL Nat.zero)
                  (prod_mk a0' (prod_mk a1' (prod_mk a2' (prod_mk a3' (prod_mk a4' (prod_mk a5' (prod_mk a6' a7')))))))
                  fun (n : ℕ) ↦ BOTTOM)
              a0 a1 a2 a3 a4 a5 a6 a7))) →
      ∀ (x : CHAR), P x

axiom hol_char_RECURSION :
  ∀ {Z' : Type} [Nonempty Z'] (f : Prop → Prop → Prop → Prop → Prop → Prop → Prop → Prop → Z'),
    ∃ (fn : CHAR → Z'),
      ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : Prop),
        fn
            (_mk_char
              ((fun (a0' a1' a2' a3' a4' a5' a6' a7' : Prop) ↦
                  CONSTR (NUMERAL Nat.zero)
                    (prod_mk a0'
                      (prod_mk a1' (prod_mk a2' (prod_mk a3' (prod_mk a4' (prod_mk a5' (prod_mk a6' a7')))))))
                    fun (n : ℕ) ↦ BOTTOM)
                a0 a1 a2 a3 a4 a5 a6 a7)) =
          f a0 a1 a2 a3 a4 a5 a6 a7
