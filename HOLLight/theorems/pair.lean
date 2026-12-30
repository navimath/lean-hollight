import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_LET_DEF :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (x : A), f x = f x

axiom hol_LET_END_DEF :
  ∀ {A : Type} [Nonempty A] (t : A), id t = t

axiom hol_GABS_DEF :
  ∀ {A : Type} [inst : Nonempty A] (P : Set A), Classical.epsilon P = Classical.epsilon P

axiom hol_GEQ_DEF :
  ∀ {A : Type} [Nonempty A] (a b : A), (a = b) = (a = b)

axiom hol__SEQPATTERN :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B],
    _SEQPATTERN = fun (r s : A → Set B) (x : A) ↦ if ∃ (y : B), r x y then r x else s x

axiom hol__UNGUARDED_PATTERN :
  (fun (p r : Prop) ↦ p ∧ r) = fun (p r : Prop) ↦ p ∧ r

axiom hol__GUARDED_PATTERN :
  (fun (p g r : Prop) ↦ p ∧ g ∧ r) = fun (p g r : Prop) ↦ p ∧ g ∧ r

axiom hol__MATCH :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B],
    _MATCH = fun (e : A) (r : A → Set B) ↦
      if ExistsUnique (r e) then Classical.epsilon (r e) else Classical.epsilon fun (z : B) ↦ False

axiom hol__FUNCTION :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B],
    _FUNCTION = fun (r : A → Set B) (x : A) ↦
      if ExistsUnique (r x) then Classical.epsilon (r x) else Classical.epsilon fun (z : B) ↦ False

axiom hol_mk_pair_def :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (x : A) (y : B),
    mk_pair x y = fun (a : A) (b : B) ↦ a = x ∧ b = y

axiom hol_PAIR_EXISTS_THM :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B], ∃ (x : A → Set B) (a : A) (b : B), x = mk_pair a b

axiom hol_REP_ABS_PAIR :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (x : A) (y : B),
    REP_prod (ABS_prod (mk_pair x y)) = mk_pair x y

axiom hol_COMMA_DEF :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (x : A) (y : B), (x, y) = ABS_prod (mk_pair x y)

axiom hol_FST_DEF :
  ∀ {A B : Type} [inst : Nonempty A] [Nonempty B] (p : A × B),
    p.1 = Classical.epsilon fun (x : A) ↦ ∃ (y : B), p = (x, y)

axiom hol_SND_DEF :
  ∀ {A B : Type} [Nonempty A] [inst : Nonempty B] (p : A × B),
    p.2 = Classical.epsilon fun (y : B) ↦ ∃ (x : A), p = (x, y)

axiom hol_PAIR_EQ :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (x : A) (y : B) (a : A) (b : B), ((x, y) = (a, b)) = (x = a ∧ y = b)

axiom hol_PAIR_SURJECTIVE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (p : A × B), ∃ (x : A) (y : B), p = (x, y)

axiom hol_FST :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (x : A) (y : B), (x, y).1 = x

axiom hol_SND :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (x : A) (y : B), (x, y).2 = y

axiom hol_PAIR :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (x : A × B), (x.1, x.2) = x

axiom hol_pair_INDUCT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (A × B)), (∀ (x : A) (y : B), P (x, y)) → ∀ (p : A × B), P p

axiom hol_pair_RECURSION :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (PAIR' : A → B → C),
    ∃ (fn : A × B → C), ∀ (a0 : A) (a1 : B), fn (a0, a1) = PAIR' a0 a1

axiom hol_CURRY_DEF :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : A × B → C) (x : A) (y : B), f (x, y) = f (x, y)

axiom hol_UNCURRY_DEF :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : A → B → C) (x : A) (y : B), f (x, y).1 (x, y).2 = f x y

axiom hol_PASSOC_DEF :
  ∀ {A B C D : Type} [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] (f : (A × B) × C → D) (x : A) (y : B) (z : C),
    f (((x, y, z).1, (x, y, z).2.1), (x, y, z).2.2) = f ((x, y), z)

axiom hol_FORALL_PAIR_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (A × B)), (∀ (p : A × B), P p) = ∀ (p1 : A) (p2 : B), P (p1, p2)

axiom hol_EXISTS_PAIR_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set (A × B)), (∃ (p : A × B), P p) = ∃ (p1 : A) (p2 : B), P (p1, p2)

axiom hol_LAMBDA_PAIR_THM :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [inst : Nonempty C] (t : A × B → C),
    (fun (p : A × B) ↦ t p) = Classical.epsilon fun (f : A × B → C) ↦ ∀ (x : A) (y : B), f (x, y) = t (x, y)

axiom hol_LAMBDA_PAIR :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [inst : Nonempty C] (f : A → B → C),
    (Classical.epsilon fun (f' : A × B → C) ↦ ∀ (x : A) (y : B), f' (x, y) = f x y) = fun (p : A × B) ↦ f p.1 p.2

axiom hol_LAMBDA_TRIPLE_THM :
  ∀ {A B C D : Type} [Nonempty A] [Nonempty B] [Nonempty C] [inst : Nonempty D] (f : A × B × C → D),
    (fun (t : A × B × C) ↦ f t) =
      Classical.epsilon fun (f' : A × B × C → D) ↦ ∀ (x : A) (y : B) (z : C), f' (x, y, z) = f (x, y, z)

axiom hol_LAMBDA_TRIPLE :
  ∀ {A B C D : Type} [Nonempty A] [Nonempty B] [Nonempty C] [inst : Nonempty D] (f : A → B → C → D),
    (Classical.epsilon fun (f' : A × B × C → D) ↦ ∀ (x : A) (y : B) (z : C), f' (x, y, z) = f x y z) =
      fun (t : A × B × C) ↦ f t.1 t.2.1 t.2.2

axiom hol_PAIRED_ETA_THM :
  ∀ {A B C D E : Type} [Nonempty A] [Nonempty B] [inst : Nonempty C] [inst_1 : Nonempty D] [inst_2 : Nonempty E],
    (∀ (f : A × B → C), (Classical.epsilon fun (f' : A × B → C) ↦ ∀ (x : A) (y : B), f' (x, y) = f (x, y)) = f) ∧
      (∀ (f : A × B × C → D),
          (Classical.epsilon fun (f' : A × B × C → D) ↦ ∀ (x : A) (y : B) (z : C), f' (x, y, z) = f (x, y, z)) = f) ∧
        ∀ (f : A × B × C × D → E),
          (Classical.epsilon fun (f' : A × B × C × D → E) ↦
              ∀ (w : A) (x : B) (y : C) (z : D), f' (w, x, y, z) = f (w, x, y, z)) =
            f

axiom hol_FORALL_UNCURRY :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : Set (A → B → C)),
    (∀ (f : A → B → C), P f) = ∀ (f : A × B → C), P fun (a : A) (b : B) ↦ f (a, b)

axiom hol_EXISTS_UNCURRY :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : Set (A → B → C)),
    (∃ (f : A → B → C), P f) = ∃ (f : A × B → C), P fun (a : A) (b : B) ↦ f (a, b)

axiom hol_EXISTS_CURRY :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [inst : Nonempty C] (P : Set (A × B → C)),
    (∃ (f : A × B → C), P f) =
      ∃ (f : A → B → C), P (Classical.epsilon fun (f' : A × B → C) ↦ ∀ (a : A) (b : B), f' (a, b) = f a b)

axiom hol_FORALL_CURRY :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [inst : Nonempty C] (P : Set (A × B → C)),
    (∀ (f : A × B → C), P f) =
      ∀ (f : A → B → C), P (Classical.epsilon fun (f' : A × B → C) ↦ ∀ (a : A) (b : B), f' (a, b) = f a b)

axiom hol_FORALL_UNPAIR_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B), (∀ (x : A) (y : B), P x y) = ∀ (z : A × B), P z.1 z.2

axiom hol_EXISTS_UNPAIR_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B), (∃ (x : A) (y : B), P x y) = ∃ (z : A × B), P z.1 z.2

axiom hol_FORALL_PAIR_FUN_THM :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : Set (A → B × C)),
    (∀ (f : A → B × C), P f) = ∀ (g : A → B) (h : A → C), P fun (a : A) ↦ (g a, h a)

axiom hol_EXISTS_PAIR_FUN_THM :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : Set (A → B × C)),
    (∃ (f : A → B × C), P f) = ∃ (g : A → B) (h : A → C), P fun (a : A) ↦ (g a, h a)

axiom hol_FORALL_UNPAIR_FUN_THM :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : (A → B) → Set (A → C)),
    (∀ (f : A → B) (g : A → C), P f g) = ∀ (h : A → B × C), P (Prod.fst ∘ h) (Prod.snd ∘ h)

axiom hol_EXISTS_UNPAIR_FUN_THM :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : (A → B) → Set (A → C)),
    (∃ (f : A → B) (g : A → C), P f g) = ∃ (h : A → B × C), P (Prod.fst ∘ h) (Prod.snd ∘ h)

axiom hol_EXISTS_SWAP_FUN_THM :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : Set (A → B → C)),
    (∃ (f : A → B → C), P f) = ∃ (f : B → A → C), P fun (a : A) (b : B) ↦ f b a

axiom hol_FORALL_PAIRED_THM :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : A → Set B),
    hol_FORALL (Classical.epsilon fun (f : Set (A × B)) ↦ ∀ (x : A) (y : B), f (x, y) = P x y) =
      ∀ (x : A) (y : B), P x y

axiom hol_EXISTS_PAIRED_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B),
    Exists (Classical.epsilon fun (f : Set (A × B)) ↦ ∀ (x : A) (y : B), f (x, y) = P x y) = ∃ (x : A) (y : B), P x y

axiom hol_FORALL_TRIPLED_THM :
  ∀ {A B C : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] (P : A → B → Set C),
    hol_FORALL (Classical.epsilon fun (f : Set (A × B × C)) ↦ ∀ (x : A) (y : B) (z : C), f (x, y, z) = P x y z) =
      ∀ (x : A) (y : B) (z : C), P x y z

axiom hol_EXISTS_TRIPLED_THM :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (P : A → B → Set C),
    Exists (Classical.epsilon fun (f : Set (A × B × C)) ↦ ∀ (x : A) (y : B) (z : C), f (x, y, z) = P x y z) =
      ∃ (x : A) (y : B) (z : C), P x y z

axiom hol_CHOICE_UNPAIR_THM :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : A → Set B),
    Classical.epsilon (Classical.epsilon fun (f : Set (A × B)) ↦ ∀ (x : A) (y : B), f (x, y) = P x y) =
      Classical.epsilon fun (p : A × B) ↦ P p.1 p.2

axiom hol_CHOICE_PAIRED_THM :
  ∀ {A B : Type} [inst : Nonempty A] [inst_1 : Nonempty B] (P : A → Set B) (Q : Set (A × B)),
    ((∃ (x : A) (y : B), P x y) ∧ ∀ (x : A) (y : B), P x y → Q (x, y)) →
      Q (Classical.epsilon (Classical.epsilon fun (f : Set (A × B)) ↦ ∀ (x : A) (y : B), f (x, y) = P x y))
