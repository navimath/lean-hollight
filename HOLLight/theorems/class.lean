import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_ETA_AX :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (t : A → B), (fun (x : A) ↦ t x) = t

axiom hol_EQ_EXT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f g : A → B), (∀ (x : A), f x = g x) → f = g

axiom hol_FUN_EQ_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f g : A → B), (f = g) = ∀ (x : A), f x = g x

axiom hol_SELECT_AX :
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (x : A), P x → P (Classical.epsilon P)

axiom hol_EXISTS_THM :
  ∀ {A : Type} [inst : Nonempty A], Exists = fun (P : Set A) ↦ P (Classical.epsilon P)

axiom hol_SELECT_REFL :
  ∀ {A : Type} [inst : Nonempty A] (x : A), (Classical.epsilon fun (y : A) ↦ y = x) = x

axiom hol_SELECT_UNIQUE :
  ∀ {A : Type} [inst : Nonempty A] (P : Set A) (x : A), (∀ (y : A), P y = (y = x)) → Classical.epsilon P = x

axiom hol_EXCLUDED_MIDDLE :
  ∀ (t : Prop), t ∨ ¬t

axiom hol_BOOL_CASES_AX :
  ∀ (t : Prop), t = True ∨ t = False

axiom hol_DE_MORGAN_THM :
  ∀ (t1 t2 : Prop), (¬(t1 ∧ t2)) = (¬t1 ∨ ¬t2) ∧ (¬(t1 ∨ t2)) = (¬t1 ∧ ¬t2)

axiom hol_NOT_CLAUSES :
  (∀ (t : Prop), (¬¬t) = t) ∧ (¬True) = False ∧ (¬False) = True

axiom hol_NOT_IMP :
  ∀ (t1 t2 : Prop), (¬(t1 → t2)) = (t1 ∧ ¬t2)

axiom hol_CONTRAPOS_THM :
  ∀ (t1 t2 : Prop), (¬t1 → ¬t2) = (t2 → t1)

axiom hol_NOT_EXISTS_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A), (¬∃ (x : A), P x) = ∀ (x : A), ¬P x

axiom hol_EXISTS_NOT_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A), (∃ (x : A), ¬P x) = ¬∀ (x : A), P x

axiom hol_NOT_FORALL_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A), (¬∀ (x : A), P x) = ∃ (x : A), ¬P x

axiom hol_FORALL_NOT_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A), (∀ (x : A), ¬P x) = ¬∃ (x : A), P x

axiom hol_FORALL_BOOL_THM :
  ∀ (P : Set Prop), (∀ (b : Prop), P b) = (P True ∧ P False)

axiom hol_EXISTS_BOOL_THM :
  ∀ (P : Set Prop), (∃ (b : Prop), P b) = (P True ∨ P False)

axiom hol_LEFT_FORALL_OR_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), (∀ (x : A), P x ∨ Q) = ((∀ (x : A), P x) ∨ Q)

axiom hol_RIGHT_FORALL_OR_THM :
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (∀ (x : A), P ∨ Q x) = (P ∨ ∀ (x : A), Q x)

axiom hol_LEFT_OR_FORALL_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), ((∀ (x : A), P x) ∨ Q) = ∀ (x : A), P x ∨ Q

axiom hol_RIGHT_OR_FORALL_THM :
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (P ∨ ∀ (x : A), Q x) = ∀ (x : A), P ∨ Q x

axiom hol_LEFT_IMP_FORALL_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), ((∀ (x : A), P x) → Q) = ∃ (x : A), P x → Q

axiom hol_LEFT_EXISTS_IMP_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), (∃ (x : A), P x → Q) = ((∀ (x : A), P x) → Q)

axiom hol_RIGHT_IMP_EXISTS_THM :
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (P → ∃ (x : A), Q x) = ∃ (x : A), P → Q x

axiom hol_RIGHT_EXISTS_IMP_THM :
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (∃ (x : A), P → Q x) = (P → ∃ (x : A), Q x)

axiom hol_COND_DEF :
  ∀ {A : Type} [inst : Nonempty A],
    (fun (P : Prop) (x y : A) ↦ if P then x else y) = fun (t : Prop) (t1 t2 : A) ↦
      Classical.epsilon fun (x : A) ↦ (t = True → x = t1) ∧ (t = False → x = t2)

axiom hol_COND_CLAUSES :
  ∀ {A : Type} [Nonempty A] (t1 t2 : A), (if True then t1 else t2) = t1 ∧ (if False then t1 else t2) = t2

axiom hol_COND_EXPAND :
  ∀ (b t1 t2 : Prop), (if b then t1 else t2) = ((¬b ∨ t1) ∧ (b ∨ t2))

axiom hol_COND_ID :
  ∀ {A : Type} [Nonempty A] (b : Prop) (t : A), (if b then t else t) = t

axiom hol_COND_RAND :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (b : Prop) (f : A → B) (x y : A),
    f (if b then x else y) = if b then f x else f y

axiom hol_COND_RATOR :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (b : Prop) (f g : A → B) (x : A),
    (if b then f else g) x = if b then f x else g x

axiom hol_COND_ABS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (b : Prop) (f g : A → B),
    (fun (x : A) ↦ if b then f x else g x) = if b then f else g

axiom hol_COND_SWAP :
  ∀ {A : Type} [Nonempty A] (p : Prop) (x y : A), (if ¬p then x else y) = if p then y else x

axiom hol_MONO_COND :
  ∀ (A C b B D : Prop), (A → B) ∧ (C → D) → (if b then A else C) → if b then B else D

axiom hol_COND_ELIM_THM :
  ∀ {A : Type} [Nonempty A] (x : A) (c : Prop) (P : Set A) (y : A), P (if c then x else y) = ((c → P x) ∧ (¬c → P y))

axiom hol_SKOLEM_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B),
    (∀ (x : A), ∃ (y : B), P x y) = ∃ (y : A → B), ∀ (x : A), P x (y x)

axiom hol_SKOLEM_THM_GEN :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set A) (R' : A → Set B),
    (∀ (x : A), P x → ∃ (y : B), R' x y) = ∃ (f : A → B), ∀ (x : A), P x → R' x (f x)

axiom hol_UNIQUE_SKOLEM_ALT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B),
    (∀ (x : A), ∃! y : B, P x y) = ∃ (f : A → B), ∀ (x : A) (y : B), P x y = (f x = y)

axiom hol_UNIQUE_SKOLEM_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B),
    (∀ (x : A), ∃! y : B, P x y) = ∃! f : A → B, ∀ (x : A), P x (f x)

axiom hol_bool_INDUCT :
  ∀ (P : Set Prop), P False ∧ P True → ∀ (x : Prop), P x

axiom hol_bool_RECURSION :
  ∀ {A : Type} [Nonempty A] (a b : A), ∃ (f : Prop → A), f False = a ∧ f True = b
