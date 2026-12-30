import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_EQ_REFL :
  ∀ {A : Type} [Nonempty A] (x : A), x = x

axiom hol_REFL_CLAUSE :
  ∀ {A : Type} [Nonempty A] (x : A), (x = x) = True

axiom hol_EQ_SYM :
  ∀ {A : Type} [Nonempty A] (x y : A), x = y → y = x

axiom hol_EQ_SYM_EQ :
  ∀ {A : Type} [Nonempty A] (x y : A), (x = y) = (y = x)

axiom hol_EQ_TRANS :
  ∀ {A : Type} [Nonempty A] (x y z : A), x = y ∧ y = z → x = z

axiom hol_BETA_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B) (y : A), (fun (x : A) ↦ f x) y = f y

axiom hol_ABS_SIMP :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (t1 : A) (t2 : B), (fun (x : B) ↦ t1) t2 = t1

axiom hol_CONJ_ASSOC :
  ∀ (t1 t2 t3 : Prop), (t1 ∧ t2 ∧ t3) = ((t1 ∧ t2) ∧ t3)

axiom hol_CONJ_SYM :
  ∀ (t1 t2 : Prop), (t1 ∧ t2) = (t2 ∧ t1)

axiom hol_CONJ_ACI :
  ∀ (r p q : Prop),
    (p ∧ q) = (q ∧ p) ∧ ((p ∧ q) ∧ r) = (p ∧ q ∧ r) ∧ (p ∧ q ∧ r) = (q ∧ p ∧ r) ∧ (p ∧ p) = p ∧ (p ∧ p ∧ q) = (p ∧ q)

axiom hol_DISJ_ASSOC :
  ∀ (t1 t2 t3 : Prop), (t1 ∨ t2 ∨ t3) = ((t1 ∨ t2) ∨ t3)

axiom hol_DISJ_SYM :
  ∀ (t1 t2 : Prop), (t1 ∨ t2) = (t2 ∨ t1)

axiom hol_DISJ_ACI :
  ∀ (r p q : Prop),
    (p ∨ q) = (q ∨ p) ∧ ((p ∨ q) ∨ r) = (p ∨ q ∨ r) ∧ (p ∨ q ∨ r) = (q ∨ p ∨ r) ∧ (p ∨ p) = p ∧ (p ∨ p ∨ q) = (p ∨ q)

axiom hol_IMP_CONJ :
  ∀ (p q r : Prop), (p ∧ q → r) = (p → q → r)

axiom hol_IMP_CONJ_ALT :
  ∀ (q p r : Prop), (p ∧ q → r) = (q → p → r)

axiom hol_LEFT_OR_DISTRIB :
  ∀ (p q r : Prop), (p ∧ (q ∨ r)) = (p ∧ q ∨ p ∧ r)

axiom hol_RIGHT_OR_DISTRIB :
  ∀ (p q r : Prop), ((p ∨ q) ∧ r) = (p ∧ r ∨ q ∧ r)

axiom hol_FORALL_SIMP :
  ∀ {A : Type} [Nonempty A] (t : Prop), (∀ (x : A), t) = t

axiom hol_EXISTS_SIMP :
  ∀ {A : Type} [Nonempty A] (t : Prop), (∃ (x : A), t) = t

axiom hol_EQ_CLAUSES :
  ∀ (t : Prop), (True = t) = t ∧ (t = True) = t ∧ (False = t) = ¬t ∧ (t = False) = ¬t

axiom hol_NOT_CLAUSES_WEAK :
  (¬True) = False ∧ (¬False) = True

axiom hol_AND_CLAUSES :
  ∀ (t : Prop), (True ∧ t) = t ∧ (t ∧ True) = t ∧ (False ∧ t) = False ∧ (t ∧ False) = False ∧ (t ∧ t) = t

axiom hol_OR_CLAUSES :
  ∀ (t : Prop), (True ∨ t) = True ∧ (t ∨ True) = True ∧ (False ∨ t) = t ∧ (t ∨ False) = t ∧ (t ∨ t) = t

axiom hol_IMP_CLAUSES :
  ∀ (t : Prop), (True → t) = t ∧ (t → True) = True ∧ (False → t) = True ∧ (t → t) = True ∧ (t → False) = ¬t

axiom hol_EXISTS_UNIQUE_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A), (∃! x : A, P x) = ((∃ (x : A), P x) ∧ ∀ (x x' : A), P x ∧ P x' → x = x')

axiom hol_EXISTS_REFL :
  ∀ {A : Type} [Nonempty A] (a : A), ∃ (x : A), x = a

axiom hol_EXISTS_UNIQUE_REFL :
  ∀ {A : Type} [Nonempty A] (a : A), ∃! x : A, x = a

axiom hol_UNWIND_THM1 :
  ∀ {A : Type} [Nonempty A] (P : Set A) (a : A), (∃ (x : A), a = x ∧ P x) = P a

axiom hol_UNWIND_THM2 :
  ∀ {A : Type} [Nonempty A] (P : Set A) (a : A), (∃ (x : A), x = a ∧ P x) = P a

axiom hol_FORALL_UNWIND_THM2 :
  ∀ {A : Type} [Nonempty A] (P : Set A) (a : A), (∀ (x : A), x = a → P x) = P a

axiom hol_FORALL_UNWIND_THM1 :
  ∀ {A : Type} [Nonempty A] (P : Set A) (a : A), (∀ (x : A), a = x → P x) = P a

axiom hol_SWAP_FORALL_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B), (∀ (x : A) (y : B), P x y) = ∀ (y : B) (x : A), P x y

axiom hol_SWAP_EXISTS_THM :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : A → Set B), (∃ (x : A) (y : B), P x y) = ∃ (y : B) (x : A), P x y

axiom hol_FORALL_AND_THM :
  ∀ {A : Type} [Nonempty A] (P Q : Set A), (∀ (x : A), P x ∧ Q x) = ((∀ (x : A), P x) ∧ ∀ (x : A), Q x)

axiom hol_AND_FORALL_THM :
  ∀ {A : Type} [Nonempty A] (P Q : Set A), ((∀ (x : A), P x) ∧ ∀ (x : A), Q x) = ∀ (x : A), P x ∧ Q x

axiom hol_LEFT_AND_FORALL_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), ((∀ (x : A), P x) ∧ Q) = ∀ (x : A), P x ∧ Q

axiom hol_RIGHT_AND_FORALL_THM :
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (P ∧ ∀ (x : A), Q x) = ∀ (x : A), P ∧ Q x

axiom hol_EXISTS_OR_THM :
  ∀ {A : Type} [Nonempty A] (P Q : Set A), (∃ (x : A), P x ∨ Q x) = ((∃ (x : A), P x) ∨ ∃ (x : A), Q x)

axiom hol_OR_EXISTS_THM :
  ∀ {A : Type} [Nonempty A] (P Q : Set A), ((∃ (x : A), P x) ∨ ∃ (x : A), Q x) = ∃ (x : A), P x ∨ Q x

axiom hol_LEFT_OR_EXISTS_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), ((∃ (x : A), P x) ∨ Q) = ∃ (x : A), P x ∨ Q

axiom hol_RIGHT_OR_EXISTS_THM :
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (P ∨ ∃ (x : A), Q x) = ∃ (x : A), P ∨ Q x

axiom hol_LEFT_EXISTS_AND_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), (∃ (x : A), P x ∧ Q) = ((∃ (x : A), P x) ∧ Q)

axiom hol_RIGHT_EXISTS_AND_THM :
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (∃ (x : A), P ∧ Q x) = (P ∧ ∃ (x : A), Q x)

axiom hol_TRIV_EXISTS_AND_THM :
  ∀ {A : Type} [Nonempty A] (P Q : Prop), (∃ (x : A), P ∧ Q) = ((∃ (x : A), P) ∧ ∃ (x : A), Q)

axiom hol_LEFT_AND_EXISTS_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), ((∃ (x : A), P x) ∧ Q) = ∃ (x : A), P x ∧ Q

axiom hol_RIGHT_AND_EXISTS_THM :
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (P ∧ ∃ (x : A), Q x) = ∃ (x : A), P ∧ Q x

axiom hol_TRIV_AND_EXISTS_THM :
  ∀ {A : Type} [Nonempty A] (P Q : Prop), ((∃ (x : A), P) ∧ ∃ (x : A), Q) = ∃ (x : A), P ∧ Q

axiom hol_TRIV_FORALL_OR_THM :
  ∀ {A : Type} [Nonempty A] (P Q : Prop), (∀ (x : A), P ∨ Q) = ((∀ (x : A), P) ∨ ∀ (x : A), Q)

axiom hol_TRIV_OR_FORALL_THM :
  ∀ {A : Type} [Nonempty A] (P Q : Prop), ((∀ (x : A), P) ∨ ∀ (x : A), Q) = ∀ (x : A), P ∨ Q

axiom hol_RIGHT_IMP_FORALL_THM :
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (P → ∀ (x : A), Q x) = ∀ (x : A), P → Q x

axiom hol_RIGHT_FORALL_IMP_THM :
  ∀ {A : Type} [Nonempty A] (P : Prop) (Q : Set A), (∀ (x : A), P → Q x) = (P → ∀ (x : A), Q x)

axiom hol_LEFT_IMP_EXISTS_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), ((∃ (x : A), P x) → Q) = ∀ (x : A), P x → Q

axiom hol_LEFT_FORALL_IMP_THM :
  ∀ {A : Type} [Nonempty A] (P : Set A) (Q : Prop), (∀ (x : A), P x → Q) = ((∃ (x : A), P x) → Q)

axiom hol_TRIV_FORALL_IMP_THM :
  ∀ {A : Type} [Nonempty A] (P Q : Prop), (∀ (x : A), P → Q) = ((∃ (x : A), P) → ∀ (x : A), Q)

axiom hol_TRIV_EXISTS_IMP_THM :
  ∀ {A : Type} [Nonempty A] (P Q : Prop), (∃ (x : A), P → Q) = ((∀ (x : A), P) → ∃ (x : A), Q)

axiom hol_MONO_FORALL :
  ∀ {A : Type} [Nonempty A] (P Q : Set A), (∀ (x : A), P x → Q x) → (∀ (x : A), P x) → ∀ (x : A), Q x

axiom hol_MONO_EXISTS :
  ∀ {A : Type} [Nonempty A] (P Q : Set A), (∀ (x : A), P x → Q x) → (∃ (x : A), P x) → ∃ (x : A), Q x

axiom hol_WLOG_RELATION :
  ∀ {A : Type} [Nonempty A] (R' P : A → Set A),
    ((∀ (x y : A), P x y → P y x) ∧ (∀ (x y : A), R' x y ∨ R' y x) ∧ ∀ (x y : A), R' x y → P x y) → ∀ (x y : A), P x y

axiom hol_EXISTS_UNIQUE_ALT :
  ∀ {A : Type} [Nonempty A] (P : Set A), (∃! x : A, P x) = ∃ (x : A), ∀ (y : A), P y = (x = y)

axiom hol_EXISTS_UNIQUE :
  ∀ {A : Type} [Nonempty A] (P : Set A), (∃! x : A, P x) = ∃ (x : A), P x ∧ ∀ (y : A), P y → y = x
