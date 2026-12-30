import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_o_DEF :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : B → C) (g : A → B), f ∘ g = fun (x : A) ↦ f (g x)

axiom hol_I_DEF :
  ∀ {A : Type} [Nonempty A], id = fun (x : A) ↦ x

axiom hol_o_THM :
  ∀ {A B C : Type} [Nonempty A] [Nonempty B] [Nonempty C] (f : B → C) (g : A → B) (x : A), (f ∘ g) x = f (g x)

axiom hol_o_ASSOC :
  ∀ {A B C D : Type} [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] (f : C → D) (g : B → C) (h : A → B),
    f ∘ g ∘ h = (f ∘ g) ∘ h

axiom hol_I_THM :
  ∀ {A : Type} [Nonempty A] (x : A), id x = x

axiom hol_I_O_ID :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (f : A → B), id ∘ f = f ∧ f ∘ id = f

axiom hol_EXISTS_ONE_REP :
  ∃ (b : Prop), b

axiom hol_one_DEF :
  () = Classical.epsilon fun (x : Unit) ↦ True

axiom hol_one :
  ∀ (v : Unit), v = ()

axiom hol_one_axiom :
  ∀ {A : Type} [Nonempty A] (f g : A → Unit), f = g

axiom hol_one_INDUCT :
  ∀ (P : Set Unit), P () → ∀ (x : Unit), P x

axiom hol_one_RECURSION :
  ∀ {A : Type} [Nonempty A] (e : A), ∃ (fn : Unit → A), fn () = e

axiom hol_one_Axiom :
  ∀ {A : Type} [Nonempty A] (e : A), ∃! fn : Unit → A, fn () = e

axiom hol_FORALL_ONE_THM :
  ∀ (P : Set Unit), (∀ (x : Unit), P x) = P ()

axiom hol_EXISTS_ONE_THM :
  ∀ (P : Set Unit), (∃ (x : Unit), P x) = P ()

axiom hol_ETA_ONE :
  ∀ {A : Type} [Nonempty A] (f : Unit → A), (fun (x : Unit) ↦ f ()) = f
