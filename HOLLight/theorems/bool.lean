import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_T_DEF :
  True = ((fun (p : Prop) ↦ p) = fun (p : Prop) ↦ p)

axiom hol_AND_DEF :
  And = fun (p q : Prop) ↦ (fun (f : Prop → Set Prop) ↦ f p q) = fun (f : Prop → Set Prop) ↦ f True True

axiom hol_IMP_DEF :
  hol_imp = fun (p q : Prop) ↦ (p ∧ q) = p

axiom hol_FORALL_DEF :
  ∀ {A : Type} [inst : Nonempty A], hol_FORALL = fun (P : Set A) ↦ P = fun (x : A) ↦ True

axiom hol_EXISTS_DEF :
  ∀ {A : Type} [Nonempty A], Exists = fun (P : Set A) ↦ ∀ (q : Prop), (∀ (x : A), P x → q) → q

axiom hol_OR_DEF :
  Or = fun (p q : Prop) ↦ ∀ (r : Prop), (p → r) → (q → r) → r

axiom hol_F_DEF :
  False = ∀ (p : Prop), p

axiom hol_NOT_DEF :
  Not = fun (p : Prop) ↦ p → False

axiom hol_EXISTS_UNIQUE_DEF :
  ∀ {A : Type} [Nonempty A], ExistsUnique = fun (P : Set A) ↦ Exists P ∧ ∀ (x y : A), P x ∧ P y → x = y
