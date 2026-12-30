import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_WF :
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    WellFounded lt2 = ∀ (P : Set A), (∃ (x : A), P x) → ∃ (x : A), P x ∧ ∀ (y : A), lt2 y x → ¬P y

axiom hol_WF_EQ :
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    WellFounded lt2 = ∀ (P : Set A), (∃ (x : A), P x) = ∃ (x : A), P x ∧ ∀ (y : A), lt2 y x → ¬P y

axiom hol_WF_IND :
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    WellFounded lt2 = ∀ (P : Set A), (∀ (x : A), (∀ (y : A), lt2 y x → P y) → P x) → ∀ (x : A), P x

axiom hol_WF_DCHAIN :
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A), WellFounded lt2 = ¬∃ (s : ℕ → A), ∀ (n : ℕ), lt2 (s (n + (1 : ℕ))) (s n)

axiom hol_WF_DHAIN_TRANSITIVE :
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    (∀ (x y z : A), lt2 x y ∧ lt2 y z → lt2 x z) →
      WellFounded lt2 = ¬∃ (s : ℕ → A), ∀ (i j : ℕ), i < j → lt2 (s j) (s i)

axiom hol_WF_UREC :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A),
    WellFounded lt2 →
      ∀ (H : (A → B) → A → B),
        (∀ (f g : A → B) (x : A), (∀ (z : A), lt2 z x → f z = g z) → H f x = H g x) →
          ∀ (f g : A → B), ((∀ (x : A), f x = H f x) ∧ ∀ (x : A), g x = H g x) → f = g

axiom hol_WF_UREC_WF :
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    (∀ (H : Set A → Set A),
        (∀ (f g : Set A) (x : A), (∀ (z : A), lt2 z x → f z = g z) → H f x = H g x) →
          ∀ (f g : Set A), ((∀ (x : A), f x = H f x) ∧ ∀ (x : A), g x = H g x) → f = g) →
      WellFounded lt2

axiom hol_WF_REC_INVARIANT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A),
    WellFounded lt2 →
      ∀ (H : (A → B) → A → B) (S' : A → Set B),
        (∀ (f g : A → B) (x : A), (∀ (z : A), lt2 z x → f z = g z ∧ S' z (f z)) → H f x = H g x ∧ S' x (H f x)) →
          ∃ (f : A → B), ∀ (x : A), f x = H f x

axiom hol_WF_REC :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A),
    WellFounded lt2 →
      ∀ (H : (A → B) → A → B),
        (∀ (f g : A → B) (x : A), (∀ (z : A), lt2 z x → f z = g z) → H f x = H g x) →
          ∃ (f : A → B), ∀ (x : A), f x = H f x

axiom hol_WF_REC_WF :
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A),
    (∀ (H : (A → ℕ) → A → ℕ),
        (∀ (f g : A → ℕ) (x : A), (∀ (z : A), lt2 z x → f z = g z) → H f x = H g x) →
          ∃ (f : A → ℕ), ∀ (x : A), f x = H f x) →
      WellFounded lt2

axiom hol_WF_EREC :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A),
    WellFounded lt2 →
      ∀ (H : (A → B) → A → B),
        (∀ (f g : A → B) (x : A), (∀ (z : A), lt2 z x → f z = g z) → H f x = H g x) →
          ∃! f : A → B, ∀ (x : A), f x = H f x

axiom hol_WF_REC_EXISTS :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A),
    WellFounded lt2 →
      ∀ (P : (A → B) → A → Set B),
        ((∀ (f g : A → B) (x : A) (y : B), (∀ (z : A), lt2 z x → f z = g z) → P f x y = P g x y) ∧
            ∀ (f : A → B) (x : A), (∀ (z : A), lt2 z x → P f z (f z)) → ∃ (y : B), P f x y) →
          ∃ (f : A → B), ∀ (x : A), P f x (f x)

axiom hol_WF_SUBSET :
  ∀ {A : Type} [Nonempty A] (lt2 lt3 : A → Set A), (∀ (x y : A), lt2 x y → lt3 x y) ∧ WellFounded lt3 → WellFounded lt2

axiom hol_WF_RESTRICT :
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A) (P : Set A),
    WellFounded lt2 → WellFounded fun (x y : A) ↦ P x ∧ P y ∧ lt2 x y

axiom hol_WF_MEASURE_GEN :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : B → Set B) (m : A → B),
    WellFounded lt2 → WellFounded fun (x x' : A) ↦ lt2 (m x) (m x')

axiom hol_WF_LEX_DEPENDENT :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (R' : A → Set A) (S' : A → B → Set B),
    (WellFounded R' ∧ ∀ (a : A), WellFounded (S' a)) →
      WellFounded
        (Classical.epsilon fun (f : A × B → Set (A × B)) ↦
          ∀ (r1 : A) (s1 : B),
            f (r1, s1) =
              Classical.epsilon fun (f' : Set (A × B)) ↦
                ∀ (r2 : A) (s2 : B), f' (r2, s2) = (R' r1 r2 ∨ r1 = r2 ∧ S' r1 s1 s2))

axiom hol_WF_LEX :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (R' : A → Set A) (S' : B → Set B),
    WellFounded R' ∧ WellFounded S' →
      WellFounded
        (Classical.epsilon fun (f : A × B → Set (A × B)) ↦
          ∀ (r1 : A) (s1 : B),
            f (r1, s1) =
              Classical.epsilon fun (f' : Set (A × B)) ↦
                ∀ (r2 : A) (s2 : B), f' (r2, s2) = (R' r1 r2 ∨ r1 = r2 ∧ S' s1 s2))

axiom hol_WF_POINTWISE :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A) (lt3 : B → Set B),
    WellFounded lt2 ∧ WellFounded lt3 →
      WellFounded
        (Classical.epsilon fun (f : A × B → Set (A × B)) ↦
          ∀ (x1 : A) (y1 : B),
            f (x1, y1) =
              Classical.epsilon fun (f' : Set (A × B)) ↦ ∀ (x2 : A) (y2 : B), f' (x2, y2) = (lt2 x1 x2 ∧ lt3 y1 y2))

axiom hol_WF_num :
  WellFounded fun (x1 x2 : ℕ) ↦ x1 < x2

axiom hol_WF_REC_num :
  ∀ {A : Type} [Nonempty A] (H : (ℕ → A) → ℕ → A),
    (∀ (f g : ℕ → A) (n : ℕ), (∀ m < n, f m = g m) → H f n = H g n) → ∃ (f : ℕ → A), ∀ (n : ℕ), f n = H f n

axiom hol_MEASURE :
  ∀ {A : Type} [Nonempty A] (m : A → ℕ), (fun (x y : A) ↦ m x < m y) = fun (x y : A) ↦ m x < m y

axiom hol_WF_MEASURE :
  ∀ {A : Type} [Nonempty A] (m : A → ℕ), WellFounded fun (x y : A) ↦ m x < m y

axiom hol_MEASURE_LE :
  ∀ {A : Type} [Nonempty A] (a b : A) (m : A → ℕ), (∀ (y : A), m y < m a → m y < m b) = (m a ≤ m b)

axiom hol_WF_ANTISYM :
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A) (x y : A), WellFounded lt2 → ¬(lt2 x y ∧ lt2 y x)

axiom hol_WF_REFL :
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A) (x : A), WellFounded lt2 → ¬lt2 x x

axiom hol_WF_FALSE :
  ∀ {A : Type} [Nonempty A], WellFounded fun (x y : A) ↦ False

axiom hol_MINIMAL_BAD_SEQUENCE :
  ∀ {A : Type} [Nonempty A] (lt2 : A → Set A) (bad : Set (ℕ → A)),
    (WellFounded lt2 ∧
        (∀ (x : ℕ → A), ¬bad x → ∃ (n : ℕ), ∀ (y : ℕ → A), (∀ k < n, y k = x k) → ¬bad y) ∧ ∃ (x : ℕ → A), bad x) →
      ∃ (y : ℕ → A), bad y ∧ ∀ (z : ℕ → A) (n : ℕ), (bad z ∧ ∀ k < n, z k = y k) → ¬lt2 (z n) (y n)

axiom hol_WF_REC_TAIL :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (P : Set A) (g : A → A) (h : A → B),
    ∃ (f : A → B), ∀ (x : A), f x = if P x then f (g x) else h x

axiom hol_WF_REC_TAIL_GENERAL :
  ∀ {A B : Type} [Nonempty A] [Nonempty B] (lt2 : A → Set A) (P : (A → B) → Set A) (G : (A → B) → A → A)
    (H : (A → B) → A → B),
    (WellFounded lt2 ∧
        (∀ (f g : A → B) (x : A), (∀ (z : A), lt2 z x → f z = g z) → P f x = P g x ∧ G f x = G g x ∧ H f x = H g x) ∧
          (∀ (f g : A → B) (x : A), (∀ (z : A), lt2 z x → f z = g z) → H f x = H g x) ∧
            ∀ (f : A → B) (x y : A), P f x ∧ lt2 y (G f x) → lt2 y x) →
      ∃ (f : A → B), ∀ (x : A), f x = if P f x then f (G f x) else H f x
