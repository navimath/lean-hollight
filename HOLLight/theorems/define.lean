import HOLLight.HOLLight
import HOLLight.alignment

attribute [local instance 10000] Classical.propDecidable

open HOLLight.real_type.alignment HOLLight.alignment

axiom hol_CASEWISE_DEF :
  ∀ {_138002 _138038 _138042 _138043 : Type} [inst : Nonempty _138002] [inst_1 : Nonempty _138038]
    [inst_2 : Nonempty _138042] [inst_3 : Nonempty _138043] (h : (_138038 → _138042) × (_138043 → _138038 → _138002))
    (t : List ((_138038 → _138042) × (_138043 → _138038 → _138002))) (f : _138043) (x : _138042),
    (CASEWISE ([] : List ((_138038 → _138042) × (_138043 → _138038 → _138002))) f x =
        Classical.epsilon fun (y : _138002) ↦ True) ∧
      CASEWISE (h :: t) f x =
        if ∃ (y : _138038), h.1 y = x then h.2 f (Classical.epsilon fun (y : _138038) ↦ h.1 y = x) else CASEWISE t f x

axiom hol_CASEWISE :
  ∀ {_138054 _138062 _138063 _138102 _138103 _138105 : Type} [inst : Nonempty _138054] [inst_1 : Nonempty _138062]
    [inst_2 : Nonempty _138063] [inst_3 : Nonempty _138102] [inst_4 : Nonempty _138103] [inst_5 : Nonempty _138105]
    (t : _138103 → _138105 → _138063) (s : _138105 → _138102)
    (clauses : List ((_138105 → _138102) × (_138103 → _138105 → _138063))) (f : _138103) (x : _138102),
    (CASEWISE ([] : List ((_138054 → _138102) × (_138103 → _138054 → _138062))) f x =
        Classical.epsilon fun (y : _138062) ↦ True) ∧
      CASEWISE ((s, t) :: clauses) f x =
        if ∃ (y : _138105), s y = x then t f (Classical.epsilon fun (y : _138105) ↦ s y = x) else CASEWISE clauses f x

axiom hol_CASEWISE_CASES :
  ∀ {_138194 _138195 _138197 _138204 : Type} [inst : Nonempty _138194] [inst_1 : Nonempty _138195]
    [inst_2 : Nonempty _138197] [inst_3 : Nonempty _138204]
    (clauses : List ((_138197 → _138194) × (_138195 → _138197 → _138204))) (c : _138195) (x : _138194),
    (∃ (s : _138197 → _138194) (t : _138195 → _138197 → _138204) (a : _138197),
        (s, t) ∈ clauses ∧ s a = x ∧ CASEWISE clauses c x = t c a) ∨
      (¬∃ (s : _138197 → _138194) (t : _138195 → _138197 → _138204) (a : _138197), (s, t) ∈ clauses ∧ s a = x) ∧
        CASEWISE clauses c x = Classical.epsilon fun (y : _138204) ↦ True

axiom hol_CASEWISE_WORKS :
  ∀ {A B C P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] [inst_3 : Nonempty P]
    (clauses : List ((P → A) × (C → P → B))) (c : C),
    (∀ (s : P → A) (t : C → P → B) (s' : P → A) (t' : C → P → B) (x y : P),
        (s, t) ∈ clauses ∧ (s', t') ∈ clauses ∧ s x = s' y → t c x = t' c y) →
      ALL
        (Classical.epsilon fun (f : Set ((P → A) × (C → P → B))) ↦
          ∀ (s : P → A) (t : C → P → B), f (s, t) = ∀ (x : P), CASEWISE clauses c (s x) = t c x)
        clauses

axiom hol_admissible :
  ∀ {_138333 _138336 _138340 _138341 _138346 : Type} [inst : Nonempty _138333] [inst_1 : Nonempty _138336]
    [inst_2 : Nonempty _138340] [inst_3 : Nonempty _138341] [inst_4 : Nonempty _138346]
    (p : (_138340 → _138336) → Set _138346) (lt2 : _138340 → Set _138333) (s : _138346 → _138333)
    (t : (_138340 → _138336) → _138346 → _138341),
    admissible lt2 p s t =
      ∀ (f g : _138340 → _138336) (a : _138346),
        (p f a ∧ p g a ∧ ∀ (z : _138340), lt2 z (s a) → f z = g z) → t f a = t g a

axiom hol_tailadmissible :
  ∀ {A B P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty P] (lt2 : A → Set A) (s : P → A)
    (p : (A → B) → Set P) (t : (A → B) → P → B),
    tailadmissible lt2 p s t =
      ∃ (P' : (A → B) → Set P) (G : (A → B) → P → A) (H : (A → B) → P → B),
        (∀ (f : A → B) (a : P) (y : A), P' f a ∧ lt2 y (G f a) → lt2 y (s a)) ∧
          (∀ (f g : A → B) (a : P),
              (∀ (z : A), lt2 z (s a) → f z = g z) → P' f a = P' g a ∧ G f a = G g a ∧ H f a = H g a) ∧
            ∀ (f : A → B) (a : P), p f a → t f a = if P' f a then f (G f a) else H f a

axiom hol_superadmissible :
  ∀ {_138490 _138492 _138498 : Type} [inst : Nonempty _138490] [inst_1 : Nonempty _138492] [inst_2 : Nonempty _138498]
    (lt2 : _138490 → Set _138490) (p : (_138490 → _138492) → Set _138498) (s : _138498 → _138490)
    (t : (_138490 → _138492) → _138498 → _138492),
    superadmissible lt2 p s t =
      (admissible lt2 (fun (f : _138490 → _138492) (a : _138498) ↦ True) s p → tailadmissible lt2 p s t)

axiom hol_MATCH_SEQPATTERN :
  ∀ {_138526 _138533 : Type} [inst : Nonempty _138526] [inst_1 : Nonempty _138533] (r : _138533 → Set _138526)
    (x : _138533) (s : _138533 → Set _138526),
    _MATCH x (_SEQPATTERN r s) = if ∃ (y : _138526), r x y then _MATCH x r else _MATCH x s

axiom hol_ADMISSIBLE_CONST :
  ∀ {_138553 _138554 _138555 _138556 _138557 : Type} [inst : Nonempty _138553] [inst_1 : Nonempty _138554]
    [inst_2 : Nonempty _138555] [inst_3 : Nonempty _138556] [inst_4 : Nonempty _138557] (lt2 : _138554 → Set _138553)
    (p : (_138554 → _138555) → Set _138556) (s : _138556 → _138553) (c : _138556 → _138557),
    admissible lt2 p s fun (f : _138554 → _138555) ↦ c

axiom hol_ADMISSIBLE_BASE :
  ∀ {A B P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty P] (lt2 : A → Set A)
    (p : (A → B) → Set P) (s t : P → A),
    (∀ (f : A → B) (a : P), p f a → lt2 (t a) (s a)) → admissible lt2 p s fun (f : A → B) (x : P) ↦ f (t x)

axiom hol_ADMISSIBLE_COMB :
  ∀ {A B C D P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] [inst_3 : Nonempty D]
    [inst_4 : Nonempty P] (lt2 : A → Set A) (p : (A → B) → Set P) (s : P → A) (g : (A → B) → P → C → D)
    (y : (A → B) → P → C),
    admissible lt2 p s g ∧ admissible lt2 p s y → admissible lt2 p s fun (f : A → B) (x : P) ↦ g f x (y f x)

axiom hol_ADMISSIBLE_RAND :
  ∀ {A B C D P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] [inst_3 : Nonempty D]
    [inst_4 : Nonempty P] (lt2 : A → Set A) (p : (A → B) → Set P) (s : P → A) (g : P → C → D) (y : (A → B) → P → C),
    admissible lt2 p s y → admissible lt2 p s fun (f : A → B) (x : P) ↦ g x (y f x)

axiom hol_ADMISSIBLE_LAMBDA :
  ∀ {A B C P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] [inst_3 : Nonempty P]
    (lt2 : A → Set A) (p : (A → B) → Set P) (s : P → A) (t : (A → B) → C → Set P),
    (admissible lt2 (fun (f : A → B) ↦ Classical.epsilon fun (f' : Set (C × P)) ↦ ∀ (u : C) (x : P), f' (u, x) = p f x)
        (Classical.epsilon fun (f : C × P → A) ↦ ∀ (u : C) (x : P), f (u, x) = s x) fun (f : A → B) ↦
        Classical.epsilon fun (f' : Set (C × P)) ↦ ∀ (u : C) (x : P), f' (u, x) = t f u x) →
      admissible lt2 p s fun (f : A → B) (x : P) (u : C) ↦ t f u x

axiom hol_ADMISSIBLE_NEST :
  ∀ {A B P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty P] (lt2 : A → Set A)
    (p : (A → B) → Set P) (s : P → A) (t : (A → B) → P → A),
    (admissible lt2 p s t ∧ ∀ (f : A → B) (a : P), p f a → lt2 (t f a) (s a)) →
      admissible lt2 p s fun (f : A → B) (x : P) ↦ f (t f x)

axiom hol_ADMISSIBLE_COND :
  ∀ {_138890 _138891 _138922 _138947 P : Type} [inst : Nonempty _138890] [inst_1 : Nonempty _138891]
    [inst_2 : Nonempty _138922] [inst_3 : Nonempty _138947] [inst_4 : Nonempty P] (lt2 : _138891 → Set _138890)
    (p P' : (_138891 → _138922) → Set P) (s : P → _138890) (h k : (_138891 → _138922) → P → _138947),
    admissible lt2 p s P' ∧
        admissible lt2 (fun (f : _138891 → _138922) (x : P) ↦ p f x ∧ P' f x) s h ∧
          admissible lt2 (fun (f : _138891 → _138922) (x : P) ↦ p f x ∧ ¬P' f x) s k →
      admissible lt2 p s fun (f : _138891 → _138922) (x : P) ↦ if P' f x then h f x else k f x

axiom hol_ADMISSIBLE_MATCH :
  ∀ {_138988 _138989 _138990 _139022 _139025 P : Type} [inst : Nonempty _138988] [inst_1 : Nonempty _138989]
    [inst_2 : Nonempty _138990] [inst_3 : Nonempty _139022] [inst_4 : Nonempty _139025] [inst_5 : Nonempty P]
    (lt2 : _138989 → Set _138988) (p : (_138989 → _138990) → Set P) (s : P → _138988)
    (e : (_138989 → _138990) → P → _139025) (c : (_138989 → _138990) → P → _139025 → Set _139022),
    (admissible lt2 p s e ∧ admissible lt2 p s fun (f : _138989 → _138990) (x : P) ↦ c f x (e f x)) →
      admissible lt2 p s fun (f : _138989 → _138990) (x : P) ↦ _MATCH (e f x) (c f x)

axiom hol_ADMISSIBLE_SEQPATTERN :
  ∀ {_139065 _139066 _139128 _139144 _139154 P : Type} [inst : Nonempty _139065] [inst_1 : Nonempty _139066]
    [inst_2 : Nonempty _139128] [inst_3 : Nonempty _139144] [inst_4 : Nonempty _139154] [inst_5 : Nonempty P]
    (lt2 : _139066 → Set _139065) (p : (_139066 → _139128) → Set P) (s : P → _139065)
    (c1 c2 : (_139066 → _139128) → P → _139154 → Set _139144) (e : (_139066 → _139128) → P → _139154),
    ((admissible lt2 p s fun (f : _139066 → _139128) (x : P) ↦ ∃ (y : _139144), c1 f x (e f x) y) ∧
        (admissible lt2 (fun (f : _139066 → _139128) (x : P) ↦ p f x ∧ ∃ (y : _139144), c1 f x (e f x) y) s
            fun (f : _139066 → _139128) (x : P) ↦ c1 f x (e f x)) ∧
          admissible lt2 (fun (f : _139066 → _139128) (x : P) ↦ p f x ∧ ¬∃ (y : _139144), c1 f x (e f x) y) s
            fun (f : _139066 → _139128) (x : P) ↦ c2 f x (e f x)) →
      admissible lt2 p s fun (f : _139066 → _139128) (x : P) ↦ _SEQPATTERN (c1 f x) (c2 f x) (e f x)

axiom hol_ADMISSIBLE_UNGUARDED_PATTERN :
  ∀ {_139239 _139240 _139287 _139320 _139327 P : Type} [inst : Nonempty _139239] [inst_1 : Nonempty _139240]
    [inst_2 : Nonempty _139287] [inst_3 : Nonempty _139320] [inst_4 : Nonempty _139327] [inst_5 : Nonempty P]
    (lt2 : _139240 → Set _139239) (p : (_139240 → _139287) → Set P) (s : P → _139239)
    (pat e : (_139240 → _139287) → P → _139320) (t y : (_139240 → _139287) → P → _139327),
    admissible lt2 p s pat ∧
        admissible lt2 p s e ∧
          admissible lt2 (fun (f : _139240 → _139287) (x : P) ↦ p f x ∧ pat f x = e f x) s t ∧
            admissible lt2 (fun (f : _139240 → _139287) (x : P) ↦ p f x ∧ pat f x = e f x) s y →
      admissible lt2 p s fun (f : _139240 → _139287) (x : P) ↦ pat f x = e f x ∧ t f x = y f x

axiom hol_ADMISSIBLE_GUARDED_PATTERN :
  ∀ {_139413 _139414 _139491 _139529 _139538 P : Type} [inst : Nonempty _139413] [inst_1 : Nonempty _139414]
    [inst_2 : Nonempty _139491] [inst_3 : Nonempty _139529] [inst_4 : Nonempty _139538] [inst_5 : Nonempty P]
    (lt2 : _139414 → Set _139413) (p : (_139414 → _139491) → Set P) (s : P → _139413)
    (pat : (_139414 → _139491) → P → _139529) (q : (_139414 → _139491) → Set P) (e : (_139414 → _139491) → P → _139529)
    (t y : (_139414 → _139491) → P → _139538),
    admissible lt2 p s pat ∧
        admissible lt2 p s e ∧
          admissible lt2 (fun (f : _139414 → _139491) (x : P) ↦ p f x ∧ pat f x = e f x ∧ q f x) s t ∧
            admissible lt2 (fun (f : _139414 → _139491) (x : P) ↦ p f x ∧ pat f x = e f x) s q ∧
              admissible lt2 (fun (f : _139414 → _139491) (x : P) ↦ p f x ∧ pat f x = e f x ∧ q f x) s y →
      admissible lt2 p s fun (f : _139414 → _139491) (x : P) ↦ pat f x = e f x ∧ q f x ∧ t f x = y f x

axiom hol_ADMISSIBLE_NSUM :
  ∀ {A B C P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] [inst_3 : Nonempty P]
    (lt2 : B → Set A) (p : (B → C) → Set P) (s : P → A) (h : (B → C) → P → ℕ → ℕ) (a b : P → ℕ),
    (admissible lt2
        (fun (f : B → C) ↦
          Classical.epsilon fun (f' : Set (ℕ × P)) ↦ ∀ (k : ℕ) (x : P), f' (k, x) = (a x ≤ k ∧ k ≤ b x ∧ p f x))
        (Classical.epsilon fun (f : ℕ × P → A) ↦ ∀ (k : ℕ) (x : P), f (k, x) = s x) fun (f : B → C) ↦
        Classical.epsilon fun (f' : ℕ × P → ℕ) ↦ ∀ (k : ℕ) (x : P), f' (k, x) = h f x k) →
      admissible lt2 p s fun (f : B → C) (x : P) ↦ ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (a x) (b x)), h f x i

axiom hol_ADMISSIBLE_SUM :
  ∀ {A B C P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty C] [inst_3 : Nonempty P]
    (lt2 : B → Set A) (p : (B → C) → Set P) (s : P → A) (h : (B → C) → P → ℕ → ℝ) (a b : P → ℕ),
    (admissible lt2
        (fun (f : B → C) ↦
          Classical.epsilon fun (f' : Set (ℕ × P)) ↦ ∀ (k : ℕ) (x : P), f' (k, x) = (a x ≤ k ∧ k ≤ b x ∧ p f x))
        (Classical.epsilon fun (f : ℕ × P → A) ↦ ∀ (k : ℕ) (x : P), f (k, x) = s x) fun (f : B → C) ↦
        Classical.epsilon fun (f' : ℕ × P → ℝ) ↦ ∀ (k : ℕ) (x : P), f' (k, x) = h f x k) →
      admissible lt2 p s fun (f : B → C) (x : P) ↦ ∑ᶠ (i : ℕ) (_ : i ∈ Set.Icc (a x) (b x)), h f x i

axiom hol_ADMISSIBLE_MAP :
  ∀ {_139831 _139840 _139846 A B P : Type} [inst : Nonempty _139831] [inst_1 : Nonempty _139840]
    [inst_2 : Nonempty _139846] [inst_3 : Nonempty A] [inst_4 : Nonempty B] [inst_5 : Nonempty P]
    (lt2 : A → Set _139831) (p : (A → B) → Set P) (s : P → _139831) (h : (A → B) → P → _139846 → _139840)
    (l : (A → B) → P → List _139846),
    (admissible lt2 p s l ∧
        admissible lt2
          (fun (f : A → B) ↦
            Classical.epsilon fun (f' : Set (_139846 × P)) ↦ ∀ (y : _139846) (x : P), f' (y, x) = (p f x ∧ y ∈ l f x))
          (Classical.epsilon fun (f : _139846 × P → _139831) ↦ ∀ (y : _139846) (x : P), f (y, x) = s x)
          fun (f : A → B) ↦
          Classical.epsilon fun (f' : _139846 × P → _139840) ↦ ∀ (y : _139846) (x : P), f' (y, x) = h f x y) →
      admissible lt2 p s fun (f : A → B) (x : P) ↦ List.map (h f x) (l f x)

axiom hol_ADMISSIBLE_MATCH_SEQPATTERN :
  ∀ {_139903 _139904 _139969 _139993 _140024 P : Type} [inst : Nonempty _139903] [inst_1 : Nonempty _139904]
    [inst_2 : Nonempty _139969] [inst_3 : Nonempty _139993] [inst_4 : Nonempty _140024] [inst_5 : Nonempty P]
    (lt2 : _139904 → Set _139903) (p : (_139904 → _139969) → Set P) (s : P → _139903)
    (c1 c2 : (_139904 → _139969) → P → _140024 → Set _139993) (e : (_139904 → _139969) → P → _140024),
    ((admissible lt2 p s fun (f : _139904 → _139969) (x : P) ↦ ∃ (y : _139993), c1 f x (e f x) y) ∧
        (admissible lt2 (fun (f : _139904 → _139969) (x : P) ↦ p f x ∧ ∃ (y : _139993), c1 f x (e f x) y) s
            fun (f : _139904 → _139969) (x : P) ↦ _MATCH (e f x) (c1 f x)) ∧
          admissible lt2 (fun (f : _139904 → _139969) (x : P) ↦ p f x ∧ ¬∃ (y : _139993), c1 f x (e f x) y) s
            fun (f : _139904 → _139969) (x : P) ↦ _MATCH (e f x) (c2 f x)) →
      admissible lt2 p s fun (f : _139904 → _139969) (x : P) ↦ _MATCH (e f x) (_SEQPATTERN (c1 f x) (c2 f x))

axiom hol_ADMISSIBLE_IMP_SUPERADMISSIBLE :
  ∀ {A B P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty P] (lt2 : A → Set A)
    (p : (A → B) → Set P) (s : P → A) (t : (A → B) → P → B), admissible lt2 p s t → superadmissible lt2 p s t

axiom hol_SUPERADMISSIBLE_CONST :
  ∀ {_140103 _140104 _140105 : Type} [inst : Nonempty _140103] [inst_1 : Nonempty _140104] [inst_2 : Nonempty _140105]
    (lt2 : _140103 → Set _140103) (p : (_140103 → _140105) → Set _140104) (s : _140104 → _140103)
    (c : _140104 → _140105), superadmissible lt2 p s fun (f : _140103 → _140105) ↦ c

axiom hol_SUPERADMISSIBLE_TAIL :
  ∀ {A B P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty P] (lt2 : A → Set A)
    (p : (A → B) → Set P) (s : P → A) (t : (A → B) → P → A),
    (admissible lt2 p s t ∧ ∀ (f : A → B) (a : P), p f a → ∀ (y : A), lt2 y (t f a) → lt2 y (s a)) →
      superadmissible lt2 p s fun (f : A → B) (x : P) ↦ f (t f x)

axiom hol_SUPERADMISSIBLE_COND :
  ∀ {A B P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty P] (lt2 : A → Set A)
    (p P' : (A → B) → Set P) (s : P → A) (h k : (A → B) → P → B),
    admissible lt2 p s P' ∧
        superadmissible lt2 (fun (f : A → B) (x : P) ↦ p f x ∧ P' f x) s h ∧
          superadmissible lt2 (fun (f : A → B) (x : P) ↦ p f x ∧ ¬P' f x) s k →
      superadmissible lt2 p s fun (f : A → B) (x : P) ↦ if P' f x then h f x else k f x

axiom hol_SUPERADMISSIBLE_MATCH_SEQPATTERN :
  ∀ {_140424 _140539 _140540 P : Type} [inst : Nonempty _140424] [inst_1 : Nonempty _140539] [inst_2 : Nonempty _140540]
    [inst_3 : Nonempty P] (lt2 : _140424 → Set _140424) (p : (_140424 → _140540) → Set P) (s : P → _140424)
    (c1 c2 : (_140424 → _140540) → P → _140539 → Set _140540) (e : (_140424 → _140540) → P → _140539),
    ((admissible lt2 p s fun (f : _140424 → _140540) (x : P) ↦ ∃ (y : _140540), c1 f x (e f x) y) ∧
        (superadmissible lt2 (fun (f : _140424 → _140540) (x : P) ↦ p f x ∧ ∃ (y : _140540), c1 f x (e f x) y) s
            fun (f : _140424 → _140540) (x : P) ↦ _MATCH (e f x) (c1 f x)) ∧
          superadmissible lt2 (fun (f : _140424 → _140540) (x : P) ↦ p f x ∧ ¬∃ (y : _140540), c1 f x (e f x) y) s
            fun (f : _140424 → _140540) (x : P) ↦ _MATCH (e f x) (c2 f x)) →
      superadmissible lt2 p s fun (f : _140424 → _140540) (x : P) ↦ _MATCH (e f x) (_SEQPATTERN (c1 f x) (c2 f x))

axiom hol_SUPERADMISSIBLE_MATCH_UNGUARDED_PATTERN :
  ∀ {A B D P Q : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty D] [inst_3 : Nonempty P]
    [Nonempty Q] (lt2 : A → Set A) (p : (A → B) → Set P) (s : P → A) (e : P → D) (pat : Q → D) (arg : P → Q → A),
    ((∀ (f : A → B) (a : P) (t u : Q), p f a ∧ pat t = e a ∧ pat u = e a → arg a t = arg a u) ∧
        ∀ (f : A → B) (a : P) (t : Q), p f a ∧ pat t = e a → ∀ (y : A), lt2 y (arg a t) → lt2 y (s a)) →
      superadmissible lt2 p s fun (f : A → B) (x : P) ↦
        _MATCH (e x) fun (u : D) (v : B) ↦ ∃ (t : Q), pat t = u ∧ f (arg x t) = v

axiom hol_SUPERADMISSIBLE_MATCH_GUARDED_PATTERN :
  ∀ {A B D P Q : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty D] [inst_3 : Nonempty P]
    [Nonempty Q] (lt2 : A → Set A) (p : (A → B) → Set P) (s : P → A) (e : P → D) (pat : Q → D) (q : P → Set Q)
    (arg : P → Q → A),
    ((∀ (f : A → B) (a : P) (t u : Q), p f a ∧ pat t = e a ∧ q a t ∧ pat u = e a ∧ q a u → arg a t = arg a u) ∧
        ∀ (f : A → B) (a : P) (t : Q), p f a ∧ q a t ∧ pat t = e a → ∀ (y : A), lt2 y (arg a t) → lt2 y (s a)) →
      superadmissible lt2 p s fun (f : A → B) (x : P) ↦
        _MATCH (e x) fun (u : D) (v : B) ↦ ∃ (t : Q), pat t = u ∧ q x t ∧ f (arg x t) = v

axiom hol_WF_REC_CASES :
  ∀ {A B P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty P] (lt2 : A → Set A)
    (clauses : List ((P → A) × ((A → B) → P → B))),
    WellFounded lt2 ∧
        ALL
          (Classical.epsilon fun (f : Set ((P → A) × ((A → B) → P → B))) ↦
            ∀ (s : P → A) (t : (A → B) → P → B),
              f (s, t) =
                ∃ (P' : (A → B) → Set P) (G : (A → B) → P → A) (H : (A → B) → P → B),
                  (∀ (f' : A → B) (a : P) (y : A), P' f' a ∧ lt2 y (G f' a) → lt2 y (s a)) ∧
                    (∀ (f' g : A → B) (a : P),
                        (∀ (z : A), lt2 z (s a) → f' z = g z) → P' f' a = P' g a ∧ G f' a = G g a ∧ H f' a = H g a) ∧
                      ∀ (f' : A → B) (a : P), t f' a = if P' f' a then f' (G f' a) else H f' a)
          clauses →
      ∃ (f : A → B), ∀ (x : A), f x = CASEWISE clauses f x

axiom hol_RECURSION_CASEWISE :
  ∀ {A B P : Type} [inst : Nonempty A] [inst_1 : Nonempty B] [inst_2 : Nonempty P]
    (clauses : List ((P → A) × ((A → B) → P → B))),
    ((∃ (lt2 : A → Set A),
          WellFounded lt2 ∧
            ALL
              (Classical.epsilon fun (f : Set ((P → A) × ((A → B) → P → B))) ↦
                ∀ (s : P → A) (t : (A → B) → P → B),
                  f (s, t) = tailadmissible lt2 (fun (f' : A → B) (a : P) ↦ True) s t)
              clauses) ∧
        ∀ (s : P → A) (t : (A → B) → P → B) (s' : P → A) (t' : (A → B) → P → B) (f : A → B) (x y : P),
          (s, t) ∈ clauses ∧ (s', t') ∈ clauses → s x = s' y → t f x = t' f y) →
      ∃ (f : A → B),
        ALL
          (Classical.epsilon fun (f' : Set ((P → A) × ((A → B) → P → B))) ↦
            ∀ (s : P → A) (t : (A → B) → P → B), f' (s, t) = ∀ (x : P), f (s x) = t f x)
          clauses

axiom hol_RECURSION_CASEWISE_PAIRWISE :
  ∀ {_141763 _141779 _141783 : Type} [inst : Nonempty _141763] [inst_1 : Nonempty _141779] [inst_2 : Nonempty _141783]
    (clauses : List ((_141783 → _141763) × ((_141763 → _141779) → _141783 → _141779))),
    (∃ (lt2 : _141763 → Set _141763),
          WellFounded lt2 ∧
            ALL
              (Classical.epsilon fun (f : Set ((_141783 → _141763) × ((_141763 → _141779) → _141783 → _141779))) ↦
                ∀ (s : _141783 → _141763) (t : (_141763 → _141779) → _141783 → _141779),
                  f (s, t) = tailadmissible lt2 (fun (f' : _141763 → _141779) (a : _141783) ↦ True) s t)
              clauses) ∧
        ALL
            (Classical.epsilon fun (f : Set ((_141783 → _141763) × ((_141763 → _141779) → _141783 → _141779))) ↦
              ∀ (s : _141783 → _141763) (t : (_141763 → _141779) → _141783 → _141779),
                f (s, t) = ∀ (f' : _141763 → _141779) (x y : _141783), s x = s y → t f' x = t f' y)
            clauses ∧
          List.Pairwise
            (Classical.epsilon
              fun
                (f :
                  (_141783 → _141763) × ((_141763 → _141779) → _141783 → _141779) →
                    Set ((_141783 → _141763) × ((_141763 → _141779) → _141783 → _141779))) ↦
              ∀ (s : _141783 → _141763) (t : (_141763 → _141779) → _141783 → _141779),
                f (s, t) =
                  Classical.epsilon fun (f' : Set ((_141783 → _141763) × ((_141763 → _141779) → _141783 → _141779))) ↦
                    ∀ (s' : _141783 → _141763) (t' : (_141763 → _141779) → _141783 → _141779),
                      f' (s', t') = ∀ (f'' : _141763 → _141779) (x y : _141783), s x = s' y → t f'' x = t' f'' y)
            clauses →
      ∃ (f : _141763 → _141779),
        ALL
          (Classical.epsilon fun (f' : Set ((_141783 → _141763) × ((_141763 → _141779) → _141783 → _141779))) ↦
            ∀ (s : _141783 → _141763) (t : (_141763 → _141779) → _141783 → _141779),
              f' (s, t) = ∀ (x : _141783), f (s x) = t f x)
          clauses

axiom hol_SUPERADMISSIBLE_T :
  ∀ {_141893 _141895 _141899 : Type} [inst : Nonempty _141893] [inst_1 : Nonempty _141895] [inst_2 : Nonempty _141899]
    (lt2 : _141893 → Set _141893) (s : _141899 → _141893) (t : (_141893 → _141895) → _141899 → _141895),
    superadmissible lt2 (fun (f : _141893 → _141895) (x : _141899) ↦ True) s t =
      tailadmissible lt2 (fun (f : _141893 → _141895) (x : _141899) ↦ True) s t
