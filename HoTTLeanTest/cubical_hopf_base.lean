import HoTTLean.Frontend.Commands

/-!
# Synthetic Hopf Fibration & 3-Sphere `S³` Base Theory (`cubical_hopf`)

Declares the 18-axiom untruncated cubical HoTT theory `cubical_hopf` containing:
- `funext₀₀` (level-0 dependent function extensionality),
- `ua₀` (untruncated Voevodsky univalence at level 0 — zero `isSet` hypotheses!),
- `S1`, `S1.base`, `S1.loop`, `S1.ind₀`, `S1.ind₀_base` (cubical circle + dependent induction),
- `S2`, `S2.north`, `S2.south`, `S2.merid`, `S2.rec₁`, `S2.rec₁_north`, `S2.rec₁_south`
  (cubical 2-sphere + universe-valued recursion & pole β-rules),
- `S3`, `S3.north`, `S3.south`, `S3.merid` (cubical 3-sphere HIT),

together with path algebra and Voevodsky's `isEquiv_isProp` (`isProp_isSet`, `isContr_isProp`,
`pi_isProp`, `isEquiv_isProp`).

The Hopf fibration $S^1 \to E_{\mathrm{Hopf}} \to S^2$ and 3-sphere 3-cell are constructed in
`HoTTLeanTest.cubical_hopf` and compiled into `Cubical.cubicalUHomSeq` in
`HoTTLeanTest.cubical_hopf_semantics`.
-/

declare_theory cubical_hopf

noncomputable section

namespace CubicalHopf

/-! ## 1. Untruncated Cubical HoTT + `S¹`, `S²`, `S³` Axioms (18 Axioms) -/

cubical_hopf def isContr₀ (X : Type) : Type :=
  (c : X) × ((x : X) → @Identity X c x)

cubical_hopf def fiber₀ (A B : Type) (f : A → B) (b : B) : Type :=
  (a : A) × @Identity B (f a) b

cubical_hopf def isEquiv₀ (A B : Type) (f : A → B) : Type :=
  (b : B) → isContr₀ (fiber₀ A B f b)

cubical_hopf def Equiv₀ (A B : Type) : Type :=
  (f : A → B) × isEquiv₀ A B f

cubical_hopf def isProp₀ (X : Type) : Type :=
  (x y : X) → @Identity X x y

-- Axiom 1: Dependent function extensionality at level 0.
cubical_hopf axiom funext₀₀ :
  (A : Type) → (B : A → Type) → (f g : (a : A) → B a) →
    ((a : A) → @Identity (B a) (f a) (g a)) → @Identity ((a : A) → B a) f g

-- Axiom 2: Untruncated Voevodsky univalence at level 0.
cubical_hopf axiom ua₀ :
  (A B : Type) → Equiv₀ A B → @Identity Type A B

-- Axioms 3–7: Cubical circle `S¹` and dependent induction `S1.ind₀` + `S1.ind₀_base`.
cubical_hopf axiom S1 : Type

cubical_hopf axiom S1.base : S1

cubical_hopf axiom S1.loop : @Identity S1 S1.base S1.base

cubical_hopf axiom S1.ind₀ :
  (P : S1 → Type) → (b : P S1.base) →
    @Identity (P S1.base) (@Identity.rec S1 S1.base (fun x _ => P x) b S1.base S1.loop) b →
    (x : S1) → P x

cubical_hopf axiom S1.ind₀_base :
  (P : S1 → Type) → (b : P S1.base) →
    (l : @Identity (P S1.base) (@Identity.rec S1 S1.base (fun x _ => P x) b S1.base S1.loop) b) →
    @Identity (P S1.base) (S1.ind₀ P b l S1.base) b

-- Axioms 8–14: Cubical 2-sphere `S²` and level-1 eliminator `S2.rec₁` + pole β-rules.
cubical_hopf axiom S2 : Type

cubical_hopf axiom S2.north : S2

cubical_hopf axiom S2.south : S2

cubical_hopf axiom S2.merid : S1 → @Identity S2 S2.north S2.south

cubical_hopf axiom S2.rec₁ :
  (B : Type 1) → (n s : B) → (S1 → @Identity B n s) → S2 → B

cubical_hopf axiom S2.rec₁_north :
  (B : Type 1) → (n s : B) → (m : S1 → @Identity B n s) →
    @Identity B (S2.rec₁ B n s m S2.north) n

cubical_hopf axiom S2.rec₁_south :
  (B : Type 1) → (n s : B) → (m : S1 → @Identity B n s) →
    @Identity B (S2.rec₁ B n s m S2.south) s

-- Axioms 15–18: Cubical 3-sphere `S³ := Σ S²`.
cubical_hopf axiom S3 : Type

cubical_hopf axiom S3.north : S3

cubical_hopf axiom S3.south : S3

cubical_hopf axiom S3.merid : S2 → @Identity S3 S3.north S3.south

/-! ## 2. Path Algebra & Transport Helpers -/

cubical_hopf def trans₀ {A : Type} {a b c : A} (p : @Identity A a b) (q : @Identity A b c) :
    @Identity A a c :=
  @Identity.rec A b (fun x _ => @Identity A a x) p c q

cubical_hopf def symm₀ {A : Type} {a b : A} (p : @Identity A a b) : @Identity A b a :=
  @Identity.rec A a (fun x _ => @Identity A x a) (@Identity.refl A a) b p

cubical_hopf def symm₁ {A : Type 1} {a b : A} (p : @Identity A a b) : @Identity A b a :=
  @Identity.rec A a (fun x _ => @Identity A x a) (@Identity.refl A a) b p

cubical_hopf def ap₀ {A B : Type} (f : A → B) {a b : A} (p : @Identity A a b) :
    @Identity B (f a) (f b) :=
  @Identity.rec A a (fun x _ => @Identity B (f a) (f x)) (@Identity.refl B (f a)) b p

cubical_hopf def transport₀ {A B : Type} (p : @Identity Type A B) (x : A) : B :=
  @Identity.rec Type A (fun X _ => X) x B p

cubical_hopf def transportF {A : Type} (P : A → Type) {a b : A} (p : @Identity A a b) (x : P a) :
    P b :=
  @Identity.rec A a (fun x _ => P x) x b p

cubical_hopf def transport_const {A B : Type} {a b : A} (p : @Identity A a b) (y : B) :
    @Identity B (transportF (fun _ => B) p y) y :=
  @Identity.rec A a (fun _ p => @Identity B (transportF (fun _ => B) p y) y)
    (@Identity.refl B y) b p

cubical_hopf def trans_refl_l {A : Type} {a b : A} (p : @Identity A a b) :
    @Identity (@Identity A a b) (trans₀ (@Identity.refl A a) p) p :=
  @Identity.rec A a (fun b p => @Identity (@Identity A a b) (trans₀ (@Identity.refl A a) p) p)
    (@Identity.refl (@Identity A a a) (@Identity.refl A a)) b p

cubical_hopf def trans_symm_l {A : Type} {a b : A} (p : @Identity A a b) :
    @Identity (@Identity A b b) (trans₀ (symm₀ p) p) (@Identity.refl A b) :=
  @Identity.rec A a (fun b p => @Identity (@Identity A b b) (trans₀ (symm₀ p) p) (@Identity.refl A b))
    (@Identity.refl (@Identity A a a) (@Identity.refl A a)) b p

cubical_hopf def transport_id_self {A : Type} {a b : A} (p : @Identity A a b) (q : @Identity A a a) :
    @Identity (@Identity A b b)
      (transportF (fun z => @Identity A z z) p q)
      (trans₀ (symm₀ p) (trans₀ q p)) :=
  @Identity.rec A a
    (fun b p => @Identity (@Identity A b b)
      (transportF (fun z => @Identity A z z) p q)
      (trans₀ (symm₀ p) (trans₀ q p)))
    (symm₀ (trans_refl_l q)) b p

cubical_hopf def trans_symm_cancel {A : Type} {a b c : A}
    (p : @Identity A a b) (q : @Identity A b c) :
    @Identity (@Identity A b c) (trans₀ (symm₀ p) (trans₀ p q)) q :=
  @Identity.rec A a
    (fun b p => (q : @Identity A b c) →
      @Identity (@Identity A b c) (trans₀ (symm₀ p) (trans₀ p q)) q)
    (fun q => trans₀ (trans_refl_l (trans₀ (@Identity.refl A a) q)) (trans_refl_l q))
    b p q

-- Key loop self-transport lemma: `transport (fun z => z = z) p p = p` for any loop `p : a = a`.
cubical_hopf def transport_loop_self {A : Type} {a : A} (p : @Identity A a a) :
    @Identity (@Identity A a a) (transportF (fun z => @Identity A z z) p p) p :=
  trans₀ (transport_id_self p p) (trans_symm_cancel p p)

/-! ## 3. Voevodsky's `isEquiv_isProp` (from `funext₀₀`) -/

cubical_hopf def isProp_path_canon {X : Type} (h : isProp₀ X) {a b : X} (p : @Identity X a b) :
    @Identity (@Identity X a b) p (trans₀ (symm₀ (h a a)) (h a b)) :=
  @Identity.rec X a
    (fun b p => @Identity (@Identity X a b) p (trans₀ (symm₀ (h a a)) (h a b)))
    (symm₀ (trans_symm_l (h a a))) b p

cubical_hopf def isProp_isSet {X : Type} (h : isProp₀ X) {a b : X} (p q : @Identity X a b) :
    @Identity (@Identity X a b) p q :=
  trans₀ (isProp_path_canon h p) (symm₀ (isProp_path_canon h q))

cubical_hopf def sigma_eq {A : Type} {B : A → Type} {a₁ a₂ : A} {b₁ : B a₁} {b₂ : B a₂}
    (p : @Identity A a₁ a₂) (q : @Identity (B a₂) (transportF B p b₁) b₂) :
    @Identity ((a : A) × B a) ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ :=
  @Identity.rec A a₁
    (fun a₂ p => (b₂ : B a₂) → @Identity (B a₂) (transportF B p b₁) b₂ →
      @Identity ((a : A) × B a) ⟨a₁, b₁⟩ ⟨a₂, b₂⟩)
    (fun b₂ q =>
      @Identity.rec (B a₁) b₁ (fun b₂ _ => @Identity ((a : A) × B a) ⟨a₁, b₁⟩ ⟨a₁, b₂⟩)
        (@Identity.refl ((a : A) × B a) ⟨a₁, b₁⟩) b₂ q)
    a₂ p b₂ q

cubical_hopf def isContr_isProp {X : Type} : isProp₀ (isContr₀ X) :=
  fun c₁ c₂ =>
    sigma_eq (c₁.2 c₂.1)
      (funext₀₀ X (fun x => @Identity X c₂.1 x)
        (transportF (fun c => (x : X) → @Identity X c x) (c₁.2 c₂.1) c₁.2)
        c₂.2
        (fun _ => isProp_isSet (fun u v => trans₀ (symm₀ (c₁.2 u)) (c₁.2 v)) _ _))

cubical_hopf def pi_isProp {A : Type} (B : A → Type) (hB : (a : A) → isProp₀ (B a)) :
    isProp₀ ((a : A) → B a) :=
  fun f g => funext₀₀ A B f g (fun a => hB a (f a) (g a))

cubical_hopf def isEquiv_isProp (A B : Type) (f : A → B) : isProp₀ (isEquiv₀ A B f) :=
  pi_isProp (fun b => isContr₀ (fiber₀ A B f b)) (fun _ => isContr_isProp)

end CubicalHopf

end
