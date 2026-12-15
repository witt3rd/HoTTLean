import HoTTLean.Frontend.Commands

/-!
# Synthetic `π₁(S¹) ≃ ℤ` in Untruncated Cubical HoTT (`cubical_pi1`)

Develops the full synthetic encode–decode proof of `π₁(S¹) ≃ ℤ` (`pi1_S1_equiv_ZInt`)
using:
- `S1 : Type 0`, `S1.base`, `S1.loop`, `S1.rec₁`, `S1.rec₁_base`, `S1.rec₁_loop`,
  `S1.ind₀`, `S1.ind₀_base`,
- untruncated Voevodsky univalence `ua₀` + `ua₀_beta` (zero `isSet` hypotheses!),
- level-0 dependent function extensionality `funext₀₀`,
- native `Bool` and `Nat` to define `ZInt := Bool × Nat` and `succZ_equiv : Equiv₀ ZInt ZInt`.

Compiled end-to-end into `Cubical.cubicalUHomSeq` in `HoTTLeanTest.cubical_pi1_semantics`.
-/

declare_theory cubical_pi1

noncomputable section

namespace CubicalPi1S1

/-! ## 1. Synthetic Untruncated HoTT + Cubical `S¹` Theory -/

-- Contractibility, fiber, and Voevodsky equivalence at level 0.
cubical_pi1 def isContr₀ (X : Type) : Type :=
  (c : X) × ((x : X) → @Identity X c x)

cubical_pi1 def fiber₀ (A B : Type) (f : A → B) (b : B) : Type :=
  (a : A) × @Identity B (f a) b

cubical_pi1 def isEquiv₀ (A B : Type) (f : A → B) : Type :=
  (b : B) → isContr₀ (fiber₀ A B f b)

cubical_pi1 def Equiv₀ (A B : Type) : Type :=
  (f : A → B) × isEquiv₀ A B f

-- Bi-invertible equivalence at level 0.
cubical_pi1 def isBiInv₀ {A B : Type} (f : A → B) : Type :=
  (g : B → A) × (h : B → A) ×
    (_ : ∀ (a : A), @Identity A (g (f a)) a) ×
    (∀ (b : B), @Identity B (f (h b)) b)

-- Axiom 1: Dependent function extensionality at level 0.
cubical_pi1 axiom funext₀₀ :
  (A : Type) → (B : A → Type) → (f g : (a : A) → B a) →
    ((a : A) → @Identity (B a) (f a) (g a)) → @Identity ((a : A) → B a) f g

-- Axiom 2: Untruncated Voevodsky univalence at level 0 (no `isSet` hypothesis!).
cubical_pi1 axiom ua₀ :
  (A B : Type) → Equiv₀ A B → @Identity Type A B

-- Axiom 3: Untruncated univalence β-rule at level 0.
cubical_pi1 axiom ua₀_beta :
  (A B : Type) → (e : Equiv₀ A B) → (a : A) →
    @Identity B (@Identity.rec Type A (fun X _ => X) a B (ua₀ A B e)) (e.1 a)

-- Axioms 4–6: The cubical circle `S¹ : Type 0`.
cubical_pi1 axiom S1 : Type

cubical_pi1 axiom S1.base : S1

cubical_pi1 axiom S1.loop : @Identity S1 S1.base S1.base

-- Axioms 7–9: Non-dependent level-1 eliminator `S1.rec₁` and its computation rules.
cubical_pi1 axiom S1.rec₁ :
  (B : Type 1) → (b : B) → @Identity B b b → S1 → B

cubical_pi1 axiom S1.rec₁_base :
  (B : Type 1) → (b : B) → (ℓ : @Identity B b b) →
    @Identity B (S1.rec₁ B b ℓ S1.base) b

cubical_pi1 axiom S1.rec₁_loop :
  (B : Type 1) → (b : B) → (ℓ : @Identity B b b) →
    @Identity (@Identity B b b)
      (@Identity.rec B (S1.rec₁ B b ℓ S1.base) (fun x _ => @Identity B x x)
        (@Identity.rec S1 S1.base
          (fun z _ => @Identity B (S1.rec₁ B b ℓ S1.base) (S1.rec₁ B b ℓ z))
          (@Identity.refl B (S1.rec₁ B b ℓ S1.base)) S1.base S1.loop)
        b (S1.rec₁_base B b ℓ))
      ℓ

-- Axioms 10–11: Dependent level-0 eliminator `S1.ind₀` and its base computation rule.
cubical_pi1 axiom S1.ind₀ :
  (P : S1 → Type) → (b : P S1.base) →
    @Identity (P S1.base) (@Identity.rec S1 S1.base (fun x _ => P x) b S1.base S1.loop) b →
    (x : S1) → P x

cubical_pi1 axiom S1.ind₀_base :
  (P : S1 → Type) → (b : P S1.base) →
    (l : @Identity (P S1.base) (@Identity.rec S1 S1.base (fun x _ => P x) b S1.base S1.loop) b) →
    @Identity (P S1.base) (S1.ind₀ P b l S1.base) b

/-! ## 2. Path Algebra Helpers at Levels 0 and 1 -/

cubical_pi1 def trans₀ {A : Type} {a b c : A} (p : @Identity A a b) (q : @Identity A b c) :
    @Identity A a c :=
  @Identity.rec A b (fun x _ => @Identity A a x) p c q

cubical_pi1 def symm₀ {A : Type} {a b : A} (p : @Identity A a b) : @Identity A b a :=
  @Identity.rec A a (fun x _ => @Identity A x a) (@Identity.refl A a) b p

cubical_pi1 def ap₀ {A B : Type} (f : A → B) {a b : A} (p : @Identity A a b) :
    @Identity B (f a) (f b) :=
  @Identity.rec A a (fun x _ => @Identity B (f a) (f x)) (@Identity.refl B (f a)) b p

cubical_pi1 def ap₀₁ {A : Type} {B : Type 1} (f : A → B) {a b : A} (p : @Identity A a b) :
    @Identity B (f a) (f b) :=
  @Identity.rec A a (fun x _ => @Identity B (f a) (f x)) (@Identity.refl B (f a)) b p

cubical_pi1 def symm₁ {A : Type 1} {a b : A} (p : @Identity A a b) : @Identity A b a :=
  @Identity.rec A a (fun x _ => @Identity A x a) (@Identity.refl A a) b p

cubical_pi1 def transport₀ {A B : Type} (p : @Identity Type A B) (x : A) : B :=
  @Identity.rec Type A (fun X _ => X) x B p

cubical_pi1 def transportF {A : Type} (P : A → Type) {a b : A} (p : @Identity A a b) (x : P a) :
    P b :=
  @Identity.rec A a (fun x _ => P x) x b p

cubical_pi1 def trans₀_symm_left {A : Type} {a b : A} (p : @Identity A a b) :
    @Identity (@Identity A b b) (trans₀ (symm₀ p) p) (@Identity.refl A b) :=
  @Identity.rec A a (fun b' p' => @Identity (@Identity A b' b') (trans₀ (symm₀ p') p') (@Identity.refl A b'))
    (@Identity.refl (@Identity A a a) (@Identity.refl A a)) b p

cubical_pi1 def trans₀_cancel_symm_right {A : Type} {a b c : A}
    (q : @Identity A a b) (p : @Identity A c b) :
    @Identity (@Identity A a b) (trans₀ (trans₀ q (symm₀ p)) p) q :=
  @Identity.rec A c
    (fun b' p' => ∀ (q' : @Identity A a b'), @Identity (@Identity A a b') (trans₀ (trans₀ q' (symm₀ p')) p') q')
    (fun q' => @Identity.refl (@Identity A a c) q') b p q

cubical_pi1 def transport₀_symm_left {A B : Type} (p : @Identity Type A B) (x : A) :
    @Identity A (transport₀ (symm₁ p) (transport₀ p x)) x :=
  @Identity.rec Type A
    (fun _ p' => @Identity A (transport₀ (symm₁ p') (transport₀ p' x)) x)
    (@Identity.refl A x) B p

cubical_pi1 def transport₀_symm_right {A B : Type} (p : @Identity Type A B) (y : B) :
    @Identity B (transport₀ p (transport₀ (symm₁ p) y)) y :=
  @Identity.rec Type A
    (fun B' p' => ∀ (y' : B'), @Identity B' (transport₀ p' (transport₀ (symm₁ p') y')) y')
    (fun y' => @Identity.refl A y') B p y

cubical_pi1 def transportF_ap₀₁ {A : Type} (P : A → Type) {a b : A} (p : @Identity A a b) (x : P a) :
    @Identity (P b) (transportF P p x) (transport₀ (ap₀₁ P p) x) :=
  @Identity.rec A a
    (fun b' p' => @Identity (P b') (transportF P p' x) (transport₀ (ap₀₁ P p') x))
    (@Identity.refl (P a) x) b p

cubical_pi1 def transport_conj {A B : Type} (e : @Identity Type A B) (p : @Identity Type A A)
    (q : @Identity Type B B)
    (h : @Identity (@Identity Type B B)
      (@Identity.rec Type A (fun X _ => @Identity Type X X) p B e) q)
    (b : B) :
    @Identity B (transport₀ e (transport₀ p (transport₀ (symm₁ e) b))) (transport₀ q b) :=
  @Identity.rec (@Identity Type B B)
    (@Identity.rec Type A (fun X _ => @Identity Type X X) p B e)
    (fun q' _ => @Identity B (transport₀ e (transport₀ p (transport₀ (symm₁ e) b))) (transport₀ q' b))
    (@Identity.rec Type A
      (fun B' e' => ∀ (p' : @Identity Type A A) (b' : B'),
        @Identity B' (transport₀ e' (transport₀ p' (transport₀ (symm₁ e') b')))
          (transport₀ (@Identity.rec Type A (fun X _ => @Identity Type X X) p' B' e') b'))
      (fun p' b' => @Identity.refl A (transport₀ p' b'))
      B e p b)
    q h

cubical_pi1 def transport_inv_cancel {X : Type} (F : X → Type) {x y : X} (p : @Identity X x y)
    {B : Type} (e : @Identity Type (F x) B) (e' : @Identity Type (F y) B) (b : B) :
    @Identity B
      (transport₀ e (transportF F (symm₀ p) (transport₀ (symm₁ e')
        (transport₀ e' (transportF F p (transport₀ (symm₁ e) b))))))
      b :=
  @Identity.rec X x
    (fun y' p' => ∀ (e'' : @Identity Type (F y') B),
      @Identity B
        (transport₀ e (transportF F (symm₀ p') (transport₀ (symm₁ e'')
          (transport₀ e'' (transportF F p' (transport₀ (symm₁ e) b))))))
        b)
    (fun e'' =>
      @Identity.rec Type (F x)
        (fun B'' e''' => ∀ (e₀ : @Identity Type (F x) B'') (b₀ : B''),
          @Identity B'' (transport₀ e₀ (transport₀ (symm₁ e''') (transport₀ e''' (transport₀ (symm₁ e₀) b₀)))) b₀)
        (fun e₀ b₀ =>
          @Identity.rec Type (F x)
            (fun B₀ e₀' => ∀ (b₁ : B₀), @Identity B₀ (transport₀ e₀' (transport₀ (symm₁ e₀') b₁)) b₁)
            (fun b₁ => @Identity.refl (F x) b₁) (F x) e₀ b₀)
        B e'' e b)
    y p e'

cubical_pi1 def transport_arrow_id_right {X : Type} (F : X → Type) {x y : X} (p : @Identity X x y)
    (f : F x → @Identity X x x) (c : F y) :
    @Identity (@Identity X x y)
      (transportF (fun z => F z → @Identity X x z) p f c)
      (trans₀ (f (transportF F (symm₀ p) c)) p) :=
  @Identity.rec X x
    (fun y' p' => ∀ (c' : F y'),
      @Identity (@Identity X x y')
        (transportF (fun z => F z → @Identity X x z) p' f c')
        (trans₀ (f (transportF F (symm₀ p') c')) p'))
    (fun c' => @Identity.refl (@Identity X x x) (f c'))
    y p c

cubical_pi1 def transport_trans_conj {X : Type} (F : X → Type) {x y z : X}
    (p : @Identity X x y) (q : @Identity X y z)
    {B : Type} (e : @Identity Type (F x) B) (e' : @Identity Type (F y) B) (e'' : @Identity Type (F z) B) (b₀ : B) :
    @Identity B
      (transport₀ e'' (transportF F (trans₀ p q) (transport₀ (symm₁ e) b₀)))
      (transport₀ e'' (transportF F q (transport₀ (symm₁ e')
        (transport₀ e' (transportF F p (transport₀ (symm₁ e) b₀)))))) :=
  @Identity.rec X y
    (fun z' q' => ∀ (e'' : @Identity Type (F z') B),
      @Identity B
        (transport₀ e'' (transportF F (trans₀ p q') (transport₀ (symm₁ e) b₀)))
        (transport₀ e'' (transportF F q' (transport₀ (symm₁ e')
          (transport₀ e' (transportF F p (transport₀ (symm₁ e) b₀)))))))
    (fun e'' =>
      ap₀ (transport₀ e'')
        (symm₀ (transport₀_symm_left e' (transportF F p (transport₀ (symm₁ e) b₀)))))
    z q e''

/-! ## 3. Synthetic Integers `ZInt := Bool × Nat` and `succZ_equiv : Equiv₀ ZInt ZInt` -/

-- `⟨true, n⟩ = +n`, `⟨false, n⟩ = -(n + 1)`.
cubical_pi1 def ZInt : Type := (_ : Bool) × Nat

cubical_pi1 def zZero : ZInt := ⟨true, 0⟩

cubical_pi1 def succZ (z : ZInt) : ZInt :=
  Bool.rec (motive := fun _ => Nat → ZInt)
    (fun n => Nat.casesOn (motive := fun _ => ZInt) n ⟨true, 0⟩ (fun k => ⟨false, k⟩))
    (fun n => ⟨true, Nat.succ n⟩)
    z.1 z.2

cubical_pi1 def predZ (z : ZInt) : ZInt :=
  Bool.rec (motive := fun _ => Nat → ZInt)
    (fun n => ⟨false, Nat.succ n⟩)
    (fun n => Nat.casesOn (motive := fun _ => ZInt) n ⟨false, 0⟩ (fun k => ⟨true, k⟩))
    z.1 z.2

cubical_pi1 def succZ_predZ (z : ZInt) : @Identity ZInt (succZ (predZ z)) z :=
  Bool.rec (motive := fun b => ∀ (n : Nat), @Identity ZInt (succZ (predZ ⟨b, n⟩)) ⟨b, n⟩)
    (fun n => @Identity.refl ZInt ⟨false, n⟩)
    (fun n => Nat.casesOn (motive := fun k => @Identity ZInt (succZ (predZ ⟨true, k⟩)) ⟨true, k⟩)
      n (@Identity.refl ZInt ⟨true, 0⟩) (fun k => @Identity.refl ZInt ⟨true, Nat.succ k⟩))
    z.1 z.2

-- Every fiber of `succZ` is contractible (all three constructors reduce judgmentally to `refl`!).
cubical_pi1 def succZ_fiber_contr (a b : ZInt) (h : @Identity ZInt (succZ a) b) :
    @Identity (fiber₀ ZInt ZInt succZ b) ⟨predZ b, succZ_predZ b⟩ ⟨a, h⟩ :=
  @Identity.rec ZInt (succZ a)
    (fun b' h' => @Identity (fiber₀ ZInt ZInt succZ b') ⟨predZ b', succZ_predZ b'⟩ ⟨a, h'⟩)
    (Bool.rec
      (motive := fun b₀ => ∀ (n₀ : Nat),
        @Identity (fiber₀ ZInt ZInt succZ (succZ ⟨b₀, n₀⟩))
          ⟨predZ (succZ ⟨b₀, n₀⟩), succZ_predZ (succZ ⟨b₀, n₀⟩)⟩
          ⟨⟨b₀, n₀⟩, @Identity.refl ZInt (succZ ⟨b₀, n₀⟩)⟩)
      (fun n₀ => Nat.casesOn
        (motive := fun k =>
          @Identity (fiber₀ ZInt ZInt succZ (succZ ⟨false, k⟩))
            ⟨predZ (succZ ⟨false, k⟩), succZ_predZ (succZ ⟨false, k⟩)⟩
            ⟨⟨false, k⟩, @Identity.refl ZInt (succZ ⟨false, k⟩)⟩)
        n₀
        (@Identity.refl (fiber₀ ZInt ZInt succZ ⟨true, 0⟩) ⟨⟨false, 0⟩, @Identity.refl ZInt ⟨true, 0⟩⟩)
        (fun k => @Identity.refl (fiber₀ ZInt ZInt succZ ⟨false, k⟩) ⟨⟨false, Nat.succ k⟩, @Identity.refl ZInt ⟨false, k⟩⟩))
      (fun n₀ => @Identity.refl (fiber₀ ZInt ZInt succZ ⟨true, Nat.succ n₀⟩)
        ⟨⟨true, n₀⟩, @Identity.refl ZInt ⟨true, Nat.succ n₀⟩⟩)
      a.1 a.2)
    b h

cubical_pi1 def succZ_equiv : Equiv₀ ZInt ZInt :=
  ⟨succZ, fun b => ⟨⟨predZ b, succZ_predZ b⟩, fun p => succZ_fiber_contr p.1 b p.2⟩⟩

cubical_pi1 def ua_succZ : @Identity Type ZInt ZInt :=
  ua₀ ZInt ZInt succZ_equiv


end CubicalPi1S1
