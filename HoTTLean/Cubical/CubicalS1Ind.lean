module

public import HoTTLean.Cubical.CubicalCircle
public import HoTTLean.Cubical.CubicalS1RecLoop

/-!
# Cubical `S¹` Dependent Induction Infrastructure (`CubicalS1Ind`)

Provides two self-contained building blocks for the `S1.ind₀` and `S1.ind₀_base`
semantic witnesses in `Cubical.cubicalUHomSeq`:

1. `fibReplInd_map`, `fibReplIndOverZero_restr`, `fibReplIndOverZero_pull`,
   `cubicalS1Ind_restr`, and `cubicalS1Ind_pull` — naturality and context-pullback
   functoriality of `cubicalS1Ind`.
2. `lineComposeRight`, `lineComposeRight_face0`, `lineComposeRight_face1`, and
   `lineComposeRight_natural` — composing a line section `s` over `I × 1` with a
   vertical path `q` at the `i = 1` endpoint via an open-box Kan composition on
   `∂i = (i = 0) ∨ (i = 1)`.

Zero `sorry`, zero custom axioms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace Cubical

@[expose] public section

/-! ## 1. Naturality and Pullback Functoriality of `cubicalS1Ind` -/

/-- Morphism naturality of `fibReplInd` between two dependent fibrant families over `fibReplFam X`. -/
theorem fibReplInd_map {I : CubeCat} (X : HSFam.{0} I)
    (P₁ P₂ : DepFibFam.{0} (fibReplFam X))
    (s₁ : ∀ {J : CubeCat} (f : J ⟶ I) (x : X.fiber f), P₁.fam.fiber f (fibReplEta X f x))
    (hs₁ : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (x : X.fiber f),
      HEq (P₁.fam.restr σ f (s₁ f x)) (s₁ (σ ≫ f) (X.restr σ f x)))
    (s₂ : ∀ {J : CubeCat} (f : J ⟶ I) (x : X.fiber f), P₂.fam.fiber f (fibReplEta X f x))
    (hs₂ : ∀ {K J : CubeCat} (σ : K ⟶ J) (f : J ⟶ I) (x : X.fiber f),
      HEq (P₂.fam.restr σ f (s₂ f x)) (s₂ (σ ≫ f) (X.restr σ f x)))
    (m : ∀ {J : CubeCat} (f : J ⟶ I) (a : (fibReplFam X).fam.fiber f),
      P₁.fam.fiber f a → P₂.fam.fiber f a)
    (hm_eta : ∀ {J : CubeCat} (f : J ⟶ I) (x : X.fiber f),
      m f (fibReplEta X f x) (s₁ f x) = s₂ f x)
    (hm_comp : ∀ {J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I)
      (a : (fibReplFam X).fam.fiber g) (φ : Face J.dim)
      (u₁ : DepTube P₁.fam g a φ) (b₁ : P₁.fam.fiber (CubeCat.face0 J ≫ g) ((fibReplFam X).fam.restr (CubeCat.face0 J) g a)) (h₁)
      (u₂ : DepTube P₂.fam g a φ) (b₂ : P₂.fam.fiber (CubeCat.face0 J ≫ g) ((fibReplFam X).fam.restr (CubeCat.face0 J) g a)) (h₂),
      (∀ {K : CubeCat} (σ : K ⟶ CubeCat.prod J CubeCat.one) (hσ),
        m (σ ≫ g) ((fibReplFam X).fam.restr σ g a) (u₁.val σ hσ) = u₂.val σ hσ) →
      m (CubeCat.face0 J ≫ g) ((fibReplFam X).fam.restr (CubeCat.face0 J) g a) b₁ = b₂ →
      m (CubeCat.face1 J ≫ g) ((fibReplFam X).fam.restr (CubeCat.face1 J) g a) (P₁.comp.comp g a φ u₁ b₁ h₁) =
        P₂.comp.comp g a φ u₂ b₂ h₂)
    {J : CubeCat} (f : J ⟶ I) (a : (fibReplFam X).fam.fiber f) :
    m f a (fibReplInd X P₁ s₁ hs₁ f a) = fibReplInd X P₂ s₂ hs₂ f a := by
  have hstage : ∀ (n : ℕ) {L : CubeCat} (g : L ⟶ I) (x : ((fibReplSeq X).fam n).fiber g),
      m g ((fibReplSeq X).incl n g x) ((indStage X P₁ s₁ hs₁ n).fn g x) =
        (indStage X P₂ s₂ hs₂ n).fn g x := by
    intro n
    induction n with
    | zero => intro L g x; exact hm_eta g x
    | succ n ih =>
      intro L g x
      induction x using Quot.ind with
      | _ r =>
        cases r with
        | incl x =>
          dsimp only [indStage, indStageSucc]
          have hcast : ∀ (a₁ a₂ : (fibReplFam X).fam.fiber g) (ha : a₁ = a₂) (y : P₁.fam.fiber g a₁),
              HEq (m g a₂ (cast (congrArg (P₁.fam.fiber g) ha) y)) (m g a₁ y) := by
            rintro _ _ rfl _; rfl
          apply eq_of_heq
          exact (hcast _ _ ((fibReplSeq X).incl_step n g x).symm _).trans ((heq_of_eq (ih g x)).trans (cast_heq _ _).symm)
        | hcomp g₀ hg φ u a₀ hagree =>
          dsimp only [indStage, indStageSucc]
          have hcast : ∀ (g₁ g₂ : L ⟶ I) (hg' : g₁ = g₂)
              (a₁ : (fibReplFam X).fam.fiber g₁) (a₂ : (fibReplFam X).fam.fiber g₂) (ha : HEq a₁ a₂)
              (y : P₁.fam.fiber g₁ a₁),
              HEq (m g₂ a₂ (cast (by subst hg'; cases eq_of_heq ha; rfl : P₁.fam.fiber g₁ a₁ = P₁.fam.fiber g₂ a₂) y))
                (m g₁ a₁ y) := by
            rintro _ _ rfl _ _ ha _; cases eq_of_heq ha; rfl
          apply eq_of_heq
          refine (hcast _ _ hg _ _ (by
            have h1 := (fibReplFam X).comp.fill_face1 g₀ φ ((fibReplSeq X).inclPartial n u)
              ((fibReplSeq X).incl n (CubeCat.face0 L ≫ g₀) a₀)
              (fun {K} σ hσ => by
                dsimp only [fibReplFam]
                exact ((fibReplSeq X).incl_restr n σ (CubeCat.face0 L ≫ g₀) a₀).symm.trans
                  (congrArg ((fibReplSeq X).incl n (σ ≫ CubeCat.face0 L ≫ g₀)) (hagree σ hσ)))
            have h2 := fibReplComp_incl X n g₀ φ u a₀ hagree
            subst hg
            exact heq_of_eq (h1.trans h2)) _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
          refine heq_of_eq (hm_comp g₀ _ φ _ _ _ _ _ _ ?_ ?_)
          · intro K σ hσ
            dsimp only [mapDepTube]
            have hcast' : ∀ (a₁ a₂ : (fibReplFam X).fam.fiber (σ ≫ g₀)) (ha : a₁ = a₂)
                (y : P₁.fam.fiber (σ ≫ g₀) a₁),
                HEq (m (σ ≫ g₀) a₂ (cast (congrArg (P₁.fam.fiber (σ ≫ g₀)) ha) y)) (m (σ ≫ g₀) a₁ y) := by
              rintro _ _ rfl _; rfl
            apply eq_of_heq
            exact (hcast' _ _ ((fibReplFam X).comp.fill_tube g₀ φ ((fibReplSeq X).inclPartial n u)
              ((fibReplSeq X).incl n (CubeCat.face0 L ≫ g₀) a₀) _ σ hσ).symm _).trans
              ((heq_of_eq (ih (σ ≫ g₀) (u.val σ hσ))).trans (cast_heq _ _).symm)
          · have hcast' : ∀ (a₁ a₂ : (fibReplFam X).fam.fiber (CubeCat.face0 L ≫ g₀)) (ha : a₁ = a₂)
                (y : P₁.fam.fiber (CubeCat.face0 L ≫ g₀) a₁),
                HEq (m (CubeCat.face0 L ≫ g₀) a₂ (cast (congrArg (P₁.fam.fiber (CubeCat.face0 L ≫ g₀)) ha) y))
                  (m (CubeCat.face0 L ≫ g₀) a₁ y) := by
              rintro _ _ rfl _; rfl
            apply eq_of_heq
            exact (hcast' _ _ ((fibReplFam X).comp.fill_face0 g₀ φ ((fibReplSeq X).inclPartial n u)
              ((fibReplSeq X).incl n (CubeCat.face0 L ≫ g₀) a₀) _).symm _).trans
              ((heq_of_eq (ih _ a₀)).trans (cast_heq _ _).symm)
  induction a using Quot.ind with
  | _ p =>
  rcases p with ⟨n, x⟩
  exact hstage n f x

theorem fibReplIndOverZero_restr {K L J : CubeCat} (X : HSFam.{0} CubeCat.zero)
    (P : DepFibFam.{0} ((fibReplFam X).pull (CubeCat.toZero K)))
    (s : ∀ {M : CubeCat} (f : M ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)),
      P.fam.fiber f (fibReplEta X (f ≫ CubeCat.toZero K) x))
    (hs : ∀ {N M : CubeCat} (σ : N ⟶ M) (f : M ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)),
      HEq (P.fam.restr σ f (s f x)) (s (σ ≫ f) (X.restr σ (f ≫ CubeCat.toZero K) x)))
    (σ : L ⟶ J) (f : J ⟶ K) (a : (fibReplFam X).fam.fiber (f ≫ CubeCat.toZero K)) :
    HEq (P.fam.restr σ f (fibReplIndOverZero X P s hs f a))
      (fibReplIndOverZero X P s hs (σ ≫ f) ((fibReplFam X).fam.restr σ (f ≫ CubeCat.toZero K) a)) := by
  dsimp only [fibReplIndOverZero]
  have hcast : ∀ (a₁ a₂ : (fibReplFam X).fam.fiber (f ≫ CubeCat.toZero K)) (ha : a₁ = a₂)
      (b : P.fam.fiber f a₁),
      HEq (P.fam.restr σ f (cast (congrArg (P.fam.fiber f) ha) b)) (P.fam.restr σ f b) := by
    rintro _ _ rfl _; rfl
  refine (hcast _ _ (by apply eq_of_heq; exact (cast_heq _ _).trans (heq_of_eq ((fibReplFam X).fam.restr_id _ a))) _).trans ?_
  refine (PushDepToZeroElem.nat _ σ (𝟙 J) f).trans ?_
  have hval : ∀ (g₁ g₂ : L ⟶ CubeCat.zero) (_ : g₁ = g₂)
      (a₁ : (fibReplFam X).fam.fiber g₁) (a₂ : (fibReplFam X).fam.fiber g₂) (_ : HEq a₁ a₂)
      (u₁ : PushDepToZeroElem P.fam g₁ a₁) (u₂ : PushDepToZeroElem P.fam g₂ a₂),
      HEq u₁ u₂ → HEq (u₁.val (𝟙 L) (σ ≫ f)) (u₂.val (𝟙 L) (σ ≫ f)) := by
    rintro _ _ rfl _ _ ha _ _ hu; cases eq_of_heq ha; cases eq_of_heq hu; rfl
  have haux : ∀ (u : PushDepToZeroElem P.fam (f ≫ CubeCat.toZero K) a) (ρ₁ ρ₂ : L ⟶ J) (_ : ρ₁ = ρ₂),
      HEq (u.val ρ₁ (σ ≫ f)) (u.val ρ₂ (σ ≫ f)) := by
    rintro _ _ _ rfl; rfl
  refine (haux _ (σ ≫ 𝟙 J) (𝟙 L ≫ σ) (by rw [Category.comp_id, Category.id_comp])).trans ?_
  exact ((cast_heq _ _).symm.trans (hval _ _ rfl _ _ HEq.rfl _ _ (fibReplInd_restr X (pushDepToZero P) _ _ σ (f ≫ CubeCat.toZero K) a))).trans (cast_heq _ _).symm

/-- Helper: `(A.pull (CubeCat.toZero K)).pull σ = A.pull (CubeCat.toZero K')`. -/
theorem fibFam_pull_toZero_pull {K' K : CubeCat} (σ : K' ⟶ K) (A : FibFam.{0} CubeCat.zero) :
    (A.pull (CubeCat.toZero K)).pull σ = A.pull (CubeCat.toZero K') := by
  rw [← FibFam.pull_comp, cubeCat_toZero_eq (σ ≫ CubeCat.toZero K) (CubeCat.toZero K')]

/-- Pullback functoriality of `fibReplIndOverZero` along any `σ : K' ⟶ K` and `P₂ ≍ P.pull σ`. -/
theorem fibReplIndOverZero_pull {K' K : CubeCat} (σ : K' ⟶ K)
    (X : HSFam.{0} CubeCat.zero)
    (P : DepFibFam.{0} ((fibReplFam X).pull (CubeCat.toZero K)))
    (P₂ : DepFibFam.{0} ((fibReplFam X).pull (CubeCat.toZero K')))
    (hP : HEq P₂ (P.pull σ))
    (s₁ : ∀ {M : CubeCat} (f : M ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)),
      P.fam.fiber f (fibReplEta X (f ≫ CubeCat.toZero K) x))
    (hs₁ : ∀ {N M : CubeCat} (τ : N ⟶ M) (f : M ⟶ K) (x : X.fiber (f ≫ CubeCat.toZero K)),
      HEq (P.fam.restr τ f (s₁ f x)) (s₁ (τ ≫ f) (X.restr τ (f ≫ CubeCat.toZero K) x)))
    (s₂ : ∀ {M : CubeCat} (f : M ⟶ K') (x : X.fiber (f ≫ CubeCat.toZero K')),
      P₂.fam.fiber f (fibReplEta X (f ≫ CubeCat.toZero K') x))
    (hs₂ : ∀ {N M : CubeCat} (τ : N ⟶ M) (f : M ⟶ K') (x : X.fiber (f ≫ CubeCat.toZero K')),
      HEq (P₂.fam.restr τ f (s₂ f x)) (s₂ (τ ≫ f) (X.restr τ (f ≫ CubeCat.toZero K') x)))
    (hs_eq : ∀ {M : CubeCat} (f : M ⟶ K') (x : X.fiber (f ≫ CubeCat.toZero K')),
      HEq (s₁ (f ≫ σ) (cast (congrArg X.fiber (cubeCat_toZero_eq _ _)) x)) (s₂ f x))
    {J : CubeCat} (f : J ⟶ K') (a : (fibReplFam X).fam.fiber (f ≫ CubeCat.toZero K')) :
    HEq (fibReplIndOverZero X P s₁ hs₁ (f ≫ σ)
          (cast (congrArg (fibReplFam X).fam.fiber (cubeCat_toZero_eq _ _)) a))
      (fibReplIndOverZero X P₂ s₂ hs₂ f a) := by
  have hP_fib : ∀ {L : CubeCat} (h : L ⟶ K') (a₁ : (fibReplFam X).fam.fiber ((h ≫ σ) ≫ CubeCat.toZero K))
      (a₂ : (fibReplFam X).fam.fiber (h ≫ CubeCat.toZero K')), HEq a₁ a₂ →
      P.fam.fiber (h ≫ σ) a₁ = P₂.fam.fiber h a₂ := by
    intro L h a₁ a₂ ha
    have haux : ∀ (A₁ A₂ : FibFam.{0} K') (_ : A₁ = A₂)
        (Q₁ : DepFibFam.{0} A₁) (Q₂ : DepFibFam.{0} A₂) (_ : HEq Q₁ Q₂)
        (x₁ : A₁.fam.fiber h) (x₂ : A₂.fam.fiber h) (_ : HEq x₁ x₂),
        Q₁.fam.fiber h x₁ = Q₂.fam.fiber h x₂ := by
      rintro _ _ rfl _ _ hQ _ _ hx; cases eq_of_heq hQ; cases eq_of_heq hx; rfl
    exact haux _ _ (fibFam_pull_toZero_pull σ (fibReplFam X)) (P.pull σ) P₂ hP.symm a₁ a₂ ha
  have hP_restr : ∀ {N L : CubeCat} (τ' : N ⟶ L) (h : L ⟶ K')
      (a₁ : (fibReplFam X).fam.fiber ((h ≫ σ) ≫ CubeCat.toZero K))
      (a₂ : (fibReplFam X).fam.fiber (h ≫ CubeCat.toZero K')) (_ : HEq a₁ a₂)
      (b₁ : P.fam.fiber (h ≫ σ) a₁) (b₂ : P₂.fam.fiber h a₂) (_ : HEq b₁ b₂),
      HEq (P₂.fam.restr τ' h b₂) (P.fam.restr τ' (h ≫ σ) b₁) := by
    intro N L τ' h a₁ a₂ ha b₁ b₂ hb
    have haux : ∀ (A₁ A₂ : FibFam.{0} K') (_ : A₁ = A₂)
        (Q₁ : DepFibFam.{0} A₁) (Q₂ : DepFibFam.{0} A₂) (_ : HEq Q₁ Q₂)
        (x₁ : A₁.fam.fiber h) (x₂ : A₂.fam.fiber h) (_ : HEq x₁ x₂)
        (y₁ : Q₁.fam.fiber h x₁) (y₂ : Q₂.fam.fiber h x₂) (_ : HEq y₁ y₂),
        HEq (Q₂.fam.restr τ' h y₂) (Q₁.fam.restr τ' h y₁) := by
      rintro _ _ rfl _ _ hQ _ _ hx _ _ hy; cases eq_of_heq hQ; cases eq_of_heq hx; cases eq_of_heq hy; rfl
    exact haux _ _ (fibFam_pull_toZero_pull σ (fibReplFam X)) (P.pull σ) P₂ hP.symm a₁ a₂ ha b₁ b₂ hb
  let m : ∀ {M : CubeCat} (g : M ⟶ CubeCat.zero) (a : (fibReplFam X).fam.fiber g),
      (pushDepToZero P).fam.fiber g a → (pushDepToZero P₂).fam.fiber g a :=
    fun {_} g a s =>
      { val := fun {L} τ h =>
          cast (hP_fib h _ _ ((cast_heq _ _).trans (cast_heq _ _).symm)) (s.val τ (h ≫ σ))
        nat := fun {N L} τ' τ h => by
          refine (hP_restr τ' h _ _ ((cast_heq _ _).trans (cast_heq _ _).symm)
            (s.val τ (h ≫ σ)) _ (cast_heq _ _).symm).trans ?_
          refine (s.nat τ' τ (h ≫ σ)).trans ?_
          refine (?_ : HEq _ _).trans (cast_heq _ _).symm
          have haux : ∀ (f₁ f₂ : N ⟶ K) (_ : f₁ = f₂), HEq (s.val (τ' ≫ τ) f₁) (s.val (τ' ≫ τ) f₂) := by
            rintro _ _ rfl; rfl
          exact haux (τ' ≫ h ≫ σ) ((τ' ≫ h) ≫ σ) (Category.assoc ..).symm }
  have hm_val : ∀ {M L : CubeCat} (g : M ⟶ CubeCat.zero) (a : (fibReplFam X).fam.fiber g)
      (s : (pushDepToZero P).fam.fiber g a) (τ : L ⟶ M) (h : L ⟶ K'),
      HEq ((m g a s).val τ h) (s.val τ (h ≫ σ)) :=
    fun _ _ _ _ _ => cast_heq _ _
  have hm_comp : ∀ {M : CubeCat} (g : CubeCat.prod M CubeCat.one ⟶ CubeCat.zero)
      (a : (fibReplFam X).fam.fiber g) (φ : Face M.dim)
      (u₁ : DepTube (pushDepToZero P).fam g a φ)
      (b₁ : (pushDepToZero P).fam.fiber (CubeCat.face0 M ≫ g) ((fibReplFam X).fam.restr (CubeCat.face0 M) g a)) (h₁)
      (u₂ : DepTube (pushDepToZero P₂).fam g a φ)
      (b₂ : (pushDepToZero P₂).fam.fiber (CubeCat.face0 M ≫ g) ((fibReplFam X).fam.restr (CubeCat.face0 M) g a)) (h₂),
      (∀ {L : CubeCat} (τ : L ⟶ CubeCat.prod M CubeCat.one) (hτ),
        m (τ ≫ g) ((fibReplFam X).fam.restr τ g a) (u₁.val τ hτ) = u₂.val τ hτ) →
      m (CubeCat.face0 M ≫ g) ((fibReplFam X).fam.restr (CubeCat.face0 M) g a) b₁ = b₂ →
      m (CubeCat.face1 M ≫ g) ((fibReplFam X).fam.restr (CubeCat.face1 M) g a) ((pushDepToZero P).comp.comp g a φ u₁ b₁ h₁) =
        (pushDepToZero P₂).comp.comp g a φ u₂ b₂ h₂ := by
    intro M g a φ u₁ b₁ h₁ u₂ b₂ h₂ hu hb
    apply PushDepToZeroElem.ext; intro L τ h
    apply eq_of_heq
    refine (hm_val _ _ _ τ h).trans ?_
    dsimp only [pushDepToZero, pushDepToZeroComp]
    -- Now compare `P.comp.comp (wk L ≫ h ≫ σ) ...` directly with `P₂.comp.comp (wk L ≫ h) ...`
    -- by generalizing `(A₂, Q₂)` to `(A₁, P.pull σ)`!
    have hgen : ∀ (A₂ : FibFam.{0} K') (hA : ((fibReplFam X).pull (CubeCat.toZero K)).pull σ = A₂)
        (Q₂ : DepFibFam.{0} A₂) (hQ : HEq Q₂ (P.pull σ))
        (a₁ : ((fibReplFam X).pull (CubeCat.toZero K)).fam.fiber (CubeCat.wk L ≫ h ≫ σ))
        (a₂ : A₂.fam.fiber (CubeCat.wk L ≫ h)) (ha : HEq a₁ a₂)
        (t₁ : DepTube P.fam (CubeCat.wk L ≫ h ≫ σ) a₁ (Face.subst τ φ))
        (t₂ : DepTube Q₂.fam (CubeCat.wk L ≫ h) a₂ (Face.subst τ φ))
        (ht : ∀ {N} (ρ : N ⟶ CubeCat.prod L CubeCat.one) (hρ), HEq (t₁.val ρ hρ) (t₂.val ρ hρ))
        (x₁ : P.fam.fiber (CubeCat.face0 L ≫ CubeCat.wk L ≫ h ≫ σ)
          (((fibReplFam X).pull (CubeCat.toZero K)).fam.restr (CubeCat.face0 L) (CubeCat.wk L ≫ h ≫ σ) a₁))
        (x₂ : Q₂.fam.fiber (CubeCat.face0 L ≫ CubeCat.wk L ≫ h)
          (A₂.fam.restr (CubeCat.face0 L) (CubeCat.wk L ≫ h) a₂))
        (hx : HEq x₁ x₂) h₁' h₂',
        HEq (P.comp.comp (CubeCat.wk L ≫ h ≫ σ) a₁ (Face.subst τ φ) t₁ x₁ h₁')
            (Q₂.comp.comp (CubeCat.wk L ≫ h) a₂ (Face.subst τ φ) t₂ x₂ h₂') := by
      rintro _ rfl _ hQ a₁ a₂ ha t₁ t₂ ht x₁ x₂ hx h₁' h₂'
      cases eq_of_heq hQ
      dsimp only [DepFibFam.pull]
      have hcomp_P : ∀ (g₁ g₂ : CubeCat.prod L CubeCat.one ⟶ K) (_ : g₁ = g₂)
          (u₁' : (fibReplFam X).fam.fiber (g₁ ≫ CubeCat.toZero K))
          (u₂' : (fibReplFam X).fam.fiber (g₂ ≫ CubeCat.toZero K)) (_ : HEq u₁' u₂')
          (tu₁ : DepTube P.fam g₁ u₁' (Face.subst τ φ)) (tu₂ : DepTube P.fam g₂ u₂' (Face.subst τ φ))
          (_ : ∀ {N} (ρ : N ⟶ CubeCat.prod L CubeCat.one) (hρ), HEq (tu₁.val ρ hρ) (tu₂.val ρ hρ))
          (xb₁ : P.fam.fiber (CubeCat.face0 L ≫ g₁) ((fibReplFam X).fam.restr (CubeCat.face0 L) (g₁ ≫ CubeCat.toZero K) u₁'))
          (xb₂ : P.fam.fiber (CubeCat.face0 L ≫ g₂) ((fibReplFam X).fam.restr (CubeCat.face0 L) (g₂ ≫ CubeCat.toZero K) u₂'))
          (_ : HEq xb₁ xb₂) ha₁ ha₂,
          HEq (P.comp.comp g₁ u₁' (Face.subst τ φ) tu₁ xb₁ ha₁)
              (P.comp.comp g₂ u₂' (Face.subst τ φ) tu₂ xb₂ ha₂) := by
        rintro _ _ rfl _ _ h' tu₁ tu₂ htu xb₁ xb₂ hxb _ _
        cases eq_of_heq h'
        have htu' : tu₁ = tu₂ := DepPartialElem.ext fun ρ hρ => eq_of_heq (htu ρ hρ)
        cases htu'; cases eq_of_heq hxb; rfl
      exact hcomp_P (CubeCat.wk L ≫ h ≫ σ) ((CubeCat.wk L ≫ h) ≫ σ) (Category.assoc ..).symm
        a₁ a₂ ha t₁ _ (fun ρ hρ => ht ρ hρ) x₁ _ hx _ _
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    refine hgen _ (fibFam_pull_toZero_pull σ (fibReplFam X)) P₂ hP _ _ ((cast_heq _ _).trans (cast_heq _ _).symm) _ _ ?_ _ _ ?_ _ _
    · intro N ρ hρ
      have hρ' : (Face.subst (CubeCat.wk M) φ).holds (ρ ≫ cubeLift τ) := by
        rw [Face.holds_subst_iff, Category.assoc]
        have hwk : cubeLift τ ≫ CubeCat.wk M = CubeCat.wk L ≫ τ := by dsimp only [cubeLift, CubeCat.wk]; rw [CubeCat.pair_fst]
        rw [hwk, ← Category.assoc]
        exact (Face.holds_subst_iff φ τ (ρ ≫ CubeCat.wk L)).mp ((Face.holds_subst_iff (Face.subst τ φ) (CubeCat.wk L) ρ).mp hρ)
      have hu' := congrArg (fun z => z.val (𝟙 N) (ρ ≫ CubeCat.wk L ≫ h)) (hu (ρ ≫ cubeLift τ) hρ')
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      refine (hm_val _ _ (u₁.val (ρ ≫ cubeLift τ) hρ') (𝟙 N) (ρ ≫ CubeCat.wk L ≫ h)).symm.trans (heq_of_eq hu')
    · have hb' := congrArg (fun z => z.val τ h) hb
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      exact (hm_val _ _ b₁ τ h).symm.trans (heq_of_eq hb')
  dsimp only [fibReplIndOverZero]
  refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  have hc : ∀ (g₁ g₂ : J ⟶ CubeCat.zero) (_ : g₁ = g₂)
      (a₁ : (fibReplFam X).fam.fiber g₁) (a₂ : (fibReplFam X).fam.fiber g₂) (_ : HEq a₁ a₂)
      (u : ∀ {M} (g : M ⟶ CubeCat.zero) (a : (fibReplFam X).fam.fiber g), (pushDepToZero P).fam.fiber g a),
      HEq ((u g₁ a₁).val (𝟙 J) (f ≫ σ)) ((u g₂ a₂).val (𝟙 J) (f ≫ σ)) := by
    rintro _ _ rfl _ _ ha _; cases eq_of_heq ha; rfl
  refine (hc _ _ (cubeCat_toZero_eq _ _) _ _ (cast_heq _ _) (fun g a => fibReplInd X (pushDepToZero P) _ _ g a)).trans ?_
  refine (hm_val _ _ _ (𝟙 J) f).symm.trans (heq_of_eq (congrArg (fun s : PushDepToZeroElem P₂.fam (f ≫ CubeCat.toZero K') a => s.val (𝟙 J) f) ?_))
  exact fibReplInd_map X (pushDepToZero P) (pushDepToZero P₂) _ _ _ _ m
    (fun {M} g x => by
      apply PushDepToZeroElem.ext; intro L τ h
      apply eq_of_heq
      refine (hm_val _ _ _ τ h).trans ((cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm))
      refine (?_ : HEq _ _).trans (hs_eq h _)
      have haux : ∀ (x₁ x₂ : X.fiber ((h ≫ σ) ≫ CubeCat.toZero K)), x₁ = x₂ → HEq (s₁ (h ≫ σ) x₁) (s₁ (h ≫ σ) x₂) := by
        rintro _ _ rfl; rfl
      exact haux _ _ (eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)))
    hm_comp (f ≫ CubeCat.toZero K') a

/-- Restriction naturality of `cubicalS1Ind`. -/
theorem cubicalS1Ind_restr {K L J : CubeCat}
    (P : DepFibFam.{0} (cubicalS1.pull (CubeCat.toZero K)))
    (b : P.fam.fiber (𝟙 K) cubicalS1Base)
    (ℓ : P.fam.fiber (CubeCat.wk K) (cubicalS1Loop (CubeCat.snd K CubeCat.one 0)))
    (hℓ0 : HEq (P.fam.restr (CubeCat.face0 K) (CubeCat.wk K) ℓ) b)
    (hℓ1 : HEq (P.fam.restr (CubeCat.face1 K) (CubeCat.wk K) ℓ) b)
    (σ : L ⟶ J) (f : J ⟶ K) (a : cubicalS1.fam.fiber (f ≫ CubeCat.toZero K)) :
    HEq (P.fam.restr σ f (cubicalS1Ind P b ℓ hℓ0 hℓ1 f a))
      (cubicalS1Ind P b ℓ hℓ0 hℓ1 (σ ≫ f) (cubicalS1.fam.restr σ (f ≫ CubeCat.toZero K) a)) := by
  dsimp only [cubicalS1Ind]
  exact fibReplIndOverZero_restr S1Pre P _ _ σ f a

/-- Context-pullback functoriality of `cubicalS1Ind` along any `σ : K' ⟶ K` and `P₂ ≍ P.pull σ`. -/
theorem cubicalS1Ind_pull {K' K : CubeCat} (σ : K' ⟶ K)
    (P : DepFibFam.{0} (cubicalS1.pull (CubeCat.toZero K)))
    (P₂ : DepFibFam.{0} (cubicalS1.pull (CubeCat.toZero K')))
    (hP : HEq P₂ (P.pull σ))
    (b : P.fam.fiber (𝟙 K) cubicalS1Base)
    (ℓ : P.fam.fiber (CubeCat.wk K) (cubicalS1Loop (CubeCat.snd K CubeCat.one 0)))
    (hℓ0 : HEq (P.fam.restr (CubeCat.face0 K) (CubeCat.wk K) ℓ) b)
    (hℓ1 : HEq (P.fam.restr (CubeCat.face1 K) (CubeCat.wk K) ℓ) b)
    (b' : P₂.fam.fiber (𝟙 K') cubicalS1Base)
    (ℓ' : P₂.fam.fiber (CubeCat.wk K') (cubicalS1Loop (CubeCat.snd K' CubeCat.one 0)))
    (hℓ0' : HEq (P₂.fam.restr (CubeCat.face0 K') (CubeCat.wk K') ℓ') b')
    (hℓ1' : HEq (P₂.fam.restr (CubeCat.face1 K') (CubeCat.wk K') ℓ') b')
    (hb : HEq (P.fam.restr σ (𝟙 K) b) b')
    (hℓ : HEq (P.fam.restr (cubeLift σ) (CubeCat.wk K) ℓ) ℓ')
    {J : CubeCat} (f : J ⟶ K') (a : cubicalS1.fam.fiber (f ≫ CubeCat.toZero K')) :
    HEq (cubicalS1Ind P b ℓ hℓ0 hℓ1 (f ≫ σ)
          (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) a))
      (cubicalS1Ind P₂ b' ℓ' hℓ0' hℓ1' f a) := by
  dsimp only [cubicalS1Ind]
  refine fibReplIndOverZero_pull σ S1Pre P P₂ hP _ _ _ _ ?_ f a
  intro M g x
  have hP_restr : ∀ {N L : CubeCat} (τ' : N ⟶ L) (h : L ⟶ K')
      (a₁ : cubicalS1.fam.fiber ((h ≫ σ) ≫ CubeCat.toZero K))
      (a₂ : cubicalS1.fam.fiber (h ≫ CubeCat.toZero K')) (_ : HEq a₁ a₂)
      (b₁ : P.fam.fiber (h ≫ σ) a₁) (b₂ : P₂.fam.fiber h a₂) (_ : HEq b₁ b₂),
      HEq (P.fam.restr τ' (h ≫ σ) b₁) (P₂.fam.restr τ' h b₂) := by
    intro N L τ' h a₁ a₂ ha b₁ b₂ hb'
    have haux : ∀ (A₁ A₂ : FibFam.{0} K') (_ : A₁ = A₂)
        (Q₁ : DepFibFam.{0} A₁) (Q₂ : DepFibFam.{0} A₂) (_ : HEq Q₁ Q₂)
        (x₁ : A₁.fam.fiber h) (x₂ : A₂.fam.fiber h) (_ : HEq x₁ x₂)
        (y₁ : Q₁.fam.fiber h x₁) (y₂ : Q₂.fam.fiber h x₂) (_ : HEq y₁ y₂),
        HEq (Q₁.fam.restr τ' h y₁) (Q₂.fam.restr τ' h y₂) := by
      rintro _ _ rfl _ _ hQ _ _ hx _ _ hy; cases eq_of_heq hQ; cases eq_of_heq hx; cases eq_of_heq hy; rfl
    exact haux _ _ (fibFam_pull_toZero_pull σ cubicalS1) (P.pull σ) P₂ hP.symm a₁ a₂ ha b₁ b₂ hb'
  induction x using Quot.ind with
  | _ r =>
    have hcast_q : ∀ (u₁ u₂ : M ⟶ CubeCat.zero) (_ : u₁ = u₂) (r₀ : S1Raw M),
        cast (congrArg S1Pre.fiber ‹u₁ = u₂›) (Quot.mk (S1Rel M) r₀) = Quot.mk (S1Rel M) r₀ := by
      rintro _ _ rfl _; rfl
    rw [hcast_q _ _ (cubeCat_toZero_eq _ _) r]
    have hcc : ∀ {α₁ β₁ α₂ β₂ : Type} (h₁ : α₁ = β₁) (h₂ : α₂ = β₂) (a₁ : α₁) (a₂ : α₂),
        HEq a₁ a₂ → HEq (cast h₁ a₁) (cast h₂ a₂) := by
      rintro _ _ _ _ rfl rfl _ _ ha; exact ha
    have hgen_fib : ∀ {N : CubeCat} (Q : DepFibFam.{0} (cubicalS1.pull (CubeCat.toZero N)))
        (f₁ f₂ : M ⟶ N) (_ : f₁ = f₂)
        (a₁ : cubicalS1.fam.fiber (f₁ ≫ CubeCat.toZero N))
        (a₂ : cubicalS1.fam.fiber (f₂ ≫ CubeCat.toZero N)),
        HEq a₁ a₂ → Q.fam.fiber f₁ a₁ = Q.fam.fiber f₂ a₂ := by
      rintro _ _ _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
    cases r with
    | base =>
      refine hcc
        (hgen_fib P ((g ≫ σ) ≫ 𝟙 K) (g ≫ σ) (Category.comp_id _) _ _ (by
          dsimp only [FibFam.pull, HSFam.pull]; rw [cubicalS1Base_restr]
          have hc : ∀ (u₁ u₂ : M ⟶ CubeCat.zero), u₁ = u₂ →
              HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
          exact hc _ _ (cubeCat_toZero_eq _ _)))
        (hgen_fib P₂ (g ≫ 𝟙 K') g (Category.comp_id _) _ _ (by
          dsimp only [FibFam.pull, HSFam.pull]; rw [cubicalS1Base_restr]
          have hc : ∀ (u₁ u₂ : M ⟶ CubeCat.zero), u₁ = u₂ →
              HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
          exact hc _ _ (cubeCat_toZero_eq _ _)))
        (P.fam.restr (g ≫ σ) (𝟙 K) b) (P₂.fam.restr g (𝟙 K') b') ?_
      refine (P.fam.restr_comp g σ (𝟙 K) cubicalS1Base b).trans ?_
      have hba : HEq (cubicalS1.fam.restr σ (𝟙 K ≫ CubeCat.toZero K) cubicalS1Base)
          (cubicalS1Base (f := 𝟙 K' ≫ CubeCat.toZero K')) := by
        rw [cubicalS1Base_restr]
        have hc : ∀ (u₁ u₂ : K' ⟶ CubeCat.zero), u₁ = u₂ →
            HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
        exact hc _ _ (cubeCat_toZero_eq _ _)
      have h1 : HEq (P.fam.restr g (σ ≫ 𝟙 K) (P.fam.restr σ (𝟙 K) b))
          (P.fam.restr g (𝟙 K' ≫ σ) (cast (by
            have hgen : ∀ (f₁ f₂ : K' ⟶ K) (_ : f₁ = f₂)
                (a₁ : cubicalS1.fam.fiber (f₁ ≫ CubeCat.toZero K))
                (a₂ : cubicalS1.fam.fiber (f₂ ≫ CubeCat.toZero K)),
                HEq a₁ a₂ → P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂ := by
              rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
            exact hgen (σ ≫ 𝟙 K) (𝟙 K' ≫ σ) (by rw [Category.comp_id, Category.id_comp]) _ _ HEq.rfl)
            (P.fam.restr σ (𝟙 K) b))) := by
        have haux : ∀ (f₁ f₂ : K' ⟶ K) (_ : f₁ = f₂)
            (a₁ : cubicalS1.fam.fiber (f₁ ≫ CubeCat.toZero K))
            (a₂ : cubicalS1.fam.fiber (f₂ ≫ CubeCat.toZero K)) (_ : HEq a₁ a₂)
            (y₁ : P.fam.fiber f₁ a₁) (y₂ : P.fam.fiber f₂ a₂) (_ : HEq y₁ y₂),
            HEq (P.fam.restr g f₁ y₁) (P.fam.restr g f₂ y₂) := by
          rintro _ _ rfl _ _ ha _ _ hy; cases eq_of_heq ha; cases eq_of_heq hy; rfl
        exact haux (σ ≫ 𝟙 K) (𝟙 K' ≫ σ) (by rw [Category.comp_id, Category.id_comp]) _ _ HEq.rfl _ _ (cast_heq _ _).symm
      exact h1.trans (hP_restr g (𝟙 K') _ _ hba _ b' ((cast_heq _ _).trans hb))
    | loop t =>
      refine hcc
        (hgen_fib P (CubeCat.pair (g ≫ σ) (dmToOne t) ≫ CubeCat.wk K) (g ≫ σ) (CubeCat.pair_fst ..) _ _ (by
          dsimp only [FibFam.pull, HSFam.pull]; rw [cubicalS1Loop_restr]
          have ht : FreeDM.subst (CubeCat.pair (g ≫ σ) (dmToOne t)) (CubeCat.snd K CubeCat.one 0) = t :=
            congrFun (CubeCat.pair_snd (g ≫ σ) (dmToOne t)) 0
          rw [ht]
          have hc : ∀ (u₁ u₂ : M ⟶ CubeCat.zero), u₁ = u₂ →
              HEq (cubicalS1Loop (f := u₁) t) (cubicalS1Loop (f := u₂) t) := by rintro _ _ rfl; rfl
          exact hc _ _ (cubeCat_toZero_eq _ _)))
        (hgen_fib P₂ (CubeCat.pair g (dmToOne t) ≫ CubeCat.wk K') g (CubeCat.pair_fst ..) _ _ (by
          dsimp only [FibFam.pull, HSFam.pull]; rw [cubicalS1Loop_restr]
          have ht : FreeDM.subst (CubeCat.pair g (dmToOne t)) (CubeCat.snd K' CubeCat.one 0) = t :=
            congrFun (CubeCat.pair_snd g (dmToOne t)) 0
          rw [ht]
          have hc : ∀ (u₁ u₂ : M ⟶ CubeCat.zero), u₁ = u₂ →
              HEq (cubicalS1Loop (f := u₁) t) (cubicalS1Loop (f := u₂) t) := by rintro _ _ rfl; rfl
          exact hc _ _ (cubeCat_toZero_eq _ _)))
        (P.fam.restr (CubeCat.pair (g ≫ σ) (dmToOne t)) (CubeCat.wk K) ℓ)
        (P₂.fam.restr (CubeCat.pair g (dmToOne t)) (CubeCat.wk K') ℓ') ?_
      have hpair : CubeCat.pair (g ≫ σ) (dmToOne t) = CubeCat.pair g (dmToOne t) ≫ cubeLift σ := by
        apply CubeCat.prod_hom_ext
        · dsimp only [cubeLift, CubeCat.wk]; rw [CubeCat.pair_fst, Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst]
        · dsimp only [cubeLift]; rw [CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]
      refine (P.fam.restr_heq_of_eq hpair (CubeCat.wk K) ℓ).trans ?_
      refine (P.fam.restr_comp (CubeCat.pair g (dmToOne t)) (cubeLift σ) (CubeCat.wk K) _ ℓ).trans ?_
      have hla : HEq (cubicalS1.fam.restr (cubeLift σ) (CubeCat.wk K ≫ CubeCat.toZero K)
            (cubicalS1Loop (CubeCat.snd K CubeCat.one 0)))
          (cubicalS1Loop (f := CubeCat.wk K' ≫ CubeCat.toZero K') (CubeCat.snd K' CubeCat.one 0)) := by
        rw [cubicalS1Loop_restr]
        have hs : FreeDM.subst (cubeLift σ) (CubeCat.snd K CubeCat.one 0) = CubeCat.snd K' CubeCat.one 0 :=
          congrFun (CubeCat.pair_snd (CubeCat.wk K' ≫ σ) (CubeCat.snd K' CubeCat.one)) 0
        rw [hs]
        have hc : ∀ (u₁ u₂ : CubeCat.prod K' CubeCat.one ⟶ CubeCat.zero), u₁ = u₂ →
            HEq (cubicalS1Loop (f := u₁) (CubeCat.snd K' CubeCat.one 0))
              (cubicalS1Loop (f := u₂) (CubeCat.snd K' CubeCat.one 0)) := by rintro _ _ rfl; rfl
        exact hc _ _ (cubeCat_toZero_eq _ _)
      have hwk_eq : cubeLift σ ≫ CubeCat.wk K = CubeCat.wk K' ≫ σ := by
        dsimp only [cubeLift, CubeCat.wk]; rw [CubeCat.pair_fst]
      let a_loop_wk : cubicalS1.fam.fiber ((CubeCat.wk K' ≫ σ) ≫ CubeCat.toZero K) :=
        cast (congrArg cubicalS1.fam.fiber (by rw [← Category.assoc, hwk_eq]))
          (cubicalS1.fam.restr (cubeLift σ) (CubeCat.wk K ≫ CubeCat.toZero K)
            (cubicalS1Loop (CubeCat.snd K CubeCat.one 0)))
      have h1 : HEq (P.fam.restr (CubeCat.pair g (dmToOne t)) (cubeLift σ ≫ CubeCat.wk K) (P.fam.restr (cubeLift σ) (CubeCat.wk K) ℓ))
          (P.fam.restr (CubeCat.pair g (dmToOne t)) (CubeCat.wk K' ≫ σ) (cast (by
            have hgen : ∀ (f₁ f₂ : CubeCat.prod K' CubeCat.one ⟶ K) (_ : f₁ = f₂)
                (a₁ : cubicalS1.fam.fiber (f₁ ≫ CubeCat.toZero K))
                (a₂ : cubicalS1.fam.fiber (f₂ ≫ CubeCat.toZero K)),
                HEq a₁ a₂ → P.fam.fiber f₁ a₁ = P.fam.fiber f₂ a₂ := by
              rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
            exact hgen (cubeLift σ ≫ CubeCat.wk K) (CubeCat.wk K' ≫ σ) hwk_eq _ a_loop_wk (cast_heq _ _).symm)
            (P.fam.restr (cubeLift σ) (CubeCat.wk K) ℓ))) := by
        have haux : ∀ (f₁ f₂ : CubeCat.prod K' CubeCat.one ⟶ K) (_ : f₁ = f₂)
            (a₁ : cubicalS1.fam.fiber (f₁ ≫ CubeCat.toZero K))
            (a₂ : cubicalS1.fam.fiber (f₂ ≫ CubeCat.toZero K)) (_ : HEq a₁ a₂)
            (y₁ : P.fam.fiber f₁ a₁) (y₂ : P.fam.fiber f₂ a₂) (_ : HEq y₁ y₂),
            HEq (P.fam.restr (CubeCat.pair g (dmToOne t)) f₁ y₁) (P.fam.restr (CubeCat.pair g (dmToOne t)) f₂ y₂) := by
          rintro _ _ rfl _ _ ha _ _ hy; cases eq_of_heq ha; cases eq_of_heq hy; rfl
        exact haux (cubeLift σ ≫ CubeCat.wk K) (CubeCat.wk K' ≫ σ) hwk_eq _ a_loop_wk (cast_heq _ _).symm _ _ (cast_heq _ _).symm
      exact h1.trans (hP_restr (CubeCat.pair g (dmToOne t)) (CubeCat.wk K') a_loop_wk _ ((cast_heq _ _).trans hla) _ ℓ' ((cast_heq _ _).trans hℓ))

/-! ## 2. Right-Endpoint Composition of a Line Section with a Vertical Path -/

section LineComposeRight

/-- The last coordinate `i` of `I × 1` as a `Fin (I × 1).dim`. -/
abbrev lastCoordIdx (I : CubeCat) : Fin (CubeCat.prod I CubeCat.one).dim :=
  ⟨I.dim, Nat.lt_succ_self I.dim⟩

/-- The last coordinate `i` of `I × 1` as a `FreeDM (I × 1).dim`. -/
abbrev lastCoord (I : CubeCat) : FreeDM (CubeCat.prod I CubeCat.one).dim :=
  FreeDM.var (lastCoordIdx I)

/-- The boundary `∂i = (i = 0) ∨ (i = 1)` of the last coordinate of `I × 1`. -/
abbrev boundaryFace (I : CubeCat) : Face (CubeCat.prod I CubeCat.one).dim :=
  Face.or (Face.eq0 (lastCoord I)) (Face.eq1 (lastCoord I))

/-- Helper: `Face.eq0 t` and `Face.eq1 t` are disjoint on any cube morphism `σ`. -/
theorem holds_eq0_eq1_false {n : ℕ} (t : FreeDM n) {K : CubeCat} (σ : K ⟶ CubeCat.mk n)
    (h0 : (Face.eq0 t).holds σ) (h1 : (Face.eq1 t).holds σ) : False :=
  FreeDM.bot_ne_top (((Face.holds_eq0_iff t σ).mp h0).symm.trans ((Face.holds_eq1_iff t σ).mp h1))

/-- Helper: if `(Face.eq1 (lastCoord I)).holds ρ`, then `ρ = (ρ ≫ wk I) ≫ face1 I`. -/
theorem eq_wk_face1_of_holds_eq1 {I K : CubeCat} (ρ : K ⟶ CubeCat.prod I CubeCat.one)
    (h1 : (Face.eq1 (lastCoord I)).holds ρ) :
    ρ = (ρ ≫ CubeCat.wk I) ≫ CubeCat.face1 I := by
  have h1' : ρ (lastCoordIdx I) = FreeDM.top := (Face.holds_eq1_iff (lastCoord I) ρ).mp h1
  apply CubeCat.prod_hom_ext
  · rw [Category.assoc]
    change ρ ≫ CubeCat.wk I = (ρ ≫ CubeCat.wk I) ≫ CubeCat.face1 I ≫ CubeCat.wk I
    rw [CubeCat.face1_wk, Category.comp_id]
  · funext k
    rcases k with ⟨k, hk⟩
    match k, hk with
    | 0, _ =>
      have hL : (ρ ≫ CubeCat.snd I CubeCat.one) ⟨0, Nat.zero_lt_one⟩ = ρ (lastCoordIdx I) := rfl
      have hR : (((ρ ≫ CubeCat.wk I) ≫ CubeCat.face1 I) ≫ CubeCat.snd I CubeCat.one) ⟨0, Nat.zero_lt_one⟩ = FreeDM.top := by
        dsimp only [CubeCat.face1]; rw [Category.assoc, CubeCat.pair_snd]; rfl
      exact hL.trans (h1'.trans hR.symm)

/-- Project `(I × 1) × 1` to `I × 1` by dropping the middle `i`-coordinate and keeping `(I, j)`. -/
def dropMid (I : CubeCat) :
    CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ CubeCat.prod I CubeCat.one :=
  CubeCat.pair
    (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I)
    (CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one)

theorem dropMid_comp_wk_face1 {I K : CubeCat}
    (σ : K ⟶ CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one)
    (hσ : (Face.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (Face.eq1 (lastCoord I))).holds σ) :
    (σ ≫ dropMid I) ≫ CubeCat.wk I ≫ CubeCat.face1 I =
      σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) := by
  have h1 : (Face.eq1 (lastCoord I)).holds (σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) :=
    (Face.holds_subst_iff (Face.eq1 (lastCoord I)) (CubeCat.wk (CubeCat.prod I CubeCat.one)) σ).mp hσ
  have hwk : (σ ≫ dropMid I) ≫ CubeCat.wk I = (σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) ≫ CubeCat.wk I := by
    dsimp only [dropMid, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_fst, Category.assoc]
  rw [← Category.assoc, hwk]
  exact (eq_wk_face1_of_holds_eq1 (σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) h1).symm

theorem face0_comp_dropMid (I : CubeCat) :
    CubeCat.face0 (CubeCat.prod I CubeCat.one) ≫ dropMid I = CubeCat.wk I ≫ CubeCat.face0 I := by
  apply CubeCat.prod_hom_ext
  · dsimp only [dropMid]
    rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.face0_wk, Category.id_comp, Category.assoc]
    change CubeCat.wk I = CubeCat.wk I ≫ CubeCat.face0 I ≫ CubeCat.wk I
    rw [CubeCat.face0_wk, Category.comp_id]
  · dsimp only [dropMid, CubeCat.face0]
    rw [Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]
    rfl

theorem face1_face1_comp_dropMid (I : CubeCat) :
    (CubeCat.face1 I ≫ CubeCat.face1 (CubeCat.prod I CubeCat.one)) ≫ dropMid I = CubeCat.face1 I := by
  apply CubeCat.prod_hom_ext
  · dsimp only [dropMid]
    rw [Category.assoc, Category.assoc, CubeCat.pair_fst, ← Category.assoc]
    change (CubeCat.face1 I ≫ (CubeCat.face1 (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one))) ≫ CubeCat.wk I = _
    rw [CubeCat.face1_wk, Category.comp_id]; rfl
  · dsimp only [dropMid, CubeCat.face1]
    rw [Category.assoc, Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd, CubeCat.pair_snd]
    rfl

theorem cubeLift_cubeLift_comp_dropMid {K I : CubeCat} (f : K ⟶ I) :
    cubeLift (cubeLift f) ≫ dropMid I = dropMid K ≫ cubeLift f := by
  apply CubeCat.prod_hom_ext
  · dsimp only [dropMid, cubeLift, CubeCat.wk]
    rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst,
        Category.assoc, CubeCat.pair_fst, Category.assoc, CubeCat.pair_fst,
        ← Category.assoc]
    change ((CubeCat.prod K CubeCat.one).fst CubeCat.one ≫ K.fst CubeCat.one) ≫ f =
      (CubeCat.pair _ _ ≫ K.fst CubeCat.one) ≫ f
    rw [CubeCat.pair_fst]
  · dsimp only [dropMid, cubeLift]
    rw [Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]

/-- Compose a line section `s : M.fam.fiber (𝟙 (I × 1))` with a vertical path
    `q : M.fam.fiber (CubeCat.wk I ≫ CubeCat.face1 I)` at `i = 1` (with `q|_{j=0} ≍ s|_{i=1}`),
    producing a new line section `ℓ : M.fam.fiber (𝟙 (I × 1))` with `ℓ|_{i=0} ≍ s|_{i=0}`
    and `ℓ|_{i=1} ≍ q|_{j=1}`. -/
def lineComposeRight {I : CubeCat} (M : FibFam.{0} (CubeCat.prod I CubeCat.one))
    (s : M.fam.fiber (𝟙 (CubeCat.prod I CubeCat.one)))
    (q : M.fam.fiber (CubeCat.wk I ≫ CubeCat.face1 I))
    (hq0 : HEq (M.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ CubeCat.face1 I) q)
      (M.fam.restr (CubeCat.face1 I) (𝟙 (CubeCat.prod I CubeCat.one)) s)) :
    M.fam.fiber (𝟙 (CubeCat.prod I CubeCat.one)) :=
  let φ₀ := Face.eq0 (lastCoord I)
  let φ₁ := Face.eq1 (lastCoord I)
  let u₀ : Tube M.fam (CubeCat.wk (CubeCat.prod I CubeCat.one)) φ₀ :=
    { val := fun {K} σ _ =>
        M.fam.restr (σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) (𝟙 (CubeCat.prod I CubeCat.one)) s
      nat := fun {L K} τ σ _ => by
        apply eq_of_heq
        refine (heq_of_eq (M.fam.restr_comp τ (σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) _ s).symm).trans ?_
        exact M.fam.restr_heq_of_eq (Category.assoc ..).symm _ s }
  let u₁ : Tube M.fam (CubeCat.wk (CubeCat.prod I CubeCat.one)) φ₁ :=
    { val := fun {K} σ hσ =>
        cast (congrArg M.fam.fiber (dropMid_comp_wk_face1 σ hσ))
          (M.fam.restr (σ ≫ dropMid I) (CubeCat.wk I ≫ CubeCat.face1 I) q)
      nat := fun {L K} τ σ hσ => by
        apply eq_of_heq
        have hcast : ∀ (g₁ g₂ : K ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂) (y : M.fam.fiber g₁),
            HEq (M.fam.restr τ g₂ (cast (congrArg M.fam.fiber hg) y)) (M.fam.restr τ g₁ y) := by
          rintro _ _ rfl _; rfl
        refine (hcast _ _ (dropMid_comp_wk_face1 σ hσ) _).trans ?_
        refine (heq_of_eq (M.fam.restr_comp τ (σ ≫ dropMid I) _ q).symm).trans ?_
        exact (M.fam.restr_heq_of_eq (Category.assoc τ σ (dropMid I)).symm _ q).trans (cast_heq _ _).symm }
  let hcompat : ∀ {K : CubeCat} (σ : K ⟶ CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one)
      (h0 : (Face.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) φ₀).holds σ)
      (h1 : (Face.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) φ₁).holds σ),
      u₀.val σ h0 = u₁.val σ h1 := fun σ h0 h1 =>
    False.elim (holds_eq0_eq1_false (lastCoord I) (σ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one))
      ((Face.holds_subst_iff φ₀ _ σ).mp h0) ((Face.holds_subst_iff φ₁ _ σ).mp h1))
  let u : Tube M.fam (CubeCat.wk (CubeCat.prod I CubeCat.one)) (boundaryFace I) :=
    PartialElem.union u₀ u₁ hcompat
  let b₀ : M.fam.fiber (CubeCat.face0 (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) :=
    cast (congrArg M.fam.fiber (CubeCat.face0_wk (CubeCat.prod I CubeCat.one)).symm) s
  have hagree : ∀ {K : CubeCat} (σ : K ⟶ CubeCat.prod I CubeCat.one) (hσ : (boundaryFace I).holds σ),
      M.fam.restr σ (CubeCat.face0 (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) b₀ =
        u.at0.val σ hσ := by
    intro K σ hσ
    rcases (Face.holds_or_iff φ₀ φ₁ σ).mp hσ with h0 | h1
    · have h0' : (Face.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) φ₀).holds
          (σ ≫ CubeCat.face0 (CubeCat.prod I CubeCat.one)) :=
        (Face.holds_subst_iff φ₀ _ _).mpr (by rw [Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact h0)
      rw [Tube.at0, PartialElem.union_left u₀ u₁ hcompat _ h0']
      apply eq_of_heq
      have hcast : ∀ (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂)
          (y : M.fam.fiber g₁), HEq (M.fam.restr σ g₂ (cast (congrArg M.fam.fiber hg) y)) (M.fam.restr σ g₁ y) := by
        rintro _ _ rfl _; rfl
      refine (hcast _ _ (CubeCat.face0_wk (CubeCat.prod I CubeCat.one)).symm s).trans ?_
      exact M.fam.restr_heq_of_eq (by rw [Category.assoc, CubeCat.face0_wk, Category.comp_id]) _ s
    · have h1' : (Face.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) φ₁).holds
          (σ ≫ CubeCat.face0 (CubeCat.prod I CubeCat.one)) :=
        (Face.holds_subst_iff φ₁ _ _).mpr (by rw [Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact h1)
      rw [Tube.at0, PartialElem.union_right u₀ u₁ hcompat _ h1']
      apply eq_of_heq
      have hcast : ∀ (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂)
          (y : M.fam.fiber g₁), HEq (M.fam.restr σ g₂ (cast (congrArg M.fam.fiber hg) y)) (M.fam.restr σ g₁ y) := by
        rintro _ _ rfl _; rfl
      refine (hcast _ _ (CubeCat.face0_wk (CubeCat.prod I CubeCat.one)).symm s).trans ?_
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have hσ_eq : σ = (σ ≫ CubeCat.wk I) ≫ CubeCat.face1 I := eq_wk_face1_of_holds_eq1 σ h1
      refine (M.fam.restr_heq_of_eq hσ_eq _ s).trans ?_
      refine (heq_of_eq (M.fam.restr_comp (σ ≫ CubeCat.wk I) (CubeCat.face1 I) _ s)).trans ?_
      have hrestr_heq : ∀ (g₁ g₂ : I ⟶ CubeCat.prod I CubeCat.one) (_ : g₁ = g₂)
          (y₁ : M.fam.fiber g₁) (y₂ : M.fam.fiber g₂) (_ : HEq y₁ y₂),
          HEq (M.fam.restr (σ ≫ CubeCat.wk I) g₁ y₁) (M.fam.restr (σ ≫ CubeCat.wk I) g₂ y₂) := by
        rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
      refine (hrestr_heq _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp, Category.comp_id])
        _ _ hq0.symm).trans ?_
      refine (heq_of_eq (M.fam.restr_comp (σ ≫ CubeCat.wk I) (CubeCat.face0 I) _ q).symm).trans ?_
      exact M.fam.restr_heq_of_eq ((Category.assoc σ (CubeCat.face0 (CubeCat.prod I CubeCat.one)) (dropMid I)).trans
        (congrArg (σ ≫ ·) (face0_comp_dropMid I))).symm _ q
  cast (congrArg M.fam.fiber (CubeCat.face1_wk (CubeCat.prod I CubeCat.one)))
    (M.comp.comp (CubeCat.wk (CubeCat.prod I CubeCat.one)) (boundaryFace I) u b₀ hagree)

/-- At `i = 0`, `lineComposeRight M s q hq0` restricts strictly to `s|_{i=0}`. -/
theorem lineComposeRight_face0 {I : CubeCat} (M : FibFam.{0} (CubeCat.prod I CubeCat.one))
    (s : M.fam.fiber (𝟙 (CubeCat.prod I CubeCat.one)))
    (q : M.fam.fiber (CubeCat.wk I ≫ CubeCat.face1 I))
    (hq0 : HEq (M.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ CubeCat.face1 I) q)
      (M.fam.restr (CubeCat.face1 I) (𝟙 (CubeCat.prod I CubeCat.one)) s)) :
    HEq (M.fam.restr (CubeCat.face0 I) (𝟙 (CubeCat.prod I CubeCat.one)) (lineComposeRight M s q hq0))
      (M.fam.restr (CubeCat.face0 I) (𝟙 (CubeCat.prod I CubeCat.one)) s) := by
  dsimp only [lineComposeRight]
  have hcast : ∀ (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂)
      (y : M.fam.fiber g₁),
      HEq (M.fam.restr (CubeCat.face0 I) g₂ (cast (congrArg M.fam.fiber hg) y))
        (M.fam.restr (CubeCat.face0 I) g₁ y) := by rintro _ _ rfl _; rfl
  refine (hcast _ _ (CubeCat.face1_wk (CubeCat.prod I CubeCat.one)) _).trans ?_
  have h0 : (Face.eq0 (lastCoord I)).holds (CubeCat.face0 I) :=
    (Face.holds_eq0_iff (lastCoord I) (CubeCat.face0 I)).mpr
      (congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0)
  have hbd : (boundaryFace I).holds (CubeCat.face0 I) :=
    (Face.holds_or_iff _ _ _).mpr (Or.inl h0)
  refine (heq_of_eq (M.comp.comp_face _ _ _ _ _ (CubeCat.face0 I) hbd)).trans ?_
  have h0' : (Face.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (Face.eq0 (lastCoord I))).holds
      (CubeCat.face0 I ≫ CubeCat.face1 (CubeCat.prod I CubeCat.one)) :=
    (Face.holds_subst_iff _ _ _).mpr (by rw [Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact h0)
  refine (heq_of_eq (by dsimp only [Tube.at1]; exact PartialElem.union_left _ _ _ _ h0')).trans ?_
  exact M.fam.restr_heq_of_eq (by rw [Category.assoc, CubeCat.face1_wk, Category.comp_id]) _ s

/-- At `i = 1`, `lineComposeRight M s q hq0` restricts strictly to `q|_{j=1}`. -/
theorem lineComposeRight_face1 {I : CubeCat} (M : FibFam.{0} (CubeCat.prod I CubeCat.one))
    (s : M.fam.fiber (𝟙 (CubeCat.prod I CubeCat.one)))
    (q : M.fam.fiber (CubeCat.wk I ≫ CubeCat.face1 I))
    (hq0 : HEq (M.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ CubeCat.face1 I) q)
      (M.fam.restr (CubeCat.face1 I) (𝟙 (CubeCat.prod I CubeCat.one)) s)) :
    HEq (M.fam.restr (CubeCat.face1 I) (𝟙 (CubeCat.prod I CubeCat.one)) (lineComposeRight M s q hq0))
      (M.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ CubeCat.face1 I) q) := by
  dsimp only [lineComposeRight]
  have hcast : ∀ (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂)
      (y : M.fam.fiber g₁),
      HEq (M.fam.restr (CubeCat.face1 I) g₂ (cast (congrArg M.fam.fiber hg) y))
        (M.fam.restr (CubeCat.face1 I) g₁ y) := by rintro _ _ rfl _; rfl
  refine (hcast _ _ (CubeCat.face1_wk (CubeCat.prod I CubeCat.one)) _).trans ?_
  have h1 : (Face.eq1 (lastCoord I)).holds (CubeCat.face1 I) :=
    (Face.holds_eq1_iff (lastCoord I) (CubeCat.face1 I)).mpr
      (congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0)
  have hbd : (boundaryFace I).holds (CubeCat.face1 I) :=
    (Face.holds_or_iff _ _ _).mpr (Or.inr h1)
  refine (heq_of_eq (M.comp.comp_face _ _ _ _ _ (CubeCat.face1 I) hbd)).trans ?_
  have h1' : (Face.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (Face.eq1 (lastCoord I))).holds
      (CubeCat.face1 I ≫ CubeCat.face1 (CubeCat.prod I CubeCat.one)) :=
    (Face.holds_subst_iff _ _ _).mpr (by rw [Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact h1)
  refine (heq_of_eq (by dsimp only [Tube.at1]; exact PartialElem.union_right _ _ _ _ h1')).trans ?_
  refine (cast_heq _ _).trans ?_
  exact M.fam.restr_heq_of_eq (face1_face1_comp_dropMid I) _ q

/-- Strict naturality of `lineComposeRight` under cube morphisms `f : K ⟶ I`. -/
theorem lineComposeRight_natural {K I : CubeCat} (f : K ⟶ I)
    (M : FibFam.{0} (CubeCat.prod I CubeCat.one))
    (s : M.fam.fiber (𝟙 (CubeCat.prod I CubeCat.one)))
    (q : M.fam.fiber (CubeCat.wk I ≫ CubeCat.face1 I))
    (hq0 : HEq (M.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ CubeCat.face1 I) q)
      (M.fam.restr (CubeCat.face1 I) (𝟙 (CubeCat.prod I CubeCat.one)) s))
    (M' : FibFam.{0} (CubeCat.prod K CubeCat.one))
    (hM' : M' = M.pull (cubeLift f))
    (s' : M'.fam.fiber (𝟙 (CubeCat.prod K CubeCat.one)))
    (hs' : HEq s' (M.fam.restr (cubeLift f) (𝟙 (CubeCat.prod I CubeCat.one)) s))
    (q' : M'.fam.fiber (CubeCat.wk K ≫ CubeCat.face1 K))
    (hq' : HEq q' (M.fam.restr (cubeLift f) (CubeCat.wk I ≫ CubeCat.face1 I) q))
    (hq0' : HEq (M'.fam.restr (CubeCat.face0 K) (CubeCat.wk K ≫ CubeCat.face1 K) q')
      (M'.fam.restr (CubeCat.face1 K) (𝟙 (CubeCat.prod K CubeCat.one)) s')) :
    HEq (lineComposeRight M' s' q' hq0')
      (M.fam.restr (cubeLift f) (𝟙 (CubeCat.prod I CubeCat.one)) (lineComposeRight M s q hq0)) := by
  subst hM'
  dsimp only [lineComposeRight]
  refine (cast_heq _ _).trans ?_
  have hcast : ∀ (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂)
      (y : M.fam.fiber g₁),
      HEq (M.fam.restr (cubeLift f) g₂ (cast (congrArg M.fam.fiber hg) y))
        (M.fam.restr (cubeLift f) g₁ y) := by rintro _ _ rfl _; rfl
  refine (?_ : HEq _ _).trans (hcast _ _ (CubeCat.face1_wk (CubeCat.prod I CubeCat.one)) _).symm
  refine (?_ : HEq _ _).trans (M.comp.comp_natural (cubeLift f) (CubeCat.wk (CubeCat.prod I CubeCat.one)) (boundaryFace I) _ _ _).symm
  have hlast : (cubeLift f) (lastCoordIdx I) = FreeDM.var (lastCoordIdx K) :=
    congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one)) 0
  have hl0 : Face.subst (cubeLift f) (Face.eq0 (lastCoord I)) = Face.eq0 (lastCoord K) := by
    ext ρ; dsimp only [Face.subst, Face.eq0, lastCoord]
    rw [K3.eval_var, hlast]
  have hl1 : Face.subst (cubeLift f) (Face.eq1 (lastCoord I)) = Face.eq1 (lastCoord K) := by
    ext ρ; dsimp only [Face.subst, Face.eq1, lastCoord]
    rw [K3.eval_var, hlast]
  have hbd_subst : Face.subst (cubeLift f) (boundaryFace I) = boundaryFace K := by
    ext ρ
    have h0 := congrFun (congrArg Subtype.val hl0) ρ
    have h1 := congrFun (congrArg Subtype.val hl1) ρ
    exact congrArg₂ Bool.or h0 h1
  dsimp only [FibFam.pull, CompStruct.pull]
  have hcomp_eq : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ CubeCat.prod I CubeCat.one)
      (_ : g₁ = g₂) (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (_ : φ₁ = φ₂)
      (t₁ : Tube M.fam g₁ φ₁) (t₂ : Tube M.fam g₂ φ₂)
      (_ : ∀ {L} (σ : L ⟶ CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one) (h₁ : (Face.subst (CubeCat.wk _) φ₁).holds σ)
        (h₂ : (Face.subst (CubeCat.wk _) φ₂).holds σ), HEq (t₁.val σ h₁) (t₂.val σ h₂))
      (b₁ : M.fam.fiber (CubeCat.face0 _ ≫ g₁)) (b₂ : M.fam.fiber (CubeCat.face0 _ ≫ g₂))
      (_ : HEq b₁ b₂) ha₁ ha₂,
      HEq (M.comp.comp g₁ φ₁ t₁ b₁ ha₁) (M.comp.comp g₂ φ₂ t₂ b₂ ha₂) := by
    rintro _ _ rfl _ _ rfl t₁ t₂ ht b₁ b₂ hb _ _
    have ht' : t₁ = t₂ := PartialElem.ext fun σ hσ => eq_of_heq (ht σ hσ hσ)
    cases ht'; cases eq_of_heq hb; rfl
  have hwk_eq : CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ cubeLift f =
      cubeLift (cubeLift f) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) := by
    dsimp only [cubeLift, CubeCat.wk]; rw [CubeCat.pair_fst]
  refine hcomp_eq _ _ hwk_eq (boundaryFace K) (Face.subst (cubeLift f) (boundaryFace I)) hbd_subst.symm _ _ ?_ _ _ ?_ _ _
  · intro L σ hσK hσI
    have hσK' := (Face.holds_subst_iff (boundaryFace K) _ σ).mp hσK
    rcases (Face.holds_or_iff _ _ _).mp hσK' with h0 | h1
    · have h0K : (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) (Face.eq0 (lastCoord K))).holds σ :=
        (Face.holds_subst_iff _ _ σ).mpr h0
      have h0I : (Face.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (Face.eq0 (lastCoord I))).holds
          (σ ≫ cubeLift (cubeLift f)) := by
        rw [Face.holds_subst_iff, Category.assoc, ← hwk_eq, ← Category.assoc]
        exact (Face.holds_subst_iff (Face.eq0 (lastCoord I)) (cubeLift f) _).mp (hl0.symm ▸ h0)
      refine (heq_of_eq (PartialElem.union_left _ _
        (fun τ h0 h1 => False.elim (holds_eq0_eq1_false (lastCoord K) (τ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one))
          ((Face.holds_subst_iff _ _ τ).mp h0) ((Face.holds_subst_iff _ _ τ).mp h1))) _ h0K)).trans ?_
      dsimp only [Tube.pull]
      refine (?_ : HEq _ _).trans (heq_of_eq (PartialElem.union_left _ _
        (fun τ h0 h1 => False.elim (holds_eq0_eq1_false (lastCoord I) (τ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one))
          ((Face.holds_subst_iff _ _ τ).mp h0) ((Face.holds_subst_iff _ _ τ).mp h1))) _ h0I)).symm
      dsimp only [HSFam.pull]
      have hrestr_heq : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (_ : g₁ = g₂)
          (y₁ : M.fam.fiber g₁) (y₂ : M.fam.fiber g₂) (_ : HEq y₁ y₂),
          HEq (M.fam.restr (σ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one)) g₁ y₁)
            (M.fam.restr (σ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one)) g₂ y₂) := by
        rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
      refine (hrestr_heq _ _ (Category.id_comp (cubeLift f)) s' _ hs').trans ?_
      refine (heq_of_eq (M.fam.restr_comp (σ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one)) (cubeLift f) _ s).symm).trans ?_
      exact M.fam.restr_heq_of_eq (by rw [Category.assoc, hwk_eq, ← Category.assoc]) _ s
    · have h1K : (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) (Face.eq1 (lastCoord K))).holds σ :=
        (Face.holds_subst_iff _ _ σ).mpr h1
      have h1I : (Face.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (Face.eq1 (lastCoord I))).holds
          (σ ≫ cubeLift (cubeLift f)) := by
        rw [Face.holds_subst_iff, Category.assoc, ← hwk_eq, ← Category.assoc]
        exact (Face.holds_subst_iff (Face.eq1 (lastCoord I)) (cubeLift f) _).mp (hl1.symm ▸ h1)
      refine (heq_of_eq (PartialElem.union_right _ _
        (fun τ h0 h1 => False.elim (holds_eq0_eq1_false (lastCoord K) (τ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one))
          ((Face.holds_subst_iff _ _ τ).mp h0) ((Face.holds_subst_iff _ _ τ).mp h1))) _ h1K)).trans ?_
      dsimp only [Tube.pull]
      refine (?_ : HEq _ _).trans (heq_of_eq (PartialElem.union_right _ _
        (fun τ h0 h1 => False.elim (holds_eq0_eq1_false (lastCoord I) (τ ≫ CubeCat.wk (CubeCat.prod I CubeCat.one))
          ((Face.holds_subst_iff _ _ τ).mp h0) ((Face.holds_subst_iff _ _ τ).mp h1))) _ h1I)).symm
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      dsimp only [HSFam.pull]
      have hwk_f1 : (CubeCat.wk K ≫ CubeCat.face1 K) ≫ cubeLift f = cubeLift f ≫ CubeCat.wk I ≫ CubeCat.face1 I := by
        apply CubeCat.prod_hom_ext
        · dsimp only [cubeLift]
          rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, Category.assoc (CubeCat.wk K)]
          change (CubeCat.wk K ≫ CubeCat.face1 K ≫ CubeCat.wk K) ≫ f =
            ((CubeCat.pair (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one) ≫ CubeCat.wk I) ≫ CubeCat.face1 I ≫ CubeCat.wk I)
          rw [CubeCat.face1_wk, Category.comp_id, CubeCat.face1_wk, Category.comp_id]
          exact (CubeCat.pair_fst (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one)).symm
        · dsimp only [cubeLift, CubeCat.face1]
          rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd, Category.assoc, Category.assoc, CubeCat.pair_snd]
          rfl
      have hrestr_heq : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (_ : g₁ = g₂)
          (y₁ : M.fam.fiber g₁) (y₂ : M.fam.fiber g₂) (_ : HEq y₁ y₂),
          HEq (M.fam.restr (σ ≫ dropMid K) g₁ y₁) (M.fam.restr (σ ≫ dropMid K) g₂ y₂) := by
        rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
      refine (hrestr_heq _ _ hwk_f1 q' _ hq').trans ?_
      refine (heq_of_eq (M.fam.restr_comp (σ ≫ dropMid K) (cubeLift f) _ q).symm).trans ?_
      exact M.fam.restr_heq_of_eq (by rw [Category.assoc, ← cubeLift_cubeLift_comp_dropMid f, ← Category.assoc]) _ q
  · refine (cast_heq _ _).trans (hs'.trans ?_)
    have hcast' : ∀ (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂)
        (y : M.fam.fiber g₁),
        HEq (M.fam.restr (cubeLift f) g₂ (cast (congrArg M.fam.fiber hg) y))
          (M.fam.restr (cubeLift f) g₁ y) := by rintro _ _ rfl _; rfl
    exact (hcast' _ _ (CubeCat.face0_wk (CubeCat.prod I CubeCat.one)).symm s).symm.trans (cast_heq _ _).symm

end LineComposeRight

end

end Cubical
