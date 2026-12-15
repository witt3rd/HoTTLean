module

public import HoTTLean.Cubical.CubicalPushout
public import HoTTLean.Cubical.CubicalSuspension
public import HoTTLean.Cubical.Equiv

/-!
# Cubical Equivalence `pushoutSusp A ≃ cubicalSusp A` & $\Sigma S^1 \simeq S^2$

Constructs a genuine CCHM cubical equivalence `suspPushoutEquiv A : CubicalEquiv (pushoutSusp A) (cubicalSusp A)`
between the homotopy pushout `1 ← A → 1` (`pushoutSusp A`) and the cubical suspension (`cubicalSusp A`),
specialized to `pushoutS2EquivS2 : CubicalEquiv (pushoutSusp cubicalS1.fam) cubicalS2` ($\Sigma S^1 \simeq S^2$):

1. Strict presheaf isomorphism `pushoutPreToSuspPre` / `suspPreToPushoutPre` between
   `PushoutPre (toUnitFamMap A) (toUnitFamMap A)` and `SuspPre A`.
2. Strict Kan-fibrant isomorphism `pushoutSuspToSuspFam` / `suspToPushoutSuspFam` between
   `pushoutSusp A` and `cubicalSusp A` via `fibReplRec` with:
   - strict β-rules on `inl`, `inr`, `glue` and `north`, `south`, `merid`,
   - strict round-trip identities `suspToPushoutSusp_pushoutSuspToSusp` and
     `pushoutSuspToSusp_suspToPushoutSusp`.
3. Generic `cubicalEquivOfStrictIso` lifting any strict `HSFam` isomorphism between `FibFam`s
   to a genuine CCHM `CubicalEquiv` (contractible fibers with `extend`, `extend_face`, `extend_natural`),
   instantiated to `suspPushoutEquiv A` and `pushoutS2EquivS2`.

Zero `sorry`, zero custom axioms.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Cubical

@[expose] public section

universe u

/-! ## 1. Strict Presheaf Isomorphism `PushoutPre (1 ← A → 1) ≅ SuspPre A` -/

/-- Forward raw map `PushoutRaw (1 ← A → 1) J → SuspRaw A J`. -/
def pushoutRawToSuspRaw (A : HSFam.{0} CubeCat.zero) (J : CubeCat) :
    PushoutRaw (toUnitFamMap A) (toUnitFamMap A) J → SuspRaw A J
  | .inl _ => .north
  | .inr _ => .south
  | .glue a t => .merid a t

/-- Inverse raw map `SuspRaw A J → PushoutRaw (1 ← A → 1) J`. -/
def suspRawToPushoutRaw (A : HSFam.{0} CubeCat.zero) (J : CubeCat) :
    SuspRaw A J → PushoutRaw (toUnitFamMap A) (toUnitFamMap A) J
  | .north => .inl PUnit.unit
  | .south => .inr PUnit.unit
  | .merid a t => .glue a t

/-- Forward presheaf map `PushoutPre (1 ← A → 1) → SuspPre A`. -/
def pushoutPreToSuspPre (A : HSFam.{0} CubeCat.zero) :
    FamMap (PushoutPre (toUnitFamMap A) (toUnitFamMap A)) (SuspPre A) where
  map {J} _ := Quot.lift (fun r => Quot.mk (SuspRel A J) (pushoutRawToSuspRaw A J r)) (by
    intro x y h
    cases h with
    | glue_bot a => exact Quot.sound (SuspRel.merid_bot a)
    | glue_top a => exact Quot.sound (SuspRel.merid_top a))
  map_restr {K J} σ _ x := by
    induction x using Quot.ind with
    | _ r => cases r <;> rfl

/-- Inverse presheaf map `SuspPre A → PushoutPre (1 ← A → 1)`. -/
def suspPreToPushoutPre (A : HSFam.{0} CubeCat.zero) :
    FamMap (SuspPre A) (PushoutPre (toUnitFamMap A) (toUnitFamMap A)) where
  map {J} _ := Quot.lift (fun r => Quot.mk (PushoutRel (toUnitFamMap A) (toUnitFamMap A) J) (suspRawToPushoutRaw A J r)) (by
    intro x y h
    cases h with
    | merid_bot a => exact Quot.sound (PushoutRel.glue_bot a)
    | merid_top a => exact Quot.sound (PushoutRel.glue_top a))
  map_restr {K J} σ _ x := by
    induction x using Quot.ind with
    | _ r => cases r <;> rfl

theorem suspPreToPushoutPre_comp (A : HSFam.{0} CubeCat.zero) {J : CubeCat} (f : J ⟶ CubeCat.zero)
    (x : (PushoutPre (toUnitFamMap A) (toUnitFamMap A)).fiber f) :
    (suspPreToPushoutPre A).map f ((pushoutPreToSuspPre A).map f x) = x := by
  induction x using Quot.ind with
  | _ r => cases r <;> rfl

theorem pushoutPreToSuspPre_comp (A : HSFam.{0} CubeCat.zero) {J : CubeCat} (f : J ⟶ CubeCat.zero)
    (y : (SuspPre A).fiber f) :
    (pushoutPreToSuspPre A).map f ((suspPreToPushoutPre A).map f y) = y := by
  induction y using Quot.ind with
  | _ r => cases r <;> rfl

/-! ## 2. Functoriality of `fibReplFam` & Strict Isomorphism `pushoutSusp A ≅ cubicalSusp A` -/

/-- Functorial action of `fibReplFam` on any `FamMap X Y` over `I`. -/
def fibReplMap {I : CubeCat} {X Y : HSFam.{0} I} (m : FamMap X Y) :
    FamMap (fibReplFam X).fam (fibReplFam Y).fam where
  map {J} f := fibReplRec X (fibReplFam Y)
    (fun g x => fibReplEta Y g (m.map g x))
    (fun σ g x => by rw [fibReplEta_restr, m.map_restr]) f
  map_restr {K J} σ f a := fibReplRec_restr X (fibReplFam Y) _ _ σ f a

theorem fibReplMap_eta {I : CubeCat} {X Y : HSFam.{0} I} (m : FamMap X Y)
    {J : CubeCat} (f : J ⟶ I) (x : X.fiber f) :
    (fibReplMap m).map f (fibReplEta X f x) = fibReplEta Y f (m.map f x) :=
  rfl

theorem fibReplMap_comp_hcomp {I : CubeCat} {X Y : HSFam.{0} I} (m : FamMap X Y)
    {J : CubeCat} (g : CubeCat.prod J CubeCat.one ⟶ I) (φ : Face J.dim)
    (u₁ : Tube (fibReplFam X).fam g φ) (b₁ : (fibReplFam X).fam.fiber (CubeCat.face0 J ≫ g)) (h₁)
    (u₂ : Tube (fibReplFam Y).fam g φ) (b₂ : (fibReplFam Y).fam.fiber (CubeCat.face0 J ≫ g)) (h₂)
    (hu : ∀ {K : CubeCat} (σ : K ⟶ CubeCat.prod J CubeCat.one) (hσ),
      (fibReplMap m).map (σ ≫ g) (u₁.val σ hσ) = u₂.val σ hσ)
    (hb : (fibReplMap m).map (CubeCat.face0 J ≫ g) b₁ = b₂) :
    (fibReplMap m).map (CubeCat.face1 J ≫ g) ((fibReplFam X).comp.comp g φ u₁ b₁ h₁) =
      (fibReplFam Y).comp.comp g φ u₂ b₂ h₂ := by
  let h := (fibReplSeq X).liftOpenBox g φ u₁ b₁ h₁
  let N := h.choose
  let uN := h.choose_spec.choose
  let aN := h.choose_spec.choose_spec.choose
  let huN := h.choose_spec.choose_spec.choose_spec.1
  let haN := h.choose_spec.choose_spec.choose_spec.2.1
  let R := recStage X (fibReplFam Y) (fun g x => fibReplEta Y g (m.map g x))
    (fun σ g x => by rw [fibReplEta_restr, m.map_restr]) N
  have heq : (fibReplMap m).map (CubeCat.face1 J ≫ g) ((fibReplFam X).comp.comp g φ u₁ b₁ h₁) =
      (fibReplFam Y).comp.comp g φ (mapTube R.fn R.nat uN) (R.fn (CubeCat.face0 J ≫ g) aN)
        (fun {K} σ hσ => by rw [R.nat]; erw [h.choose_spec.choose_spec.choose_spec.2.2 σ hσ]; rfl) := rfl
  rw [heq]
  have hcomp_cong : ∀ (t₁ t₂ : Tube (fibReplFam Y).fam g φ) (_ : t₁ = t₂)
      (c₁ c₂ : (fibReplFam Y).fam.fiber (CubeCat.face0 J ≫ g)) (_ : c₁ = c₂) ha₁ ha₂,
      (fibReplFam Y).comp.comp g φ t₁ c₁ ha₁ = (fibReplFam Y).comp.comp g φ t₂ c₂ ha₂ := by
    rintro _ _ rfl _ _ rfl _ _; rfl
  refine hcomp_cong _ _ (PartialElem.ext fun {K} σ hσ => ?_) _ _ ?_ _ h₂
  · dsimp only [mapTube]
    have hspec : (fibReplSeq X).incl N (σ ≫ g) (uN.val σ hσ) = u₁.val σ hσ :=
      congrArg (fun t : PartialElem _ _ _ => t.val σ hσ) huN
    change (fibReplMap m).map (σ ≫ g) ((fibReplSeq X).incl N (σ ≫ g) (uN.val σ hσ)) = u₂.val σ hσ
    rw [hspec]; exact hu σ hσ
  · change (fibReplMap m).map (CubeCat.face0 J ≫ g) ((fibReplSeq X).incl N (CubeCat.face0 J ≫ g) aN) = b₂
    rw [haN]; exact hb

theorem fibReplMap_comp {I : CubeCat} {X Y Z : HSFam.{0} I} (m₁ : FamMap X Y) (m₂ : FamMap Y Z)
    {J : CubeCat} (f : J ⟶ I) (a : (fibReplFam X).fam.fiber f) :
    (fibReplMap m₂).map f ((fibReplMap m₁).map f a) =
      (fibReplMap (FamMap.comp m₁ m₂)).map f a :=
  fibReplRec_map X (fibReplFam Y) (fibReplFam Z)
    (fun g x => fibReplEta Y g (m₁.map g x))
    (fun σ g x => by rw [fibReplEta_restr, m₁.map_restr])
    (fun g x => fibReplEta Z g (m₂.map g (m₁.map g x)))
    (fun σ g x => by rw [fibReplEta_restr, m₂.map_restr, m₁.map_restr])
    (fun g y => (fibReplMap m₂).map g y)
    (fun g x => fibReplMap_eta m₂ g (m₁.map g x))
    (fun g φ u₁ b₁ h₁ u₂ b₂ h₂ hu hb => fibReplMap_comp_hcomp m₂ g φ u₁ b₁ h₁ u₂ b₂ h₂ hu hb)
    f a

theorem fibReplMap_id {I : CubeCat} (X : HSFam.{0} I)
    {J : CubeCat} (f : J ⟶ I) (a : (fibReplFam X).fam.fiber f) :
    (fibReplMap (FamMap.id X)).map f a = a := by
  induction a using Quot.ind with
  | _ p =>
    rcases p with ⟨n, x⟩
    change (recStage X (fibReplFam X) (fun g x => fibReplEta X g x) (fun σ g x => fibReplEta_restr X σ g x) n).fn f x =
      (fibReplSeq X).incl n f x
    induction n generalizing J with
    | zero => rfl
    | succ n ih =>
      induction x using Quot.ind with
      | _ r =>
        cases r with
        | incl x => exact (ih f x).trans ((fibReplSeq X).incl_step n f x).symm
        | hcomp g hg φ u a₀ hagree =>
          cases hg
          dsimp only [recStage, recStageSucc]
          refine .trans ?_ (fibReplComp_incl X n g φ u a₀ hagree)
          have hcomp_cong : ∀ (t₁ t₂ : Tube (fibReplFam X).fam g φ) (_ : t₁ = t₂)
              (c₁ c₂ : (fibReplFam X).fam.fiber (CubeCat.face0 _ ≫ g)) (_ : c₁ = c₂) ha₁ ha₂,
              (fibReplComp X).comp g φ t₁ c₁ ha₁ = (fibReplComp X).comp g φ t₂ c₂ ha₂ := by
            rintro _ _ rfl _ _ rfl _ _; rfl
          exact hcomp_cong _ _ (PartialElem.ext fun σ hσ => ih (σ ≫ g) (u.val σ hσ))
            _ _ (ih _ a₀) _ _

/-- Canonical Kan-fibrant map `pushoutSusp A → cubicalSusp A` via `fibReplMap`. -/
def pushoutSuspToSuspFam (A : HSFam.{0} CubeCat.zero) :
    FamMap (pushoutSusp A).fam (cubicalSusp A).fam :=
  fibReplMap (pushoutPreToSuspPre A)

/-- Canonical Kan-fibrant inverse `cubicalSusp A → pushoutSusp A` via `fibReplMap`. -/
def suspToPushoutSuspFam (A : HSFam.{0} CubeCat.zero) :
    FamMap (cubicalSusp A).fam (pushoutSusp A).fam :=
  fibReplMap (suspPreToPushoutPre A)

theorem pushoutSuspToSuspFam_inl (A : HSFam.{0} CubeCat.zero) {J : CubeCat} (f : J ⟶ CubeCat.zero) :
    (pushoutSuspToSuspFam A).map f (cubicalPushoutInl PUnit.unit) = cubicalSuspNorth (A := A) (f := f) :=
  fibReplMap_eta (pushoutPreToSuspPre A) f _

theorem pushoutSuspToSuspFam_inr (A : HSFam.{0} CubeCat.zero) {J : CubeCat} (f : J ⟶ CubeCat.zero) :
    (pushoutSuspToSuspFam A).map f (cubicalPushoutInr PUnit.unit) = cubicalSuspSouth (A := A) (f := f) :=
  fibReplMap_eta (pushoutPreToSuspPre A) f _

theorem pushoutSuspToSuspFam_glue (A : HSFam.{0} CubeCat.zero) {J : CubeCat} (f : J ⟶ CubeCat.zero)
    (a : A.fiber (CubeCat.toZero J)) (t : FreeDM J.dim) :
    (pushoutSuspToSuspFam A).map f (cubicalPushoutGlue (f := toUnitFamMap A) (g := toUnitFamMap A) a t) =
      cubicalSuspMerid (A := A) (f := f) a t :=
  fibReplMap_eta (pushoutPreToSuspPre A) f _

theorem suspToPushoutSuspFam_north (A : HSFam.{0} CubeCat.zero) {J : CubeCat} (f : J ⟶ CubeCat.zero) :
    (suspToPushoutSuspFam A).map f (cubicalSuspNorth (A := A) (f := f)) = cubicalPushoutInl PUnit.unit :=
  fibReplMap_eta (suspPreToPushoutPre A) f _

theorem suspToPushoutSuspFam_south (A : HSFam.{0} CubeCat.zero) {J : CubeCat} (f : J ⟶ CubeCat.zero) :
    (suspToPushoutSuspFam A).map f (cubicalSuspSouth (A := A) (f := f)) = cubicalPushoutInr PUnit.unit :=
  fibReplMap_eta (suspPreToPushoutPre A) f _

theorem suspToPushoutSuspFam_merid (A : HSFam.{0} CubeCat.zero) {J : CubeCat} (f : J ⟶ CubeCat.zero)
    (a : A.fiber (CubeCat.toZero J)) (t : FreeDM J.dim) :
    (suspToPushoutSuspFam A).map f (cubicalSuspMerid (A := A) (f := f) a t) =
      cubicalPushoutGlue (f := toUnitFamMap A) (g := toUnitFamMap A) a t :=
  fibReplMap_eta (suspPreToPushoutPre A) f _

/-- Strict left-inverse identity: `suspToPushoutSusp (pushoutSuspToSusp x) = x`. -/
theorem suspToPushoutSusp_pushoutSuspToSusp (A : HSFam.{0} CubeCat.zero)
    {J : CubeCat} (f : J ⟶ CubeCat.zero) (x : (pushoutSusp A).fam.fiber f) :
    (suspToPushoutSuspFam A).map f ((pushoutSuspToSuspFam A).map f x) = x := by
  rw [pushoutSuspToSuspFam, suspToPushoutSuspFam, fibReplMap_comp]
  have hid : FamMap.comp (pushoutPreToSuspPre A) (suspPreToPushoutPre A) =
      FamMap.id (PushoutPre (toUnitFamMap A) (toUnitFamMap A)) := by
    cases h : FamMap.comp (pushoutPreToSuspPre A) (suspPreToPushoutPre A)
    have hmap : ∀ {K : CubeCat} (g : K ⟶ CubeCat.zero) (z : (PushoutPre (toUnitFamMap A) (toUnitFamMap A)).fiber g),
        (FamMap.comp (pushoutPreToSuspPre A) (suspPreToPushoutPre A)).map g z = z :=
      fun g z => suspPreToPushoutPre_comp A g z
    rw [h] at hmap
    congr 1; funext K g z; exact hmap g z
  rw [hid, fibReplMap_id]

/-- Strict right-inverse identity: `pushoutSuspToSusp (suspToPushoutSusp y) = y`. -/
theorem pushoutSuspToSusp_suspToPushoutSusp (A : HSFam.{0} CubeCat.zero)
    {J : CubeCat} (f : J ⟶ CubeCat.zero) (y : (cubicalSusp A).fam.fiber f) :
    (pushoutSuspToSuspFam A).map f ((suspToPushoutSuspFam A).map f y) = y := by
  rw [pushoutSuspToSuspFam, suspToPushoutSuspFam, fibReplMap_comp]
  have hid : FamMap.comp (suspPreToPushoutPre A) (pushoutPreToSuspPre A) =
      FamMap.id (SuspPre A) := by
    cases h : FamMap.comp (suspPreToPushoutPre A) (pushoutPreToSuspPre A)
    have hmap : ∀ {K : CubeCat} (g : K ⟶ CubeCat.zero) (z : (SuspPre A).fiber g),
        (FamMap.comp (suspPreToPushoutPre A) (pushoutPreToSuspPre A)).map g z = z :=
      fun g z => pushoutPreToSuspPre_comp A g z
    rw [h] at hmap
    congr 1; funext K g z; exact hmap g z
  rw [hid, fibReplMap_id]

/-! ## 3. Lifting Any Strict Isomorphism of `FibFam`s to a CCHM `CubicalEquiv` -/

/-- Transport a `PartialFiber` of `toMap : A → B` into a `PartialFiber` of `id B`. -/
def liftPartialFiberToId {I : CubeCat} (A B : FibFam.{u} I)
    (toMap : FamMap A.fam B.fam)
    {J : CubeCat} (g : J ⟶ I) (b : B.fam.fiber g) (φ : Face J.dim)
    (u : PartialFiber A.fam B.fam toMap g b φ) :
    PartialFiber B.fam B.fam (FamMap.id B.fam) g b φ where
  val {K} σ hσ :=
    let e := u.val σ hσ
    { val := toMap.map (σ ≫ g) e.val
      path := e.path
      path0 := e.path0
      path1 := e.path1 }
  nat {L K} h σ hσ := by
    have hun := u.nat h σ hσ
    dsimp only [FiberElem.restr] at hun ⊢
    have hval : HEq (B.fam.restr h (σ ≫ g) (toMap.map (σ ≫ g) (u.val σ hσ).val))
        (toMap.map ((h ≫ σ) ≫ g) (u.val (h ≫ σ) (Face.holds_comp h hσ)).val) := by
      rw [toMap.map_restr]
      have h1 : HEq (A.fam.restr h (σ ≫ g) (u.val σ hσ).val)
          (u.val (h ≫ σ) (Face.holds_comp h hσ)).val := by
        have hc : ∀ (g₁ g₂ : L ⟶ I) (_ : g₁ = g₂) (b₁ : B.fam.fiber g₁) (b₂ : B.fam.fiber g₂)
            (_ : HEq b₁ b₂) (e₁ : FiberElem A.fam B.fam toMap g₁ b₁)
            (e₂ : FiberElem A.fam B.fam toMap g₂ b₂), HEq e₁ e₂ → HEq e₁.val e₂.val := by
          rintro _ _ rfl _ _ hb _ _ he; cases eq_of_heq hb; cases eq_of_heq he; rfl
        exact hc _ _ (Category.assoc h σ g).symm _ _ (heq_of_eq (B.fam.restr_comp h σ g b).symm) _ _ hun
      have hc2 : ∀ (g₁ g₂ : L ⟶ I) (_ : g₁ = g₂) (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂),
          HEq a₁ a₂ → HEq (toMap.map g₁ a₁) (toMap.map g₂ a₂) := by
        rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
      exact hc2 _ _ (Category.assoc h σ g).symm _ _ h1
    have hpath : HEq (B.fam.restr (cubeLift h) (CubeCat.wk K ≫ σ ≫ g) (u.val σ hσ).path)
        (u.val (h ≫ σ) (Face.holds_comp h hσ)).path := by
      have hc : ∀ (g₁ g₂ : L ⟶ I) (_ : g₁ = g₂) (b₁ : B.fam.fiber g₁) (b₂ : B.fam.fiber g₂)
          (_ : HEq b₁ b₂) (e₁ : FiberElem A.fam B.fam toMap g₁ b₁)
          (e₂ : FiberElem A.fam B.fam toMap g₂ b₂), HEq e₁ e₂ → HEq e₁.path e₂.path := by
        rintro _ _ rfl _ _ hb _ _ he; cases eq_of_heq hb; cases eq_of_heq he; rfl
      exact (cast_heq _ _).symm.trans
        (hc _ _ (Category.assoc h σ g).symm _ _ (heq_of_eq (B.fam.restr_comp h σ g b).symm) _ _ hun)
    have hfe : ∀ (g₁ g₂ : L ⟶ I) (_ : g₁ = g₂) (b₁ : B.fam.fiber g₁) (b₂ : B.fam.fiber g₂)
        (_ : HEq b₁ b₂) (e₁ : FiberElem B.fam B.fam (FamMap.id B.fam) g₁ b₁)
        (e₂ : FiberElem B.fam B.fam (FamMap.id B.fam) g₂ b₂),
        HEq e₁.val e₂.val → HEq e₁.path e₂.path → HEq e₁ e₂ := by
      rintro _ _ rfl _ _ hb _ _ hv hp
      cases eq_of_heq hb; exact heq_of_eq (FiberElem.ext (eq_of_heq hv) (eq_of_heq hp))
    exact hfe _ _ (Category.assoc h σ g).symm _ _ (heq_of_eq (B.fam.restr_comp h σ g b).symm) _ _
      hval ((cast_heq _ _).trans hpath)

/-- Any strict isomorphism `(toMap, invMap)` between `FibFam.{u} I`s induces a genuine
    CCHM `CubicalEquiv A B` (contractible fibers with `extend`, `extend_face`, `extend_natural`)
    by transporting `CubicalEquiv.id B` along `invMap`! -/
def cubicalEquivOfStrictIso {I : CubeCat} (A B : FibFam.{u} I)
    (toMap : FamMap A.fam B.fam) (invMap : FamMap B.fam A.fam)
    (hleft : ∀ {J : CubeCat} (g : J ⟶ I) (a : A.fam.fiber g), invMap.map g (toMap.map g a) = a)
    (hright : ∀ {J : CubeCat} (g : J ⟶ I) (b : B.fam.fiber g), toMap.map g (invMap.map g b) = b) :
    CubicalEquiv A B where
  toMap := toMap
  extend {J} g b φ u :=
    let res := (CubicalEquiv.id B).extend g b φ (liftPartialFiberToId A B toMap g b φ u)
    { val := invMap.map g res.val
      path := res.path
      path0 := res.path0.trans (heq_of_eq (hright g res.val).symm)
      path1 := res.path1 }
  extend_face {J} g b φ u {K} σ hσ := by
    have hface := (CubicalEquiv.id B).extend_face g b φ (liftPartialFiberToId A B toMap g b φ u) σ hσ
    apply FiberElem.ext
    · dsimp only [FiberElem.restr]
      rw [invMap.map_restr]
      have hv : B.fam.restr σ g ((CubicalEquiv.id B).extend g b φ (liftPartialFiberToId A B toMap g b φ u)).val =
          toMap.map (σ ≫ g) (u.val σ hσ).val :=
        congrArg FiberElem.val hface
      rw [hv, hleft]
    · exact congrArg (fun e : FiberElem B.fam B.fam (FamMap.id B.fam) (σ ≫ g) (B.fam.restr σ g b) => e.path) hface
  extend_natural {K J} h g b φ u := by
    have hpull : PartialFiber.pull h (liftPartialFiberToId A B toMap g b φ u) =
        liftPartialFiberToId A B toMap (h ≫ g) (B.fam.restr h g b) (Face.subst h φ) (PartialFiber.pull h u) := by
      cases hp1 : PartialFiber.pull h (liftPartialFiberToId A B toMap g b φ u)
      cases hp2 : liftPartialFiberToId A B toMap (h ≫ g) (B.fam.restr h g b) (Face.subst h φ) (PartialFiber.pull h u)
      congr 1; funext L σ hσ
      have h1 : (PartialFiber.pull h (liftPartialFiberToId A B toMap g b φ u)).val σ hσ =
          (liftPartialFiberToId A B toMap (h ≫ g) (B.fam.restr h g b) (Face.subst h φ) (PartialFiber.pull h u)).val σ hσ := by
        apply FiberElem.ext
        · dsimp only [PartialFiber.pull, liftPartialFiberToId]
          apply eq_of_heq
          have hc : ∀ (g₁ g₂ : L ⟶ I) (_ : g₁ = g₂) (a₁ : A.fam.fiber g₁) (a₂ : A.fam.fiber g₂),
              HEq a₁ a₂ → HEq (toMap.map g₁ a₁) (toMap.map g₂ a₂) := by
            rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
          exact (cast_heq _ _).trans (hc _ _ (Category.assoc σ h g).symm _ _ (cast_heq _ _).symm)
        · rfl
      rw [hp1, hp2] at h1; exact h1
    have hnat := (CubicalEquiv.id B).extend_natural h g b φ (liftPartialFiberToId A B toMap g b φ u)
    rw [hpull] at hnat
    apply FiberElem.ext
    · dsimp only [FiberElem.restr]
      rw [invMap.map_restr]
      exact congrArg (invMap.map (h ≫ g)) (congrArg FiberElem.val hnat)
    · exact congrArg (fun e : FiberElem B.fam B.fam (FamMap.id B.fam) (h ≫ g) (B.fam.restr h g b) => e.path) hnat

/-- **Main Theorem (`pushoutSusp A ≃ cubicalSusp A`)**:
    Genuine CCHM cubical equivalence between the homotopy pushout `1 ← A → 1`
    and the cubical suspension `cubicalSusp A` for any `A : HSFam.{0} CubeCat.zero`! -/
def suspPushoutEquiv (A : HSFam.{0} CubeCat.zero) :
    CubicalEquiv (pushoutSusp A) (cubicalSusp A) :=
  cubicalEquivOfStrictIso (pushoutSusp A) (cubicalSusp A)
    (pushoutSuspToSuspFam A) (suspToPushoutSuspFam A)
    (suspToPushoutSusp_pushoutSuspToSusp A)
    (pushoutSuspToSusp_suspToPushoutSusp A)

/-- **Flagship 2-Sphere Equivalence ($\mathrm{Pushout}(1 \leftarrow S^1 \to 1) \simeq \Sigma S^1 = S^2$)**:
    Genuine CCHM cubical equivalence `pushoutSusp cubicalS1.fam ≃ cubicalS2`! -/
def pushoutS2EquivS2 : CubicalEquiv (pushoutSusp cubicalS1.fam) cubicalS2 :=
  suspPushoutEquiv cubicalS1.fam

end

end Cubical
