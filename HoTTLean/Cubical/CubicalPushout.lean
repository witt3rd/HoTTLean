module

public import HoTTLean.Cubical.CubicalCircle
public import HoTTLean.Cubical.Equiv

/-!
# Kan-Fibrant Cubical Homotopy Pushout (`cubicalPushout f g`) via `fibReplFam`

Constructs the general Kan-fibrant homotopy pushout HIT for any span
$B \xleftarrow{f} A \xrightarrow{g} C$ of `HSFam.{0} CubeCat.zero`:
1. **`PushoutPre f g : HSFam.{0} CubeCat.zero`**: presheaf pushout with generators
   `inl b`, `inr c`, and `glue a r` (`r : FreeDM J.dim`) subject to `glue a ⊥ = inl (f a)`
   and `glue a ⊤ = inr (g a)`.
2. **`cubicalPushout f g : FibFam.{0} CubeCat.zero := fibReplFam (PushoutPre f g)`**:
   Kan-fibrant pushout at universe level `0`, with `cubicalPushoutInl`, `cubicalPushoutInr`,
   `cubicalPushoutGlue`, `cubicalPushoutGluePath`, and `cubicalPushoutGlueSwan`.
3. **`cubicalPushoutRec`**: universe-polymorphic non-dependent eliminator into ANY
   `Y : FibFam.{u} K` over any cube `K`, with strict β-rules `cubicalPushoutRec_inl`,
   `cubicalPushoutRec_inr`, and `cubicalPushoutRec_glue`.
4. **Suspension-as-Pushout (`pushoutSusp`)**: realizes $\Sigma A$ as the pushout of
   $1 \leftarrow A \rightarrow 1$ (including $S^2$ as the pushout of $1 \leftarrow S^1 \rightarrow 1$).
-/

noncomputable section

open CategoryTheory Opposite

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

/-! ## 1. Presheaf Pushout `PushoutPre f g` -/

/-- Raw generators of the homotopy pushout of `B ←f- A -g→ C` at cube `J`. -/
inductive PushoutRaw {A B C : HSFam.{0} CubeCat.zero}
    (f : FamMap A B) (g : FamMap A C) (J : CubeCat) : Type 0
  | inl (b : B.fiber (CubeCat.toZero J)) : PushoutRaw f g J
  | inr (c : C.fiber (CubeCat.toZero J)) : PushoutRaw f g J
  | glue (a : A.fiber (CubeCat.toZero J)) (r : FreeDM J.dim) : PushoutRaw f g J

/-- Endpoint identifications `glue a ⊥ = inl (f a)` and `glue a ⊤ = inr (g a)`. -/
inductive PushoutRel {A B C : HSFam.{0} CubeCat.zero}
    (f : FamMap A B) (g : FamMap A C) (J : CubeCat) :
    PushoutRaw f g J → PushoutRaw f g J → Prop
  | glue_bot (a : A.fiber (CubeCat.toZero J)) :
      PushoutRel f g J (.glue a FreeDM.bot) (.inl (f.map (CubeCat.toZero J) a))
  | glue_top (a : A.fiber (CubeCat.toZero J)) :
      PushoutRel f g J (.glue a FreeDM.top) (.inr (g.map (CubeCat.toZero J) a))

/-- Restriction on `PushoutRaw f g`. -/
def PushoutRaw.restr {A B C : HSFam.{0} CubeCat.zero}
    {f : FamMap A B} {g : FamMap A C} {K J : CubeCat} (σ : K ⟶ J) :
    PushoutRaw f g J → PushoutRaw f g K
  | .inl b => .inl (cast (congrArg B.fiber (cubeCat_toZero_eq _ _)) (B.restr σ (CubeCat.toZero J) b))
  | .inr c => .inr (cast (congrArg C.fiber (cubeCat_toZero_eq _ _)) (C.restr σ (CubeCat.toZero J) c))
  | .glue a r =>
      .glue (cast (congrArg A.fiber (cubeCat_toZero_eq _ _)) (A.restr σ (CubeCat.toZero J) a))
        (FreeDM.subst σ r)

/-- The presheaf homotopy pushout `PushoutPre f g : HSFam.{0} CubeCat.zero`. -/
def PushoutPre {A B C : HSFam.{0} CubeCat.zero}
    (f : FamMap A B) (g : FamMap A C) : HSFam.{0} CubeCat.zero where
  fiber {J} _ := Quot (PushoutRel f g J)
  restr {K J} σ _ := Quot.lift (fun x => Quot.mk (PushoutRel f g K) (PushoutRaw.restr σ x)) (by
    intro x y h
    cases h with
    | glue_bot a =>
      have hnat : cast (congrArg B.fiber (cubeCat_toZero_eq _ _))
          (B.restr σ (CubeCat.toZero J) (f.map (CubeCat.toZero J) a)) =
          f.map (CubeCat.toZero K)
            (cast (congrArg A.fiber (cubeCat_toZero_eq _ _)) (A.restr σ (CubeCat.toZero J) a)) := by
        rw [f.map_restr σ (CubeCat.toZero J) a]
        have hc : ∀ (u₁ u₂ : K ⟶ CubeCat.zero) (hu : u₁ = u₂) (a' : A.fiber u₁),
            cast (congrArg B.fiber hu) (f.map u₁ a') = f.map u₂ (cast (congrArg A.fiber hu) a') := by
          rintro _ _ rfl _; rfl
        exact hc _ _ (cubeCat_toZero_eq _ _) _
      dsimp only [PushoutRaw.restr]
      rw [hnat]
      exact Quot.sound (PushoutRel.glue_bot _)
    | glue_top a =>
      have hnat : cast (congrArg C.fiber (cubeCat_toZero_eq _ _))
          (C.restr σ (CubeCat.toZero J) (g.map (CubeCat.toZero J) a)) =
          g.map (CubeCat.toZero K)
            (cast (congrArg A.fiber (cubeCat_toZero_eq _ _)) (A.restr σ (CubeCat.toZero J) a)) := by
        rw [g.map_restr σ (CubeCat.toZero J) a]
        have hc : ∀ (u₁ u₂ : K ⟶ CubeCat.zero) (hu : u₁ = u₂) (a' : A.fiber u₁),
            cast (congrArg C.fiber hu) (g.map u₁ a') = g.map u₂ (cast (congrArg A.fiber hu) a') := by
          rintro _ _ rfl _; rfl
        exact hc _ _ (cubeCat_toZero_eq _ _) _
      dsimp only [PushoutRaw.restr]
      rw [hnat]
      exact Quot.sound (PushoutRel.glue_top _))
  restr_id {J} _ x := by
    induction x using Quot.ind with
    | _ r =>
      cases r with
      | inl b =>
        apply congrArg (Quot.mk _); apply congrArg PushoutRaw.inl
        exact eq_of_heq ((cast_heq _ _).trans (heq_of_eq (B.restr_id (CubeCat.toZero J) b)))
      | inr c =>
        apply congrArg (Quot.mk _); apply congrArg PushoutRaw.inr
        exact eq_of_heq ((cast_heq _ _).trans (heq_of_eq (C.restr_id (CubeCat.toZero J) c)))
      | glue a t =>
        apply congrArg (Quot.mk _)
        have ha : cast (congrArg A.fiber (cubeCat_toZero_eq _ _)) (A.restr (𝟙 J) (CubeCat.toZero J) a) = a :=
          eq_of_heq ((cast_heq _ _).trans (heq_of_eq (A.restr_id (CubeCat.toZero J) a)))
        dsimp only [PushoutRaw.restr]
        exact congrArg₂ PushoutRaw.glue ha (FreeDM.subst_id t)
  restr_comp {L K J} h σ _ x := by
    induction x using Quot.ind with
    | _ r =>
      cases r with
      | inl b =>
        apply congrArg (Quot.mk _); apply congrArg PushoutRaw.inl
        apply eq_of_heq
        have hcast : ∀ (g₁ g₂ : K ⟶ CubeCat.zero) (hg : g₁ = g₂) (y : B.fiber g₁),
            HEq (B.restr h g₂ (cast (congrArg B.fiber hg) y)) (B.restr h g₁ y) := by
          rintro _ _ rfl _; rfl
        exact (cast_heq _ _).trans ((heq_of_eq (B.restr_comp h σ (CubeCat.toZero J) b)).trans
          ((hcast _ _ (cubeCat_toZero_eq _ _) _).symm.trans (cast_heq _ _).symm))
      | inr c =>
        apply congrArg (Quot.mk _); apply congrArg PushoutRaw.inr
        apply eq_of_heq
        have hcast : ∀ (g₁ g₂ : K ⟶ CubeCat.zero) (hg : g₁ = g₂) (y : C.fiber g₁),
            HEq (C.restr h g₂ (cast (congrArg C.fiber hg) y)) (C.restr h g₁ y) := by
          rintro _ _ rfl _; rfl
        exact (cast_heq _ _).trans ((heq_of_eq (C.restr_comp h σ (CubeCat.toZero J) c)).trans
          ((hcast _ _ (cubeCat_toZero_eq _ _) _).symm.trans (cast_heq _ _).symm))
      | glue a t =>
        apply congrArg (Quot.mk _)
        have ha : cast (congrArg A.fiber (cubeCat_toZero_eq _ (CubeCat.toZero L))) (A.restr (h ≫ σ) (CubeCat.toZero J) a) =
            cast (congrArg A.fiber (cubeCat_toZero_eq _ (CubeCat.toZero L)))
              (A.restr h (CubeCat.toZero K)
                (cast (congrArg A.fiber (cubeCat_toZero_eq _ (CubeCat.toZero K))) (A.restr σ (CubeCat.toZero J) a))) := by
          apply eq_of_heq
          have hcast : ∀ (g₁ g₂ : K ⟶ CubeCat.zero) (hg : g₁ = g₂) (y : A.fiber g₁),
              HEq (A.restr h g₂ (cast (congrArg A.fiber hg) y)) (A.restr h g₁ y) := by
            rintro _ _ rfl _; rfl
          exact (cast_heq _ _).trans ((heq_of_eq (A.restr_comp h σ (CubeCat.toZero J) a)).trans
            ((hcast _ _ (cubeCat_toZero_eq _ _) _).symm.trans (cast_heq _ _).symm))
        dsimp only [PushoutRaw.restr]
        exact congrArg₂ PushoutRaw.glue ha (FreeDM.subst_comp h σ t)

/-! ## 2. Kan-Fibrant Homotopy Pushout `cubicalPushout f g` -/

/-- The Kan-fibrant cubical homotopy pushout of `B ←f- A -g→ C` at universe level `0`! -/
def cubicalPushout {A B C : HSFam.{0} CubeCat.zero}
    (f : FamMap A B) (g : FamMap A C) : FibFam.{0} CubeCat.zero :=
  fibReplFam (PushoutPre f g)

/-- Left injection `inl : B → Pushout f g`. -/
def cubicalPushoutInl {A B C : HSFam.{0} CubeCat.zero}
    {f : FamMap A B} {g : FamMap A C} {J : CubeCat} {h : J ⟶ CubeCat.zero}
    (b : B.fiber (CubeCat.toZero J)) : (cubicalPushout f g).fam.fiber h :=
  fibReplEta (PushoutPre f g) h (Quot.mk _ (.inl b))

/-- Right injection `inr : C → Pushout f g`. -/
def cubicalPushoutInr {A B C : HSFam.{0} CubeCat.zero}
    {f : FamMap A B} {g : FamMap A C} {J : CubeCat} {h : J ⟶ CubeCat.zero}
    (c : C.fiber (CubeCat.toZero J)) : (cubicalPushout f g).fam.fiber h :=
  fibReplEta (PushoutPre f g) h (Quot.mk _ (.inr c))

/-- Glue path generator `glue a r : Pushout f g`. -/
def cubicalPushoutGlue {A B C : HSFam.{0} CubeCat.zero}
    {f : FamMap A B} {g : FamMap A C} {J : CubeCat} {h : J ⟶ CubeCat.zero}
    (a : A.fiber (CubeCat.toZero J)) (r : FreeDM J.dim) : (cubicalPushout f g).fam.fiber h :=
  fibReplEta (PushoutPre f g) h (Quot.mk _ (.glue a r))

theorem cubicalPushoutInl_restr {A B C : HSFam.{0} CubeCat.zero}
    {f : FamMap A B} {g : FamMap A C} {K J : CubeCat} (σ : K ⟶ J) (h : J ⟶ CubeCat.zero)
    (b : B.fiber (CubeCat.toZero J)) :
    (cubicalPushout f g).fam.restr σ h (cubicalPushoutInl (f := f) (g := g) (h := h) b) =
      cubicalPushoutInl (f := f) (g := g) (h := σ ≫ h)
        (cast (congrArg B.fiber (cubeCat_toZero_eq _ _)) (B.restr σ (CubeCat.toZero J) b)) :=
  fibReplEta_restr (PushoutPre f g) σ h (Quot.mk _ (.inl b))

theorem cubicalPushoutInr_restr {A B C : HSFam.{0} CubeCat.zero}
    {f : FamMap A B} {g : FamMap A C} {K J : CubeCat} (σ : K ⟶ J) (h : J ⟶ CubeCat.zero)
    (c : C.fiber (CubeCat.toZero J)) :
    (cubicalPushout f g).fam.restr σ h (cubicalPushoutInr (f := f) (g := g) (h := h) c) =
      cubicalPushoutInr (f := f) (g := g) (h := σ ≫ h)
        (cast (congrArg C.fiber (cubeCat_toZero_eq _ _)) (C.restr σ (CubeCat.toZero J) c)) :=
  fibReplEta_restr (PushoutPre f g) σ h (Quot.mk _ (.inr c))

theorem cubicalPushoutGlue_restr {A B C : HSFam.{0} CubeCat.zero}
    {f : FamMap A B} {g : FamMap A C} {K J : CubeCat} (σ : K ⟶ J) (h : J ⟶ CubeCat.zero)
    (a : A.fiber (CubeCat.toZero J)) (r : FreeDM J.dim) :
    (cubicalPushout f g).fam.restr σ h (cubicalPushoutGlue (f := f) (g := g) (h := h) a r) =
      cubicalPushoutGlue (f := f) (g := g) (h := σ ≫ h)
        (cast (congrArg A.fiber (cubeCat_toZero_eq _ _)) (A.restr σ (CubeCat.toZero J) a))
        (FreeDM.subst σ r) :=
  fibReplEta_restr (PushoutPre f g) σ h (Quot.mk _ (.glue a r))

theorem cubicalPushoutGlue_bot {A B C : HSFam.{0} CubeCat.zero}
    {f : FamMap A B} {g : FamMap A C} {J : CubeCat} {h : J ⟶ CubeCat.zero}
    (a : A.fiber (CubeCat.toZero J)) :
    cubicalPushoutGlue (f := f) (g := g) (h := h) a FreeDM.bot =
      cubicalPushoutInl (f := f) (g := g) (h := h) (f.map (CubeCat.toZero J) a) :=
  congrArg (fibReplEta (PushoutPre f g) h) (Quot.sound (PushoutRel.glue_bot a))

theorem cubicalPushoutGlue_top {A B C : HSFam.{0} CubeCat.zero}
    {f : FamMap A B} {g : FamMap A C} {J : CubeCat} {h : J ⟶ CubeCat.zero}
    (a : A.fiber (CubeCat.toZero J)) :
    cubicalPushoutGlue (f := f) (g := g) (h := h) a FreeDM.top =
      cubicalPushoutInr (f := f) (g := g) (h := h) (g.map (CubeCat.toZero J) a) :=
  congrArg (fibReplEta (PushoutPre f g) h) (Quot.sound (PushoutRel.glue_top a))

/-! ## 3. Universe-Polymorphic Non-Dependent Eliminator `cubicalPushoutRec` -/

/-- Universe-polymorphic non-dependent eliminator for `cubicalPushout f g` into ANY `Y : FibFam.{u} K`! -/
def cubicalPushoutRec {A B C : HSFam.{0} CubeCat.zero}
    {f : FamMap A B} {g : FamMap A C} {K : CubeCat} (Y : FibFam.{u} K)
    (l : ∀ {L : CubeCat} (h : L ⟶ K), B.fiber (CubeCat.toZero L) → Y.fam.fiber h)
    (hl : ∀ {M L : CubeCat} (σ : M ⟶ L) (h : L ⟶ K) (b : B.fiber (CubeCat.toZero L)),
      Y.fam.restr σ h (l h b) =
        l (σ ≫ h) (cast (congrArg B.fiber (cubeCat_toZero_eq _ _)) (B.restr σ (CubeCat.toZero L) b)))
    (r : ∀ {L : CubeCat} (h : L ⟶ K), C.fiber (CubeCat.toZero L) → Y.fam.fiber h)
    (hr : ∀ {M L : CubeCat} (σ : M ⟶ L) (h : L ⟶ K) (c : C.fiber (CubeCat.toZero L)),
      Y.fam.restr σ h (r h c) =
        r (σ ≫ h) (cast (congrArg C.fiber (cubeCat_toZero_eq _ _)) (C.restr σ (CubeCat.toZero L) c)))
    (gl : ∀ {L : CubeCat} (h : L ⟶ K) (a : A.fiber (CubeCat.toZero L)),
      { p : Y.fam.fiber (CubeCat.wk L ≫ h) //
        HEq (Y.fam.restr (CubeCat.face0 L) (CubeCat.wk L ≫ h) p) (l h (f.map (CubeCat.toZero L) a)) ∧
        HEq (Y.fam.restr (CubeCat.face1 L) (CubeCat.wk L ≫ h) p) (r h (g.map (CubeCat.toZero L) a)) })
    (hgl : ∀ {M L : CubeCat} (σ : M ⟶ L) (h : L ⟶ K) (a : A.fiber (CubeCat.toZero L)),
      Y.fam.restr (cubeLift σ) (CubeCat.wk L ≫ h) (gl h a).1 =
        cast (congrArg Y.fam.fiber (by rw [← Category.assoc, ← cubeLift_wk, Category.assoc]))
          (gl (σ ≫ h) (cast (congrArg A.fiber (cubeCat_toZero_eq _ _)) (A.restr σ (CubeCat.toZero L) a))).1)
    {J : CubeCat} (h : J ⟶ K) (x : (cubicalPushout f g).fam.fiber (h ≫ CubeCat.toZero K)) :
    Y.fam.fiber h :=
  let η : ∀ {L : CubeCat} (h' : L ⟶ K), (PushoutPre f g).fiber (h' ≫ CubeCat.toZero K) → Y.fam.fiber h' :=
    fun {L} h' => Quot.lift (fun raw => match raw with
      | .inl b => l h' b
      | .inr c => r h' c
      | .glue a t =>
          cast (congrArg Y.fam.fiber (by
            rw [← Category.assoc]; dsimp only [CubeCat.wk]; rw [CubeCat.pair_fst, Category.id_comp]))
            (Y.fam.restr (CubeCat.pair (𝟙 L) (dmToOne t)) (CubeCat.wk L ≫ h') (gl h' a).1)) (by
      intro x₁ x₂ rel
      cases rel with
      | glue_bot a =>
        apply eq_of_heq
        refine (cast_heq _ _).trans ?_
        have hpair : CubeCat.pair (𝟙 L) (dmToOne FreeDM.bot) = CubeCat.face0 L := by
          rw [pair_dmToOne_bot, Category.id_comp]
        exact (Y.fam.restr_heq_of_eq hpair (CubeCat.wk L ≫ h') (gl h' a).1).trans (gl h' a).2.1
      | glue_top a =>
        apply eq_of_heq
        refine (cast_heq _ _).trans ?_
        have hpair : CubeCat.pair (𝟙 L) (dmToOne FreeDM.top) = CubeCat.face1 L := by
          rw [pair_dmToOne_top, Category.id_comp]
        exact (Y.fam.restr_heq_of_eq hpair (CubeCat.wk L ≫ h') (gl h' a).1).trans (gl h' a).2.2)
  let hη : ∀ {M L : CubeCat} (σ : M ⟶ L) (h' : L ⟶ K)
      (q : (PushoutPre f g).fiber (h' ≫ CubeCat.toZero K)),
      Y.fam.restr σ h' (η h' q) = η (σ ≫ h') ((PushoutPre f g).restr σ (h' ≫ CubeCat.toZero K) q) := by
    intro M L σ h' q
    induction q using Quot.ind with
    | _ raw =>
      cases raw with
      | inl b => exact hl σ h' b
      | inr c => exact hr σ h' c
      | glue a t =>
        apply eq_of_heq
        have hcast : ∀ (f₁ f₂ : L ⟶ K) (hf : f₁ = f₂) (y : Y.fam.fiber f₁),
            HEq (Y.fam.restr σ f₂ (cast (congrArg Y.fam.fiber hf) y)) (Y.fam.restr σ f₁ y) := by
          rintro _ _ rfl _; rfl
        refine (hcast _ _ (by
          rw [← Category.assoc]; dsimp only [CubeCat.wk]; rw [CubeCat.pair_fst, Category.id_comp]) _).trans ?_
        refine (heq_of_eq (Y.fam.restr_comp σ (CubeCat.pair (𝟙 L) (dmToOne t)) (CubeCat.wk L ≫ h') (gl h' a).1).symm).trans ?_
        have hpair : σ ≫ CubeCat.pair (𝟙 L) (dmToOne t) =
            CubeCat.pair (𝟙 M) (dmToOne (FreeDM.subst σ t)) ≫ cubeLift σ := by
          apply CubeCat.prod_hom_ext
          · change (σ ≫ CubeCat.pair (𝟙 L) (dmToOne t)) ≫ CubeCat.wk L =
              (CubeCat.pair (𝟙 M) (dmToOne (FreeDM.subst σ t)) ≫ cubeLift σ) ≫ CubeCat.wk L
            rw [Category.assoc, Category.assoc, cubeLift_wk, ← Category.assoc]
            dsimp only [CubeCat.wk]
            rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.comp_id, Category.id_comp]
          · rw [Category.assoc, CubeCat.pair_snd, Category.assoc]
            have hs : cubeLift σ ≫ CubeCat.snd L CubeCat.one = CubeCat.snd M CubeCat.one := CubeCat.pair_snd ..
            rw [hs, CubeCat.pair_snd]; rfl
        refine (Y.fam.restr_heq_of_eq hpair (CubeCat.wk L ≫ h') (gl h' a).1).trans ?_
        refine (heq_of_eq (Y.fam.restr_comp (CubeCat.pair (𝟙 M) (dmToOne (FreeDM.subst σ t)))
          (cubeLift σ) (CubeCat.wk L ≫ h') (gl h' a).1)).trans ?_
        rw [hgl σ h' a]
        have hcast2 : ∀ (f₁ f₂ : CubeCat.prod M CubeCat.one ⟶ K) (hf : f₁ = f₂) (y : Y.fam.fiber f₁),
            HEq (Y.fam.restr (CubeCat.pair (𝟙 M) (dmToOne (FreeDM.subst σ t))) f₂ (cast (congrArg Y.fam.fiber hf) y))
              (Y.fam.restr (CubeCat.pair (𝟙 M) (dmToOne (FreeDM.subst σ t))) f₁ y) := by
          rintro _ _ rfl _; rfl
        exact (hcast2 _ _ (by rw [← Category.assoc, ← cubeLift_wk, Category.assoc]) _).trans (cast_heq _ _).symm
  fibReplRecOverZero (PushoutPre f g) Y η hη h x

/-- Strict β-rule on `inl`: `cubicalPushoutRec ... h (inl b) = l h b` on the nose! -/
theorem cubicalPushoutRec_inl {A B C : HSFam.{0} CubeCat.zero}
    {f : FamMap A B} {g : FamMap A C} {K : CubeCat} (Y : FibFam.{u} K)
    (l hl r hr gl hgl) {J : CubeCat} (h : J ⟶ K) (b : B.fiber (CubeCat.toZero J)) :
    cubicalPushoutRec (f := f) (g := g) Y l hl r hr gl hgl h (cubicalPushoutInl b) = l h b := by
  dsimp only [cubicalPushoutRec, cubicalPushoutInl]
  rw [fibReplRecOverZero_eta]

/-- Strict β-rule on `inr`: `cubicalPushoutRec ... h (inr c) = r h c` on the nose! -/
theorem cubicalPushoutRec_inr {A B C : HSFam.{0} CubeCat.zero}
    {f : FamMap A B} {g : FamMap A C} {K : CubeCat} (Y : FibFam.{u} K)
    (l hl r hr gl hgl) {J : CubeCat} (h : J ⟶ K) (c : C.fiber (CubeCat.toZero J)) :
    cubicalPushoutRec (f := f) (g := g) Y l hl r hr gl hgl h (cubicalPushoutInr c) = r h c := by
  dsimp only [cubicalPushoutRec, cubicalPushoutInr]
  rw [fibReplRecOverZero_eta]

/-- Strict β-rule on `glue a t`! -/
theorem cubicalPushoutRec_glue {A B C : HSFam.{0} CubeCat.zero}
    {f : FamMap A B} {g : FamMap A C} {K : CubeCat} (Y : FibFam.{u} K)
    (l hl r hr gl hgl) {J : CubeCat} (h : J ⟶ K) (a : A.fiber (CubeCat.toZero J)) (t : FreeDM J.dim) :
    HEq (cubicalPushoutRec (f := f) (g := g) Y l hl r hr gl hgl h (cubicalPushoutGlue a t))
      (Y.fam.restr (CubeCat.pair (𝟙 J) (dmToOne t)) (CubeCat.wk J ≫ h) (gl h a).1) := by
  dsimp only [cubicalPushoutRec, cubicalPushoutGlue]
  rw [fibReplRecOverZero_eta]
  exact cast_heq _ _

/-! ## 4. Suspension as a Pushout (`pushoutSusp`) -/

/-- The constant unit presheaf `1 : HSFam.{0} CubeCat.zero`. -/
def unitHSFamZero : HSFam.{0} CubeCat.zero :=
  (FibFam.ofDiscrete PUnit.{1} CubeCat.zero).fam

/-- Terminal map `A → 1` of `HSFam.{0} CubeCat.zero`. -/
def toUnitFamMap (A : HSFam.{0} CubeCat.zero) : FamMap A unitHSFamZero where
  map _ _ := PUnit.unit
  map_restr _ _ _ := rfl

/-- Suspension `ΣA` realized as the homotopy pushout of `1 ← A → 1`. -/
def pushoutSusp (A : HSFam.{0} CubeCat.zero) : FibFam.{0} CubeCat.zero :=
  cubicalPushout (toUnitFamMap A) (toUnitFamMap A)

end

end Cubical
