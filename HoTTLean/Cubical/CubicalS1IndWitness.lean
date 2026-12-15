module

public import HoTTLean.Cubical.CubicalS1Ind
public import HoTTLean.Cubical.CubicalS1RecLoopWitness

/-!
# Cubical `S¹` Dependent Induction Semantic Witnesses (`S1.ind₀` & `S1.ind₀_base`)

Constructs the closed level-1 semantic witnesses in `Cubical.cubicalUHomSeq`:
- `CubicalS1IndCtx.ind₀Witness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[1].Tm`
  for `S1.ind₀ : ∀ (P : S1 → Type 0) (b : P S1.base) (l : Identity (P S1.base) (Identity.rec (fun x _ => P x) b S1.loop) b) (x : S1), P x`
- `CubicalS1IndCtx.ind₀BaseWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[1].Tm`
  for `S1.ind₀_base : ∀ (P : S1 → Type 0) (b : P S1.base) (l : ...), Identity (P S1.base) (S1.ind₀ P b l S1.base) b`

Zero `sorry`, zero custom axioms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

/-- Polymorphic helper: at any point `x` whose Swan-Id cofibration is `Face.bot`,
    `swanJElim.{0, 0, 4}` evaluates to `M.comp.comp (𝟙 I) Face.bot (botTube ...) b₀ _`. -/
theorem swanJElim_bot_app0 {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (a : Γ ⟶ fibUAt.{0, 4}.Tm) (ha : a ≫ fibUAt.{0, 4}.tp = A)
    (C : fibUAt_polyIdIntro.{0, 4}.motiveCtx a ha ⟶ fibUAt.{0, 4}.Ty)
    (d : Γ ⟶ fibUAt.{0, 4}.Tm)
    (hd : d ≫ fibUAt.{0, 4}.tp = fibUAt_polyIdIntro.{0, 4}.reflInst a ha ≫ C)
    {I : CubeCat} (x : (fibUAt_polyIdIntro.{0, 4}.motiveCtx a ha).obj (op I))
    (hφ : (motiveCtxSwanElem a ha x).1.2 = Face.bot)
    (M : FibFam.{0} (CubeCat.prod I CubeCat.one))
    (hM : (C.app (op (CubeCat.prod I CubeCat.one)) (swanJLine a ha x)).down = M)
    (b₀ : M.fam.fiber (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)))
    (hb₀ : HEq (d.app (op I) x.1.1).down.2 b₀) :
    HEq ((swanJElim.{0, 0, 4} a ha C d hd).app (op I) x).down.2
      (M.comp.comp (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot (botTube M.fam (𝟙 _)) b₀
        (fun _ h => False.elim (Face.not_holds_bot h))) := by
  dsimp only [swanJElim]
  refine (cast_heq _ _).trans ?_
  have hcomp_eq : ∀ (M₁ M₂ : FibFam.{0} (CubeCat.prod I CubeCat.one)) (_ : M₁ = M₂)
      (φ₁ φ₂ : Face I.dim) (_ : φ₁ = φ₂) (_ : φ₂ = Face.bot)
      (u₁ : Tube M₁.fam (𝟙 _) φ₁) (u₂ : Tube M₂.fam (𝟙 _) φ₂)
      (b₁ : M₁.fam.fiber (CubeCat.face0 I ≫ 𝟙 _)) (b₂ : M₂.fam.fiber (CubeCat.face0 I ≫ 𝟙 _))
      (_ : HEq b₁ b₂) ha₁ ha₂,
      HEq (M₁.comp.comp (𝟙 _) φ₁ u₁ b₁ ha₁) (M₂.comp.comp (𝟙 _) φ₂ u₂ b₂ ha₂) := by
    rintro _ _ rfl _ _ rfl rfl u₁ u₂ b₁ b₂ hb ha₁ ha₂
    cases eq_of_heq hb
    have : u₁ = u₂ := PartialElem.ext fun _ h =>
      False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot _ _).mp h))
    subst this; rfl
  exact hcomp_eq _ M hM _ Face.bot hφ rfl _ _ _ b₀ ((cast_heq _ _).trans hb₀) _ _

/-- Polymorphic naturality of the fiber element of any `t : Γ ⟶ fibUAt.{0, 4}.Tm`. -/
theorem fibUAt0_tm_restr_heq {Γ : cSet.{4}} {X : Γ ⟶ fibUAt.{0, 4}.Ty}
    (t : Γ ⟶ fibUAt.{0, 4}.Tm) (ht : t ≫ fibUAt.{0, 4}.tp = X)
    {I J : CubeCatᵒᵖ} (f : I ⟶ J) (γ : Γ.obj I) :
    HEq (cast (congrArg (fun Y : FibFam.{0} J.unop => Y.fam.fiber (𝟙 J.unop))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ht J) (Γ.map f γ))))
          (t.app J (Γ.map f γ)).down.2)
        ((X.app I γ).down.fam.restr f.unop (𝟙 I.unop)
          (cast (congrArg (fun Y : FibFam.{0} I.unop => Y.fam.fiber (𝟙 I.unop))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ht I) γ)))
            (t.app I γ).down.2)) := by
  have hnat := congrArg ULift.down (ConcreteCategory.congr_hom (t.naturality f) γ)
  have htpI : (t.app I γ).down.1 = (X.app I γ).down :=
    show ((t ≫ fibUAt.{0, 4}.tp).app I γ).down = _ from
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ht I) γ)
  have hsnd : ∀ {p q : Σ Y : FibFam.{0} J.unop, Y.fam.fiber (𝟙 J.unop)}, p = q → HEq p.2 q.2 := by
    rintro _ _ rfl; rfl
  have haux : ∀ (X₁ X₂ : FibFam.{0} I.unop) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I.unop)),
      HEq (X₁.fam.restr f.unop (𝟙 I.unop) z)
        (X₂.fam.restr f.unop (𝟙 I.unop)
          (cast (congrArg (fun Y : FibFam.{0} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) z)) := by
    rintro _ _ rfl _; rfl
  exact (cast_heq _ _).trans ((hsnd hnat).trans (haux _ _ htpI _))

/-- Polymorphic helper: `fibUAtDepFibAt B p.1 (𝟙 I.unop) p.2 = (B.app I p).down`. -/
theorem fibUAtDepFibAt_id_eq {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    {I : CubeCatᵒᵖ} (p : (fibUAt.{0, 4}.ext A).obj I) :
    fibUAtDepFibAt B p.1 (𝟙 I.unop) p.2 = (B.app I p).down := by
  dsimp only [fibUAtDepFibAt, fibUAtExtPt]
  apply congrArg ULift.down; apply congrArg (B.app I)
  exact Sigma.ext (ConcreteCategory.congr_hom (Γ.map_id I) p.1) (cast_heq _ _)

namespace CubicalS1IndCtx

/-! ### 1. Context telescope `(P : S1 → Type 0, b : P base, l : Id (P base) (transport P loop b) b, x : S1)` -/

abbrev Γ₀ : cubicalUHomSeq.CObj := cubicalUHomSeq.nilCObj
abbrev S1_₀ : Γ₀.1 ⟶ cubicalUHomSeq[0].Ty := cubicalS1Ty.{4} Γ₀.1
abbrev Γ₀S1 : cubicalUHomSeq.CObj := Γ₀.snoc (by decide) S1_₀
abbrev U₀_S1 : Γ₀S1.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.homSucc 0 (by decide)).wkU Γ₀S1.1
abbrev PFamTy : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).Pi U₀_S1

abbrev Γ₁ : cubicalUHomSeq.CObj := Γ₀.snoc (by decide) PFamTy
abbrev d₁ : Γ₁.1 ⟶ Γ₀.1 := cubicalUHomSeq[1].disp PFamTy
abbrev vP₁ : Γ₁.1 ⟶ cubicalUHomSeq[1].Tm := cubicalUHomSeq[1].var PFamTy
abbrev S1_₁ : Γ₁.1 ⟶ cubicalUHomSeq[0].Ty := cubicalS1Ty.{4} Γ₁.1
abbrev Γ₁S1 : cubicalUHomSeq.CObj := Γ₁.snoc (by decide) S1_₁
abbrev base₁ : Γ₁.1 ⟶ cubicalUHomSeq[0].Tm := cubicalS1BaseTm.{4} Γ₁.1
theorem base₁_tp : base₁ ≫ cubicalUHomSeq[0].tp = S1_₁ := cubicalS1BaseTm_tp.{4} Γ₁.1

theorem vP₁_tp :
    vP₁ ≫ cubicalUHomSeq[1].tp =
      (cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).Pi
        ((cubicalUHomSeq.homSucc 0 (by decide)).wkU Γ₁S1.1) := by
  refine (cubicalUHomSeq[1].var_tp PFamTy).trans ?_
  refine ((cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).Pi_comp d₁ S1_₀ (cubicalS1Ty_comp.{4} d₁) U₀_S1).symm.trans ?_
  exact congrArg ((cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).Pi)
    ((cubicalUHomSeq.homSucc 0 (by decide)).comp_wkU _)

abbrev vP_unLam : Γ₁S1.1 ⟶ cubicalUHomSeq[1].Tm :=
  (cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).unLam
    ((cubicalUHomSeq.homSucc 0 (by decide)).wkU Γ₁S1.1) vP₁ vP₁_tp

theorem vP_unLam_tp :
    vP_unLam ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0 (by decide)).wkU Γ₁S1.1 :=
  (cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).unLam_tp _ _ _

/-- The family `P x : Type 0` in context `(P : S1 → Type 0, x : S1)`. -/
def P_ty₁ : Γ₁S1.1 ⟶ cubicalUHomSeq[0].Ty :=
  cubicalUHomSeq.el (i := 0) (by decide) vP_unLam vP_unLam_tp

/-- The fiber `P base : Type 0` in context `(P : S1 → Type 0)`. -/
def P_base₁ : Γ₁.1 ⟶ cubicalUHomSeq[0].Ty :=
  cubicalUHomSeq[0].sec S1_₁ base₁ base₁_tp ≫ P_ty₁

abbrev Γ₂ : cubicalUHomSeq.CObj := Γ₁.snoc (by decide) P_base₁
abbrev d₂ : Γ₂.1 ⟶ Γ₁.1 := cubicalUHomSeq[0].disp P_base₁
abbrev b₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var P_base₁
theorem b₂_tp : b₂ ≫ cubicalUHomSeq[0].tp = d₂ ≫ P_base₁ := cubicalUHomSeq[0].var_tp P_base₁

abbrev S1_₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty := cubicalS1Ty.{4} Γ₂.1
abbrev Γ₂S1 : cubicalUHomSeq.CObj := Γ₂.snoc (by decide) S1_₂
abbrev base₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Tm := cubicalS1BaseTm.{4} Γ₂.1
theorem base₂_tp : base₂ ≫ cubicalUHomSeq[0].tp = S1_₂ := cubicalS1BaseTm_tp.{4} Γ₂.1
abbrev loop₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Tm := cubicalS1LoopTm Γ₂.1
theorem loop₂_tp :
    loop₂ ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.idIntro 0 (by decide)).Id base₂ base₂ base₂_tp base₂_tp :=
  cubicalS1LoopTm_tp Γ₂.1

/-- `P x : Type 0` in context `(P, b, x : S1)`. -/
def P_ty₂ : Γ₂S1.1 ⟶ cubicalUHomSeq[0].Ty :=
  cubicalUHomSeq[0].substWk d₂ S1_₁ S1_₂ (cubicalS1Ty_comp.{4} d₂) ≫ P_ty₁

theorem sec_base₂_comp_P_ty₂ :
    cubicalUHomSeq[0].sec S1_₂ base₂ base₂_tp ≫ P_ty₂ = d₂ ≫ P_base₁ := by
  dsimp only [P_ty₂, P_base₁]
  have hsec : cubicalUHomSeq[0].sec S1_₂ base₂ base₂_tp ≫
      cubicalUHomSeq[0].substWk d₂ S1_₁ S1_₂ (cubicalS1Ty_comp.{4} d₂) =
      d₂ ≫ cubicalUHomSeq[0].sec S1_₁ base₁ base₁_tp := by
    apply (cubicalUHomSeq[0].disp_pullback S1_₁).hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cubicalUHomSeq[0].substWk_var ..)).trans
        ((cubicalUHomSeq[0].sec_var ..).trans ((cubicalS1BaseTm_comp.{4} d₂).symm.trans
          ((congrArg (d₂ ≫ ·) (cubicalUHomSeq[0].sec_var ..).symm).trans (Category.assoc _ _ _).symm))))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cubicalUHomSeq[0].substWk_disp ..)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d₂) (cubicalUHomSeq[0].sec_disp ..)).trans
          ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
            ((congrArg (d₂ ≫ ·) (cubicalUHomSeq[0].sec_disp ..).symm).trans (Category.assoc _ _ _).symm))))))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P_ty₁) hsec).trans (Category.assoc _ _ _))

/-! ### 2. Transport `trLoop₂ := Identity.rec (fun x _ => P x) b S1.loop` in `Γ₂` -/

abbrev Γ_tr₂_CObj : cubicalUHomSeq.CObj :=
  Γ₂S1.snoc (by decide) ((cubicalUHomSeq.idIntro 0 (by decide)).weakenId base₂ base₂_tp)
abbrev d_tr₂_z : Γ_tr₂_CObj.1 ⟶ Γ₂S1.1 :=
  cubicalUHomSeq[0].disp ((cubicalUHomSeq.idIntro 0 (by decide)).weakenId base₂ base₂_tp)

/-- Motive `M_tr₂ := fun x _ => P x : Γ_tr₂ ⟶ Ty[0]`. -/
def M_tr₂ : Γ_tr₂_CObj.1 ⟶ cubicalUHomSeq[0].Ty := d_tr₂_z ≫ P_ty₂

theorem reflInst_base₂_comp_M_tr₂ :
    (cubicalUHomSeq.idIntro 0 (by decide)).reflInst base₂ base₂_tp ≫ M_tr₂ = d₂ ≫ P_base₁ := by
  dsimp only [M_tr₂]
  have hd : (cubicalUHomSeq.idIntro 0 (by decide)).reflInst base₂ base₂_tp ≫ d_tr₂_z =
      cubicalUHomSeq[0].sec S1_₂ base₂ base₂_tp :=
    cubicalUHomSeq[0].substCons_disp _ _ _ _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P_ty₂) hd).trans sec_base₂_comp_P_ty₂)

abbrev σ_loop₂ : Γ₂.1 ⟶ Γ_tr₂_CObj.1 :=
  (cubicalUHomSeq.idIntro 0 (by decide)).motiveInst base₂ base₂_tp base₂ base₂_tp loop₂ loop₂_tp

theorem σ_loop₂_comp_M_tr₂ : σ_loop₂ ≫ M_tr₂ = d₂ ≫ P_base₁ := by
  dsimp only [M_tr₂]
  have h1' : σ_loop₂ ≫ d_tr₂_z =
      cubicalUHomSeq[0].substCons (𝟙 Γ₂.1) S1_₂ base₂ (by rw [Category.id_comp, base₂_tp]) :=
    cubicalUHomSeq[0].substCons_disp _ _ _ _
  have hd : σ_loop₂ ≫ d_tr₂_z = cubicalUHomSeq[0].sec S1_₂ base₂ base₂_tp := by
    apply (cubicalUHomSeq[0].disp_pullback S1_₂).hom_ext
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cubicalUHomSeq[0].var S1_₂) h1').trans
        ((cubicalUHomSeq[0].substCons_var _ _ _ _).trans (cubicalUHomSeq[0].sec_var _ _ _).symm))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cubicalUHomSeq[0].disp S1_₂) h1').trans
        ((cubicalUHomSeq[0].substCons_disp _ _ _ _).trans (cubicalUHomSeq[0].sec_disp _ _ _).symm))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P_ty₂) hd).trans sec_base₂_comp_P_ty₂)

/-- `trLoop₂ := Identity.rec (fun x _ => P x) b S1.loop : Γ₂ ⟶ Tm[0]`. -/
def trLoop₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Tm :=
  (cubicalUHomSeq.idElim 0 0 (by decide) (by decide)).idRec base₂ base₂_tp
    ((cubicalUHomSeq.idIntro 0 (by decide)).weakenId base₂ base₂_tp) rfl M_tr₂ b₂
    (b₂_tp.trans reflInst_base₂_comp_M_tr₂.symm)
    base₂ base₂_tp loop₂ loop₂_tp

theorem trLoop₂_tp : trLoop₂ ≫ cubicalUHomSeq[0].tp = d₂ ≫ P_base₁ :=
  ((cubicalUHomSeq.idElim 0 0 (by decide) (by decide)).idRec_tp base₂ base₂_tp
    ((cubicalUHomSeq.idIntro 0 (by decide)).weakenId base₂ base₂_tp) rfl M_tr₂ b₂
    (b₂_tp.trans reflInst_base₂_comp_M_tr₂.symm)
    base₂ base₂_tp loop₂ loop₂_tp).trans σ_loop₂_comp_M_tr₂

/-! ### 3. Context `Γ₃ = (P, b, l : Id (P base) (trLoop₂) b)` and `Γ₃S1` -/

abbrev Id₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.idIntro 0 (by decide)).Id trLoop₂ b₂ trLoop₂_tp b₂_tp

abbrev Γ₃ : cubicalUHomSeq.CObj := Γ₂.snoc (by decide) Id₂
abbrev d₃ : Γ₃.1 ⟶ Γ₂.1 := cubicalUHomSeq[0].disp Id₂
abbrev b₃ : Γ₃.1 ⟶ cubicalUHomSeq[0].Tm := d₃ ≫ b₂
theorem b₃_tp : b₃ ≫ cubicalUHomSeq[0].tp = d₃ ≫ d₂ ≫ P_base₁ :=
  (Category.assoc _ _ _).trans (congrArg (d₃ ≫ ·) b₂_tp)
abbrev trLoop₃ : Γ₃.1 ⟶ cubicalUHomSeq[0].Tm := d₃ ≫ trLoop₂
theorem trLoop₃_tp : trLoop₃ ≫ cubicalUHomSeq[0].tp = d₃ ≫ d₂ ≫ P_base₁ :=
  (Category.assoc _ _ _).trans (congrArg (d₃ ≫ ·) trLoop₂_tp)
abbrev l₃ : Γ₃.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var Id₂
theorem l₃_tp :
    l₃ ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.idIntro 0 (by decide)).Id trLoop₃ b₃ trLoop₃_tp b₃_tp :=
  (cubicalUHomSeq[0].var_tp Id₂).trans
    ((cubicalUHomSeq.idIntro 0 (by decide)).Id_comp d₃ trLoop₂ b₂ trLoop₂_tp b₂_tp).symm

abbrev S1_₃ : Γ₃.1 ⟶ cubicalUHomSeq[0].Ty := cubicalS1Ty.{4} Γ₃.1
abbrev Γ₃S1 : cubicalUHomSeq.CObj := Γ₃.snoc (by decide) S1_₃
abbrev base₃ : Γ₃.1 ⟶ cubicalUHomSeq[0].Tm := cubicalS1BaseTm.{4} Γ₃.1
theorem base₃_tp : base₃ ≫ cubicalUHomSeq[0].tp = S1_₃ := cubicalS1BaseTm_tp.{4} Γ₃.1

/-- `P x : Type 0` in context `(P, b, l, x : S1)`. -/
def P_ty₃ : Γ₃S1.1 ⟶ cubicalUHomSeq[0].Ty :=
  cubicalUHomSeq[0].substWk d₃ S1_₂ S1_₃ (cubicalS1Ty_comp.{4} d₃) ≫ P_ty₂

theorem sec_base₃_comp_P_ty₃ :
    cubicalUHomSeq[0].sec S1_₃ base₃ base₃_tp ≫ P_ty₃ = d₃ ≫ d₂ ≫ P_base₁ := by
  dsimp only [P_ty₃]
  have hsec : cubicalUHomSeq[0].sec S1_₃ base₃ base₃_tp ≫
      cubicalUHomSeq[0].substWk d₃ S1_₂ S1_₃ (cubicalS1Ty_comp.{4} d₃) =
      d₃ ≫ cubicalUHomSeq[0].sec S1_₂ base₂ base₂_tp := by
    apply (cubicalUHomSeq[0].disp_pullback S1_₂).hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cubicalUHomSeq[0].substWk_var ..)).trans
        ((cubicalUHomSeq[0].sec_var ..).trans ((cubicalS1BaseTm_comp.{4} d₃).symm.trans
          ((congrArg (d₃ ≫ ·) (cubicalUHomSeq[0].sec_var ..).symm).trans (Category.assoc _ _ _).symm))))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cubicalUHomSeq[0].substWk_disp ..)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ d₃) (cubicalUHomSeq[0].sec_disp ..)).trans
          ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
            ((congrArg (d₃ ≫ ·) (cubicalUHomSeq[0].sec_disp ..).symm).trans (Category.assoc _ _ _).symm))))))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ P_ty₂) hsec).trans
      ((Category.assoc _ _ _).trans (congrArg (d₃ ≫ ·) sec_base₂_comp_P_ty₂)))

/-! ### 4. Fiberwise projections, `trLoop₂` evaluation, and `ind₀Term` -/

abbrev γP {I : CubeCat} (γ : Γ₃.1.obj (op I)) : DepFibFam.{0} (cubicalS1.pull (CubeCat.toZero I)) :=
  fibUAtDepFibFam P_ty₃ I γ

abbrev γPbase {I : CubeCat} (γ : Γ₃.1.obj (op I)) : FibFam.{0} I :=
  ((d₃ ≫ d₂ ≫ P_base₁).app (op I) γ).down

abbrev γM {I : CubeCat} (γ : Γ₃.1.obj (op I)) : FibFam.{0} (CubeCat.prod I CubeCat.one) :=
  fibUAtDepFibAt P_ty₃ γ (CubeCat.wk I) (cubicalS1Loop (CubeCat.snd I CubeCat.one 0))

/-- Helper: evaluating `sec S1_₃ base₃` at `γ` gives `⟨γ, cubicalS1Base⟩`. -/
theorem sec_base₃_app {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    (cubicalUHomSeq[0].sec S1_₃ base₃ base₃_tp).app (op I) γ =
      ⟨γ, (cubicalS1Base : (S1_₃.app (op I) γ).down.fam.fiber (𝟙 I))⟩ := by
  have hdisp : ((cubicalUHomSeq[0].sec S1_₃ base₃ base₃_tp).app (op I) γ).1 = γ := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (cubicalUHomSeq[0].sec_disp S1_₃ base₃ base₃_tp) (op I)) γ
    exact h
  have hvar := congrArg ULift.down
    (ConcreteCategory.congr_hom (NatTrans.congr_app (cubicalUHomSeq[0].sec_var S1_₃ base₃ base₃_tp) (op I)) γ)
  exact Sigma.ext hdisp (Sigma.ext_iff.mp hvar).2

/-- Helper: `fibUAtDepFibAt P_ty₃ γ (𝟙 I) cubicalS1Base = γPbase γ`. -/
theorem fibUAtDepFibAt_base_eq {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    fibUAtDepFibAt P_ty₃ γ (𝟙 I) cubicalS1Base = γPbase γ := by
  have hsec := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app sec_base₃_comp_P_ty₃ (op I)) γ)
  have hsec' : (P_ty₃.app (op I) ⟨γ, (cubicalS1Base : (S1_₃.app (op I) γ).down.fam.fiber (𝟙 I))⟩).down = γPbase γ := by
    have h := sec_base₃_app γ
    exact (congrArg (fun p => (P_ty₃.app (op I) p).down) h.symm).trans hsec
  exact (fibUAtDepFibAt_id_eq P_ty₃ (I := op I) ⟨γ, (cubicalS1Base : (S1_₃.app (op I) γ).down.fam.fiber (𝟙 I))⟩).trans hsec'

theorem γM_pull_face0 {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    (γM γ).pull (CubeCat.face0 I) = γPbase γ := by
  have h1 := fibUAtDepFibAt_pull P_ty₃ γ (CubeCat.face0 I) (CubeCat.wk I)
    (cubicalS1Loop (CubeCat.snd I CubeCat.one 0))
  refine h1.trans ?_
  refine (?_ : fibUAtDepFibAt P_ty₃ γ (CubeCat.face0 I ≫ CubeCat.wk I) _ = fibUAtDepFibAt P_ty₃ γ (𝟙 I) cubicalS1Base).trans
    (fibUAtDepFibAt_base_eq γ)
  have hgen : ∀ (f₁ f₂ : I ⟶ I) (_ : f₁ = f₂)
      (a₁ : (cubicalS1.pull (CubeCat.toZero I)).fam.fiber f₁)
      (a₂ : (cubicalS1.pull (CubeCat.toZero I)).fam.fiber f₂),
      HEq a₁ a₂ → fibUAtDepFibAt P_ty₃ γ f₁ a₁ = fibUAtDepFibAt P_ty₃ γ f₂ a₂ := by
    rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
  refine hgen (CubeCat.face0 I ≫ CubeCat.wk I) (𝟙 I) (CubeCat.face0_wk I) _ _ ?_
  change HEq (cubicalS1.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ CubeCat.toZero I) (cubicalS1Loop (CubeCat.snd I CubeCat.one 0))) cubicalS1Base
  rw [cubicalS1Loop_restr]
  have h0 : FreeDM.subst (CubeCat.face0 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.bot :=
    congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0
  rw [h0, cubicalS1Loop_bot]
  have hc : ∀ (u₁ u₂ : I ⟶ CubeCat.zero), u₁ = u₂ →
      HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
  exact hc _ _ (cubeCat_toZero_eq _ _)

theorem γM_pull_face1 {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    (γM γ).pull (CubeCat.face1 I) = γPbase γ := by
  have h1 := fibUAtDepFibAt_pull P_ty₃ γ (CubeCat.face1 I) (CubeCat.wk I)
    (cubicalS1Loop (CubeCat.snd I CubeCat.one 0))
  refine h1.trans ?_
  refine (?_ : fibUAtDepFibAt P_ty₃ γ (CubeCat.face1 I ≫ CubeCat.wk I) _ = fibUAtDepFibAt P_ty₃ γ (𝟙 I) cubicalS1Base).trans
    (fibUAtDepFibAt_base_eq γ)
  have hgen : ∀ (f₁ f₂ : I ⟶ I) (_ : f₁ = f₂)
      (a₁ : (cubicalS1.pull (CubeCat.toZero I)).fam.fiber f₁)
      (a₂ : (cubicalS1.pull (CubeCat.toZero I)).fam.fiber f₂),
      HEq a₁ a₂ → fibUAtDepFibAt P_ty₃ γ f₁ a₁ = fibUAtDepFibAt P_ty₃ γ f₂ a₂ := by
    rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
  refine hgen (CubeCat.face1 I ≫ CubeCat.wk I) (𝟙 I) (CubeCat.face1_wk I) _ _ ?_
  change HEq (cubicalS1.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ CubeCat.toZero I) (cubicalS1Loop (CubeCat.snd I CubeCat.one 0))) cubicalS1Base
  rw [cubicalS1Loop_restr]
  have h1' : FreeDM.subst (CubeCat.face1 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.top :=
    congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0
  rw [h1', cubicalS1Loop_top]
  have hc : ∀ (u₁ u₂ : I ⟶ CubeCat.zero), u₁ = u₂ →
      HEq (cubicalS1Base (f := u₁)) (cubicalS1Base (f := u₂)) := by rintro _ _ rfl; rfl
  exact hc _ _ (cubeCat_toZero_eq _ _)

abbrev γb {I : CubeCat} (γ : Γ₃.1.obj (op I)) : (γPbase γ).fam.fiber (𝟙 I) :=
  cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (𝟙 I))
    (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app b₃_tp (op I)) γ)))
    (b₃.app (op I) γ).down.2

abbrev γtr {I : CubeCat} (γ : Γ₃.1.obj (op I)) : (γPbase γ).fam.fiber (𝟙 I) :=
  cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (𝟙 I))
    (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app trLoop₃_tp (op I)) γ)))
    (trLoop₃.app (op I) γ).down.2

abbrev γl {I : CubeCat} (γ : Γ₃.1.obj (op I)) : SwanIdElem (γPbase γ).fam (γtr γ) (γb γ) (𝟙 I) :=
  cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (𝟙 I))
    (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app l₃_tp (op I)) γ)))
    (l₃.app (op I) γ).down.2

/-- The Kan filler of `γb γ` along the loop fiber `γM γ`. -/
def γs {I : CubeCat} (γ : Γ₃.1.obj (op I)) : (γM γ).fam.fiber (𝟙 (CubeCat.prod I CubeCat.one)) :=
  (γM γ).comp.fill (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot (botTube (γM γ).fam (𝟙 _))
    (cast (congrArg (γM γ).fam.fiber (by rw [Category.comp_id, Category.id_comp]))
      (cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (𝟙 I)) (γM_pull_face0 γ).symm) (γb γ)))
    (fun _ h => False.elim (Face.not_holds_bot h))

/-- `σ_loop₂` parts at `d₃ γ`. -/
theorem σ_loop₂_app_parts {I : CubeCat} (γ₂ : Γ₂.1.obj (op I)) :
    let x : Γ_tr₂_CObj.1.obj (op I) := σ_loop₂.app (op I) γ₂
    x.1.1 = γ₂ ∧ x.1.2 = cubicalS1Base ∧
    HEq (motiveCtxSwanElem base₂ base₂_tp x) (cubicalS1LoopSwanAt I) := by
  intro x
  let σb := cubicalUHomSeq[0].substCons (𝟙 Γ₂.1) S1_₂ base₂ (by rw [Category.id_comp, base₂_tp])
  have hσb_d : σb ≫ cubicalUHomSeq[0].disp S1_₂ = 𝟙 Γ₂.1 :=
    cubicalUHomSeq[0].substCons_disp (𝟙 Γ₂.1) S1_₂ base₂ (by rw [Category.id_comp, base₂_tp])
  have hσb_v : σb ≫ cubicalUHomSeq[0].var S1_₂ = base₂ :=
    cubicalUHomSeq[0].substCons_var (𝟙 Γ₂.1) S1_₂ base₂ (by rw [Category.id_comp, base₂_tp])
  have hloop_tp : loop₂ ≫ cubicalUHomSeq[0].tp = σb ≫ (cubicalUHomSeq.idIntro 0 (by decide)).weakenId base₂ base₂_tp := by
    rw [loop₂_tp, PolymorphicIdIntro.weakenId, ← (cubicalUHomSeq.idIntro 0 (by decide)).Id_comp]
    have hcongr : ∀ (X₁ X₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty) (_ : X₁ = X₂)
        (u₁ v₁ u₂ v₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Tm) (_ : u₁ = u₂) (_ : v₁ = v₂)
        (hu₁ : u₁ ≫ cubicalUHomSeq[0].tp = X₁) (hv₁ : v₁ ≫ cubicalUHomSeq[0].tp = X₁)
        (hu₂ : u₂ ≫ cubicalUHomSeq[0].tp = X₂) (hv₂ : v₂ ≫ cubicalUHomSeq[0].tp = X₂),
        (cubicalUHomSeq.idIntro 0 (by decide)).Id (A := X₁) u₁ v₁ hu₁ hv₁ =
        (cubicalUHomSeq.idIntro 0 (by decide)).Id (A := X₂) u₂ v₂ hu₂ hv₂ := by
      rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
    exact hcongr _ _
      ((Category.id_comp _).symm.trans ((congrArg (· ≫ S1_₂) hσb_d.symm).trans (Category.assoc _ _ _)))
      _ _ _ _
      ((Category.id_comp _).symm.trans ((congrArg (· ≫ base₂) hσb_d.symm).trans (Category.assoc _ _ _)))
      hσb_v.symm _ _ _ _
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (cubicalUHomSeq[0].substCons_disp σb ((cubicalUHomSeq.idIntro 0 (by decide)).weakenId base₂ base₂_tp) loop₂ hloop_tp) (op I)) γ₂
  have h2d := ConcreteCategory.congr_hom (NatTrans.congr_app hσb_d (op I)) γ₂
  have h2v := ConcreteCategory.congr_hom (NatTrans.congr_app hσb_v (op I)) γ₂
  have hvar := ConcreteCategory.congr_hom (NatTrans.congr_app
    (cubicalUHomSeq[0].substCons_var σb ((cubicalUHomSeq.idIntro 0 (by decide)).weakenId base₂ base₂_tp) loop₂ hloop_tp) (op I)) γ₂
  have hsnd : ∀ {p q : Σ X : FibFam.{0} I, X.fam.fiber (𝟙 I)}, p = q → HEq p.2 q.2 := by
    rintro _ _ rfl; rfl
  refine ⟨(congrArg Sigma.fst h1).trans h2d, ?_, (motiveCtxSwanElem_heq base₂ base₂_tp x).trans (hsnd (congrArg ULift.down hvar))⟩
  have hx1 : x.1 = σb.app (op I) γ₂ := h1
  exact eq_of_heq ((show HEq x.1.2 (σb.app (op I) γ₂).2 from by rw [hx1]).trans (hsnd (congrArg ULift.down h2v)))

/-- Key evaluation: `(M_tr₂.app (op (I × 1)) (swanJLine base₂ base₂_tp (σ_loop₂ (d₃ γ)))).down = γM γ`. -/
theorem trLoop₂_C_line_eq {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    let γ₂ := d₃.app (op I) γ
    let x := σ_loop₂.app (op I) γ₂
    (M_tr₂.app (op (CubeCat.prod I CubeCat.one)) (swanJLine base₂ base₂_tp x)).down = γM γ := by
  intro γ₂ x
  obtain ⟨hx11, hx12, hsw⟩ := σ_loop₂_app_parts γ₂
  have hsw_p : HEq (motiveCtxSwanElem base₂ base₂_tp x).1.1.1 (cubicalS1LoopSwanAt I).1.1.1 := by
    have hproj : ∀ (c₁ c₂ : (cubicalS1.pull (CubeCat.toZero I)).fam.fiber (𝟙 I)) (_ : c₁ = c₂)
        (s₁ : SwanIdElem (cubicalS1.pull (CubeCat.toZero I)).fam cubicalS1Base c₁ (𝟙 I))
        (s₂ : SwanIdElem (cubicalS1.pull (CubeCat.toZero I)).fam cubicalS1Base c₂ (𝟙 I)),
        HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 := by
      rintro _ _ rfl _ _ hs; cases eq_of_heq hs; rfl
    exact hproj x.1.2 cubicalS1Base hx12 (motiveCtxSwanElem base₂ base₂_tp x) (cubicalS1LoopSwanAt I) hsw
  dsimp only [M_tr₂, γM, P_ty₃, fibUAtDepFibAt]
  apply congrArg ULift.down
  apply congrArg (P_ty₂.app (op (CubeCat.prod I CubeCat.one)))
  -- Compare `(d_tr₂_z (swanJLine base₂ base₂_tp x))` with `substWk d₃ ... (fibUAtExtPt γ (wk I) loop)`
  have h1 : (d_tr₂_z.app (op (CubeCat.prod I CubeCat.one)) (swanJLine base₂ base₂_tp x)).1 =
      Γ₂.1.map (CubeCat.wk I).op γ₂ := by
    change (swanJLine base₂ base₂_tp x).1.1 = _; dsimp only [swanJLine, fibUAtExtPt]; rw [hx11]
  have h2 : ((cubicalUHomSeq[0].substWk d₃ S1_₂ S1_₃ (cubicalS1Ty_comp.{4} d₃)).app (op (CubeCat.prod I CubeCat.one))
      (fibUAtExtPt (A := S1_₃) γ (CubeCat.wk I) (cubicalS1Loop (CubeCat.snd I CubeCat.one 0)))).1 =
      Γ₂.1.map (CubeCat.wk I).op γ₂ := by
    have hdisp := ConcreteCategory.congr_hom
      (NatTrans.congr_app (cubicalUHomSeq[0].substWk_disp d₃ S1_₂ S1_₃ (cubicalS1Ty_comp.{4} d₃))
        (op (CubeCat.prod I CubeCat.one)))
      (fibUAtExtPt (A := S1_₃) γ (CubeCat.wk I) (cubicalS1Loop (CubeCat.snd I CubeCat.one 0)))
    exact hdisp.trans (ConcreteCategory.congr_hom (d₃.naturality (CubeCat.wk I).op) γ)
  refine Sigma.ext (h1.trans h2.symm) ?_
  have hfst : HEq (d_tr₂_z.app (op (CubeCat.prod I CubeCat.one)) (swanJLine base₂ base₂_tp x)).2
      (cubicalS1Loop (f := (CubeCat.wk I ≫ 𝟙 I) ≫ CubeCat.toZero I) (CubeCat.snd I CubeCat.one 0)) := by
    refine (cast_heq _ _).trans (hsw_p.trans ?_)
    dsimp only [cubicalS1LoopSwanAt, cubicalS1LoopPath]
    exact HEq.rfl
  have hsnd : HEq ((cubicalUHomSeq[0].substWk d₃ S1_₂ S1_₃ (cubicalS1Ty_comp.{4} d₃)).app (op (CubeCat.prod I CubeCat.one))
      (fibUAtExtPt (A := S1_₃) γ (CubeCat.wk I) (cubicalS1Loop (CubeCat.snd I CubeCat.one 0)))).2
      (cubicalS1Loop (f := (CubeCat.wk I ≫ 𝟙 I) ≫ CubeCat.toZero I) (CubeCat.snd I CubeCat.one 0)) := by
    have hvar := congrArg ULift.down (ConcreteCategory.congr_hom
      (NatTrans.congr_app (cubicalUHomSeq[0].substWk_var d₃ S1_₂ S1_₃ (cubicalS1Ty_comp.{4} d₃))
        (op (CubeCat.prod I CubeCat.one)))
      (fibUAtExtPt (A := S1_₃) γ (CubeCat.wk I) (cubicalS1Loop (CubeCat.snd I CubeCat.one 0))))
    have hsubst_snd : HEq ((cubicalUHomSeq[0].substWk d₃ S1_₂ S1_₃ (cubicalS1Ty_comp.{4} d₃)).app (op (CubeCat.prod I CubeCat.one))
        (fibUAtExtPt (A := S1_₃) γ (CubeCat.wk I) (cubicalS1Loop (CubeCat.snd I CubeCat.one 0)))).2
        (fibUAtExtPt (A := S1_₃) γ (CubeCat.wk I) (cubicalS1Loop (CubeCat.snd I CubeCat.one 0))).2 :=
      (Sigma.ext_iff.mp hvar).2
    refine hsubst_snd.trans ((cast_heq _ _).trans ?_)
    have hc : ∀ (u₁ u₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.zero), u₁ = u₂ →
        HEq (cubicalS1Loop (f := u₁) (CubeCat.snd I CubeCat.one 0))
          (cubicalS1Loop (f := u₂) (CubeCat.snd I CubeCat.one 0)) := by rintro _ _ rfl; rfl
    exact hc _ _ (cubeCat_toZero_eq _ _)
  exact hfst.trans hsnd.symm

/-- Key evaluation: `γtr γ ≍ (γM γ).fam.restr (CubeCat.face1 I) (𝟙 _) (γs γ)`. -/
theorem γtr_heq_γs_face1 {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    HEq (γtr γ) ((γM γ).fam.restr (CubeCat.face1 I) (𝟙 (CubeCat.prod I CubeCat.one)) (γs γ)) := by
  let γ₂ := d₃.app (op I) γ
  let x := σ_loop₂.app (op I) γ₂
  obtain ⟨hx11, hx12, hsw⟩ := σ_loop₂_app_parts γ₂
  have hφ : (motiveCtxSwanElem base₂ base₂_tp x).1.2 = Face.bot := by
    have hproj : ∀ (c₁ c₂ : (cubicalS1.pull (CubeCat.toZero I)).fam.fiber (𝟙 I)) (_ : c₁ = c₂)
        (s₁ : SwanIdElem (cubicalS1.pull (CubeCat.toZero I)).fam cubicalS1Base c₁ (𝟙 I))
        (s₂ : SwanIdElem (cubicalS1.pull (CubeCat.toZero I)).fam cubicalS1Base c₂ (𝟙 I)),
        HEq s₁ s₂ → s₁.1.2 = s₂.1.2 := by
      rintro _ _ rfl _ _ hs; cases eq_of_heq hs; rfl
    exact hproj x.1.2 cubicalS1Base hx12 (motiveCtxSwanElem base₂ base₂_tp x) (cubicalS1LoopSwanAt I) hsw
  have hC := trLoop₂_C_line_eq γ
  have hb₀ : HEq (b₂.app (op I) x.1.1).down.2
      (cast (congrArg (γM γ).fam.fiber
        (by simp only [Category.id_comp, Category.comp_id] : 𝟙 I ≫ CubeCat.face0 I = CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)))
        (cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (𝟙 I)) (γM_pull_face0 γ).symm) (γb γ))) := by
    have hx_eq : HEq (b₂.app (op I) x.1.1).down.2 (b₂.app (op I) γ₂).down.2 := by
      have h' := congrArg (fun u => (b₂.app (op I) u).down) hx11
      have hsnd : ∀ {p q : Σ X : FibFam.{0} I, X.fam.fiber (𝟙 I)}, p = q → HEq p.2 q.2 := by rintro _ _ rfl; rfl
      exact hsnd h'
    exact hx_eq.trans ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
  let M' : cubicalUHomSeq[0].ext ((cubicalUHomSeq.idIntro 0 (by decide)).Id (cubicalUHomSeq[0].disp S1_₂ ≫ base₂)
      (cubicalUHomSeq[0].var S1_₂) _ _) ⟶ cubicalUHomSeq[0].Ty := eqToHom rfl ≫ M_tr₂
  have hM' : M' = M_tr₂ := (congrArg (· ≫ M_tr₂) (eqToHom_refl _ rfl)).trans (Category.id_comp M_tr₂)
  have hb_tp' : b₂ ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.idIntro 0 (by decide)).reflInst base₂ base₂_tp ≫ M' :=
    b₂_tp.trans (reflInst_base₂_comp_M_tr₂.symm.trans (congrArg _ hM'.symm))
  have hj := swanJElim_bot_app0 base₂ base₂_tp M' b₂ hb_tp' x hφ (γM γ)
    ((congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hM' (op (CubeCat.prod I CubeCat.one))) _)).trans hC)
    _ hb₀
  have hfill1 := (γM γ).comp.fill_face1 (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot (botTube (γM γ).fam (𝟙 _))
    (cast (congrArg (γM γ).fam.fiber (by rw [Category.comp_id, Category.id_comp]))
      (cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (𝟙 I)) (γM_pull_face0 γ).symm) (γb γ)))
    (fun _ h => False.elim (Face.not_holds_bot h))
  exact (cast_heq _ _).trans (hj.trans (heq_of_eq hfill1.symm))

/-- Extract the vertical path `γq γ : (γM γ).fam.fiber (CubeCat.wk I ≫ CubeCat.face1 I)` from `γl γ`. -/
def γq {I : CubeCat} (γ : Γ₃.1.obj (op I)) : (γM γ).fam.fiber (CubeCat.wk I ≫ CubeCat.face1 I) :=
  cast (congrArg (γM γ).fam.fiber (by rw [Category.comp_id]))
    (cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (CubeCat.wk I ≫ 𝟙 I)) (γM_pull_face1 γ).symm)
      (γl γ).1.1.1)

theorem γq_face0 {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    HEq ((γM γ).fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ CubeCat.face1 I) (γq γ))
      ((γM γ).fam.restr (CubeCat.face1 I) (𝟙 (CubeCat.prod I CubeCat.one)) (γs γ)) := by
  dsimp only [γq]
  have hcast : ∀ (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂)
      (y : (γM γ).fam.fiber g₁),
      HEq ((γM γ).fam.restr (CubeCat.face0 I) g₂ (cast (congrArg (γM γ).fam.fiber hg) y))
        ((γM γ).fam.restr (CubeCat.face0 I) g₁ y) := by rintro _ _ rfl _; rfl
  refine (hcast _ _ (by rw [Category.comp_id]) _).trans ?_
  have haux : ∀ (Y₁ Y₂ : FibFam.{0} I) (_ : Y₁ = Y₂) (y : Y₂.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
      HEq (Y₁.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I)
        (cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (CubeCat.wk I ≫ 𝟙 I)) ‹Y₁ = Y₂›.symm) y))
        (Y₂.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) y) := by rintro _ _ rfl _; rfl
  exact (haux ((γM γ).pull (CubeCat.face1 I)) (γPbase γ) (γM_pull_face1 γ) (γl γ).1.1.1).trans
    (((γl γ).1.1.2.1.trans (heq_of_eq ((γPbase γ).fam.restr_id (𝟙 I) (γtr γ)))).trans (γtr_heq_γs_face1 γ))

theorem γq_face1 {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    HEq ((γM γ).fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ CubeCat.face1 I) (γq γ)) (γb γ) := by
  dsimp only [γq]
  have hcast : ∀ (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂)
      (y : (γM γ).fam.fiber g₁),
      HEq ((γM γ).fam.restr (CubeCat.face1 I) g₂ (cast (congrArg (γM γ).fam.fiber hg) y))
        ((γM γ).fam.restr (CubeCat.face1 I) g₁ y) := by rintro _ _ rfl _; rfl
  refine (hcast _ _ (by rw [Category.comp_id]) _).trans ?_
  have haux : ∀ (Y₁ Y₂ : FibFam.{0} I) (_ : Y₁ = Y₂) (y : Y₂.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
      HEq (Y₁.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I)
        (cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (CubeCat.wk I ≫ 𝟙 I)) ‹Y₁ = Y₂›.symm) y))
        (Y₂.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) y) := by rintro _ _ rfl _; rfl
  exact (haux ((γM γ).pull (CubeCat.face1 I)) (γPbase γ) (γM_pull_face1 γ) (γl γ).1.1.1).trans
    ((γl γ).1.1.2.2.trans (heq_of_eq ((γPbase γ).fam.restr_id (𝟙 I) (γb γ))))

/-- The composed loop section `γℓ γ : (γP γ).fam.fiber (CubeCat.wk I) (cubicalS1Loop ...)`
    whose `i = 0` and `i = 1` endpoints both equal `γb γ`! -/
def γℓ {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    (γP γ).fam.fiber (CubeCat.wk I) (cubicalS1Loop (CubeCat.snd I CubeCat.one 0)) :=
  lineComposeRight (γM γ) (γs γ) (γq γ) (γq_face0 γ)

/-- `γb γ` viewed in `(γP γ).fam.fiber (𝟙 I) cubicalS1Base`. -/
def γbDep {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    (γP γ).fam.fiber (𝟙 I) cubicalS1Base :=
  cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (𝟙 I)) (fibUAtDepFibAt_base_eq γ).symm) (γb γ)

theorem γbDep_heq_γb {I : CubeCat} (γ : Γ₃.1.obj (op I)) : HEq (γbDep γ) (γb γ) :=
  cast_heq _ _

theorem γℓ_face0 {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    HEq ((γP γ).fam.restr (CubeCat.face0 I) (CubeCat.wk I) (γℓ γ)) (γbDep γ) := by
  have h1 : HEq ((γP γ).fam.restr (CubeCat.face0 I) (CubeCat.wk I) (γℓ γ))
      ((γM γ).fam.restr (CubeCat.face0 I) (𝟙 (CubeCat.prod I CubeCat.one)) (γℓ γ)) :=
    cast_heq _ _
  refine h1.trans ((lineComposeRight_face0 (γM γ) (γs γ) (γq γ) (γq_face0 γ)).trans ?_)
  dsimp only [γs, γbDep]
  refine (heq_of_eq ((γM γ).comp.fill_face0 (𝟙 _) Face.bot (botTube (γM γ).fam (𝟙 _)) _
    (fun _ h => False.elim (Face.not_holds_bot h)))).trans ?_
  exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)

theorem γℓ_face1 {I : CubeCat} (γ : Γ₃.1.obj (op I)) :
    HEq ((γP γ).fam.restr (CubeCat.face1 I) (CubeCat.wk I) (γℓ γ)) (γbDep γ) := by
  have h1 : HEq ((γP γ).fam.restr (CubeCat.face1 I) (CubeCat.wk I) (γℓ γ))
      ((γM γ).fam.restr (CubeCat.face1 I) (𝟙 (CubeCat.prod I CubeCat.one)) (γℓ γ)) :=
    cast_heq _ _
  dsimp only [γbDep]
  exact h1.trans ((lineComposeRight_face1 (γM γ) (γs γ) (γq γ) (γq_face0 γ)).trans
    ((γq_face1 γ).trans (cast_heq _ _).symm))

/-- Naturality of `γM`, `γs`, `γq`, and `γℓ` along any cube morphism `f : K ⟶ I`. -/
theorem γℓ_natural {K I : CubeCat} (f : K ⟶ I) (γ : Γ₃.1.obj (op I)) :
    let γ' := Γ₃.1.map f.op γ
    HEq (γℓ γ') ((γP γ).fam.restr (cubeLift f) (CubeCat.wk I) (γℓ γ)) := by
  intro γ'
  have hM' : γM γ' = (γM γ).pull (cubeLift f) := by
    have h1 := fibUAtDepFibAt_context_pull P_ty₃ f γ (CubeCat.wk K)
      (cubicalS1Loop (CubeCat.snd K CubeCat.one 0))
      (cubicalS1Loop (CubeCat.snd K CubeCat.one 0))
      (by
        have hc : ∀ (u₁ u₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.zero), u₁ = u₂ →
            HEq (cubicalS1Loop (f := u₁) (CubeCat.snd K CubeCat.one 0))
              (cubicalS1Loop (f := u₂) (CubeCat.snd K CubeCat.one 0)) := by rintro _ _ rfl; rfl
        exact hc _ _ (cubeCat_toZero_eq _ _))
    have h2 := fibUAtDepFibAt_pull P_ty₃ γ (cubeLift f) (CubeCat.wk I)
      (cubicalS1Loop (CubeCat.snd I CubeCat.one 0))
    refine h1.trans ((?_ : fibUAtDepFibAt P_ty₃ γ (CubeCat.wk K ≫ f) _ = _).trans h2.symm)
    have hgen : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (_ : g₁ = g₂)
        (a₁ : (cubicalS1.pull (CubeCat.toZero I)).fam.fiber g₁)
        (a₂ : (cubicalS1.pull (CubeCat.toZero I)).fam.fiber g₂),
        HEq a₁ a₂ → fibUAtDepFibAt P_ty₃ γ g₁ a₁ = fibUAtDepFibAt P_ty₃ γ g₂ a₂ := by
      rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
    refine hgen (CubeCat.wk K ≫ f) (cubeLift f ≫ CubeCat.wk I)
      (by dsimp only [cubeLift, CubeCat.wk]; rw [CubeCat.pair_fst]) _ _ ?_
    change HEq (cubicalS1Loop (CubeCat.snd K CubeCat.one 0))
      (cubicalS1.fam.restr (cubeLift f) (CubeCat.wk I ≫ CubeCat.toZero I) (cubicalS1Loop (CubeCat.snd I CubeCat.one 0)))
    rw [cubicalS1Loop_restr]
    have hs : FreeDM.subst (cubeLift f) (CubeCat.snd I CubeCat.one 0) = CubeCat.snd K CubeCat.one 0 :=
      congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one)) 0
    rw [hs]
    have hc : ∀ (u₁ u₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.zero), u₁ = u₂ →
        HEq (cubicalS1Loop (f := u₁) (CubeCat.snd K CubeCat.one 0))
          (cubicalS1Loop (f := u₂) (CubeCat.snd K CubeCat.one 0)) := by rintro _ _ rfl; rfl
    exact hc _ _ (cubeCat_toZero_eq _ _)
  have hb' : HEq (γb γ') ((γPbase γ).fam.restr f (𝟙 I) (γb γ)) :=
    fibUAt0_tm_restr_heq b₃ b₃_tp f.op γ
  have htr' : HEq (γtr γ') ((γPbase γ).fam.restr f (𝟙 I) (γtr γ)) :=
    fibUAt0_tm_restr_heq trLoop₃ trLoop₃_tp f.op γ
  have hPbase' : γPbase γ' = (γPbase γ).pull f :=
    congrArg ULift.down (ConcreteCategory.congr_hom ((d₃ ≫ d₂ ≫ P_base₁).naturality f.op) γ)
  have hs' : HEq (γs γ') ((γM γ).fam.restr (cubeLift f) (𝟙 (CubeCat.prod I CubeCat.one)) (γs γ)) := by
    dsimp only [γs]
    have hnat := (γM γ).comp.fill_natural f (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot
      (botTube (γM γ).fam (𝟙 _))
      (cast (congrArg (γM γ).fam.fiber (by rw [Category.comp_id, Category.id_comp]))
        (cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (𝟙 I)) (γM_pull_face0 γ).symm) (γb γ)))
      (fun _ h => False.elim (Face.not_holds_bot h))
    refine (?_ : HEq _ _).trans (heq_of_eq hnat.symm)
    have hfill_eq : ∀ (M₁ M₂ : FibFam.{0} (CubeCat.prod K CubeCat.one)) (_ : M₁ = M₂)
        (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod K CubeCat.one) (_ : g₁ = g₂)
        (φ₁ φ₂ : Face K.dim) (_ : φ₁ = φ₂) (_ : φ₂ = Face.bot)
        (u₁ : Tube M₁.fam g₁ φ₁) (u₂ : Tube M₂.fam g₂ φ₂)
        (b₁ : M₁.fam.fiber (CubeCat.face0 K ≫ g₁)) (b₂ : M₂.fam.fiber (CubeCat.face0 K ≫ g₂))
        (_ : HEq b₁ b₂) ha₁ ha₂,
        HEq (M₁.comp.fill g₁ φ₁ u₁ b₁ ha₁) (M₂.comp.fill g₂ φ₂ u₂ b₂ ha₂) := by
      rintro _ _ rfl _ _ rfl _ _ rfl rfl u₁ u₂ b₁ b₂ hb _ _
      cases eq_of_heq hb
      have : u₁ = u₂ := PartialElem.ext fun _ h =>
        False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot _ _).mp h))
      subst this; rfl
    have hpull_fill : HEq (((γM γ).pull (cubeLift f)).comp.fill (𝟙 (CubeCat.prod K CubeCat.one)) Face.bot
          (botTube ((γM γ).pull (cubeLift f)).fam (𝟙 _))
          (cast (congrArg ((γM γ).pull (cubeLift f)).fam.fiber (by rw [Category.comp_id, Category.id_comp]))
            (cast (congrArg (fun Y : FibFam.{0} K => Y.fam.fiber (𝟙 K)) (hM' ▸ γM_pull_face0 γ').symm) (γb γ')))
          (fun _ h => False.elim (Face.not_holds_bot h)))
        ((γM γ).comp.fill (cubeLift f ≫ 𝟙 _) (Face.subst f Face.bot)
          (Tube.pull f (botTube (γM γ).fam (𝟙 _)))
          (cast (congrArg (γM γ).fam.fiber (by rw [Category.comp_id, Category.comp_id, ← face0_cubeLift]))
            ((γM γ).fam.restr f (CubeCat.face0 I ≫ 𝟙 _)
              (cast (congrArg (γM γ).fam.fiber (by rw [Category.comp_id, Category.id_comp]))
                (cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (𝟙 I)) (γM_pull_face0 γ).symm) (γb γ)))))
          (fun _ h => False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot f _).mp h)))) := by
      change HEq ((γM γ).comp.fill (𝟙 _ ≫ cubeLift f) Face.bot
            (botTube (γM γ).fam (𝟙 _ ≫ cubeLift f))
            (cast (congrArg ((γM γ).pull (cubeLift f)).fam.fiber (by rw [Category.id_comp]))
              (cast (congrArg (fun Y : FibFam.{0} K => Y.fam.fiber (𝟙 K)) (hM' ▸ γM_pull_face0 γ').symm) (γb γ')))
            (fun _ h => False.elim (Face.not_holds_bot h))) _
      have hcomp_eq : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (_ : g₁ = g₂)
          (φ₁ φ₂ : Face K.dim) (_ : φ₁ = φ₂) (_ : φ₂ = Face.bot)
          {u₁ : Tube (γM γ).fam g₁ φ₁} {u₂ : Tube (γM γ).fam g₂ φ₂}
          {b₁ : (γM γ).fam.fiber (CubeCat.face0 K ≫ g₁)} {b₂ : (γM γ).fam.fiber (CubeCat.face0 K ≫ g₂)}
          (_ : HEq b₁ b₂) {ha₁ ha₂},
          HEq ((γM γ).comp.fill g₁ φ₁ u₁ b₁ ha₁) ((γM γ).comp.fill g₂ φ₂ u₂ b₂ ha₂) := by
        rintro _ _ rfl _ _ rfl rfl u₁ u₂ b₁ b₂ hb _ _
        cases eq_of_heq hb
        have : u₁ = u₂ := PartialElem.ext fun _ h =>
          False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot _ _).mp h))
        subst this; rfl
      refine hcomp_eq (𝟙 _ ≫ cubeLift f) (cubeLift f ≫ 𝟙 _) (by rw [Category.id_comp, Category.comp_id])
        Face.bot (Face.subst f Face.bot) (by ext ρ; rfl) (by ext ρ; rfl) ?_
      refine (cast_heq _ _).trans ((cast_heq _ _).trans (hb'.trans ?_))
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have haux : ∀ (Y₁ Y₂ : FibFam.{0} I) (_ : Y₁ = Y₂) (y : Y₂.fam.fiber (𝟙 I)),
          HEq (Y₂.fam.restr f (𝟙 I) y)
            (Y₁.fam.restr f (𝟙 I) (cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (𝟙 I)) ‹Y₁ = Y₂›.symm) y)) := by
        rintro _ _ rfl _; rfl
      refine (haux ((γM γ).pull (CubeCat.face0 I)) (γPbase γ) (γM_pull_face0 γ) (γb γ)).trans ?_
      dsimp only [FibFam.pull, HSFam.pull]
      have hcast' : ∀ (g₁ g₂ : I ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂) (y : (γM γ).fam.fiber g₁),
          HEq ((γM γ).fam.restr f g₁ y) ((γM γ).fam.restr f g₂ (cast (congrArg (γM γ).fam.fiber hg) y)) := by
        rintro _ _ rfl _; rfl
      exact hcast' (𝟙 I ≫ CubeCat.face0 I) (CubeCat.face0 I ≫ 𝟙 _) (by rw [Category.id_comp, Category.comp_id]) _
    exact (hfill_eq (γM γ') ((γM γ).pull (cubeLift f)) hM' _ _ rfl _ _ rfl rfl _ _ _ _
      ((cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))) _ _).trans hpull_fill
  have hq' : HEq (γq γ') ((γM γ).fam.restr (cubeLift f) (CubeCat.wk I ≫ CubeCat.face1 I) (γq γ)) := by
    have hl_nat : HEq (γl γ') ((fibSwanIdFam (γPbase γ) (γtr γ) (γb γ)).fam.restr f (𝟙 I) (γl γ)) :=
      fibUAt0_tm_restr_heq l₃ l₃_tp f.op γ
    let l_cast : SwanIdElem ((γPbase γ).pull f).fam _ _ (𝟙 K) :=
      cast (congrArg (fun Y : FibFam.{0} K => Y.fam.fiber (𝟙 K))
        (fibSwanIdFam_pull f (γPbase γ) (γtr γ) (γb γ)))
        ((fibSwanIdFam (γPbase γ) (γtr γ) (γb γ)).fam.restr f (𝟙 I) (γl γ))
    have hiff := (swanIdElem_pull_heq_iff f (γPbase γ).fam (γtr γ) (γb γ) (𝟙 K)
      ((fibSwanIdFam (γPbase γ) (γtr γ) (γb γ)).fam.restr f (𝟙 I) (γl γ)) l_cast).mp (cast_heq _ _).symm
    have hproj : ∀ (X₁ X₂ : FibFam.{0} K) (_ : X₁ = X₂)
        (a₁ c₁ : X₁.fam.fiber (𝟙 K)) (a₂ c₂ : X₂.fam.fiber (𝟙 K)) (_ : HEq a₁ a₂) (_ : HEq c₁ c₂)
        (s₁ : SwanIdElem X₁.fam a₁ c₁ (𝟙 K)) (s₂ : SwanIdElem X₂.fam a₂ c₂ (𝟙 K)),
        HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 := by
      rintro _ _ rfl _ _ _ _ ha hc s₁ s₂ hs
      cases eq_of_heq ha; cases eq_of_heq hc; cases eq_of_heq hs; rfl
    have h1 := hproj _ _ hPbase' _ _ _ _ htr' hb' (γl γ') l_cast (hl_nat.trans (cast_heq _ _).symm)
    have hsub : ∀ {α β : Type 0} {p : α → Prop} {q : β → Prop}
        (hα : α = β) (hpq : ∀ (a : α) (b : β), HEq a b → (p a ↔ q b))
        (u : Subtype p) (v : Subtype q), HEq u v → HEq u.1 v.1 := by
      rintro α _ p q rfl hpq ⟨a, ha⟩ ⟨b, hb⟩ huv
      have hp : p = q := funext fun z => propext (hpq z z HEq.rfl)
      subst hp; cases eq_of_heq huv; rfl
    have h2 : HEq (γl γ').1.1.1 ((γPbase γ).fam.restr (cubeLift f) (CubeCat.wk I ≫ 𝟙 I) (γl γ).1.1.1) := by
      refine h1.trans ((hsub (congrArg (γPbase γ).fam.fiber (by simp only [Category.id_comp, Category.comp_id])) ?_ _ _ hiff.1).symm.trans (cast_heq _ _))
      intro u v huv
      dsimp only [FibFam.pull, HSFam.pull]
      have hst : ∀ (g : K ⟶ CubeCat.prod K CubeCat.one)
          (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
          (x₁ : (γPbase γ).fam.fiber g₁) (x₂ : (γPbase γ).fam.fiber g₂), HEq x₁ x₂ →
          HEq ((γPbase γ).fam.restr g g₁ x₁) ((γPbase γ).fam.restr g g₂ x₂) := by
        rintro _ _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      have hbe0 : HEq ((γPbase γ).fam.restr (𝟙 K ≫ f) (𝟙 I) (γtr γ))
          ((γPbase γ).fam.restr (𝟙 K) (f ≫ 𝟙 I) ((γPbase γ).fam.restr f (𝟙 I) (γtr γ))) :=
        heq_of_eq ((γPbase γ).fam.restr_comp (𝟙 K) f (𝟙 I) (γtr γ))
      have hbe1 : HEq ((γPbase γ).fam.restr (𝟙 K ≫ f) (𝟙 I) (γb γ))
          ((γPbase γ).fam.restr (𝟙 K) (f ≫ 𝟙 I) ((γPbase γ).fam.restr f (𝟙 I) (γb γ))) :=
        heq_of_eq ((γPbase γ).fam.restr_comp (𝟙 K) f (𝟙 I) (γb γ))
      exact ⟨fun ⟨h0, h1⟩ =>
        ⟨(hst (CubeCat.face0 K) _ _ (by simp only [Category.id_comp, Category.comp_id]) u v huv).symm.trans (h0.trans hbe0),
         (hst (CubeCat.face1 K) _ _ (by simp only [Category.id_comp, Category.comp_id]) u v huv).symm.trans (h1.trans hbe1)⟩,
        fun ⟨h0, h1⟩ =>
        ⟨(hst (CubeCat.face0 K) _ _ (by simp only [Category.id_comp, Category.comp_id]) u v huv).trans (h0.trans hbe0.symm),
         (hst (CubeCat.face1 K) _ _ (by simp only [Category.id_comp, Category.comp_id]) u v huv).trans (h1.trans hbe1.symm)⟩⟩
    dsimp only [γq]
    refine (cast_heq _ _).trans ((cast_heq _ _).trans (h2.trans ?_))
    have haux : ∀ (Y₁ Y₂ : FibFam.{0} I) (_ : Y₁ = Y₂) (y : Y₂.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
        HEq (Y₂.fam.restr (cubeLift f) (CubeCat.wk I ≫ 𝟙 I) y)
          (Y₁.fam.restr (cubeLift f) (CubeCat.wk I ≫ 𝟙 I)
            (cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (CubeCat.wk I ≫ 𝟙 I)) ‹Y₁ = Y₂›.symm) y)) := by
      rintro _ _ rfl _; rfl
    refine (haux ((γM γ).pull (CubeCat.face1 I)) (γPbase γ) (γM_pull_face1 γ) (γl γ).1.1.1).trans ?_
    dsimp only [FibFam.pull, HSFam.pull]
    have hcast' : ∀ (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂)
        (y : (γM γ).fam.fiber g₁),
        HEq ((γM γ).fam.restr (cubeLift f) g₁ y) ((γM γ).fam.restr (cubeLift f) g₂ (cast (congrArg (γM γ).fam.fiber hg) y)) := by
      rintro _ _ rfl _; rfl
    exact hcast' ((CubeCat.wk I ≫ 𝟙 I) ≫ CubeCat.face1 I) (CubeCat.wk I ≫ CubeCat.face1 I) (by rw [Category.comp_id]) _
  exact (lineComposeRight_natural f (γM γ) (γs γ) (γq γ) (γq_face0 γ) (γM γ') hM' (γs γ') hs' (γq γ') hq' (γq_face0 γ')).trans
    (cast_heq _ _).symm

attribute [local irreducible] P_ty₃ P_ty₂ P_ty₁ P_base₁ trLoop₂ γbDep γℓ in
/-- The dependent induction term `ind₀Term : Γ₃S1.1 ⟶ fibUAt.{0, 4}.Tm` inhabiting `P_ty₃`! -/
def ind₀Term : Γ₃S1.1 ⟶ fibUAt.{0, 4}.Tm where
  app I := TypeCat.ofHom fun p =>
    ULift.up ⟨(P_ty₃.app I p).down,
      cast (congrArg (fun Y : FibFam.{0} I.unop => Y.fam.fiber (𝟙 I.unop)) (fibUAtDepFibAt_id_eq P_ty₃ p))
        (cubicalS1Ind (γP p.1) (γbDep p.1) (γℓ p.1) (γℓ_face0 p.1) (γℓ_face1 p.1) (𝟙 I.unop) p.2)⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro p
    apply congrArg ULift.up
    have hty : (P_ty₃.app J (Γ₃S1.1.map f p)).down = (P_ty₃.app I p).down.pull f.unop :=
      congrArg ULift.down (ConcreteCategory.congr_hom (P_ty₃.naturality f) p)
    refine Sigma.ext hty ?_
    refine (cast_heq _ _).trans ?_
    let γ' := Γ₃.1.map f p.1
    let x' : cubicalS1.fam.fiber (𝟙 J.unop ≫ CubeCat.toZero J.unop) :=
      cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _))
        (cubicalS1.fam.restr f.unop (𝟙 I.unop ≫ CubeCat.toZero I.unop) p.2)
    have hP_pull : HEq (γP γ') ((γP p.1).pull f.unop) := fibUAtDepFibFam_pull P_ty₃ f.unop p.1
    have hb_nat : HEq ((γP p.1).fam.restr f.unop (𝟙 I.unop) (γbDep p.1)) (γbDep γ') := by
      have hb' := fibUAt0_tm_restr_heq b₃ b₃_tp f p.1
      refine (cast_heq _ _).trans ?_
      have haux : ∀ (Y₁ Y₂ : FibFam.{0} I.unop) (_ : Y₁ = Y₂) (y₁ : Y₁.fam.fiber (𝟙 I.unop)) (y₂ : Y₂.fam.fiber (𝟙 I.unop)),
          HEq y₁ y₂ → HEq (Y₁.fam.restr f.unop (𝟙 I.unop) y₁) (Y₂.fam.restr f.unop (𝟙 I.unop) y₂) := by
        rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
      refine (haux (fibUAtDepFibAt P_ty₃ p.1 (𝟙 I.unop) cubicalS1Base) (γPbase p.1)
        (fibUAtDepFibAt_base_eq p.1) (γbDep p.1) (γb p.1) (γbDep_heq_γb p.1)).trans ?_
      exact hb'.symm.trans (γbDep_heq_γb γ').symm
    have hℓ_nat : HEq ((γP p.1).fam.restr (cubeLift f.unop) (CubeCat.wk I.unop) (γℓ p.1)) (γℓ γ') :=
      (γℓ_natural f.unop p.1).symm
    have hpull := cubicalS1Ind_pull f.unop (γP p.1) (γP γ') hP_pull
      (γbDep p.1) (γℓ p.1) (γℓ_face0 p.1) (γℓ_face1 p.1)
      (γbDep γ') (γℓ γ') (γℓ_face0 γ') (γℓ_face1 γ') hb_nat hℓ_nat (𝟙 J.unop) x'
    have hrestr := cubicalS1Ind_restr (γP p.1) (γbDep p.1) (γℓ p.1) (γℓ_face0 p.1) (γℓ_face1 p.1)
      f.unop (𝟙 I.unop) p.2
    have hcomp_id : HEq (cubicalS1Ind (γP p.1) (γbDep p.1) (γℓ p.1) (γℓ_face0 p.1) (γℓ_face1 p.1) (𝟙 J.unop ≫ f.unop)
          (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) x'))
        (cubicalS1Ind (γP p.1) (γbDep p.1) (γℓ p.1) (γℓ_face0 p.1) (γℓ_face1 p.1) (f.unop ≫ 𝟙 I.unop)
          (cubicalS1.fam.restr f.unop (𝟙 I.unop ≫ CubeCat.toZero I.unop) p.2)) := by
      have hgen : ∀ (g₁ g₂ : J.unop ⟶ I.unop) (_ : g₁ = g₂)
          (a₁ : cubicalS1.fam.fiber (g₁ ≫ CubeCat.toZero I.unop))
          (a₂ : cubicalS1.fam.fiber (g₂ ≫ CubeCat.toZero I.unop)),
          HEq a₁ a₂ →
          HEq (cubicalS1Ind (γP p.1) (γbDep p.1) (γℓ p.1) (γℓ_face0 p.1) (γℓ_face1 p.1) g₁ a₁)
              (cubicalS1Ind (γP p.1) (γbDep p.1) (γℓ p.1) (γℓ_face0 p.1) (γℓ_face1 p.1) g₂ a₂) := by
        rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
      exact hgen (𝟙 J.unop ≫ f.unop) (f.unop ≫ 𝟙 I.unop) (by rw [Category.id_comp, Category.comp_id])
        _ _ ((cast_heq _ _).trans (cast_heq _ _))
    have hmap_eq : (Γ₃S1.1.map f p).1 = γ' ∧ HEq (Γ₃S1.1.map f p).2 x' :=
      ⟨rfl, (cast_heq _ _).trans (cast_heq _ _).symm⟩
    have harg : HEq (cubicalS1Ind (γP (Γ₃S1.1.map f p).1) (γbDep (Γ₃S1.1.map f p).1) (γℓ (Γ₃S1.1.map f p).1)
          (γℓ_face0 (Γ₃S1.1.map f p).1) (γℓ_face1 (Γ₃S1.1.map f p).1) (𝟙 J.unop) (Γ₃S1.1.map f p).2)
        (cubicalS1Ind (γP γ') (γbDep γ') (γℓ γ') (γℓ_face0 γ') (γℓ_face1 γ') (𝟙 J.unop) x') := by
      have hgen : ∀ (a₁ a₂ : cubicalS1.fam.fiber (𝟙 J.unop ≫ CubeCat.toZero J.unop)), a₁ = a₂ →
          HEq (cubicalS1Ind (γP γ') (γbDep γ') (γℓ γ') (γℓ_face0 γ') (γℓ_face1 γ') (𝟙 J.unop) a₁)
              (cubicalS1Ind (γP γ') (γbDep γ') (γℓ γ') (γℓ_face0 γ') (γℓ_face1 γ') (𝟙 J.unop) a₂) := by
        rintro _ _ rfl; rfl
      exact hgen _ x' (eq_of_heq hmap_eq.2)
    refine (harg.trans (hpull.symm.trans (hcomp_id.trans hrestr.symm))).trans ?_
    refine (cast_heq _ _).trans ?_
    have haux : ∀ (Y₁ Y₂ : FibFam.{0} I.unop) (_ : Y₁ = Y₂) (y₁ : Y₁.fam.fiber (𝟙 I.unop)) (y₂ : Y₂.fam.fiber (𝟙 I.unop)),
        HEq y₁ y₂ → HEq (Y₁.fam.restr f.unop (𝟙 I.unop) y₁) (Y₂.fam.restr f.unop (𝟙 I.unop) y₂) := by
      rintro _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
    exact haux _ _ (fibUAtDepFibAt_id_eq P_ty₃ p) _ _ (cast_heq _ _).symm

theorem ind₀Term_tp : ind₀Term ≫ cubicalUHomSeq[0].tp = P_ty₃ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro p; rfl

/-! ### 5. Closed witnesses `ind₀Witness` and `ind₀BaseWitness` -/

abbrev IndT₃ : Γ₃.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.polyPi 0 0 (by decide) (by decide)).Pi P_ty₃
abbrev IndT₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.polyPi 0 0 (by decide) (by decide)).Pi IndT₃
abbrev IndT₁ : Γ₁.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.polyPi 0 0 (by decide) (by decide)).Pi IndT₂
abbrev IndT₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.polyPi 1 0 (by decide) (by decide)).Pi IndT₁

/-- Closed semantic witness for `S1.ind₀` in `cubicalUHomSeq[1].Tm`! -/
def ind₀Witness : Γ₀.1 ⟶ cubicalUHomSeq[1].Tm :=
  let pi00 := cubicalUHomSeq.polyPi 0 0 (by decide) (by decide)
  let pi10 := cubicalUHomSeq.polyPi 1 0 (by decide) (by decide)
  let f₃ := pi00.lam P_ty₃ ind₀Term ind₀Term_tp
  let f₂ := pi00.lam IndT₃ f₃ (pi00.lam_tp _ _ _)
  let f₁ := pi00.lam IndT₂ f₂ (pi00.lam_tp _ _ _)
  pi10.lam IndT₁ f₁ (pi00.lam_tp _ _ _)

theorem ind₀Witness_tp : ind₀Witness ≫ cubicalUHomSeq[1].tp = IndT₀ :=
  (cubicalUHomSeq.polyPi 1 0 (by decide) (by decide)).lam_tp _ _ _

/-- `S1.ind₀ P b l S1.base` in context `Γ₃` equals `b₃` STRICTLY ON THE NOSE! -/
abbrev ind₀Fn₃ : Γ₃.1 ⟶ cubicalUHomSeq[0].Tm :=
  (cubicalUHomSeq.polyPi 0 0 (by decide) (by decide)).lam P_ty₃ ind₀Term ind₀Term_tp

theorem ind₀Fn₃_tp : ind₀Fn₃ ≫ cubicalUHomSeq[0].tp = IndT₃ :=
  (cubicalUHomSeq.polyPi 0 0 (by decide) (by decide)).lam_tp _ _ _

def ind₀AppliedAtBase : Γ₃.1 ⟶ cubicalUHomSeq[0].Tm :=
  (cubicalUHomSeq.polyPi 0 0 (by decide) (by decide)).app P_ty₃ ind₀Fn₃ ind₀Fn₃_tp base₃ base₃_tp

theorem ind₀AppliedAtBase_eq : ind₀AppliedAtBase = b₃ := by
  have h1 : ind₀AppliedAtBase = cubicalUHomSeq[0].sec S1_₃ base₃ base₃_tp ≫ ind₀Term :=
    (cubicalUHomSeq.polyPi 0 0 (by decide) (by decide)).app_lam P_ty₃ ind₀Term ind₀Term_tp base₃ base₃_tp
  rw [h1]
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ
  apply congrArg ULift.up
  have hty : (P_ty₃.app I ((cubicalUHomSeq[0].sec S1_₃ base₃ base₃_tp).app I γ)).down = (b₃.app I γ).down.1 := by
    have hL := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app sec_base₃_comp_P_ty₃ I) γ)
    have hR := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app b₃_tp I) γ)
    exact hL.trans hR.symm
  refine Sigma.ext hty ?_
  dsimp only [ind₀Term]
  refine (cast_heq _ _).trans ?_
  have hpt := sec_base₃_app (I := I.unop) γ
  have hcongr : ∀ (p₁ p₂ : (cubicalUHomSeq[0].ext S1_₃).obj I) (_ : p₁ = p₂),
      HEq (cubicalS1Ind (γP p₁.1) (γbDep p₁.1) (γℓ p₁.1) (γℓ_face0 p₁.1) (γℓ_face1 p₁.1) (𝟙 I.unop) p₁.2)
          (cubicalS1Ind (γP p₂.1) (γbDep p₂.1) (γℓ p₂.1) (γℓ_face0 p₂.1) (γℓ_face1 p₂.1) (𝟙 I.unop) p₂.2) := by
    rintro _ _ rfl; rfl
  refine (hcongr _ _ hpt).trans ?_
  have hbase_eq := cubicalS1Ind_base (γP γ) (γbDep γ) (γℓ γ) (γℓ_face0 γ) (γℓ_face1 γ)
  exact (heq_of_eq hbase_eq).trans ((γbDep_heq_γb γ).trans (cast_heq _ _))

theorem ind₀AppliedAtBase_tp : ind₀AppliedAtBase ≫ cubicalUHomSeq[0].tp = d₃ ≫ d₂ ≫ P_base₁ :=
  (congrArg (· ≫ cubicalUHomSeq[0].tp) ind₀AppliedAtBase_eq).trans b₃_tp

abbrev IndBaseId₃ : Γ₃.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.idIntro 0 (by decide)).Id ind₀AppliedAtBase b₃ ind₀AppliedAtBase_tp b₃_tp
abbrev IndBaseT₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.polyPi 0 0 (by decide) (by decide)).Pi IndBaseId₃
abbrev IndBaseT₁ : Γ₁.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.polyPi 0 0 (by decide) (by decide)).Pi IndBaseT₂
abbrev IndBaseT₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.polyPi 1 0 (by decide) (by decide)).Pi IndBaseT₁

def ind₀BaseElem₃ : Γ₃.1 ⟶ cubicalUHomSeq[0].Tm :=
  (cubicalUHomSeq.idIntro 0 (by decide)).refl b₃ b₃_tp

theorem ind₀BaseElem₃_tp : ind₀BaseElem₃ ≫ cubicalUHomSeq[0].tp = IndBaseId₃ := by
  refine ((cubicalUHomSeq.idIntro 0 (by decide)).refl_tp b₃ b₃_tp).trans ?_
  have hcongr : ∀ (u₁ u₂ : Γ₃.1 ⟶ cubicalUHomSeq[0].Tm) (_ : u₁ = u₂)
      (hu₁ : u₁ ≫ cubicalUHomSeq[0].tp = d₃ ≫ d₂ ≫ P_base₁)
      (hu₂ : u₂ ≫ cubicalUHomSeq[0].tp = d₃ ≫ d₂ ≫ P_base₁),
      (cubicalUHomSeq.idIntro 0 (by decide)).Id u₁ b₃ hu₁ b₃_tp =
      (cubicalUHomSeq.idIntro 0 (by decide)).Id u₂ b₃ hu₂ b₃_tp := by
    rintro _ _ rfl _ _; rfl
  exact hcongr b₃ ind₀AppliedAtBase ind₀AppliedAtBase_eq.symm b₃_tp ind₀AppliedAtBase_tp

/-- Closed semantic witness for `S1.ind₀_base` in `cubicalUHomSeq[1].Tm`! -/
def ind₀BaseWitness : Γ₀.1 ⟶ cubicalUHomSeq[1].Tm :=
  let pi00 := cubicalUHomSeq.polyPi 0 0 (by decide) (by decide)
  let pi10 := cubicalUHomSeq.polyPi 1 0 (by decide) (by decide)
  let f₂ := pi00.lam IndBaseId₃ ind₀BaseElem₃ ind₀BaseElem₃_tp
  let f₁ := pi00.lam IndBaseT₂ f₂ (pi00.lam_tp _ _ _)
  pi10.lam IndBaseT₁ f₁ (pi00.lam_tp _ _ _)

theorem ind₀BaseWitness_tp : ind₀BaseWitness ≫ cubicalUHomSeq[1].tp = IndBaseT₀ :=
  (cubicalUHomSeq.polyPi 1 0 (by decide) (by decide)).lam_tp _ _ _

end CubicalS1IndCtx

end

end Cubical
