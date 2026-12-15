module

public import HoTTLean.Cubical.CubicalS1RecLoop

/-!
# Cubical `S¹` Loop Computation Bridge (`S1.rec₁_loop`)

Constructs the closed level-2 semantic witness
`CubicalS1RecLoopCtx.rec₁LoopWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[2].Tm`
and `Interpretation.ofType` bridge `cubicalS1Rec₁Loop_mem_ofType` for the circle
loop-computation rule:
```
∀ (B : Type 1) (b : B) (ℓ : Identity B b b),
  Identity (Identity B b b)
    (Identity.rec (fun x _ => Identity B x x)
      (Identity.rec (fun z _ => Identity B (S1.rec₁ B b ℓ S1.base) (S1.rec₁ B b ℓ z))
        (Identity.refl (S1.rec₁ B b ℓ S1.base)) S1.loop)
      (S1.rec₁_base B b ℓ))
    ℓ
```
in `Cubical.cubicalUHomSeq`.

Zero `sorry`, zero custom axioms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

namespace CubicalS1RecLoopCtx

open CubicalS1RecCtx

/-- `S1.rec₁ B b ℓ : S1 → B` in context `Γ₃₁ = (B : Type 1, b : B, ℓ : Id B b b)`. -/
def f₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm :=
  (cubicalUHomSeq.polyPi 0 1).lam B₃₁S1
    (cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp)
    (cubicalS1RecTerm_tp.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp)

theorem f₃₁_tp : f₃₁ ≫ cubicalUHomSeq[1].tp = PiS1_₃₁ :=
  (cubicalUHomSeq.polyPi 0 1).lam_tp _ _ _

/-- Basepoint `S1.base` in `Γ₃₁`. -/
abbrev base₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[0].Tm := cubicalS1BaseTm.{4} Γ₃₁.1
theorem base₃₁_tp : base₃₁ ≫ cubicalUHomSeq[0].tp = S1_₃₁ := cubicalS1BaseTm_tp.{4} Γ₃₁.1

/-- Loop `S1.loop` in `Γ₃₁`. -/
abbrev loop₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[0].Tm := cubicalS1LoopTm Γ₃₁.1
theorem loop₃₁_tp : loop₃₁ ≫ cubicalUHomSeq[0].tp =
    (cubicalUHomSeq.idIntro 0).Id base₃₁ base₃₁ base₃₁_tp base₃₁_tp :=
  cubicalS1LoopTm_tp Γ₃₁.1

/-- Motive context for `ap₀₁ f₃₁ S1.loop`: `(B, b, ℓ, z : S1, p : Id S1 base z)`. -/
abbrev Γ_ap_CObj : cubicalUHomSeq.CObj :=
  Γ₃₁S1.snoc (by get_elem_tactic) ((cubicalUHomSeq.idIntro 0).weakenId base₃₁ base₃₁_tp)
abbrev Γ_ap : cSet.{4} := Γ_ap_CObj.1
abbrev d_ap_z : Γ_ap ⟶ Γ₃₁S1.1 :=
  cubicalUHomSeq[0].disp ((cubicalUHomSeq.idIntro 0).weakenId base₃₁ base₃₁_tp)
abbrev d_ap : Γ_ap ⟶ Γ₃₁.1 := d_ap_z ≫ cubicalUHomSeq[0].disp S1_₃₁

/-- The term `f₃₁ z` in `Γ_ap` = `d_ap_z ≫ cubicalS1RecTerm ...`. -/
def fz_ap : Γ_ap ⟶ cubicalUHomSeq[1].Tm :=
  d_ap_z ≫ cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp

theorem fz_ap_tp : fz_ap ≫ cubicalUHomSeq[1].tp = d_ap ≫ B₃₁ :=
  (Category.assoc _ _ _).trans
    ((congrArg (d_ap_z ≫ ·) (cubicalS1RecTerm_tp.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp)).trans
      (Category.assoc _ _ _).symm)

/-- `f₃₁ base` weakened into `Γ_ap`. -/
abbrev fbase_ap : Γ_ap ⟶ cubicalUHomSeq[1].Tm := d_ap ≫ rec₁AppliedAtBase
theorem fbase_ap_tp : fbase_ap ≫ cubicalUHomSeq[1].tp = d_ap ≫ B₃₁ :=
  (Category.assoc _ _ _).trans (congrArg (d_ap ≫ ·) rec₁AppliedAtBase_tp)

/-- Motive `M_ap := Id B (f₃₁ base) (f₃₁ z) : Γ_ap ⟶ Ty[1]`. -/
def M_ap : Γ_ap ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.idIntro 1).Id fbase_ap fz_ap fbase_ap_tp fz_ap_tp

/-- Substitution `reflInst base₃₁ ≫ d_ap = 𝟙 Γ₃₁`. -/
theorem reflInst_base_comp_d_ap :
    (cubicalUHomSeq.idIntro 0).reflInst base₃₁ base₃₁_tp ≫ d_ap = 𝟙 Γ₃₁.1 :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ cubicalUHomSeq[0].disp S1_₃₁)
      (cubicalUHomSeq[0].substCons_disp _ _ _ _)).trans
      (cubicalUHomSeq[0].substCons_disp _ _ _ _))

/-- `reflInst base₃₁ ≫ fz_ap = rec₁AppliedAtBase`. -/
theorem reflInst_base_comp_fz_ap :
    (cubicalUHomSeq.idIntro 0).reflInst base₃₁ base₃₁_tp ≫ fz_ap = rec₁AppliedAtBase :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp)
      (cubicalUHomSeq[0].substCons_disp _ _ _ _)).trans
      ((cubicalUHomSeq.polyPi 0 1).app_lam B₃₁S1
        (cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp)
        (cubicalS1RecTerm_tp.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp)
        base₃₁ base₃₁_tp).symm)

/-- `reflInst base₃₁ ≫ M_ap = Id B (f₃₁ base) (f₃₁ base)`. -/
theorem reflInst_base_comp_M_ap :
    (cubicalUHomSeq.idIntro 0).reflInst base₃₁ base₃₁_tp ≫ M_ap =
      (cubicalUHomSeq.idIntro 1).Id rec₁AppliedAtBase rec₁AppliedAtBase
        rec₁AppliedAtBase_tp rec₁AppliedAtBase_tp := by
  refine ((cubicalUHomSeq.idIntro 1).Id_comp ((cubicalUHomSeq.idIntro 0).reflInst base₃₁ base₃₁_tp)
    fbase_ap fz_ap fbase_ap_tp fz_ap_tp).symm.trans ?_
  have hB : (cubicalUHomSeq.idIntro 0).reflInst base₃₁ base₃₁_tp ≫ d_ap ≫ B₃₁ = B₃₁ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ B₃₁) reflInst_base_comp_d_ap).trans (Category.id_comp _))
  have h1 : (cubicalUHomSeq.idIntro 0).reflInst base₃₁ base₃₁_tp ≫ fbase_ap = rec₁AppliedAtBase :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rec₁AppliedAtBase) reflInst_base_comp_d_ap).trans (Category.id_comp _))
  have h2 := reflInst_base_comp_fz_ap
  have hcongr : ∀ (X₁ X₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty) (_ : X₁ = X₂)
      (u₁ v₁ u₂ v₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm) (_ : u₁ = u₂) (_ : v₁ = v₂)
      (hu₁ : u₁ ≫ cubicalUHomSeq[1].tp = X₁) (hv₁ : v₁ ≫ cubicalUHomSeq[1].tp = X₁)
      (hu₂ : u₂ ≫ cubicalUHomSeq[1].tp = X₂) (hv₂ : v₂ ≫ cubicalUHomSeq[1].tp = X₂),
      (cubicalUHomSeq.idIntro 1 (by get_elem_tactic)).Id (A := X₁) u₁ v₁ hu₁ hv₁ =
      (cubicalUHomSeq.idIntro 1 (by get_elem_tactic)).Id (A := X₂) u₂ v₂ hu₂ hv₂ := by
    rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
  exact hcongr _ _ hB _ _ _ _ h1 h2 _ _ _ _

/-- Reflexivity base case `r_ap := refl (f₃₁ base) : Γ₃₁ ⟶ Tm[1]`. -/
def r_ap : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm :=
  (cubicalUHomSeq.idIntro 1).refl rec₁AppliedAtBase rec₁AppliedAtBase_tp

theorem r_ap_tp : r_ap ≫ cubicalUHomSeq[1].tp =
    (cubicalUHomSeq.idIntro 0).reflInst base₃₁ base₃₁_tp ≫ M_ap := by
  rw [reflInst_base_comp_M_ap]
  exact (cubicalUHomSeq.idIntro 1).refl_tp rec₁AppliedAtBase rec₁AppliedAtBase_tp

/-- Loop substitution `σ_loop : Γ₃₁ ⟶ Γ_ap` sending `z ↦ base, p ↦ loop`. -/
abbrev σ_loop : Γ₃₁.1 ⟶ Γ_ap :=
  (cubicalUHomSeq.idIntro 0).motiveInst base₃₁ base₃₁_tp base₃₁ base₃₁_tp loop₃₁ loop₃₁_tp

theorem σ_loop_comp_M_ap :
    σ_loop ≫ M_ap = (cubicalUHomSeq.idIntro 1).Id rec₁AppliedAtBase rec₁AppliedAtBase
      rec₁AppliedAtBase_tp rec₁AppliedAtBase_tp := by
  refine ((cubicalUHomSeq.idIntro 1).Id_comp σ_loop fbase_ap fz_ap fbase_ap_tp fz_ap_tp).symm.trans ?_
  have hd : σ_loop ≫ d_ap = 𝟙 Γ₃₁.1 :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ cubicalUHomSeq[0].disp S1_₃₁) (cubicalUHomSeq[0].substCons_disp _ _ _ _)).trans
        (cubicalUHomSeq[0].substCons_disp _ _ _ _))
  have hB : σ_loop ≫ d_ap ≫ B₃₁ = B₃₁ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ B₃₁) hd).trans (Category.id_comp _))
  have h1 : σ_loop ≫ fbase_ap = rec₁AppliedAtBase :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rec₁AppliedAtBase) hd).trans (Category.id_comp _))
  have h2 : σ_loop ≫ fz_ap = rec₁AppliedAtBase :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp)
        (cubicalUHomSeq[0].substCons_disp _ _ _ _)).trans
        ((cubicalUHomSeq.polyPi 0 1).app_lam B₃₁S1
          (cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp)
          (cubicalS1RecTerm_tp.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp)
          base₃₁ base₃₁_tp).symm)
  have hcongr : ∀ (X₁ X₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty) (_ : X₁ = X₂)
      (u₁ v₁ u₂ v₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm) (_ : u₁ = u₂) (_ : v₁ = v₂)
      (hu₁ : u₁ ≫ cubicalUHomSeq[1].tp = X₁) (hv₁ : v₁ ≫ cubicalUHomSeq[1].tp = X₁)
      (hu₂ : u₂ ≫ cubicalUHomSeq[1].tp = X₂) (hv₂ : v₂ ≫ cubicalUHomSeq[1].tp = X₂),
      (cubicalUHomSeq.idIntro 1 (by get_elem_tactic)).Id (A := X₁) u₁ v₁ hu₁ hv₁ =
      (cubicalUHomSeq.idIntro 1 (by get_elem_tactic)).Id (A := X₂) u₂ v₂ hu₂ hv₂ := by
    rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
  exact hcongr _ _ hB _ _ _ _ h1 h2 _ _ _ _

/-- `apLoop₃₁ := ap₀₁ (S1.rec₁ B b ℓ) S1.loop : Γ₃₁ ⟶ Tm[1]`. -/
def apLoop₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm :=
  (cubicalUHomSeq.idElim 0 1).idRec base₃₁ base₃₁_tp
    ((cubicalUHomSeq.idIntro 0).weakenId base₃₁ base₃₁_tp) rfl M_ap r_ap r_ap_tp
    base₃₁ base₃₁_tp loop₃₁ loop₃₁_tp

theorem apLoop₃₁_tp : apLoop₃₁ ≫ cubicalUHomSeq[1].tp =
    (cubicalUHomSeq.idIntro 1).Id rec₁AppliedAtBase rec₁AppliedAtBase
      rec₁AppliedAtBase_tp rec₁AppliedAtBase_tp :=
  ((cubicalUHomSeq.idElim 0 1).idRec_tp base₃₁ base₃₁_tp
    ((cubicalUHomSeq.idIntro 0).weakenId base₃₁ base₃₁_tp) rfl M_ap r_ap r_ap_tp
    base₃₁ base₃₁_tp loop₃₁ loop₃₁_tp).trans σ_loop_comp_M_ap

/-- Helper projections for `γ : Γ₃₁.1.obj (op I)`. -/
abbrev γB {I : CubeCat} (γ : Γ₃₁.1.obj (op I)) : FibFam.{1} I := (B₃₁.app (op I) γ).down

abbrev γb {I : CubeCat} (γ : Γ₃₁.1.obj (op I)) : (γB γ).fam.fiber (𝟙 I) :=
  cast (congrArg (fun X : FibFam.{1} I => X.fam.fiber (𝟙 I))
    (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app b₃₁_tp (op I)) γ)))
    (b₃₁.app (op I) γ).down.2

abbrev γℓ {I : CubeCat} (γ : Γ₃₁.1.obj (op I)) : SwanIdElem (γB γ).fam (γb γ) (γb γ) (𝟙 I) :=
  cast (congrArg (fun X : FibFam.{1} I => X.fam.fiber (𝟙 I))
    (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ℓ₃₁_tp (op I)) γ)))
    (ℓ₃₁.app (op I) γ).down.2

/-- Shared naturality helper for `γB`, `γb`, `γℓ` along any cube morphism `f : K ⟶ I`. -/
theorem γ_restr_parts {K I : CubeCat} (f : K ⟶ I) (γ : Γ₃₁.1.obj (op I)) :
    let γ' := Γ₃₁.1.map f.op γ
    γB γ' = (γB γ).pull f ∧
    HEq (γb γ') ((γB γ).fam.restr f (𝟙 I) (γb γ)) ∧
    HEq (γℓ γ').1.1.1 ((γB γ).fam.restr (cubeLift f) (CubeCat.wk I ≫ 𝟙 I) (γℓ γ).1.1.1) ∧
    (γℓ γ').1.2 = Face.subst f (γℓ γ).1.2 := by
  intro γ'
  have hB' : γB γ' = (γB γ).pull f :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B₃₁.naturality f.op) γ)
  have hsnd : ∀ {p q : Σ X : FibFam.{1} K, X.fam.fiber (𝟙 K)}, p = q → HEq p.2 q.2 := by
    rintro _ _ rfl; rfl
  have haux : ∀ (X₁ X₂ : FibFam.{1} I) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I)),
      HEq (X₁.fam.restr f (𝟙 I) z)
        (X₂.fam.restr f (𝟙 I)
          (cast (congrArg (fun Y : FibFam.{1} I => Y.fam.fiber (𝟙 I)) ‹X₁ = X₂›) z)) := by
    rintro _ _ rfl _; rfl
  have hb' : HEq (γb γ') ((γB γ).fam.restr f (𝟙 I) (γb γ)) := by
    have hnatb := congrArg ULift.down (ConcreteCategory.congr_hom (b₃₁.naturality f.op) γ)
    have htpIb : (b₃₁.app (op I) γ).down.1 = γB γ :=
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app b₃₁_tp (op I)) γ)
    exact (cast_heq _ _).trans ((hsnd hnatb).trans (haux _ _ htpIb _))
  have hℓ_nat : HEq (γℓ γ') ((fibSwanIdFam (γB γ) (γb γ) (γb γ)).fam.restr f (𝟙 I) (γℓ γ)) := by
    have hnatℓ := congrArg ULift.down (ConcreteCategory.congr_hom (ℓ₃₁.naturality f.op) γ)
    have htpIℓ : (ℓ₃₁.app (op I) γ).down.1 = fibSwanIdFam (γB γ) (γb γ) (γb γ) :=
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ℓ₃₁_tp (op I)) γ)
    exact (cast_heq _ _).trans ((hsnd hnatℓ).trans (haux _ _ htpIℓ _))
  let l_cast : SwanIdElem ((γB γ).pull f).fam _ _ (𝟙 K) :=
    cast (congrArg (fun Y : FibFam.{1} K => Y.fam.fiber (𝟙 K))
      (fibSwanIdFam_pull f (γB γ) (γb γ) (γb γ)))
      ((fibSwanIdFam (γB γ) (γb γ) (γb γ)).fam.restr f (𝟙 I) (γℓ γ))
  have hiff := (swanIdElem_pull_heq_iff f (γB γ).fam (γb γ) (γb γ) (𝟙 K)
    ((fibSwanIdFam (γB γ) (γb γ) (γb γ)).fam.restr f (𝟙 I) (γℓ γ)) l_cast).mp (cast_heq _ _).symm
  have hproj : ∀ (X₁ X₂ : FibFam.{1} K) (_ : X₁ = X₂)
      (a₁ c₁ : X₁.fam.fiber (𝟙 K)) (a₂ c₂ : X₂.fam.fiber (𝟙 K)) (_ : HEq a₁ a₂) (_ : HEq c₁ c₂)
      (s₁ : SwanIdElem X₁.fam a₁ c₁ (𝟙 K)) (s₂ : SwanIdElem X₂.fam a₂ c₂ (𝟙 K)),
      HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 ∧ s₁.1.2 = s₂.1.2 := by
    rintro _ _ rfl _ _ _ _ ha hc s₁ s₂ hs
    cases eq_of_heq ha; cases eq_of_heq hc; cases eq_of_heq hs; exact ⟨HEq.rfl, rfl⟩
  have h1 := hproj _ _ hB' _ _ _ _ hb' hb' (γℓ γ') l_cast (hℓ_nat.trans (cast_heq _ _).symm)
  refine ⟨hB', hb', h1.1.trans ?_, h1.2.trans hiff.2.symm⟩
  have hsub : ∀ {α β : Type 1} {p : α → Prop} {q : β → Prop}
      (hα : α = β) (hpq : ∀ (a : α) (b : β), HEq a b → (p a ↔ q b))
      (u : Subtype p) (v : Subtype q), HEq u v → HEq u.1 v.1 := by
    rintro α _ p q rfl hpq ⟨a, ha⟩ ⟨b, hb⟩ huv
    have hp : p = q := funext fun z => propext (hpq z z HEq.rfl)
    subst hp; cases eq_of_heq huv; rfl
  have h2 : HEq l_cast.1.1.1 (((fibSwanIdFam (γB γ) (γb γ) (γb γ)).fam.restr f (𝟙 I) (γℓ γ)).1.1.1) := by
    refine (hsub (congrArg (γB γ).fam.fiber (by simp only [Category.id_comp, Category.comp_id])) ?_ _ _ hiff.1).symm
    intro u v huv
    dsimp only [FibFam.pull, HSFam.pull]
    have hst : ∀ (g : K ⟶ CubeCat.prod K CubeCat.one)
        (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
        (x₁ : (γB γ).fam.fiber g₁) (x₂ : (γB γ).fam.fiber g₂), HEq x₁ x₂ →
        HEq ((γB γ).fam.restr g g₁ x₁) ((γB γ).fam.restr g g₂ x₂) := by
      rintro _ _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    have hbe : HEq ((γB γ).fam.restr (𝟙 K ≫ f) (𝟙 I) (γb γ))
        ((γB γ).fam.restr (𝟙 K) (f ≫ 𝟙 I) ((γB γ).fam.restr f (𝟙 I) (γb γ))) :=
      heq_of_eq ((γB γ).fam.restr_comp (𝟙 K) f (𝟙 I) (γb γ))
    exact ⟨fun ⟨h0, h1⟩ =>
      ⟨(hst (CubeCat.face0 K) _ _ (by simp only [Category.id_comp, Category.comp_id]) u v huv).symm.trans (h0.trans hbe),
       (hst (CubeCat.face1 K) _ _ (by simp only [Category.id_comp, Category.comp_id]) u v huv).symm.trans (h1.trans hbe)⟩,
      fun ⟨h0, h1⟩ =>
      ⟨(hst (CubeCat.face0 K) _ _ (by simp only [Category.id_comp, Category.comp_id]) u v huv).trans (h0.trans hbe.symm),
       (hst (CubeCat.face1 K) _ _ (by simp only [Category.id_comp, Category.comp_id]) u v huv).trans (h1.trans hbe.symm)⟩⟩
  exact h2.trans (cast_heq _ _)

/-- Helper: extract `x.1.1 = γ`, `x.1.2 = cubicalS1Base`, and `motiveCtxSwanElem ≍ cubicalS1LoopSwanAt I`
    for `x = σ_loop.app (op I) γ`. -/
theorem σ_loop_app_parts {I : CubeCat} (γ : Γ₃₁.1.obj (op I)) :
    let x : Γ_ap.obj (op I) := σ_loop.app (op I) γ
    x.1.1 = γ ∧ x.1.2 = cubicalS1Base ∧
    HEq (motiveCtxSwanElem base₃₁ base₃₁_tp x) (cubicalS1LoopSwanAt I) := by
  intro x
  let σb := cubicalUHomSeq[0].substCons (𝟙 Γ₃₁.1) S1_₃₁ base₃₁ (by rw [Category.id_comp, base₃₁_tp])
  have hσb_d : σb ≫ cubicalUHomSeq[0].disp S1_₃₁ = 𝟙 Γ₃₁.1 :=
    cubicalUHomSeq[0].substCons_disp (𝟙 Γ₃₁.1) S1_₃₁ base₃₁ (by rw [Category.id_comp, base₃₁_tp])
  have hσb_v : σb ≫ cubicalUHomSeq[0].var S1_₃₁ = base₃₁ :=
    cubicalUHomSeq[0].substCons_var (𝟙 Γ₃₁.1) S1_₃₁ base₃₁ (by rw [Category.id_comp, base₃₁_tp])
  have hloop_tp : loop₃₁ ≫ cubicalUHomSeq[0].tp = σb ≫ (cubicalUHomSeq.idIntro 0).weakenId base₃₁ base₃₁_tp := by
    rw [loop₃₁_tp, PolymorphicIdIntro.weakenId, ← (cubicalUHomSeq.idIntro 0).Id_comp]
    have hcongr : ∀ (X₁ X₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[0].Ty) (_ : X₁ = X₂)
        (u₁ v₁ u₂ v₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[0].Tm) (_ : u₁ = u₂) (_ : v₁ = v₂)
        (hu₁ : u₁ ≫ cubicalUHomSeq[0].tp = X₁) (hv₁ : v₁ ≫ cubicalUHomSeq[0].tp = X₁)
        (hu₂ : u₂ ≫ cubicalUHomSeq[0].tp = X₂) (hv₂ : v₂ ≫ cubicalUHomSeq[0].tp = X₂),
        (cubicalUHomSeq.idIntro 0 (by get_elem_tactic)).Id (A := X₁) u₁ v₁ hu₁ hv₁ =
        (cubicalUHomSeq.idIntro 0 (by get_elem_tactic)).Id (A := X₂) u₂ v₂ hu₂ hv₂ := by
      rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
    exact hcongr _ _
      ((Category.id_comp _).symm.trans ((congrArg (· ≫ S1_₃₁) hσb_d.symm).trans (Category.assoc _ _ _)))
      _ _ _ _
      ((Category.id_comp _).symm.trans ((congrArg (· ≫ base₃₁) hσb_d.symm).trans (Category.assoc _ _ _)))
      hσb_v.symm _ _ _ _
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (cubicalUHomSeq[0].substCons_disp σb ((cubicalUHomSeq.idIntro 0).weakenId base₃₁ base₃₁_tp) loop₃₁ hloop_tp) (op I)) γ
  have h2d := ConcreteCategory.congr_hom (NatTrans.congr_app hσb_d (op I)) γ
  have h2v := ConcreteCategory.congr_hom (NatTrans.congr_app hσb_v (op I)) γ
  have hvar := ConcreteCategory.congr_hom (NatTrans.congr_app
    (cubicalUHomSeq[0].substCons_var σb ((cubicalUHomSeq.idIntro 0).weakenId base₃₁ base₃₁_tp) loop₃₁ hloop_tp) (op I)) γ
  have hsnd : ∀ {p q : Σ X : FibFam.{0} I, X.fam.fiber (𝟙 I)}, p = q → HEq p.2 q.2 := by
    rintro _ _ rfl; rfl
  refine ⟨(congrArg Sigma.fst h1).trans h2d, ?_, (motiveCtxSwanElem_heq base₃₁ base₃₁_tp x).trans (hsnd (congrArg ULift.down hvar))⟩
  have hx1 : x.1 = σb.app (op I) γ := h1
  exact eq_of_heq ((show HEq x.1.2 (σb.app (op I) γ).2 from by rw [hx1]).trans (hsnd (congrArg ULift.down h2v)))

/-- Helper: the motive line `M_ap` evaluated along `swanJLine` at `σ_loop γ` equals `swanLoopLine (γB γ) (γb γ) (γℓ γ)`. -/
theorem apLoop₃₁_C_line_eq {I : CubeCat} (γ : Γ₃₁.1.obj (op I)) :
    let x : Γ_ap.obj (op I) := σ_loop.app (op I) γ
    (M_ap.app (op (CubeCat.prod I CubeCat.one)) (swanJLine base₃₁ base₃₁_tp x)).down =
      swanLoopLine (γB γ) (γb γ) (γℓ γ) := by
  intro x
  obtain ⟨hx11, hx12, hsw⟩ := σ_loop_app_parts γ
  have hsw_p : HEq (motiveCtxSwanElem base₃₁ base₃₁_tp x).1.1.1 (cubicalS1LoopSwanAt I).1.1.1 := by
    have hproj : ∀ (c₁ c₂ : (cubicalS1.pull (CubeCat.toZero I)).fam.fiber (𝟙 I)) (_ : c₁ = c₂)
        (s₁ : SwanIdElem (cubicalS1.pull (CubeCat.toZero I)).fam cubicalS1Base c₁ (𝟙 I))
        (s₂ : SwanIdElem (cubicalS1.pull (CubeCat.toZero I)).fam cubicalS1Base c₂ (𝟙 I)),
        HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 := by
      rintro _ _ rfl _ _ hs; cases eq_of_heq hs; rfl
    exact hproj x.1.2 cubicalS1Base hx12 (motiveCtxSwanElem base₃₁ base₃₁_tp x) (cubicalS1LoopSwanAt I) hsw
  let line := swanJLine base₃₁ base₃₁_tp x
  have hd_line : d_ap.app (op (CubeCat.prod I CubeCat.one)) line = Γ₃₁.1.map (CubeCat.wk I).op γ := by
    change (line.1).1 = Γ₃₁.1.map (CubeCat.wk I).op γ
    dsimp only [line, swanJLine, fibUAtExtPt]; rw [hx11]
  have hB_line : ((d_ap ≫ B₃₁).app (op (CubeCat.prod I CubeCat.one)) line).down =
      (γB γ).pull (CubeCat.wk I) := by
    change (B₃₁.app (op (CubeCat.prod I CubeCat.one)) (d_ap.app (op (CubeCat.prod I CubeCat.one)) line)).down = _
    rw [hd_line]
    exact congrArg ULift.down (ConcreteCategory.congr_hom (B₃₁.naturality (CubeCat.wk I).op) γ)
  have hfb_line : HEq
      (cast (congrArg (fun X : FibFam.{1} (CubeCat.prod I CubeCat.one) => X.fam.fiber (𝟙 _))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app fbase_ap_tp (op _)) line)))
        (fbase_ap.app (op (CubeCat.prod I CubeCat.one)) line).down.2)
      (cast (congrArg (γB γ).fam.fiber (by simp only [Category.id_comp, Category.comp_id] : CubeCat.wk I ≫ 𝟙 I = 𝟙 _ ≫ CubeCat.wk I))
        ((γB γ).fam.restr (CubeCat.wk I) (𝟙 I) (γb γ))) := by
    refine (cast_heq _ _).trans ?_
    change HEq (rec₁AppliedAtBase.app (op _) (d_ap.app (op _) line)).down.2 _
    rw [rec₁AppliedAtBase_eq, hd_line]
    have hnat := congrArg ULift.down (ConcreteCategory.congr_hom (b₃₁.naturality (CubeCat.wk I).op) γ)
    have hsnd : ∀ {p q : Σ X : FibFam.{1} (CubeCat.prod I CubeCat.one), X.fam.fiber (𝟙 _)}, p = q → HEq p.2 q.2 := by
      rintro _ _ rfl; rfl
    have htpI : (b₃₁.app (op I) γ).down.1 = γB γ :=
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app b₃₁_tp (op I)) γ)
    have haux : ∀ (X₁ X₂ : FibFam.{1} I) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I)),
        HEq (X₁.fam.restr (CubeCat.wk I) (𝟙 I) z)
          (X₂.fam.restr (CubeCat.wk I) (𝟙 I)
            (cast (congrArg (fun Y : FibFam.{1} I => Y.fam.fiber (𝟙 I)) ‹X₁ = X₂›) z)) := by
      rintro _ _ rfl _; rfl
    exact (hsnd hnat).trans ((haux _ _ htpI _).trans (cast_heq _ _).symm)
  have hfz_line : HEq
      (cast (congrArg (fun X : FibFam.{1} (CubeCat.prod I CubeCat.one) => X.fam.fiber (𝟙 _))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app fz_ap_tp (op _)) line)))
        (fz_ap.app (op (CubeCat.prod I CubeCat.one)) line).down.2)
      (cast (congrArg (γB γ).fam.fiber (by simp only [Category.id_comp, Category.comp_id] : CubeCat.wk I ≫ 𝟙 I = 𝟙 _ ≫ CubeCat.wk I))
        (γℓ γ).1.1.1) := by
    refine (cast_heq _ _).trans ?_
    change HEq ((cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp).app (op _) line.1).down.2 _
    let γ' := Γ₃₁.1.map (CubeCat.wk I).op γ
    have hline1_eq : line.1.1 = γ' := hd_line
    have hline2_eq : HEq line.1.2 (cubicalS1Loop (f := 𝟙 (CubeCat.prod I CubeCat.one) ≫ CubeCat.toZero _)
        (CubeCat.snd I CubeCat.one 0)) := by
      dsimp only [line, swanJLine, fibUAtExtPt]
      refine (cast_heq _ _).trans (hsw_p.trans ?_)
      have hc : ∀ (u₁ u₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalS1Loop (f := u₁) (CubeCat.snd I CubeCat.one 0))
              (cubicalS1Loop (f := u₂) (CubeCat.snd I CubeCat.one 0)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _)
    have hrec_eq : HEq ((cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp).app (op _) line.1).down.2
        (cubicalS1Rec (γB γ') (γb γ') (swanToPath (γℓ γ')) (𝟙 _)
          (cubicalS1Loop (f := 𝟙 _ ≫ CubeCat.toZero _) (CubeCat.snd I CubeCat.one 0))) := by
      have hstep : ∀ (p₁ p₂ : Γ₃₁S1.1.obj (op (CubeCat.prod I CubeCat.one))), p₁ = p₂ →
          HEq ((cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp).app (op _) p₁).down.2
              ((cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp).app (op _) p₂).down.2 := by
        rintro _ _ rfl; rfl
      exact hstep line.1 ⟨γ', cubicalS1Loop (CubeCat.snd I CubeCat.one 0)⟩ (Sigma.ext hline1_eq hline2_eq)
    refine hrec_eq.trans ?_
    obtain ⟨hB', hb', hℓ'_p, _⟩ := γ_restr_parts (CubeCat.wk I) γ
    have hpull_heq : ∀ (Y₁ Y₂ : FibFam.{1} (CubeCat.prod I CubeCat.one)) (_ : Y₁ = Y₂)
        (b₁ : Y₁.fam.fiber (𝟙 _)) (ℓ₁ : (pshPathFam Y₁.fam b₁ b₁).fiber (𝟙 _))
        (_ : Y₂ = (γB γ).pull (CubeCat.wk I))
        (_ : HEq b₁ ((γB γ).fam.restr (CubeCat.wk I) (𝟙 I) (γb γ)))
        (_ : HEq ℓ₁.1 ((γB γ).fam.restr (cubeLift (CubeCat.wk I)) (CubeCat.wk I ≫ 𝟙 I) (γℓ γ).1.1.1))
        (x : cubicalS1.fam.fiber (𝟙 _ ≫ CubeCat.toZero _)),
        HEq (cubicalS1Rec Y₁ b₁ ℓ₁ (𝟙 _) x)
            (cubicalS1Rec (γB γ) (γb γ) (swanToPath (γℓ γ)) (𝟙 _ ≫ CubeCat.wk I)
              (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) x)) := by
      rintro _ _ rfl b₁ ℓ₁ rfl hb₁ hℓ₁ x
      exact heq_of_eq (cubicalS1Rec_pull (CubeCat.wk I) (γB γ) (γb γ) (swanToPath (γℓ γ)) b₁ ℓ₁ hb₁ hℓ₁ (𝟙 _) x)
    refine (hpull_heq _ _ hB' (γb γ') (swanToPath (γℓ γ')) rfl hb' hℓ'_p _).trans ?_
    have hid_rec : ∀ (f₁ f₂ : CubeCat.prod I CubeCat.one ⟶ I) (_ : f₁ = f₂)
        (x₁ : cubicalS1.fam.fiber (f₁ ≫ CubeCat.toZero I)) (x₂ : cubicalS1.fam.fiber (f₂ ≫ CubeCat.toZero I)),
        HEq x₁ x₂ → HEq (cubicalS1Rec (γB γ) (γb γ) (swanToPath (γℓ γ)) f₁ x₁)
          (cubicalS1Rec (γB γ) (γb γ) (swanToPath (γℓ γ)) f₂ x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    refine (hid_rec (𝟙 _ ≫ CubeCat.wk I) (CubeCat.wk I) (Category.id_comp _) _
      (cubicalS1Loop (CubeCat.snd I CubeCat.one 0)) ?_).trans ?_
    · refine (cast_heq _ _).trans ?_
      have hc : ∀ (u₁ u₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalS1Loop (f := u₁) (CubeCat.snd I CubeCat.one 0))
              (cubicalS1Loop (f := u₂) (CubeCat.snd I CubeCat.one 0)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _)
    exact (cubicalS1Rec_loop (γB γ) (γb γ) (swanToPath (γℓ γ))).trans (cast_heq _ _).symm
  exact fibSwanIdFam_congr hB_line hfb_line hfz_line

/-- General evaluation of `swanJElim` at a point `x` whose Swan cofibration is `Face.bot`:
    reduces directly to `M.comp.comp (𝟙 _) Face.bot (botTube M.fam _) b₀ _` without unfolding `Γ` or `C`! -/
theorem swanJElim_bot_app {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (a : Γ ⟶ fibUAt.{0, 4}.Tm) (a_tp : a ≫ fibUAt.{0, 4}.tp = A)
    (C : fibUAt_polyIdIntro.{0, 4}.motiveCtx a a_tp ⟶ fibUAt.{1, 4}.Ty)
    (c : Γ ⟶ fibUAt.{1, 4}.Tm)
    (c_tp : c ≫ fibUAt.{1, 4}.tp = fibUAt_polyIdIntro.{0, 4}.reflInst a a_tp ≫ C)
    {I : CubeCat} (x : (fibUAt_polyIdIntro.{0, 4}.motiveCtx a a_tp).obj (op I))
    (hφ : (motiveCtxSwanElem a a_tp x).1.2 = Face.bot)
    (M : FibFam.{1} (CubeCat.prod I CubeCat.one))
    (hM : (C.app (op (CubeCat.prod I CubeCat.one)) (swanJLine a a_tp x)).down = M)
    (b₀ : M.fam.fiber (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)))
    (hb₀ : HEq (c.app (op I) x.1.1).down.2 b₀) :
    HEq ((swanJElim.{0, 1, 4} a a_tp C c c_tp).app (op I) x).down.2
      (M.comp.comp (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot (botTube M.fam _) b₀
        (fun _ h => False.elim (Face.not_holds_bot h))) := by
  dsimp only [swanJElim]
  refine (cast_heq _ _).trans ?_
  have hcomp_eq : ∀ (M₁ M₂ : FibFam.{1} (CubeCat.prod I CubeCat.one)) (_ : M₁ = M₂)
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

/-- **Key evaluation lemma**: `(apLoop₃₁.app (op I) γ).down.2 ≍ swanCoeReflElem (γB γ) (γb γ) (γℓ γ)`. -/
theorem apLoop₃₁_app_heq {I : CubeCat} (γ : Γ₃₁.1.obj (op I)) :
    HEq (apLoop₃₁.app (op I) γ).down.2 (swanCoeReflElem (γB γ) (γb γ) (γℓ γ)) := by
  let x : Γ_ap.obj (op I) := σ_loop.app (op I) γ
  obtain ⟨hx11, hx12, hsw⟩ := σ_loop_app_parts γ
  have hφ : (motiveCtxSwanElem base₃₁ base₃₁_tp x).1.2 = Face.bot := by
    have hproj : ∀ (c₁ c₂ : (cubicalS1.pull (CubeCat.toZero I)).fam.fiber (𝟙 I)) (_ : c₁ = c₂)
        (s₁ : SwanIdElem (cubicalS1.pull (CubeCat.toZero I)).fam cubicalS1Base c₁ (𝟙 I))
        (s₂ : SwanIdElem (cubicalS1.pull (CubeCat.toZero I)).fam cubicalS1Base c₂ (𝟙 I)),
        HEq s₁ s₂ → s₁.1.2 = s₂.1.2 := by
      rintro _ _ rfl _ _ hs; cases eq_of_heq hs; rfl
    exact hproj x.1.2 cubicalS1Base hx12 (motiveCtxSwanElem base₃₁ base₃₁_tp x) (cubicalS1LoopSwanAt I) hsw
  have hC_line := apLoop₃₁_C_line_eq γ
  have hr_ap_eq : r_ap = (cubicalUHomSeq.idIntro 1).refl b₃₁ b₃₁_tp := by
    dsimp only [r_ap]
    have hcongr : ∀ (u₁ u₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm) (_ : u₁ = u₂)
        (hu₁ : u₁ ≫ cubicalUHomSeq[1].tp = B₃₁) (hu₂ : u₂ ≫ cubicalUHomSeq[1].tp = B₃₁),
        (cubicalUHomSeq.idIntro 1 (by get_elem_tactic)).refl u₁ hu₁ =
        (cubicalUHomSeq.idIntro 1 (by get_elem_tactic)).refl u₂ hu₂ := by
      rintro _ _ rfl _ _; rfl
    exact hcongr rec₁AppliedAtBase b₃₁ rec₁AppliedAtBase_eq rec₁AppliedAtBase_tp b₃₁_tp
  have hb₀ : HEq (r_ap.app (op I) x.1.1).down.2
      (cast (congrArg (swanLoopLine (γB γ) (γb γ) (γℓ γ)).fam.fiber
        (by simp only [Category.id_comp, Category.comp_id] : 𝟙 I ≫ CubeCat.face0 I = CubeCat.face0 I ≫ 𝟙 _))
        (cast (congrArg (fun Y : FibFam.{1} I => Y.fam.fiber (𝟙 I)) (swanLoopLine_pull_face0 (γB γ) (γb γ) (γℓ γ)).symm)
          (swanReflElem (γB γ).fam (γb γ)))) := by
    rw [hx11, hr_ap_eq]
    exact ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  exact (swanJElim_bot_app base₃₁ base₃₁_tp M_ap r_ap r_ap_tp x hφ
    (swanLoopLine (γB γ) (γb γ) (γℓ γ)) hC_line _ hb₀).trans
    ((cast_heq _ _).symm.trans (cast_heq _ _).symm)

/-! ### Outer transport along `S1.rec₁_base B b ℓ` reduces strictly to `apLoop₃₁`! -/

/-- Motive context for `transport₁ (fun x => Id B x x)` along `S1.rec₁_base B b ℓ`:
    `(B, b, ℓ, x : B, q : Id B (f₃₁ base) x)`. -/
abbrev Γ_tr_CObj : cubicalUHomSeq.CObj :=
  (Γ₃₁.snoc (by get_elem_tactic) B₃₁).snoc (by get_elem_tactic)
    ((cubicalUHomSeq.idIntro 1).weakenId rec₁AppliedAtBase rec₁AppliedAtBase_tp)
abbrev Γ_tr : cSet.{4} := Γ_tr_CObj.1
abbrev d_tr_x : Γ_tr ⟶ cubicalUHomSeq[1].ext B₃₁ :=
  cubicalUHomSeq[1].disp ((cubicalUHomSeq.idIntro 1).weakenId rec₁AppliedAtBase rec₁AppliedAtBase_tp)
abbrev d_tr : Γ_tr ⟶ Γ₃₁.1 := d_tr_x ≫ cubicalUHomSeq[1].disp B₃₁

abbrev x_tr : Γ_tr ⟶ cubicalUHomSeq[1].Tm := d_tr_x ≫ cubicalUHomSeq[1].var B₃₁
theorem x_tr_tp : x_tr ≫ cubicalUHomSeq[1].tp = d_tr ≫ B₃₁ := by
  dsimp only [x_tr, d_tr]
  rw [Category.assoc, cubicalUHomSeq[1].var_tp B₃₁, Category.assoc]

/-- Motive `M_tr := Id B x x : Γ_tr ⟶ Ty[1]`. -/
def M_tr : Γ_tr ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.idIntro 1).Id x_tr x_tr x_tr_tp x_tr_tp

theorem reflInst_fbase_comp_M_tr :
    (cubicalUHomSeq.idIntro 1).reflInst rec₁AppliedAtBase rec₁AppliedAtBase_tp ≫ M_tr =
      (cubicalUHomSeq.idIntro 1).Id rec₁AppliedAtBase rec₁AppliedAtBase
        rec₁AppliedAtBase_tp rec₁AppliedAtBase_tp := by
  refine ((cubicalUHomSeq.idIntro 1).Id_comp ((cubicalUHomSeq.idIntro 1).reflInst rec₁AppliedAtBase rec₁AppliedAtBase_tp)
    x_tr x_tr x_tr_tp x_tr_tp).symm.trans ?_
  have hd : (cubicalUHomSeq.idIntro 1).reflInst rec₁AppliedAtBase rec₁AppliedAtBase_tp ≫ d_tr = 𝟙 Γ₃₁.1 :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ cubicalUHomSeq[1].disp B₃₁) (cubicalUHomSeq[1].substCons_disp _ _ _ _)).trans
        (cubicalUHomSeq[1].substCons_disp _ _ _ _))
  have hB : (cubicalUHomSeq.idIntro 1).reflInst rec₁AppliedAtBase rec₁AppliedAtBase_tp ≫ d_tr ≫ B₃₁ = B₃₁ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ B₃₁) hd).trans (Category.id_comp _))
  have hx : (cubicalUHomSeq.idIntro 1).reflInst rec₁AppliedAtBase rec₁AppliedAtBase_tp ≫ x_tr = rec₁AppliedAtBase :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ cubicalUHomSeq[1].var B₃₁) (cubicalUHomSeq[1].substCons_disp _ _ _ _)).trans
        (cubicalUHomSeq[1].substCons_var _ _ _ _))
  have hcongr : ∀ (X₁ X₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty) (_ : X₁ = X₂)
      (u₁ v₁ u₂ v₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm) (_ : u₁ = u₂) (_ : v₁ = v₂)
      (hu₁ : u₁ ≫ cubicalUHomSeq[1].tp = X₁) (hv₁ : v₁ ≫ cubicalUHomSeq[1].tp = X₁)
      (hu₂ : u₂ ≫ cubicalUHomSeq[1].tp = X₂) (hv₂ : v₂ ≫ cubicalUHomSeq[1].tp = X₂),
      (cubicalUHomSeq.idIntro 1 (by get_elem_tactic)).Id (A := X₁) u₁ v₁ hu₁ hv₁ =
      (cubicalUHomSeq.idIntro 1 (by get_elem_tactic)).Id (A := X₂) u₂ v₂ hu₂ hv₂ := by
    rintro _ _ rfl _ _ _ _ rfl rfl _ _ _ _; rfl
  exact hcongr _ _ hB _ _ _ _ hx hx _ _ _ _

/-- `S1.rec₁_base B b ℓ` in context `Γ₃₁` (strictly `refl b₃₁`). -/
def recBase₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm :=
  (cubicalUHomSeq.idIntro 1).refl b₃₁ b₃₁_tp

theorem recBase₃₁_tp : recBase₃₁ ≫ cubicalUHomSeq[1].tp = BaseId₃₁ := by
  refine ((cubicalUHomSeq.idIntro 1).refl_tp b₃₁ b₃₁_tp).trans ?_
  have hcongr : ∀ (u₁ u₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm) (_ : u₁ = u₂)
      (hu₁ : u₁ ≫ cubicalUHomSeq[1].tp = B₃₁) (hu₂ : u₂ ≫ cubicalUHomSeq[1].tp = B₃₁),
      (cubicalUHomSeq.idIntro 1).Id u₁ b₃₁ hu₁ b₃₁_tp = (cubicalUHomSeq.idIntro 1).Id u₂ b₃₁ hu₂ b₃₁_tp := by
    rintro _ _ rfl _ _; rfl
  exact hcongr b₃₁ rec₁AppliedAtBase rec₁AppliedAtBase_eq.symm b₃₁_tp rec₁AppliedAtBase_tp

/-- Substitution `σ_base : Γ₃₁ ⟶ Γ_tr` sending `x ↦ b₃₁, q ↦ recBase₃₁`. -/
abbrev σ_base : Γ₃₁.1 ⟶ Γ_tr :=
  (cubicalUHomSeq.idIntro 1).motiveInst rec₁AppliedAtBase rec₁AppliedAtBase_tp b₃₁ b₃₁_tp recBase₃₁ recBase₃₁_tp

theorem σ_base_eq_reflInst :
    σ_base = (cubicalUHomSeq.idIntro 1).reflInst rec₁AppliedAtBase rec₁AppliedAtBase_tp := by
  have hsec : cubicalUHomSeq[1].substCons (𝟙 Γ₃₁.1) B₃₁ b₃₁ (by rw [Category.id_comp, b₃₁_tp]) =
      cubicalUHomSeq[1].substCons (𝟙 Γ₃₁.1) B₃₁ rec₁AppliedAtBase (by rw [Category.id_comp, rec₁AppliedAtBase_tp]) := by
    apply (cubicalUHomSeq[1].disp_pullback B₃₁).hom_ext
    · rw [cubicalUHomSeq[1].substCons_var, cubicalUHomSeq[1].substCons_var, rec₁AppliedAtBase_eq]
    · rw [cubicalUHomSeq[1].substCons_disp, cubicalUHomSeq[1].substCons_disp]
  have hrefl : recBase₃₁ = (cubicalUHomSeq.idIntro 1).refl rec₁AppliedAtBase rec₁AppliedAtBase_tp := by
    dsimp only [recBase₃₁]
    have hcongr : ∀ (u₁ u₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm) (_ : u₁ = u₂)
        (hu₁ : u₁ ≫ cubicalUHomSeq[1].tp = B₃₁) (hu₂ : u₂ ≫ cubicalUHomSeq[1].tp = B₃₁),
        (cubicalUHomSeq.idIntro 1).refl u₁ hu₁ = (cubicalUHomSeq.idIntro 1).refl u₂ hu₂ := by
      rintro _ _ rfl _ _; rfl
    exact hcongr b₃₁ rec₁AppliedAtBase rec₁AppliedAtBase_eq.symm b₃₁_tp rec₁AppliedAtBase_tp
  apply (cubicalUHomSeq[1].disp_pullback _).hom_ext
  · exact (cubicalUHomSeq[1].substCons_var ..).trans (hrefl.trans (cubicalUHomSeq[1].substCons_var ..).symm)
  · exact (cubicalUHomSeq[1].substCons_disp ..).trans (hsec.trans (cubicalUHomSeq[1].substCons_disp ..).symm)

theorem σ_base_comp_M_tr :
    σ_base ≫ M_tr = (cubicalUHomSeq.idIntro 1).Id b₃₁ b₃₁ b₃₁_tp b₃₁_tp := by
  refine (congrArg (· ≫ M_tr) σ_base_eq_reflInst).trans (reflInst_fbase_comp_M_tr.trans ?_)
  have hcongr : ∀ (u₁ u₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm) (_ : u₁ = u₂)
      (hu₁ : u₁ ≫ cubicalUHomSeq[1].tp = B₃₁) (hu₂ : u₂ ≫ cubicalUHomSeq[1].tp = B₃₁),
      (cubicalUHomSeq.idIntro 1 (by get_elem_tactic)).Id u₁ u₁ hu₁ hu₁ =
      (cubicalUHomSeq.idIntro 1 (by get_elem_tactic)).Id u₂ u₂ hu₂ hu₂ := by
    rintro _ _ rfl _ _; rfl
  exact hcongr rec₁AppliedAtBase b₃₁ rec₁AppliedAtBase_eq rec₁AppliedAtBase_tp b₃₁_tp

/-- `conjLoop₃₁ := transport₁ (fun x => Id B x x) (S1.rec₁_base B b ℓ) (ap₀₁ (S1.rec₁ B b ℓ) S1.loop)`. -/
def conjLoop₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm :=
  (cubicalUHomSeq.idElim 1 1).idRec rec₁AppliedAtBase rec₁AppliedAtBase_tp
    ((cubicalUHomSeq.idIntro 1).weakenId rec₁AppliedAtBase rec₁AppliedAtBase_tp) rfl M_tr apLoop₃₁
    (apLoop₃₁_tp.trans reflInst_fbase_comp_M_tr.symm)
    b₃₁ b₃₁_tp recBase₃₁ recBase₃₁_tp

/-- **Strict collapse**: `conjLoop₃₁ = apLoop₃₁` on the nose via Swan's strict `reflSubst_jElim`! -/
theorem conjLoop₃₁_eq_apLoop₃₁ : conjLoop₃₁ = apLoop₃₁ := by
  dsimp only [conjLoop₃₁, PolymorphicIdElim.idRec]
  let M' := eqToHom (rfl : cubicalUHomSeq[1].ext ((cubicalUHomSeq.idIntro 1).Id _ _ _ _) = Γ_tr) ≫ M_tr
  have hr : apLoop₃₁ ≫ cubicalUHomSeq[1].tp =
      (cubicalUHomSeq.idIntro 1).reflInst rec₁AppliedAtBase rec₁AppliedAtBase_tp ≫ M' :=
    (apLoop₃₁_tp.trans reflInst_fbase_comp_M_tr.symm).trans
      (congrArg ((cubicalUHomSeq.idIntro 1).reflInst rec₁AppliedAtBase rec₁AppliedAtBase_tp ≫ ·)
        ((Category.id_comp M_tr).symm.trans (congrArg (· ≫ M_tr) (eqToHom_refl _ rfl).symm)))
  exact (congrArg (· ≫ (cubicalUHomSeq.idElim 1 1).jElim rec₁AppliedAtBase rec₁AppliedAtBase_tp M' apLoop₃₁ hr) σ_base_eq_reflInst).trans
    ((cubicalUHomSeq.idElim 1 1).reflSubst_jElim rec₁AppliedAtBase rec₁AppliedAtBase_tp M' apLoop₃₁ hr)

theorem conjLoop₃₁_tp : conjLoop₃₁ ≫ cubicalUHomSeq[1].tp =
    (cubicalUHomSeq.idIntro 1).Id b₃₁ b₃₁ b₃₁_tp b₃₁_tp :=
  ((cubicalUHomSeq.idElim 1 1).idRec_tp rec₁AppliedAtBase rec₁AppliedAtBase_tp
    ((cubicalUHomSeq.idIntro 1).weakenId rec₁AppliedAtBase rec₁AppliedAtBase_tp) rfl M_tr apLoop₃₁ _
    b₃₁ b₃₁_tp recBase₃₁ recBase₃₁_tp).trans σ_base_comp_M_tr

/-- Target identity type `Identity (Identity B b b) conjLoop₃₁ ℓ₃₁` in `Γ₃₁`. -/
abbrev LoopId₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.idIntro 1).Id conjLoop₃₁ ℓ₃₁ conjLoop₃₁_tp ℓ₃₁_tp
abbrev LoopT₂₁ : Γ₂₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1).Pi LoopId₃₁
abbrev LoopT₁₁ : Γ₁₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1).Pi LoopT₂₁
abbrev LoopT₀₁ : Γ₀.1 ⟶ cubicalUHomSeq[2].Ty := (cubicalUHomSeq.polyPi 2 1).Pi LoopT₁₁

def γc {I : CubeCat} (γ : Γ₃₁.1.obj (op I)) :
    (fibSwanIdFam (γB γ) (γb γ) (γb γ)).fam.fiber (𝟙 I) :=
  cast (congrArg (fun Y : FibFam.{1} I => Y.fam.fiber (𝟙 I))
    (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app conjLoop₃₁_tp (op I)) γ)))
    (conjLoop₃₁.app (op I) γ).down.2

theorem conjLoop₃₁_cγ_eq {I : CubeCat} (γ : Γ₃₁.1.obj (op I)) :
    γc γ = swanCoeReflElem (γB γ) (γb γ) (γℓ γ) :=
  eq_of_heq ((cast_heq _ _).trans
    ((by rw [conjLoop₃₁_eq_apLoop₃₁] : HEq (conjLoop₃₁.app (op I) γ).down.2 (apLoop₃₁.app (op I) γ).down.2).trans
      (apLoop₃₁_app_heq γ)))

/-- Polymorphic naturality of the fiber element of any `t : Γ ⟶ fibUAt.{1, 4}.Tm` (avoids unfolding `t` or `Γ`). -/
theorem fibUAt_tm_restr_heq {Γ : cSet.{4}} {X : Γ ⟶ fibUAt.{1, 4}.Ty}
    (t : Γ ⟶ fibUAt.{1, 4}.Tm) (ht : t ≫ fibUAt.{1, 4}.tp = X)
    {I J : CubeCatᵒᵖ} (f : I ⟶ J) (γ : Γ.obj I) :
    HEq (cast (congrArg (fun Y : FibFam.{1} J.unop => Y.fam.fiber (𝟙 J.unop))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ht J) (Γ.map f γ))))
          (t.app J (Γ.map f γ)).down.2)
        ((X.app I γ).down.fam.restr f.unop (𝟙 I.unop)
          (cast (congrArg (fun Y : FibFam.{1} I.unop => Y.fam.fiber (𝟙 I.unop))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ht I) γ)))
            (t.app I γ).down.2)) := by
  have hnat := congrArg ULift.down (ConcreteCategory.congr_hom (t.naturality f) γ)
  have htpI : (t.app I γ).down.1 = (X.app I γ).down :=
    show ((t ≫ fibUAt.{1, 4}.tp).app I γ).down = _ from
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ht I) γ)
  have hsnd : ∀ {p q : Σ Y : FibFam.{1} J.unop, Y.fam.fiber (𝟙 J.unop)}, p = q → HEq p.2 q.2 := by
    rintro _ _ rfl; rfl
  have haux : ∀ (X₁ X₂ : FibFam.{1} I.unop) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I.unop)),
      HEq (X₁.fam.restr f.unop (𝟙 I.unop) z)
        (X₂.fam.restr f.unop (𝟙 I.unop)
          (cast (congrArg (fun Y : FibFam.{1} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) z)) := by
    rintro _ _ rfl _; rfl
  exact (cast_heq _ _).trans ((hsnd hnat).trans (haux _ _ htpI _))

attribute [local irreducible] apLoop₃₁ conjLoop₃₁ in
/-- The fiberwise witness in `Γ₃₁` inhabiting `LoopId₃₁`, built from `swanCoeReflPath`! -/
def rec₁LoopElem₃₁ : Γ₃₁.1 ⟶ fibUAt.{1, 4}.Tm where
  app I := TypeCat.ofHom fun γ =>
    let Xγ := fibSwanIdFam (γB γ) (γb γ) (γb γ)
    ULift.up ⟨fibSwanIdFam Xγ (γc γ) (γℓ γ),
      cast (congrArg (fun u : Xγ.fam.fiber (𝟙 I.unop) => SwanIdElem Xγ.fam u (γℓ γ) (𝟙 I.unop))
        (conjLoop₃₁_cγ_eq γ).symm)
        (swanCoeReflPath (γB γ) (γb γ) (γℓ γ))⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro γ
    apply congrArg ULift.up
    obtain ⟨hB', hb', hℓ'_p, hℓ'_c⟩ := γ_restr_parts f.unop γ
    have hnat_path := swanCoeReflPath_natural f.unop (γB γ) (γb γ) (γℓ γ) (γB (Γ₃₁.1.map f γ)) hB'
      (γb (Γ₃₁.1.map f γ)) hb' (γℓ (Γ₃₁.1.map f γ)) hℓ'_p hℓ'_c
    let Xγ := fibSwanIdFam (γB γ) (γb γ) (γb γ)
    let γ' := Γ₃₁.1.map f γ
    let Xγ' := fibSwanIdFam (γB γ') (γb γ') (γb γ')
    have hX' : Xγ' = Xγ.pull f.unop :=
      (fibSwanIdFam_congr hB' hb' hb').trans (fibSwanIdFam_pull f.unop (γB γ) (γb γ) (γb γ)).symm
    have hc' : HEq (γc γ') (Xγ.fam.restr f.unop (𝟙 I.unop) (γc γ)) :=
      fibUAt_tm_restr_heq conjLoop₃₁ conjLoop₃₁_tp f γ
    have hℓ' : HEq (γℓ γ') (Xγ.fam.restr f.unop (𝟙 I.unop) (γℓ γ)) :=
      fibUAt_tm_restr_heq ℓ₃₁ ℓ₃₁_tp f γ
    have hty : fibSwanIdFam Xγ' (γc γ') (γℓ γ') = (fibSwanIdFam Xγ (γc γ) (γℓ γ)).pull f.unop :=
      (fibSwanIdFam_congr hX' hc' hℓ').trans (fibSwanIdFam_pull f.unop Xγ (γc γ) (γℓ γ)).symm
    refine Sigma.ext hty ?_
    refine (cast_heq _ _).trans (hnat_path.trans ?_)
    have htr_r : ∀ (u₁ u₂ : Xγ.fam.fiber (𝟙 I.unop)) (hu : u₁ = u₂)
        (p : SwanIdElem Xγ.fam u₁ (γℓ γ) (𝟙 I.unop)),
        HEq ((fibSwanIdFam Xγ u₁ (γℓ γ)).fam.restr f.unop (𝟙 I.unop) p)
            ((fibSwanIdFam Xγ u₂ (γℓ γ)).fam.restr f.unop (𝟙 I.unop)
              (cast (congrArg (fun u : Xγ.fam.fiber (𝟙 I.unop) => SwanIdElem Xγ.fam u (γℓ γ) (𝟙 I.unop)) hu) p)) := by
      rintro _ _ rfl _; rfl
    exact htr_r (swanCoeReflElem (γB γ) (γb γ) (γℓ γ)) (γc γ) (conjLoop₃₁_cγ_eq γ).symm (swanCoeReflPath (γB γ) (γb γ) (γℓ γ))

theorem rec₁LoopElem₃₁_tp : rec₁LoopElem₃₁ ≫ cubicalUHomSeq[1].tp = LoopId₃₁ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ; rfl

/-- Closed semantic witness for `S1.rec₁_loop` in `cubicalUHomSeq[2].Tm`! -/
def rec₁LoopWitness : Γ₀.1 ⟶ cubicalUHomSeq[2].Tm :=
  let r₂ := (cubicalUHomSeq.polyPi 1 1).lam LoopId₃₁ rec₁LoopElem₃₁ rec₁LoopElem₃₁_tp
  let r₁ := (cubicalUHomSeq.polyPi 1 1).lam LoopT₂₁ r₂ ((cubicalUHomSeq.polyPi 1 1).lam_tp _ _ _)
  (cubicalUHomSeq.polyPi 2 1).lam LoopT₁₁ r₁ ((cubicalUHomSeq.polyPi 1 1).lam_tp _ _ _)

theorem rec₁LoopWitness_tp : rec₁LoopWitness ≫ cubicalUHomSeq[2].tp = LoopT₀₁ :=
  (cubicalUHomSeq.polyPi 2 1).lam_tp _ _ _

end CubicalS1RecLoopCtx

end

end Cubical
