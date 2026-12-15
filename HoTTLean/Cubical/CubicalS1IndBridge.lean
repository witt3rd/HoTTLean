module

public import HoTTLean.Cubical.CubicalS1IndWitness

/-!
# Cubical `S¹` Dependent Induction `Interpretation.ofType` Bridges (`S1.ind₀` & `S1.ind₀_base`)

Syntactic expressions and `Interpretation.ofType` bridges in `Cubical.cubicalUHomSeq`:
- `cubicalS1Ind₀Expr` / `cubicalS1Ind₀_mem_ofType` matching `CubicalS1IndCtx.IndT₀`
- `cubicalS1Ind₀BaseExpr` / `cubicalS1Ind₀Base_mem_ofType` matching `CubicalS1IndCtx.IndBaseT₀`

Zero `sorry`, zero custom axioms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

private theorem cub0 : 0 < cubicalUHomSeq.length + 1 := by decide
private theorem cub1 : 1 < cubicalUHomSeq.length + 1 := by decide
private theorem cub0s : 0 < cubicalUHomSeq.length := by decide

/-! ## 1. Shared Syntactic Expressions -/

def s1IndBaseExpr {χ : Type*} (cS1 cBase : χ) : SynthLean.Expr χ :=
  .ax cBase (.el (.ax cS1 (.univ 0)))

def s1IndLoopExpr {χ : Type*} (cS1 cBase cLoop : χ) : SynthLean.Expr χ :=
  let eS1 : SynthLean.Expr χ := .el (.ax cS1 (.univ 0))
  .ax cLoop (.Id eS1 (.ax cBase eS1) (.ax cBase eS1))

def s1IndTrLoopExpr {χ : Type*} (cS1 cBase cLoop : χ) : SynthLean.Expr χ :=
  .idRec 0 (s1IndBaseExpr cS1 cBase)
    (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 1)))
    (.bvar 0)
    (s1IndBaseExpr cS1 cBase)
    (s1IndLoopExpr cS1 cBase cLoop)

def s1IndId₂Expr {χ : Type*} (cS1 cBase cLoop : χ) : SynthLean.Expr χ :=
  .Id (.el (.app 0 (.univ 0) (.bvar 1) (s1IndBaseExpr cS1 cBase)))
    (s1IndTrLoopExpr cS1 cBase cLoop)
    (.bvar 0)

def s1IndT₃Expr {χ : Type*} (cS1 : χ) : SynthLean.Expr χ :=
  .pi 0 0 (.el (.ax cS1 (.univ 0))) (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))

def s1IndT₂Expr {χ : Type*} (cS1 cBase cLoop : χ) : SynthLean.Expr χ :=
  .pi 0 0 (s1IndId₂Expr cS1 cBase cLoop) (s1IndT₃Expr cS1)

def s1IndT₁Expr {χ : Type*} (cS1 cBase cLoop : χ) : SynthLean.Expr χ :=
  .pi 0 0 (.el (.app 0 (.univ 0) (.bvar 0) (s1IndBaseExpr cS1 cBase)))
    (s1IndT₂Expr cS1 cBase cLoop)

/-- Closed `SynthLean.Expr` (level 1) for `S1.ind₀`:
    `∀ (P : S1 → Type 0) (b : P S1.base) (l : Identity (P S1.base) (Identity.rec (fun x _ => P x) b S1.loop) b) (x : S1), P x`. -/
def cubicalS1Ind₀Expr {χ : Type*} (cS1 cBase cLoop : χ) : SynthLean.Expr χ :=
  .pi 1 0 (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.univ 0))
    (s1IndT₁Expr cS1 cBase cLoop)

def s1IndApp3Expr {χ : Type*} (cS1 cBase cLoop cInd0 : χ) : SynthLean.Expr χ :=
  let eInd0 : SynthLean.Expr χ := .ax cInd0 (cubicalS1Ind₀Expr cS1 cBase cLoop)
  let eT1 := s1IndT₁Expr cS1 cBase cLoop
  let eT2 := s1IndT₂Expr cS1 cBase cLoop
  let eT3 := s1IndT₃Expr cS1
  let app1 : SynthLean.Expr χ :=
    .app 1 (eT1.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (eInd0.subst SynthLean.Expr.wk) (.bvar 0)
  let app2 : SynthLean.Expr χ :=
    .app 0 (eT2.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (app1.subst SynthLean.Expr.wk) (.bvar 0)
  .app 0 (eT3.subst (SynthLean.Expr.up SynthLean.Expr.wk))
    (app2.subst SynthLean.Expr.wk) (.bvar 0)

def s1IndAtBaseExpr {χ : Type*} (cS1 cBase cLoop cInd0 : χ) : SynthLean.Expr χ :=
  .app 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0)))
    (s1IndApp3Expr cS1 cBase cLoop cInd0)
    (s1IndBaseExpr cS1 cBase)

/-- Closed `SynthLean.Expr` (level 1) for `S1.ind₀_base`:
    `∀ (P : S1 → Type 0) (b : P S1.base) (l : ...), Identity (P S1.base) (S1.ind₀ P b l S1.base) b`. -/
def cubicalS1Ind₀BaseExpr {χ : Type*} (cS1 cBase cLoop cInd0 : χ) : SynthLean.Expr χ :=
  .pi 1 0 (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.univ 0))
    (.pi 0 0 (.el (.app 0 (.univ 0) (.bvar 0) (s1IndBaseExpr cS1 cBase)))
      (.pi 0 0 (s1IndId₂Expr cS1 cBase cLoop)
        (.Id (.el (.app 0 (.univ 0) (.bvar 2) (s1IndBaseExpr cS1 cBase)))
          (s1IndAtBaseExpr cS1 cBase cLoop cInd0) (.bvar 1))))

/-! ## 2. Categorical Helper Lemmas -/

private lemma s1Ind_app_var_eq_unLam {Γ : cSet.{4}} {A : Γ ⟶ cubicalUHomSeq[0].Ty}
    {B : cubicalUHomSeq[0].ext A ⟶ cubicalUHomSeq[1].Ty}
    {f : Γ ⟶ cubicalUHomSeq[1].Tm}
    (hf : f ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi B) :
    (cubicalUHomSeq.polyPi 0 1 cub0 cub1).app
      (cubicalUHomSeq[0].substWk (cubicalUHomSeq[0].disp A) A (cubicalUHomSeq[0].disp A ≫ A) rfl ≫ B)
      (cubicalUHomSeq[0].disp A ≫ f)
      ((Category.assoc _ _ _).trans ((congrArg (cubicalUHomSeq[0].disp A ≫ ·) hf).trans
        ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi_comp (cubicalUHomSeq[0].disp A) A rfl B).symm))
      (cubicalUHomSeq[0].var A) (cubicalUHomSeq[0].var_tp A) =
      (cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam B f hf := by
  dsimp only [PolymorphicPi.app]
  rw [(cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam_comp (cubicalUHomSeq[0].disp A) rfl f hf,
    ← Category.assoc]
  have hsec : cubicalUHomSeq[0].sec (cubicalUHomSeq[0].disp A ≫ A) (cubicalUHomSeq[0].var A) (cubicalUHomSeq[0].var_tp A) ≫
      cubicalUHomSeq[0].substWk (cubicalUHomSeq[0].disp A) A (cubicalUHomSeq[0].disp A ≫ A) rfl = 𝟙 _ := by
    apply (cubicalUHomSeq[0].disp_pullback A).hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cubicalUHomSeq[0].substWk_var ..)).trans
        ((cubicalUHomSeq[0].sec_var ..).trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cubicalUHomSeq[0].substWk_disp ..)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cubicalUHomSeq[0].disp A) (cubicalUHomSeq[0].sec_disp ..)).trans
          ((Category.id_comp _).trans (Category.id_comp _).symm))))
  rw [hsec, Category.id_comp]

private lemma s1Ind_el_substWk {Γ Δ : cSet.{4}}
    {A : Γ ⟶ cubicalUHomSeq[0].Ty} {A' : Δ ⟶ cubicalUHomSeq[0].Ty}
    (σ : Δ ⟶ Γ) (hA : σ ≫ A = A')
    {f : Γ ⟶ cubicalUHomSeq[1].Tm}
    (hf : f ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi
      ((cubicalUHomSeq.homSucc 0 cub0s).wkU (cubicalUHomSeq[0].ext A))) :
    let hσf : (σ ≫ f) ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi
        ((cubicalUHomSeq.homSucc 0 cub0s).wkU (cubicalUHomSeq[0].ext A')) :=
      (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) hf).trans
        (((cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi_comp σ A hA _).symm.trans
          (congrArg ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi)
            ((cubicalUHomSeq.homSucc 0 cub0s).comp_wkU _))))
    cubicalUHomSeq[0].substWk σ A A' hA ≫
        cubicalUHomSeq.el (i := 0) cub0s
          ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam _ f hf)
          ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam_tp _ f hf) =
      cubicalUHomSeq.el (i := 0) cub0s
        ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam _ (σ ≫ f) hσf)
        ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam_tp _ (σ ≫ f) hσf) := by
  intro hσf
  refine (cubicalUHomSeq.comp_el (i := 0) cub0s (cubicalUHomSeq[0].substWk σ A A' hA) _ _).trans ?_
  have hun : cubicalUHomSeq[0].substWk σ A A' hA ≫
      (cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam
        ((cubicalUHomSeq.homSucc 0 cub0s).wkU (cubicalUHomSeq[0].ext A)) f hf =
      (cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam
        ((cubicalUHomSeq.homSucc 0 cub0s).wkU (cubicalUHomSeq[0].ext A')) (σ ≫ f) hσf := by
    have hcomp := (cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam_comp σ hA f hf
    have hcongr : ∀ (B₁ B₂ : cubicalUHomSeq[0].ext A' ⟶ cubicalUHomSeq[1].Ty) (_ : B₁ = B₂)
        (h₁ : (σ ≫ f) ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi B₁)
        (h₂ : (σ ≫ f) ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi B₂),
        (cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam B₁ (σ ≫ f) h₁ =
        (cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam B₂ (σ ≫ f) h₂ := by
      rintro _ _ rfl _ _; rfl
    exact hcomp.symm.trans (hcongr _ _ ((cubicalUHomSeq.homSucc 0 cub0s).comp_wkU _) _ hσf)
  have hcongr_el : ∀ (t₁ t₂ : cubicalUHomSeq[0].ext A' ⟶ cubicalUHomSeq[1].Tm) (_ : t₁ = t₂)
      (h₁ : t₁ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0 cub0s).wkU _)
      (h₂ : t₂ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0 cub0s).wkU _),
      cubicalUHomSeq.el (i := 0) cub0s t₁ h₁ = cubicalUHomSeq.el (i := 0) cub0s t₂ h₂ := by
    rintro _ _ rfl _ _; rfl
  exact hcongr_el _ _ hun _ _

/-! ## 3. Shared Telescope Membership Lemmas -/

private lemma s1Ind_P_base₁_eq :
    CubicalS1IndCtx.P_base₁ =
      cubicalUHomSeq.el (i := 0) cub0s
        ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).app
          ((cubicalUHomSeq.homSucc 0 cub0s).wkU CubicalS1IndCtx.Γ₁S1.1)
          CubicalS1IndCtx.vP₁ CubicalS1IndCtx.vP₁_tp CubicalS1IndCtx.base₁ CubicalS1IndCtx.base₁_tp)
        (((cubicalUHomSeq.polyPi 0 1 cub0 cub1).app_tp _ _ _ _ _).trans
          ((cubicalUHomSeq.homSucc 0 cub0s).comp_wkU _)) :=
  cubicalUHomSeq.comp_el (i := 0) cub0s
    (cubicalUHomSeq[0].sec CubicalS1IndCtx.S1_₁ CubicalS1IndCtx.base₁ CubicalS1IndCtx.base₁_tp)
    CubicalS1IndCtx.vP_unLam CubicalS1IndCtx.vP_unLam_tp

private lemma s1Ind_loop_comp (Γ : cSet.{4}) :
    ChosenTerminal.isTerminal.from Γ ≫ cubicalS1LoopWitness = cubicalS1LoopTm Γ := by
  apply NatTrans.ext; funext J; apply ConcreteCategory.hom_ext; intro γ; rfl

private lemma s1Ind_M_tr₂_eq :
    CubicalS1IndCtx.M_tr₂ = CubicalS1IndCtx.d_tr₂_z ≫ CubicalS1IndCtx.P_ty₂ := rfl

private lemma s1Ind_trLoop₂_eq :
    CubicalS1IndCtx.trLoop₂ =
      (cubicalUHomSeq.idElim 0 0 cub0 cub0).idRec CubicalS1IndCtx.base₂ CubicalS1IndCtx.base₂_tp
        ((cubicalUHomSeq.idIntro 0 cub0).weakenId CubicalS1IndCtx.base₂ CubicalS1IndCtx.base₂_tp) rfl
        CubicalS1IndCtx.M_tr₂ CubicalS1IndCtx.b₂
        (CubicalS1IndCtx.b₂_tp.trans CubicalS1IndCtx.reflInst_base₂_comp_M_tr₂.symm)
        CubicalS1IndCtx.base₂ CubicalS1IndCtx.base₂_tp
        CubicalS1IndCtx.loop₂ CubicalS1IndCtx.loop₂_tp := rfl

private lemma s1Ind_atBase_eq :
    CubicalS1IndCtx.ind₀AppliedAtBase =
      (cubicalUHomSeq.polyPi 0 0 cub0 cub0).app CubicalS1IndCtx.P_ty₃
        CubicalS1IndCtx.ind₀Fn₃ CubicalS1IndCtx.ind₀Fn₃_tp
        CubicalS1IndCtx.base₃ CubicalS1IndCtx.base₃_tp := rfl

private lemma s1Ind_P_ty₂_mem {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    (hvP₂ : CubicalS1IndCtx.d₂ ≫ CubicalS1IndCtx.vP₁ ∈ I.ofTerm CubicalS1IndCtx.Γ₂ 1 (.bvar 1)) :
    CubicalS1IndCtx.P_ty₂ ∈
      I.ofType CubicalS1IndCtx.Γ₂S1 0 (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) := by
  open CubicalS1IndCtx in
  have hvP₂_tp : (d₂ ≫ vP₁) ≫ cubicalUHomSeq[1].tp =
      (cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi
        ((cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₂S1.1) :=
    (Category.assoc _ _ _).trans ((congrArg (d₂ ≫ ·) vP₁_tp).trans
      (((cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi_comp d₂ S1_₁ (cubicalS1Ty_comp.{4} d₂) _).symm.trans
        (congrArg ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi)
          ((cubicalUHomSeq.homSucc 0 cub0s).comp_wkU _))))
  have hvP₂S1 : cubicalUHomSeq[0].disp S1_₂ ≫ d₂ ≫ vP₁ ∈ I.ofTerm Γ₂S1 1 (.bvar 2) :=
    s1e_bvar_succ I (l := 0) (l' := 1) cub0 cub1 S1_₂ hvP₂
  have hx₂ : cubicalUHomSeq[0].var S1_₂ ∈ I.ofTerm Γ₂S1 0 (.bvar 0) :=
    s1e_bvar_zero I cub0 S1_₂
  let B₂S1 := cubicalUHomSeq[0].substWk (cubicalUHomSeq[0].disp S1_₂) S1_₂ (cubicalUHomSeq[0].disp S1_₂ ≫ S1_₂) rfl ≫
    (cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₂S1.1
  have hB₂S1_eq : B₂S1 = (cubicalUHomSeq.homSucc 0 cub0s).wkU (Γ₂S1.snoc cub0 (cubicalUHomSeq[0].disp S1_₂ ≫ S1_₂)).1 :=
    (cubicalUHomSeq.homSucc 0 cub0s).comp_wkU _
  have hB₂S1_mem : B₂S1 ∈ I.ofType (Γ₂S1.snoc cub0 (cubicalUHomSeq[0].disp S1_₂ ≫ S1_₂)) 1 (.univ 0) :=
    hB₂S1_eq ▸ I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvP₂S1_tp : (cubicalUHomSeq[0].disp S1_₂ ≫ d₂ ≫ vP₁) ≫ cubicalUHomSeq[1].tp =
      (cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi B₂S1 :=
    (Category.assoc _ _ _).trans ((congrArg (cubicalUHomSeq[0].disp S1_₂ ≫ ·) hvP₂_tp).trans
      ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi_comp (cubicalUHomSeq[0].disp S1_₂) S1_₂ rfl _).symm)
  have hApp₂ : (cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam
      ((cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₂S1.1) (d₂ ≫ vP₁) hvP₂_tp ∈
      I.ofTerm Γ₂S1 1 (.app 0 (.univ 0) (.bvar 2) (.bvar 0)) :=
    I.mem_ofTerm_app.2 ⟨cub0, cubicalUHomSeq[0].disp S1_₂ ≫ d₂ ≫ vP₁, hvP₂S1,
      cubicalUHomSeq[0].var S1_₂, hx₂, cubicalUHomSeq[0].disp S1_₂ ≫ S1_₂,
      cubicalUHomSeq[0].var_tp S1_₂, B₂S1, hB₂S1_mem, hvP₂S1_tp,
      (s1Ind_app_var_eq_unLam hvP₂_tp).symm⟩
  exact I.mem_ofType_el.2 ⟨cub0s,
    (cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam
      ((cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₂S1.1) (d₂ ≫ vP₁) hvP₂_tp,
    hApp₂,
    (cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam_tp _ _ _,
    s1Ind_el_substWk d₂ (cubicalS1Ty_comp.{4} d₂) vP₁_tp⟩

private lemma s1Ind_P_ty₃_mem {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    (hvP₃ : CubicalS1IndCtx.d₃ ≫ CubicalS1IndCtx.d₂ ≫ CubicalS1IndCtx.vP₁ ∈
      I.ofTerm CubicalS1IndCtx.Γ₃ 1 (.bvar 2) cub1) :
    CubicalS1IndCtx.P_ty₃ ∈
      I.ofType CubicalS1IndCtx.Γ₃S1 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) cub0 := by
  open CubicalS1IndCtx in
  have hvP₂_tp : (d₂ ≫ vP₁) ≫ cubicalUHomSeq[1].tp =
      (cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi
        ((cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₂S1.1) :=
    (Category.assoc _ _ _).trans ((congrArg (d₂ ≫ ·) vP₁_tp).trans
      (((cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi_comp d₂ S1_₁ (cubicalS1Ty_comp.{4} d₂) _).symm.trans
        (congrArg ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi)
          ((cubicalUHomSeq.homSucc 0 cub0s).comp_wkU _))))
  have hvP₃_tp : (d₃ ≫ d₂ ≫ vP₁) ≫ cubicalUHomSeq[1].tp =
      (cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi
        ((cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₃S1.1) :=
    (Category.assoc _ _ _).trans ((congrArg (d₃ ≫ ·) hvP₂_tp).trans
      (((cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi_comp d₃ S1_₂ (cubicalS1Ty_comp.{4} d₃) _).symm.trans
        (congrArg ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi)
          ((cubicalUHomSeq.homSucc 0 cub0s).comp_wkU _))))
  have hvP₃S1 : cubicalUHomSeq[0].disp S1_₃ ≫ d₃ ≫ d₂ ≫ vP₁ ∈ I.ofTerm Γ₃S1 1 (.bvar 3) cub1 :=
    s1e_bvar_succ I (l := 0) (l' := 1) cub0 cub1 S1_₃ hvP₃
  have hx₃ : cubicalUHomSeq[0].var S1_₃ ∈ I.ofTerm Γ₃S1 0 (.bvar 0) cub0 :=
    s1e_bvar_zero I cub0 S1_₃
  let B₃S1 := cubicalUHomSeq[0].substWk (cubicalUHomSeq[0].disp S1_₃) S1_₃ (cubicalUHomSeq[0].disp S1_₃ ≫ S1_₃) rfl ≫
    (cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₃S1.1
  have hB₃S1_eq : B₃S1 = (cubicalUHomSeq.homSucc 0 cub0s).wkU (Γ₃S1.snoc cub0 (cubicalUHomSeq[0].disp S1_₃ ≫ S1_₃)).1 :=
    (cubicalUHomSeq.homSucc 0 cub0s).comp_wkU _
  have hB₃S1_mem : B₃S1 ∈ I.ofType (Γ₃S1.snoc cub0 (cubicalUHomSeq[0].disp S1_₃ ≫ S1_₃)) 1 (.univ 0) cub1 :=
    hB₃S1_eq ▸ I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvP₃S1_tp : (cubicalUHomSeq[0].disp S1_₃ ≫ d₃ ≫ d₂ ≫ vP₁) ≫ cubicalUHomSeq[1].tp =
      (cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi B₃S1 :=
    (Category.assoc _ _ _).trans ((congrArg (cubicalUHomSeq[0].disp S1_₃ ≫ ·) hvP₃_tp).trans
      ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).Pi_comp (cubicalUHomSeq[0].disp S1_₃) S1_₃ rfl _).symm)
  have hApp₃ : (cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam
      ((cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₃S1.1) (d₃ ≫ d₂ ≫ vP₁) hvP₃_tp ∈
      I.ofTerm Γ₃S1 1 (.app 0 (.univ 0) (.bvar 3) (.bvar 0)) cub1 :=
    I.mem_ofTerm_app.2 ⟨cub0, cubicalUHomSeq[0].disp S1_₃ ≫ d₃ ≫ d₂ ≫ vP₁, hvP₃S1,
      cubicalUHomSeq[0].var S1_₃, hx₃, cubicalUHomSeq[0].disp S1_₃ ≫ S1_₃,
      cubicalUHomSeq[0].var_tp S1_₃, B₃S1, hB₃S1_mem, hvP₃S1_tp,
      (s1Ind_app_var_eq_unLam hvP₃_tp).symm⟩
  have h23 : P_ty₃ = cubicalUHomSeq[0].substWk d₃ S1_₂ S1_₃ (cubicalS1Ty_comp.{4} d₃) ≫
      cubicalUHomSeq.el (i := 0) cub0s
        ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam
          ((cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₂S1.1) (d₂ ≫ vP₁) hvP₂_tp)
        ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam_tp _ _ _) := by
    dsimp only [P_ty₃, P_ty₂, P_ty₁]
    exact congrArg (fun (x : Γ₂S1.1 ⟶ cubicalUHomSeq[0].Ty) =>
      cubicalUHomSeq[0].substWk d₃ S1_₂ S1_₃ (cubicalS1Ty_comp.{4} d₃) ≫ x)
      (s1Ind_el_substWk d₂ (cubicalS1Ty_comp.{4} d₂) vP₁_tp)
  exact I.mem_ofType_el.2 ⟨cub0s,
    (cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam
      ((cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₃S1.1) (d₃ ≫ d₂ ≫ vP₁) hvP₃_tp,
    hApp₃,
    (cubicalUHomSeq.polyPi 0 1 cub0 cub1).unLam_tp _ _ _,
    h23.trans (s1Ind_el_substWk d₃ (cubicalS1Ty_comp.{4} d₃) hvP₂_tp)⟩

attribute [local irreducible] CubicalS1IndCtx.P_ty₁ CubicalS1IndCtx.P_base₁
  CubicalS1IndCtx.P_ty₂ CubicalS1IndCtx.M_tr₂ CubicalS1IndCtx.trLoop₂
  CubicalS1IndCtx.P_ty₃ in
private lemma s1Ind_P_base₁_mem {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cBase : χ}
    (hS1 : I.ax cS1 1 cub1 = some cubicalS1Code)
    (hBase : I.ax cBase 0 cub0 = some cubicalS1BaseWitness) :
    CubicalS1IndCtx.PFamTy ∈ I.ofType CubicalS1IndCtx.Γ₀ 1 (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.univ 0)) cub1 ∧
    CubicalS1IndCtx.P_base₁ ∈ I.ofType CubicalS1IndCtx.Γ₁ 0 (.el (.app 0 (.univ 0) (.bvar 0) (s1IndBaseExpr cS1 cBase))) cub0 := by
  open CubicalS1IndCtx in
  have hS1_0 : S1_₀ ∈ I.ofType Γ₀ 0 (.el (.ax cS1 (.univ 0))) cub0 :=
    cubicalS1_mem_ofType I hS1
  have hU₀_S1 : U₀_S1 ∈ I.ofType Γ₀S1 1 (.univ 0) cub1 :=
    I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hPFamTy : PFamTy ∈ I.ofType Γ₀ 1 (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.univ 0)) cub1 :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₀, hS1_0, U₀_S1, hU₀_S1, rfl⟩
  have hvP₁ : vP₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) cub1 :=
    s1e_bvar_zero I cub1 PFamTy
  have hBase₁ : base₁ ∈ I.ofTerm Γ₁ 0 (s1IndBaseExpr cS1 cBase) cub0 := by
    have h := s1e_mem_ofTerm_ax I (Γ := Γ₁) (A := .el (.ax cS1 (.univ 0))) cub0 hBase
    have heq : ChosenTerminal.isTerminal.from Γ₁.1 ≫ cubicalS1BaseWitness = base₁ :=
      cubicalS1BaseTm_comp.{4} (ChosenTerminal.isTerminal.from Γ₁.1)
    exact heq ▸ h
  have hU₀_Γ₁S1 : (cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₁S1.1 ∈ I.ofType Γ₁S1 1 (.univ 0) cub1 :=
    I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hAppBase₁ : (cubicalUHomSeq.polyPi 0 1 cub0 cub1).app
      ((cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₁S1.1) vP₁ vP₁_tp base₁ base₁_tp ∈
      I.ofTerm Γ₁ 1 (.app 0 (.univ 0) (.bvar 0) (s1IndBaseExpr cS1 cBase)) cub1 :=
    I.mem_ofTerm_app.2 ⟨cub0, vP₁, hvP₁, base₁, hBase₁, S1_₁, base₁_tp,
      (cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₁S1.1, hU₀_Γ₁S1, vP₁_tp, rfl⟩
  have hP_base₁ : P_base₁ ∈ I.ofType Γ₁ 0 (.el (.app 0 (.univ 0) (.bvar 0) (s1IndBaseExpr cS1 cBase))) cub0 :=
    I.mem_ofType_el.2 ⟨cub0s,
      (cubicalUHomSeq.polyPi 0 1 cub0 cub1).app
        ((cubicalUHomSeq.homSucc 0 cub0s).wkU Γ₁S1.1) vP₁ vP₁_tp base₁ base₁_tp,
      hAppBase₁,
      ((cubicalUHomSeq.polyPi 0 1 cub0 cub1).app_tp _ _ _ _ _).trans
        ((cubicalUHomSeq.homSucc 0 cub0s).comp_wkU _),
      s1Ind_P_base₁_eq⟩
  exact ⟨hPFamTy, hP_base₁⟩

attribute [local irreducible] CubicalS1IndCtx.P_ty₁ CubicalS1IndCtx.P_base₁
  CubicalS1IndCtx.P_ty₂ CubicalS1IndCtx.M_tr₂ CubicalS1IndCtx.trLoop₂
  CubicalS1IndCtx.P_ty₃ in
private lemma s1Ind_Id₂_mem {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cBase cLoop : χ}
    (hBase : I.ax cBase 0 cub0 = some cubicalS1BaseWitness)
    (hLoop : I.ax cLoop 0 cub0 = some cubicalS1LoopWitness)
    (hP_base₁ : CubicalS1IndCtx.P_base₁ ∈
      I.ofType CubicalS1IndCtx.Γ₁ 0 (.el (.app 0 (.univ 0) (.bvar 0) (s1IndBaseExpr cS1 cBase))) cub0) :
    CubicalS1IndCtx.Id₂ ∈ I.ofType CubicalS1IndCtx.Γ₂ 0 (s1IndId₂Expr cS1 cBase cLoop) cub0 := by
  open CubicalS1IndCtx in
  have hP_base₂ : d₂ ≫ P_base₁ ∈ I.ofType Γ₂ 0 (.el (.app 0 (.univ 0) (.bvar 1) (s1IndBaseExpr cS1 cBase))) cub0 :=
    I.mem_ofType_wk cub0 (X := P_base₁) hP_base₁
  have hb₂ : b₂ ∈ I.ofTerm Γ₂ 0 (.bvar 0) cub0 := s1e_bvar_zero I cub0 P_base₁
  have hvP₂ : d₂ ≫ vP₁ ∈ I.ofTerm Γ₂ 1 (.bvar 1) cub1 :=
    s1e_bvar_succ I (l := 0) (l' := 1) cub0 cub1 P_base₁ (s1e_bvar_zero I cub1 PFamTy)
  have hP_ty₂ : P_ty₂ ∈ I.ofType Γ₂S1 0 (.el (.app 0 (.univ 0) (.bvar 2) (.bvar 0))) cub0 :=
    s1Ind_P_ty₂_mem I hvP₂
  have hM_tr₂ : M_tr₂ ∈ I.ofType Γ_tr₂_CObj 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 1))) cub0 := by
    rw [s1Ind_M_tr₂_eq]
    exact I.mem_ofType_wk cub0 hP_ty₂
  have hBase₂ : base₂ ∈ I.ofTerm Γ₂ 0 (s1IndBaseExpr cS1 cBase) cub0 := by
    have h := s1e_mem_ofTerm_ax I (Γ := Γ₂) (A := .el (.ax cS1 (.univ 0))) cub0 hBase
    have heq : ChosenTerminal.isTerminal.from Γ₂.1 ≫ cubicalS1BaseWitness = base₂ :=
      cubicalS1BaseTm_comp.{4} (ChosenTerminal.isTerminal.from Γ₂.1)
    exact heq ▸ h
  have hLoop₂ : loop₂ ∈ I.ofTerm Γ₂ 0 (s1IndLoopExpr cS1 cBase cLoop) cub0 := by
    have h := s1e_mem_ofTerm_ax I (Γ := Γ₂) (A := .Id (.el (.ax cS1 (.univ 0)))
      (s1IndBaseExpr cS1 cBase) (s1IndBaseExpr cS1 cBase)) cub0 hLoop
    have heq : ChosenTerminal.isTerminal.from Γ₂.1 ≫ cubicalS1LoopWitness = loop₂ :=
      s1Ind_loop_comp Γ₂.1
    exact heq ▸ h
  have htrLoop₂ : trLoop₂ ∈ I.ofTerm Γ₂ 0 (s1IndTrLoopExpr cS1 cBase cLoop) cub0 :=
    I.mem_ofTerm_idRec.2 ⟨cub0, base₂, hBase₂, S1_₂, base₂_tp,
      (cubicalUHomSeq.idIntro 0 cub0).weakenId base₂ base₂_tp, rfl,
      M_tr₂, hM_tr₂, b₂, hb₂, b₂_tp.trans reflInst_base₂_comp_M_tr₂.symm,
      base₂, hBase₂, base₂_tp, loop₂, hLoop₂, loop₂_tp, s1Ind_trLoop₂_eq⟩
  exact I.mem_ofType_Id.2 ⟨d₂ ≫ P_base₁, hP_base₂, trLoop₂, htrLoop₂, b₂, hb₂, trLoop₂_tp, b₂_tp, rfl⟩

attribute [local irreducible] CubicalS1IndCtx.P_ty₁ CubicalS1IndCtx.P_base₁
  CubicalS1IndCtx.P_ty₂ CubicalS1IndCtx.M_tr₂ CubicalS1IndCtx.trLoop₂
  CubicalS1IndCtx.P_ty₃ in
private lemma s1Ind_telescope_mem {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cBase cLoop : χ}
    (hS1 : I.ax cS1 1 cub1 = some cubicalS1Code)
    (hBase : I.ax cBase 0 cub0 = some cubicalS1BaseWitness)
    (hLoop : I.ax cLoop 0 cub0 = some cubicalS1LoopWitness) :
    CubicalS1IndCtx.PFamTy ∈ I.ofType CubicalS1IndCtx.Γ₀ 1 (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.univ 0)) cub1 ∧
    CubicalS1IndCtx.P_base₁ ∈ I.ofType CubicalS1IndCtx.Γ₁ 0 (.el (.app 0 (.univ 0) (.bvar 0) (s1IndBaseExpr cS1 cBase))) cub0 ∧
    CubicalS1IndCtx.Id₂ ∈ I.ofType CubicalS1IndCtx.Γ₂ 0 (s1IndId₂Expr cS1 cBase cLoop) cub0 ∧
    CubicalS1IndCtx.P_ty₃ ∈ I.ofType CubicalS1IndCtx.Γ₃S1 0 (.el (.app 0 (.univ 0) (.bvar 3) (.bvar 0))) cub0 := by
  open CubicalS1IndCtx in
  obtain ⟨hPFamTy, hP_base₁⟩ := s1Ind_P_base₁_mem I hS1 hBase
  have hId₂ := s1Ind_Id₂_mem I hBase hLoop hP_base₁
  have hvP₂ : d₂ ≫ vP₁ ∈ I.ofTerm Γ₂ 1 (.bvar 1) cub1 :=
    s1e_bvar_succ I (l := 0) (l' := 1) cub0 cub1 P_base₁ (s1e_bvar_zero I cub1 PFamTy)
  have hvP₃ : d₃ ≫ d₂ ≫ vP₁ ∈ I.ofTerm Γ₃ 1 (.bvar 2) cub1 :=
    s1e_bvar_succ I (l := 0) (l' := 1) cub0 cub1 Id₂ hvP₂
  exact ⟨hPFamTy, hP_base₁, hId₂, s1Ind_P_ty₃_mem I hvP₃⟩

/-! ## 4. Main `Interpretation.ofType` Bridges -/

attribute [local irreducible] CubicalS1IndCtx.P_ty₁ CubicalS1IndCtx.P_base₁
  CubicalS1IndCtx.P_ty₂ CubicalS1IndCtx.M_tr₂ CubicalS1IndCtx.trLoop₂
  CubicalS1IndCtx.P_ty₃ CubicalS1IndCtx.ind₀Term in
/-- `CubicalS1IndCtx.IndT₀` is the semantic interpretation of `cubicalS1Ind₀Expr`. -/
theorem cubicalS1Ind₀_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cBase cLoop : χ}
    (hS1 : I.ax cS1 1 (by decide) = some cubicalS1Code)
    (hBase : I.ax cBase 0 (by decide) = some cubicalS1BaseWitness)
    (hLoop : I.ax cLoop 0 (by decide) = some cubicalS1LoopWitness) :
    CubicalS1IndCtx.IndT₀ ∈
      I.ofType cubicalUHomSeq.nilCObj 1 (cubicalS1Ind₀Expr cS1 cBase cLoop) := by
  open CubicalS1IndCtx in
  obtain ⟨hPFamTy, hP_base₁, hId₂, hP_ty₃⟩ := s1Ind_telescope_mem I hS1 hBase hLoop
  have hS1_3 : S1_₃ ∈ I.ofType Γ₃ 0 (.el (.ax cS1 (.univ 0))) := cubicalS1_mem_ofType I hS1
  have hIndT₃ : IndT₃ ∈ I.ofType Γ₃ 0 (s1IndT₃Expr cS1) :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₃, hS1_3, P_ty₃, hP_ty₃, rfl⟩
  have hIndT₂ : IndT₂ ∈ I.ofType Γ₂ 0 (s1IndT₂Expr cS1 cBase cLoop) :=
    I.mem_ofType_pi.2 ⟨rfl, Id₂, hId₂, IndT₃, hIndT₃, rfl⟩
  have hIndT₁ : IndT₁ ∈ I.ofType Γ₁ 0 (s1IndT₁Expr cS1 cBase cLoop) :=
    I.mem_ofType_pi.2 ⟨rfl, P_base₁, hP_base₁, IndT₂, hIndT₂, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, PFamTy, hPFamTy, IndT₁, hIndT₁, rfl⟩

attribute [local irreducible] CubicalS1IndCtx.P_ty₁ CubicalS1IndCtx.P_base₁
  CubicalS1IndCtx.P_ty₂ CubicalS1IndCtx.M_tr₂ CubicalS1IndCtx.trLoop₂
  CubicalS1IndCtx.P_ty₃ CubicalS1IndCtx.ind₀Term CubicalS1IndCtx.ind₀AppliedAtBase in
/-- `CubicalS1IndCtx.IndBaseT₀` is the semantic interpretation of `cubicalS1Ind₀BaseExpr`. -/
theorem cubicalS1Ind₀Base_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cBase cLoop cInd0 : χ}
    (hS1 : I.ax cS1 1 (by decide) = some cubicalS1Code)
    (hBase : I.ax cBase 0 (by decide) = some cubicalS1BaseWitness)
    (hLoop : I.ax cLoop 0 (by decide) = some cubicalS1LoopWitness)
    (hInd0 : I.ax cInd0 1 (by decide) = some CubicalS1IndCtx.ind₀Witness) :
    CubicalS1IndCtx.IndBaseT₀ ∈
      I.ofType cubicalUHomSeq.nilCObj 1 (cubicalS1Ind₀BaseExpr cS1 cBase cLoop cInd0) := by
  open CubicalS1IndCtx in
  obtain ⟨hPFamTy, hP_base₁, hId₂, hP_ty₃⟩ := s1Ind_telescope_mem I hS1 hBase hLoop
  have hS1_3 : S1_₃ ∈ I.ofType Γ₃ 0 (.el (.ax cS1 (.univ 0))) := cubicalS1_mem_ofType I hS1
  have hIndT₃ : IndT₃ ∈ I.ofType Γ₃ 0 (s1IndT₃Expr cS1) :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₃, hS1_3, P_ty₃, hP_ty₃, rfl⟩
  have hIndT₂ : IndT₂ ∈ I.ofType Γ₂ 0 (s1IndT₂Expr cS1 cBase cLoop) :=
    I.mem_ofType_pi.2 ⟨rfl, Id₂, hId₂, IndT₃, hIndT₃, rfl⟩
  have hIndT₁ : IndT₁ ∈ I.ofType Γ₁ 0 (s1IndT₁Expr cS1 cBase cLoop) :=
    I.mem_ofType_pi.2 ⟨rfl, P_base₁, hP_base₁, IndT₂, hIndT₂, rfl⟩
  have hInd0Ax : ind₀Witness ∈ I.ofTerm Γ₀ 1 (.ax cInd0 (cubicalS1Ind₀Expr cS1 cBase cLoop)) := by
    have h := s1e_mem_ofTerm_ax I (Γ := Γ₀) (A := cubicalS1Ind₀Expr cS1 cBase cLoop) cub1 hInd0
    have hid : ChosenTerminal.isTerminal.from Γ₀.1 = 𝟙 _ := ChosenTerminal.isTerminal.hom_ext _ _
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ ind₀Witness) hid.symm) ▸ h
  let pi10 := cubicalUHomSeq.polyPi 1 0 cub1 cub0
  let pi00 := cubicalUHomSeq.polyPi 0 0 cub0 cub0
  let f2 := pi00.lam IndT₃ ind₀Fn₃ ind₀Fn₃_tp
  let f1 := pi00.lam IndT₂ f2 (pi00.lam_tp _ _ _)
  have hf1_mem := s1e_unLam_mem_ofTerm_app I (l₁ := 1) (l₂ := 0) cub1 cub0
    ind₀Witness_tp hInd0Ax hIndT₁
  have hf1_eq : pi10.unLam IndT₁ ind₀Witness ind₀Witness_tp = f1 :=
    pi10.unLam_lam IndT₁ f1 (pi00.lam_tp _ _ _)
  rw [hf1_eq] at hf1_mem
  have hf2_mem := s1e_unLam_mem_ofTerm_app I (l₁ := 0) (l₂ := 0) cub0 cub0
    (pi00.lam_tp _ _ _) hf1_mem hIndT₂
  have hf2_eq : pi00.unLam IndT₂ f1 (pi00.lam_tp _ _ _) = f2 :=
    pi00.unLam_lam IndT₂ f2 (pi00.lam_tp _ _ _)
  rw [hf2_eq] at hf2_mem
  have hf3_mem := s1e_unLam_mem_ofTerm_app I (l₁ := 0) (l₂ := 0) cub0 cub0
    (pi00.lam_tp _ _ _) hf2_mem hIndT₃
  have hf3_eq : pi00.unLam IndT₃ f2 (pi00.lam_tp _ _ _) = ind₀Fn₃ :=
    pi00.unLam_lam IndT₃ ind₀Fn₃ ind₀Fn₃_tp
  rw [hf3_eq] at hf3_mem
  have hBase₃ : base₃ ∈ I.ofTerm Γ₃ 0 (s1IndBaseExpr cS1 cBase) := by
    have h := s1e_mem_ofTerm_ax I (Γ := Γ₃) (A := .el (.ax cS1 (.univ 0))) cub0 hBase
    have heq : ChosenTerminal.isTerminal.from Γ₃.1 ≫ cubicalS1BaseWitness = base₃ :=
      cubicalS1BaseTm_comp.{4} (ChosenTerminal.isTerminal.from Γ₃.1)
    exact heq ▸ h
  have hAtBase : ind₀AppliedAtBase ∈ I.ofTerm Γ₃ 0 (s1IndAtBaseExpr cS1 cBase cLoop cInd0) :=
    I.mem_ofTerm_app.2 ⟨cub0, ind₀Fn₃, hf3_mem, base₃, hBase₃, S1_₃, base₃_tp, P_ty₃, hP_ty₃,
      ind₀Fn₃_tp, s1Ind_atBase_eq⟩
  have hP_base₂ : d₂ ≫ P_base₁ ∈ I.ofType Γ₂ 0 (.el (.app 0 (.univ 0) (.bvar 1) (s1IndBaseExpr cS1 cBase))) :=
    I.mem_ofType_wk cub0 (X := P_base₁) hP_base₁
  have hP_base₃ : d₃ ≫ d₂ ≫ P_base₁ ∈ I.ofType Γ₃ 0 (.el (.app 0 (.univ 0) (.bvar 2) (s1IndBaseExpr cS1 cBase))) :=
    I.mem_ofType_wk cub0 (X := Id₂) hP_base₂
  have hb₃ : b₃ ∈ I.ofTerm Γ₃ 0 (.bvar 1) :=
    s1e_bvar_succ I (l := 0) (l' := 0) cub0 cub0 Id₂ (s1e_bvar_zero I cub0 P_base₁)
  have hIndBaseId₃ : IndBaseId₃ ∈ I.ofType Γ₃ 0
      (.Id (.el (.app 0 (.univ 0) (.bvar 2) (s1IndBaseExpr cS1 cBase)))
        (s1IndAtBaseExpr cS1 cBase cLoop cInd0) (.bvar 1)) :=
    I.mem_ofType_Id.2 ⟨d₃ ≫ d₂ ≫ P_base₁, hP_base₃, ind₀AppliedAtBase, hAtBase, b₃, hb₃,
      ind₀AppliedAtBase_tp, b₃_tp, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, PFamTy, hPFamTy, IndBaseT₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, P_base₁, hP_base₁, IndBaseT₂, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, Id₂, hId₂, IndBaseId₃, hIndBaseId₃, rfl⟩

end

end Cubical
