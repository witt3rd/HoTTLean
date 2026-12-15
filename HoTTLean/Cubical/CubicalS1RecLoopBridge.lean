module

public import HoTTLean.Cubical.CubicalS1RecLoopWitness

/-!
# Cubical `S¹` Loop Computation `Interpretation.ofType` Bridge (`S1.rec₁_loop`)

Syntactic expression `cubicalS1Rec₁LoopExpr` and `Interpretation.ofType` bridge
`cubicalS1Rec₁Loop_mem_ofType` matching `CubicalS1RecLoopCtx.LoopT₀₁` in
`Cubical.cubicalUHomSeq`.

Zero `sorry`, zero custom axioms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

/-! ## 2. `S1.rec₁_loop` Syntactic Expression & `Interpretation.ofType` Bridge -/

/-- Closed `SynthLean.Expr` for `S1.rec₁_loop`:
    `∀ (B : Type 1) (b : B) (ℓ : Identity B b b),`
    `  Identity (Identity B b b)`
    `    (Identity.rec (fun x _ => Identity B x x)`
    `      (Identity.rec (fun z _ => Identity B (S1.rec₁ B b ℓ S1.base) (S1.rec₁ B b ℓ z))`
    `        (Identity.refl (S1.rec₁ B b ℓ S1.base)) S1.loop)`
    `      (S1.rec₁_base B b ℓ))`
    `    ℓ`. -/
def s1LoopRApp3Expr {χ : Type*} (cS1 cRec1 : χ) : SynthLean.Expr χ :=
  let eS1 : SynthLean.Expr χ := .el (.ax cS1 (.univ 0))
  let eRec1 : SynthLean.Expr χ := .ax cRec1 (cubicalS1RecExpr 1 cS1)
  let eT1 : SynthLean.Expr χ :=
    .pi 1 1 (.el (.bvar 0))
      (.pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
        (.pi 0 1 eS1 (.el (.bvar 3))))
  let eT2 : SynthLean.Expr χ :=
    .pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
      (.pi 0 1 eS1 (.el (.bvar 3)))
  let ePi3 : SynthLean.Expr χ := .pi 0 1 eS1 (.el (.bvar 3))
  let rApp1 : SynthLean.Expr χ :=
    .app 2 (eT1.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (eRec1.subst SynthLean.Expr.wk) (.bvar 0)
  let rApp2 : SynthLean.Expr χ :=
    .app 1 (eT2.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (rApp1.subst SynthLean.Expr.wk) (.bvar 0)
  .app 1 (ePi3.subst (SynthLean.Expr.up SynthLean.Expr.wk))
    (rApp2.subst SynthLean.Expr.wk) (.bvar 0)

def s1LoopRAtBaseExpr {χ : Type*} (cS1 cBase cRec1 : χ) : SynthLean.Expr χ :=
  .app 0 (.el (.bvar 3)) (s1LoopRApp3Expr cS1 cRec1) (.ax cBase (.el (.ax cS1 (.univ 0))))

def s1LoopApMotiveExpr {χ : Type*} (cS1 cBase cRec1 : χ) : SynthLean.Expr χ :=
  .Id (.el (.bvar 4))
    (((s1LoopRAtBaseExpr cS1 cBase cRec1).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
    (.app 0 (.el (.bvar 5))
      (((s1LoopRApp3Expr cS1 cRec1).subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) (.bvar 1))

def s1LoopApLoopExpr {χ : Type*} (cS1 cBase cLoop cRec1 : χ) : SynthLean.Expr χ :=
  let eS1 : SynthLean.Expr χ := .el (.ax cS1 (.univ 0))
  .idRec 0 (.ax cBase eS1) (s1LoopApMotiveExpr cS1 cBase cRec1) (.refl (s1LoopRAtBaseExpr cS1 cBase cRec1))
    (.ax cBase eS1) (.ax cLoop (.Id eS1 (.ax cBase eS1) (.ax cBase eS1)))

def s1LoopBaseApp3Expr {χ : Type*} (cS1 cBase cRec1 cRec1Base : χ) : SynthLean.Expr χ :=
  let rAtBase := s1LoopRAtBaseExpr cS1 cBase cRec1
  let eBase : SynthLean.Expr χ := .ax cRec1Base (cubicalS1Rec₁BaseExpr cS1 cBase cRec1)
  let eBT1 : SynthLean.Expr χ :=
    .pi 1 1 (.el (.bvar 0))
      (.pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
        (.Id (.el (.bvar 2)) rAtBase (.bvar 1)))
  let eBT2 : SynthLean.Expr χ :=
    .pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
      (.Id (.el (.bvar 2)) rAtBase (.bvar 1))
  let eBId : SynthLean.Expr χ := .Id (.el (.bvar 2)) rAtBase (.bvar 1)
  let bApp1 : SynthLean.Expr χ :=
    .app 2 (eBT1.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (eBase.subst SynthLean.Expr.wk) (.bvar 0)
  let bApp2 : SynthLean.Expr χ :=
    .app 1 (eBT2.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (bApp1.subst SynthLean.Expr.wk) (.bvar 0)
  .app 1 (eBId.subst (SynthLean.Expr.up SynthLean.Expr.wk))
    (bApp2.subst SynthLean.Expr.wk) (.bvar 0)

def cubicalS1Rec₁LoopConjExpr {χ : Type*} (cS1 cBase cLoop cRec1 cRec1Base : χ) : SynthLean.Expr χ :=
  .idRec 1 (s1LoopRAtBaseExpr cS1 cBase cRec1) (.Id (.el (.bvar 4)) (.bvar 1) (.bvar 1))
    (s1LoopApLoopExpr cS1 cBase cLoop cRec1) (.bvar 1) (s1LoopBaseApp3Expr cS1 cBase cRec1 cRec1Base)

def cubicalS1Rec₁LoopExpr {χ : Type*} (cS1 cBase cLoop cRec1 cRec1Base : χ) : SynthLean.Expr χ :=
  .pi 2 1 (.univ 1)
    (.pi 1 1 (.el (.bvar 0))
      (.pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
        (.Id (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 1))
          (cubicalS1Rec₁LoopConjExpr cS1 cBase cLoop cRec1 cRec1Base) (.bvar 0))))

private lemma s1Loop_wk2_ofTerm {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {l₁ l₂ l₃ : ℕ}
    (hl₁ : l₁ < cubicalUHomSeq.length + 1) (hl₂ : l₂ < cubicalUHomSeq.length + 1)
    {hl₃ : l₃ < cubicalUHomSeq.length + 1}
    (X₁ : Γ.1 ⟶ cubicalUHomSeq[l₁].Ty)
    (X₂ : (Γ.snoc hl₁ X₁).1 ⟶ cubicalUHomSeq[l₂].Ty)
    {e : SynthLean.Expr χ} {t : Γ.1 ⟶ cubicalUHomSeq[l₃].Tm}
    (ht : t ∈ I.ofTerm Γ l₃ e) :
    (cubicalUHomSeq[l₂].disp X₂ ≫ cubicalUHomSeq[l₁].disp X₁) ≫ t ∈
      I.ofTerm ((Γ.snoc hl₁ X₁).snoc hl₂ X₂) l₃ ((e.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) := by
  have h1 := I.mem_ofTerm_wk hl₁ (X := X₁) ht
  have h2 := I.mem_ofTerm_wk hl₂ (X := X₂) h1
  exact (Category.assoc (cubicalUHomSeq[l₂].disp X₂) (cubicalUHomSeq[l₁].disp X₁) t).symm ▸ h2

private lemma s1Loop_comp_var_tp {Δ Γ : cSet.{4}} {A : Γ ⟶ cubicalUHomSeq[0].Ty}
    (σ : Δ ⟶ cubicalUHomSeq[0].ext A) :
    (σ ≫ cubicalUHomSeq[0].var A) ≫ cubicalUHomSeq[0].tp = (σ ≫ cubicalUHomSeq[0].disp A) ≫ A :=
  (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (cubicalUHomSeq[0].var_tp A)).trans (Category.assoc _ _ _).symm)

private lemma s1Loop_sec_substWk {Δ Γ : cSet.{4}} {A : Γ ⟶ cubicalUHomSeq[0].Ty}
    (σ : Δ ⟶ cubicalUHomSeq[0].ext A) :
    cubicalUHomSeq[0].sec ((σ ≫ cubicalUHomSeq[0].disp A) ≫ A) (σ ≫ cubicalUHomSeq[0].var A) (s1Loop_comp_var_tp σ) ≫
      cubicalUHomSeq[0].substWk (σ ≫ cubicalUHomSeq[0].disp A) A ((σ ≫ cubicalUHomSeq[0].disp A) ≫ A) rfl = σ := by
  apply (cubicalUHomSeq[0].disp_pullback A).hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cubicalUHomSeq[0].substWk_var ..)).trans
      (cubicalUHomSeq[0].sec_var ..))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (cubicalUHomSeq[0].substWk_disp ..)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (σ ≫ cubicalUHomSeq[0].disp A)) (cubicalUHomSeq[0].sec_disp ..)).trans
        (Category.id_comp _))))

private lemma s1Loop_app_comp_lam {Δ Γ : cSet.{4}} {A : Γ ⟶ cubicalUHomSeq[0].Ty}
    {B : cubicalUHomSeq[0].ext A ⟶ cubicalUHomSeq[1].Ty}
    (t : cubicalUHomSeq[0].ext A ⟶ cubicalUHomSeq[1].Tm) (ht : t ≫ cubicalUHomSeq[1].tp = B)
    (σ : Δ ⟶ cubicalUHomSeq[0].ext A) :
    σ ≫ t =
      (cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).app
        (cubicalUHomSeq[0].substWk (σ ≫ cubicalUHomSeq[0].disp A) A ((σ ≫ cubicalUHomSeq[0].disp A) ≫ A) rfl ≫ B)
        ((σ ≫ cubicalUHomSeq[0].disp A) ≫ (cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).lam B t ht)
        ((Category.assoc _ _ _).trans ((congrArg ((σ ≫ cubicalUHomSeq[0].disp A) ≫ ·)
          ((cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).lam_tp B t ht)).trans
          ((cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).Pi_comp _ A rfl B).symm))
        (σ ≫ cubicalUHomSeq[0].var A) (s1Loop_comp_var_tp σ) := by
  dsimp only [PolymorphicPi.app]
  rw [(cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).unLam_comp (σ ≫ cubicalUHomSeq[0].disp A) rfl
        ((cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).lam B t ht)
        ((cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).lam_tp B t ht),
      (cubicalUHomSeq.polyPi 0 1 (by decide) (by decide)).unLam_lam B t ht,
      ← Category.assoc, s1Loop_sec_substWk σ]

private lemma s1Loop_M_ap_mem {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cBase cRec1 : χ}
    (hS1 : I.ax cS1 1 (by decide) = some cubicalS1Code)
    (hBase : I.ax cBase 0 (by decide) = some cubicalS1BaseWitness)
    (hRec1 : I.ax cRec1 2 (by decide) = some CubicalS1RecCtx.rec₁Witness) :
    CubicalS1RecLoopCtx.M_ap ∈
      I.ofType CubicalS1RecLoopCtx.Γ_ap_CObj 1 (s1LoopApMotiveExpr cS1 cBase cRec1) := by
  open CubicalS1RecCtx CubicalS1RecLoopCtx in
  let eS1 : SynthLean.Expr χ := .el (.ax cS1 (.univ 0))
  let rApp3 : SynthLean.Expr χ := s1LoopRApp3Expr cS1 cRec1
  let rAtBase : SynthLean.Expr χ := s1LoopRAtBaseExpr cS1 cBase cRec1
  let wk2 : SynthLean.Expr χ → SynthLean.Expr χ := fun e => (e.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk
  have hvB₁ : vB₁₁ ∈ I.ofTerm Γ₁₁ 2 (.bvar 0) := s1e_bvar_zero I (by decide) U₁
  have hvB₂ : d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₂₁ 2 (.bvar 1) :=
    s1e_bvar_succ I (l := 1) (l' := 2) (by decide) (by decide) B₁₁ hvB₁
  have htp₂ : (d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₂₁ ≫ ·) vB₁₁_tp).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hvB₃ : d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₃₁ 2 (.bvar 2) :=
    s1e_bvar_succ I (l := 1) (l' := 2) (by decide) (by decide) Id₂₁ hvB₂
  have htp₃ : (d₃₁ ≫ d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₃₁ ≫ ·) htp₂).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hvB₃S1 : cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₃₁S1 2 (.bvar 3) :=
    s1e_bvar_succ I (l := 0) (l' := 2) (by decide) (by decide) S1_₃₁ hvB₃
  have htp₃S1 : (cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp =
      (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans
      ((congrArg (cubicalUHomSeq[0].disp S1_₃₁ ≫ ·) htp₃).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hB₃S1 : B₃₁S1 ∈ I.ofType Γ₃₁S1 1 (.el (.bvar 3)) := by
    refine I.mem_ofType_el.2 ⟨by decide, cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁,
      hvB₃S1, htp₃S1, ?_⟩
    exact (congrArg (cubicalUHomSeq[0].disp S1_₃₁ ≫ ·)
      ((congrArg (d₃₁ ≫ ·) (cubicalUHomSeq.comp_el (i := 1) (by decide) d₂₁ vB₁₁ vB₁₁_tp)).trans
        (cubicalUHomSeq.comp_el (i := 1) (by decide) d₃₁ _ htp₂))).trans
      (cubicalUHomSeq.comp_el (i := 1) (by decide) (cubicalUHomSeq[0].disp S1_₃₁) _ htp₃)
  have hBase₃₁ : base₃₁ ∈ I.ofTerm Γ₃₁ 0 (.ax cBase eS1) := by
    have h := s1e_mem_ofTerm_ax I (Γ := Γ₃₁) (A := eS1) (by decide) hBase
    have heq : ChosenTerminal.isTerminal.from Γ₃₁.1 ≫ cubicalS1BaseWitness = base₃₁ :=
      cubicalS1BaseTm_comp.{4} (ChosenTerminal.isTerminal.from Γ₃₁.1)
    exact heq ▸ h
  have hf₃_mem : f₃₁ ∈ I.ofTerm Γ₃₁ 1 rApp3 := rec₁App3_mem_ofTerm I hS1 hRec1
  have hAtBase : rec₁AppliedAtBase ∈ I.ofTerm Γ₃₁ 1 rAtBase :=
    I.mem_ofTerm_app.2 ⟨(by decide : 0 < cubicalUHomSeq.length + 1), f₃₁, hf₃_mem,
      base₃₁, hBase₃₁, S1_₃₁, base₃₁_tp, B₃₁S1, hB₃S1, f₃₁_tp, rfl⟩
  have hvB_ap : d_ap ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ_ap_CObj 2 (.bvar 4) := by
    have h := s1e_bvar_succ I (l := 0) (l' := 2) (by decide) (by decide)
      ((cubicalUHomSeq.idIntro 0).weakenId base₃₁ base₃₁_tp) hvB₃S1
    exact (Category.assoc d_ap_z (cubicalUHomSeq[0].disp S1_₃₁) (d₃₁ ≫ d₂₁ ≫ vB₁₁)).symm ▸ h
  have htp_ap : (d_ap ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d_ap ≫ ·) htp₃).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hB_ap : d_ap ≫ B₃₁ ∈ I.ofType Γ_ap_CObj 1 (.el (.bvar 4)) := by
    refine I.mem_ofType_el.2 ⟨by decide, d_ap ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁, hvB_ap, htp_ap, ?_⟩
    exact (congrArg (d_ap ≫ ·)
      ((congrArg (d₃₁ ≫ ·) (cubicalUHomSeq.comp_el (i := 1) (by decide) d₂₁ vB₁₁ vB₁₁_tp)).trans
        (cubicalUHomSeq.comp_el (i := 1) (by decide) d₃₁ _ htp₂))).trans
      (cubicalUHomSeq.comp_el (i := 1) (by decide) d_ap _ htp₃)
  have hfbase_mem : fbase_ap ∈ I.ofTerm Γ_ap_CObj 1 (wk2 rAtBase) :=
    s1Loop_wk2_ofTerm I (by decide) (by decide) S1_₃₁
      ((cubicalUHomSeq.idIntro 0).weakenId base₃₁ base₃₁_tp) hAtBase
  have hfz_mem : fz_ap ∈ I.ofTerm Γ_ap_CObj 1 (.app 0 (.el (.bvar 5)) (wk2 rApp3) (.bvar 1)) := by
    have hf_ap : d_ap ≫ f₃₁ ∈ I.ofTerm Γ_ap_CObj 1 (wk2 rApp3) :=
      s1Loop_wk2_ofTerm I (by decide) (by decide) S1_₃₁
        ((cubicalUHomSeq.idIntro 0).weakenId base₃₁ base₃₁_tp) hf₃_mem
    have hz_ap : d_ap_z ≫ cubicalUHomSeq[0].var S1_₃₁ ∈ I.ofTerm Γ_ap_CObj 0 (.bvar 1) :=
      s1e_bvar_succ I (Γ := Γ₃₁S1) (l := 0) (l' := 0) (by decide) (by decide)
        ((cubicalUHomSeq.idIntro 0).weakenId base₃₁ base₃₁_tp)
        (s1e_bvar_zero I (Γ := Γ₃₁) (by decide) S1_₃₁)
    have hz_tp : (d_ap_z ≫ cubicalUHomSeq[0].var S1_₃₁) ≫ cubicalUHomSeq[0].tp = d_ap ≫ S1_₃₁ :=
      s1Loop_comp_var_tp d_ap_z
    let Γ_ap_S1 : cubicalUHomSeq.CObj := Γ_ap_CObj.snoc (by decide) (d_ap ≫ S1_₃₁)
    let B_apS1 : Γ_ap_S1.1 ⟶ cubicalUHomSeq[1].Ty :=
      cubicalUHomSeq[0].substWk d_ap S1_₃₁ (d_ap ≫ S1_₃₁) rfl ≫ B₃₁S1
    have hB_apS1 : B_apS1 ∈ I.ofType Γ_ap_S1 1 (.el (.bvar 5)) := by
      have hwk := I.mem_ofType_wk (by decide) (X := d_ap ≫ S1_₃₁) hB_ap
      have hsub : cubicalUHomSeq[0].disp (d_ap ≫ S1_₃₁) ≫ d_ap ≫ B₃₁ = B_apS1 :=
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ B₃₁) (cubicalUHomSeq[0].substWk_disp d_ap S1_₃₁ (d_ap ≫ S1_₃₁) rfl)).trans
            (Category.assoc _ _ _))).symm
      exact hsub ▸ hwk
    have hf_ap_tp : (d_ap ≫ f₃₁) ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.polyPi 0 1).Pi B_apS1 :=
      (Category.assoc _ _ _).trans ((congrArg (d_ap ≫ ·) f₃₁_tp).trans
        ((cubicalUHomSeq.polyPi 0 1).Pi_comp d_ap S1_₃₁ rfl B₃₁S1).symm)
    exact I.mem_ofTerm_app.2 ⟨(by decide : 0 < cubicalUHomSeq.length + 1), d_ap ≫ f₃₁, hf_ap,
      d_ap_z ≫ cubicalUHomSeq[0].var S1_₃₁, hz_ap, d_ap ≫ S1_₃₁, hz_tp, B_apS1, hB_apS1, hf_ap_tp,
      s1Loop_app_comp_lam (cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp)
        (cubicalS1RecTerm_tp.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp) d_ap_z⟩
  exact I.mem_ofType_Id.2 ⟨d_ap ≫ B₃₁, hB_ap, fbase_ap, hfbase_mem, fz_ap, hfz_mem, fbase_ap_tp, fz_ap_tp, rfl⟩

private lemma s1Loop_M_tr_mem {χ : Type*} (I : Interpretation χ cubicalUHomSeq) :
    CubicalS1RecLoopCtx.M_tr ∈
      I.ofType CubicalS1RecLoopCtx.Γ_tr_CObj 1 (.Id (.el (.bvar 4)) (.bvar 1) (.bvar 1)) := by
  open CubicalS1RecCtx CubicalS1RecLoopCtx in
  have hvB₁ : vB₁₁ ∈ I.ofTerm Γ₁₁ 2 (.bvar 0) := s1e_bvar_zero I (by decide) U₁
  have hvB₂ : d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₂₁ 2 (.bvar 1) :=
    s1e_bvar_succ I (l := 1) (l' := 2) (by decide) (by decide) B₁₁ hvB₁
  have htp₂ : (d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₂₁ ≫ ·) vB₁₁_tp).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hvB₃ : d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₃₁ 2 (.bvar 2) :=
    s1e_bvar_succ I (l := 1) (l' := 2) (by decide) (by decide) Id₂₁ hvB₂
  have htp₃ : (d₃₁ ≫ d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₃₁ ≫ ·) htp₂).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hvB_x : cubicalUHomSeq[1].disp B₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈
      I.ofTerm (Γ₃₁.snoc (by decide) B₃₁) 2 (.bvar 3) :=
    s1e_bvar_succ I (l := 1) (l' := 2) (by decide) (by decide) B₃₁ hvB₃
  have hvB_tr : d_tr ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ_tr_CObj 2 (.bvar 4) := by
    have h := s1e_bvar_succ I (l := 1) (l' := 2) (by decide) (by decide)
      ((cubicalUHomSeq.idIntro 1).weakenId rec₁AppliedAtBase rec₁AppliedAtBase_tp) hvB_x
    exact (Category.assoc d_tr_x (cubicalUHomSeq[1].disp B₃₁) (d₃₁ ≫ d₂₁ ≫ vB₁₁)).symm ▸ h
  have htp_tr : (d_tr ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d_tr ≫ ·) htp₃).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hB_tr : d_tr ≫ B₃₁ ∈ I.ofType Γ_tr_CObj 1 (.el (.bvar 4)) := by
    refine I.mem_ofType_el.2 ⟨by decide, d_tr ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁, hvB_tr, htp_tr, ?_⟩
    exact (congrArg (d_tr ≫ ·)
      ((congrArg (d₃₁ ≫ ·) (cubicalUHomSeq.comp_el (i := 1) (by decide) d₂₁ vB₁₁ vB₁₁_tp)).trans
        (cubicalUHomSeq.comp_el (i := 1) (by decide) d₃₁ _ htp₂))).trans
      (cubicalUHomSeq.comp_el (i := 1) (by decide) d_tr _ htp₃)
  have hx_tr : x_tr ∈ I.ofTerm Γ_tr_CObj 1 (.bvar 1) :=
    s1e_bvar_succ I (l := 1) (l' := 1) (by decide) (by decide)
      ((cubicalUHomSeq.idIntro 1).weakenId rec₁AppliedAtBase rec₁AppliedAtBase_tp)
      (s1e_bvar_zero I (by decide) B₃₁)
  exact I.mem_ofType_Id.2 ⟨d_tr ≫ B₃₁, hB_tr, x_tr, hx_tr, x_tr, hx_tr, x_tr_tp, x_tr_tp, rfl⟩

private lemma s1Loop_apLoop_eq_idRec :
    CubicalS1RecLoopCtx.apLoop₃₁ =
      (cubicalUHomSeq.idElim 0 1).idRec CubicalS1RecLoopCtx.base₃₁ CubicalS1RecLoopCtx.base₃₁_tp
        ((cubicalUHomSeq.idIntro 0).weakenId CubicalS1RecLoopCtx.base₃₁ CubicalS1RecLoopCtx.base₃₁_tp) rfl
        CubicalS1RecLoopCtx.M_ap CubicalS1RecLoopCtx.r_ap CubicalS1RecLoopCtx.r_ap_tp
        CubicalS1RecLoopCtx.base₃₁ CubicalS1RecLoopCtx.base₃₁_tp
        CubicalS1RecLoopCtx.loop₃₁ CubicalS1RecLoopCtx.loop₃₁_tp := rfl

private lemma s1Loop_conjLoop_eq_idRec :
    CubicalS1RecLoopCtx.conjLoop₃₁ =
      (cubicalUHomSeq.idElim 1 1).idRec CubicalS1RecCtx.rec₁AppliedAtBase CubicalS1RecCtx.rec₁AppliedAtBase_tp
        ((cubicalUHomSeq.idIntro 1).weakenId CubicalS1RecCtx.rec₁AppliedAtBase CubicalS1RecCtx.rec₁AppliedAtBase_tp) rfl
        CubicalS1RecLoopCtx.M_tr CubicalS1RecLoopCtx.apLoop₃₁
        (CubicalS1RecLoopCtx.apLoop₃₁_tp.trans CubicalS1RecLoopCtx.reflInst_fbase_comp_M_tr.symm)
        CubicalS1RecCtx.b₃₁ CubicalS1RecCtx.b₃₁_tp
        CubicalS1RecLoopCtx.recBase₃₁ CubicalS1RecLoopCtx.recBase₃₁_tp := rfl

attribute [local irreducible] CubicalS1RecLoopCtx.M_ap CubicalS1RecLoopCtx.M_tr
  CubicalS1RecLoopCtx.apLoop₃₁ CubicalS1RecLoopCtx.conjLoop₃₁ in
/-- `CubicalS1RecLoopCtx.LoopT₀₁` is the semantic interpretation of `cubicalS1Rec₁LoopExpr`. -/
theorem cubicalS1Rec₁Loop_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cBase cLoop cRec1 cRec1Base : χ}
    (hS1 : I.ax cS1 1 (by decide) = some cubicalS1Code)
    (hBase : I.ax cBase 0 (by decide) = some cubicalS1BaseWitness)
    (hLoop : I.ax cLoop 0 (by decide) = some cubicalS1LoopWitness)
    (hRec1 : I.ax cRec1 2 (by decide) = some CubicalS1RecCtx.rec₁Witness)
    (hRec1Base : I.ax cRec1Base 2 (by decide) = some CubicalS1RecCtx.rec₁BaseWitness) :
    CubicalS1RecLoopCtx.LoopT₀₁ ∈
      I.ofType cubicalUHomSeq.nilCObj 2
        (cubicalS1Rec₁LoopExpr cS1 cBase cLoop cRec1 cRec1Base) := by
  open CubicalS1RecCtx CubicalS1RecLoopCtx in
  have hU₁ : U₁ ∈ I.ofType Γ₀ 2 (.univ 1) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvB₁ : vB₁₁ ∈ I.ofTerm Γ₁₁ 2 (.bvar 0) := s1e_bvar_zero I (by decide) U₁
  have hB₁ : B₁₁ ∈ I.ofType Γ₁₁ 1 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by decide, vB₁₁, hvB₁, vB₁₁_tp, rfl⟩
  have hvB₂ : d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₂₁ 2 (.bvar 1) :=
    s1e_bvar_succ I (l := 1) (l' := 2) (by decide) (by decide) B₁₁ hvB₁
  have htp₂ : (d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₂₁ ≫ ·) vB₁₁_tp).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hB₂ : B₂₁ ∈ I.ofType Γ₂₁ 1 (.el (.bvar 1)) :=
    I.mem_ofType_el.2 ⟨by decide, d₂₁ ≫ vB₁₁, hvB₂, htp₂,
      cubicalUHomSeq.comp_el (i := 1) (by decide) d₂₁ vB₁₁ vB₁₁_tp⟩
  have hb₂ : b₂₁ ∈ I.ofTerm Γ₂₁ 1 (.bvar 0) := s1e_bvar_zero I (by decide) B₁₁
  have hId₂ : Id₂₁ ∈ I.ofType Γ₂₁ 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨B₂₁, hB₂, b₂₁, hb₂, b₂₁, hb₂, b₂₁_tp, b₂₁_tp, rfl⟩
  have hvB₃ : d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₃₁ 2 (.bvar 2) :=
    s1e_bvar_succ I (l := 1) (l' := 2) (by decide) (by decide) Id₂₁ hvB₂
  have htp₃ : (d₃₁ ≫ d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₃₁ ≫ ·) htp₂).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hB₃ : B₃₁ ∈ I.ofType Γ₃₁ 1 (.el (.bvar 2)) := by
    refine I.mem_ofType_el.2 ⟨by decide, d₃₁ ≫ d₂₁ ≫ vB₁₁, hvB₃, htp₃, ?_⟩
    exact (congrArg (d₃₁ ≫ ·) (cubicalUHomSeq.comp_el (i := 1) (by decide) d₂₁ vB₁₁ vB₁₁_tp)).trans
      (cubicalUHomSeq.comp_el (i := 1) (by decide) d₃₁ _ htp₂)
  have hb₃ : b₃₁ ∈ I.ofTerm Γ₃₁ 1 (.bvar 1) :=
    s1e_bvar_succ I (l := 1) (l' := 1) (by decide) (by decide) Id₂₁ hb₂
  have hℓ₃ : ℓ₃₁ ∈ I.ofTerm Γ₃₁ 1 (.bvar 0) := s1e_bvar_zero I (by decide) Id₂₁
  have hId₃ : (cubicalUHomSeq.idIntro 1).Id b₃₁ b₃₁ b₃₁_tp b₃₁_tp ∈
      I.ofType Γ₃₁ 1 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 1)) :=
    I.mem_ofType_Id.2 ⟨B₃₁, hB₃, b₃₁, hb₃, b₃₁, hb₃, b₃₁_tp, b₃₁_tp, rfl⟩
  have hvB₃S1 : cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₃₁S1 2 (.bvar 3) :=
    s1e_bvar_succ I (l := 0) (l' := 2) (by decide) (by decide) S1_₃₁ hvB₃
  have htp₃S1 : (cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp =
      (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans
      ((congrArg (cubicalUHomSeq[0].disp S1_₃₁ ≫ ·) htp₃).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hB₃S1 : B₃₁S1 ∈ I.ofType Γ₃₁S1 1 (.el (.bvar 3)) := by
    refine I.mem_ofType_el.2 ⟨by decide, cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁,
      hvB₃S1, htp₃S1, ?_⟩
    exact (congrArg (cubicalUHomSeq[0].disp S1_₃₁ ≫ ·)
      ((congrArg (d₃₁ ≫ ·) (cubicalUHomSeq.comp_el (i := 1) (by decide) d₂₁ vB₁₁ vB₁₁_tp)).trans
        (cubicalUHomSeq.comp_el (i := 1) (by decide) d₃₁ _ htp₂))).trans
      (cubicalUHomSeq.comp_el (i := 1) (by decide) (cubicalUHomSeq[0].disp S1_₃₁) _ htp₃)
  have hBase₃₁ : base₃₁ ∈ I.ofTerm Γ₃₁ 0 (.ax cBase (.el (.ax cS1 (.univ 0)))) := by
    have h := s1e_mem_ofTerm_ax I (Γ := Γ₃₁) (A := .el (.ax cS1 (.univ 0))) (by decide) hBase
    have heq : ChosenTerminal.isTerminal.from Γ₃₁.1 ≫ cubicalS1BaseWitness = base₃₁ :=
      cubicalS1BaseTm_comp.{4} (ChosenTerminal.isTerminal.from Γ₃₁.1)
    exact heq ▸ h
  have hLoop₃₁ : loop₃₁ ∈ I.ofTerm Γ₃₁ 0 (.ax cLoop (.Id (.el (.ax cS1 (.univ 0)))
      (.ax cBase (.el (.ax cS1 (.univ 0)))) (.ax cBase (.el (.ax cS1 (.univ 0)))))) := by
    have h := s1e_mem_ofTerm_ax I (Γ := Γ₃₁) (A := .Id (.el (.ax cS1 (.univ 0)))
      (.ax cBase (.el (.ax cS1 (.univ 0)))) (.ax cBase (.el (.ax cS1 (.univ 0))))) (by decide) hLoop
    have heq : ChosenTerminal.isTerminal.from Γ₃₁.1 ≫ cubicalS1LoopWitness = loop₃₁ := by
      apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ; rfl
    exact heq ▸ h
  let rApp3 : SynthLean.Expr χ := s1LoopRApp3Expr cS1 cRec1
  let rAtBase : SynthLean.Expr χ := s1LoopRAtBaseExpr cS1 cBase cRec1
  let apMotiveExpr : SynthLean.Expr χ := s1LoopApMotiveExpr cS1 cBase cRec1
  let apLoopExpr : SynthLean.Expr χ := s1LoopApLoopExpr cS1 cBase cLoop cRec1
  let eBase : SynthLean.Expr χ := .ax cRec1Base (cubicalS1Rec₁BaseExpr cS1 cBase cRec1)
  let eBT1 : SynthLean.Expr χ :=
    .pi 1 1 (.el (.bvar 0)) (.pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0)) (.Id (.el (.bvar 2)) rAtBase (.bvar 1)))
  let eBT2 : SynthLean.Expr χ :=
    .pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0)) (.Id (.el (.bvar 2)) rAtBase (.bvar 1))
  let eBId : SynthLean.Expr χ := .Id (.el (.bvar 2)) rAtBase (.bvar 1)
  let trMotiveExpr : SynthLean.Expr χ := .Id (.el (.bvar 4)) (.bvar 1) (.bvar 1)
  have hf₃_mem : f₃₁ ∈ I.ofTerm Γ₃₁ 1 rApp3 := rec₁App3_mem_ofTerm I hS1 hRec1
  have hAtBase : rec₁AppliedAtBase ∈ I.ofTerm Γ₃₁ 1 rAtBase :=
    I.mem_ofTerm_app.2 ⟨(by decide : 0 < cubicalUHomSeq.length + 1), f₃₁, hf₃_mem,
      base₃₁, hBase₃₁, S1_₃₁, base₃₁_tp, B₃₁S1, hB₃S1, f₃₁_tp, rfl⟩
  have hM_ap : M_ap ∈ I.ofType Γ_ap_CObj 1 apMotiveExpr := s1Loop_M_ap_mem I hS1 hBase hRec1
  have hr_ap_mem : r_ap ∈ I.ofTerm Γ₃₁ 1 (.refl rAtBase) := by
    refine I.mem_ofTerm_refl.2 ⟨rec₁AppliedAtBase, hAtBase, ?_⟩
    dsimp only [r_ap]
    have hcongr : ∀ (X₁ X₂ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty) (_ : X₁ = X₂)
        (h₁ : rec₁AppliedAtBase ≫ cubicalUHomSeq[1].tp = X₁)
        (h₂ : rec₁AppliedAtBase ≫ cubicalUHomSeq[1].tp = X₂),
        (cubicalUHomSeq.idIntro 1 (by decide)).refl (A := X₁) rec₁AppliedAtBase h₁ =
        (cubicalUHomSeq.idIntro 1 (by decide)).refl (A := X₂) rec₁AppliedAtBase h₂ := by
      rintro _ _ rfl _ _; rfl
    exact hcongr B₃₁ (rec₁AppliedAtBase ≫ cubicalUHomSeq[1].tp) rec₁AppliedAtBase_tp.symm rec₁AppliedAtBase_tp rfl
  have hapLoop_mem : apLoop₃₁ ∈ I.ofTerm Γ₃₁ 1 apLoopExpr :=
    I.mem_ofTerm_idRec.2 ⟨by decide, base₃₁, hBase₃₁, S1_₃₁, base₃₁_tp,
      (cubicalUHomSeq.idIntro 0).weakenId base₃₁ base₃₁_tp, rfl,
      M_ap, hM_ap, r_ap, hr_ap_mem, r_ap_tp,
      base₃₁, hBase₃₁, base₃₁_tp, loop₃₁, hLoop₃₁, loop₃₁_tp, s1Loop_apLoop_eq_idRec⟩
  -- 2) `recBase₃₁` membership in `I.ofTerm Γ₃₁ 1 bApp3`
  have hBaseId₃₁ : BaseId₃₁ ∈ I.ofType Γ₃₁ 1 eBId :=
    I.mem_ofType_Id.2 ⟨B₃₁, hB₃, rec₁AppliedAtBase, hAtBase, b₃₁, hb₃, rec₁AppliedAtBase_tp, b₃₁_tp, rfl⟩
  have hBaseT₂₁ : BaseT₂₁ ∈ I.ofType Γ₂₁ 1 eBT2 :=
    I.mem_ofType_pi.2 ⟨rfl, Id₂₁, hId₂, BaseId₃₁, hBaseId₃₁, rfl⟩
  have hBaseT₁₁ : BaseT₁₁ ∈ I.ofType Γ₁₁ 1 eBT1 :=
    I.mem_ofType_pi.2 ⟨rfl, B₁₁, hB₁, BaseT₂₁, hBaseT₂₁, rfl⟩
  have hRecBaseAx : rec₁BaseWitness ∈ I.ofTerm Γ₀ 2 eBase := by
    have h := s1e_mem_ofTerm_ax I (Γ := Γ₀) (A := cubicalS1Rec₁BaseExpr cS1 cBase cRec1) (by decide) hRec1Base
    have hid : ChosenTerminal.isTerminal.from Γ₀.1 = 𝟙 _ := ChosenTerminal.isTerminal.hom_ext _ _
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ rec₁BaseWitness) hid.symm) ▸ h
  let pi21 := cubicalUHomSeq.polyPi 2 1 (by decide) (by decide)
  let pi11 := cubicalUHomSeq.polyPi 1 1 (by decide) (by decide)
  let rb₂ := pi11.lam BaseId₃₁ recBase₃₁ recBase₃₁_tp
  let rb₁ := pi11.lam BaseT₂₁ rb₂ (pi11.lam_tp _ _ _)
  have hrb₁_mem := s1e_unLam_mem_ofTerm_app I (l₁ := 2) (l₂ := 1) (by decide) (by decide)
    rec₁BaseWitness_tp hRecBaseAx hBaseT₁₁
  have hrb₁_eq : pi21.unLam BaseT₁₁ rec₁BaseWitness rec₁BaseWitness_tp = rb₁ :=
    pi21.unLam_lam BaseT₁₁ rb₁ (pi11.lam_tp _ _ _)
  rw [hrb₁_eq] at hrb₁_mem
  have hrb₂_mem := s1e_unLam_mem_ofTerm_app I (l₁ := 1) (l₂ := 1) (by decide) (by decide)
    (pi11.lam_tp _ _ _) hrb₁_mem hBaseT₂₁
  have hrb₂_eq : pi11.unLam BaseT₂₁ rb₁ (pi11.lam_tp _ _ _) = rb₂ :=
    pi11.unLam_lam BaseT₂₁ rb₂ (pi11.lam_tp _ _ _)
  rw [hrb₂_eq] at hrb₂_mem
  have hrecBase_mem := s1e_unLam_mem_ofTerm_app I (l₁ := 1) (l₂ := 1) (by decide) (by decide)
    (pi11.lam_tp _ _ _) hrb₂_mem hBaseId₃₁
  have hrecBase_eq : pi11.unLam BaseId₃₁ rb₂ (pi11.lam_tp _ _ _) = recBase₃₁ :=
    pi11.unLam_lam BaseId₃₁ recBase₃₁ recBase₃₁_tp
  rw [hrecBase_eq] at hrecBase_mem
  -- 3) `conjLoop₃₁` membership in `I.ofTerm Γ₃₁ 1 conjLoopExpr`
  have hM_tr : M_tr ∈ I.ofType Γ_tr_CObj 1 trMotiveExpr := s1Loop_M_tr_mem I
  have hconjLoop_mem : conjLoop₃₁ ∈ I.ofTerm Γ₃₁ 1 (cubicalS1Rec₁LoopConjExpr cS1 cBase cLoop cRec1 cRec1Base) :=
    I.mem_ofTerm_idRec.2 ⟨by decide, rec₁AppliedAtBase, hAtBase, B₃₁, rec₁AppliedAtBase_tp,
      (cubicalUHomSeq.idIntro 1 (by decide)).weakenId rec₁AppliedAtBase rec₁AppliedAtBase_tp, rfl,
      M_tr, hM_tr, apLoop₃₁, hapLoop_mem, apLoop₃₁_tp.trans reflInst_fbase_comp_M_tr.symm,
      b₃₁, hb₃, b₃₁_tp, recBase₃₁, hrecBase_mem, recBase₃₁_tp, s1Loop_conjLoop_eq_idRec⟩
  -- Assemble the 3 outer Π's!
  have hLoopId₃₁ : LoopId₃₁ ∈ I.ofType Γ₃₁ 1
      (.Id (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 1))
        (cubicalS1Rec₁LoopConjExpr cS1 cBase cLoop cRec1 cRec1Base) (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨_, hId₃, conjLoop₃₁, hconjLoop_mem, ℓ₃₁, hℓ₃, conjLoop₃₁_tp, ℓ₃₁_tp, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, U₁, hU₁, LoopT₁₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₁₁, hB₁, LoopT₂₁, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, Id₂₁, hId₂, LoopId₃₁, hLoopId₃₁, rfl⟩

end

end Cubical
