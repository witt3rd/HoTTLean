module

public import HoTTLean.Cubical.CubicalHITsBridge

/-!
# Cubical `S¹` Computation & Dependent Induction Bridges (`S1.rec₁_base`, `S1.rec₁_loop`, `S1.ind₀`, `S1.ind₀_base`)

Extends `CubicalHITsBridge` with the remaining circle computation and dependent induction rules
in `Cubical.cubicalUHomSeq` needed to compile the synthetic encode–decode proof of
`π₁(S¹) ≃ ℤ` directly into `cSet.{4}`:

1. **`S1.rec₁_base` bridge (`cubicalS1Rec₁Base_mem_ofType`)**: `Interpretation.ofType` bridge
   for `CubicalS1RecCtx.rec₁BaseWitness` (strict `refl` via `rec₁AppliedAtBase_eq`).
2. **Kan open-box section combinators (`lineSectionPath`, `lineComposeRight`, `swanCoeReflPath`)**:
   - `lineSectionPath`: given a fibrant line `M : FibFam (I × 1)` and two sections `s₀, s₁`
     agreeing at `i = 0`, constructs a path in `M(1)` from `s₀(1)` to `s₁(1)`.
   - `swanCoeReflPath`: specializes `lineSectionPath` to `M(i) = fibSwanIdFam B b (ℓ i)` with
     the Kan filler of `swanReflElem` and the meet-connection `j ↦ ℓ(i ∧ j)`, proving that
     `coe (i ↦ Id B b (ℓ i)) refl` is Swan-path-equal to `ℓ`.
3. **`S1.rec₁_loop` (`CubicalS1RecLoopCtx.rec₁LoopWitness`, `cubicalS1Rec₁Loop_mem_ofType`)**:
   computes `transport₁ (fun x => Identity B x x) (S1.rec₁_base B b ℓ) (ap₀₁ (S1.rec₁ B b ℓ) S1.loop) = ℓ`.
4. **`S1.ind₀` & `S1.ind₀_base`**: dependent circle induction for `P : S1 → Type 0` via
   `fibUAtDepFibFam` + `lineComposeRight` + `cubicalS1Ind` (strict `refl` on `S1.base`).

Zero `sorry`, zero custom axioms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency true

/-! ## 1. `S1.rec₁_base` Syntactic Expression & `Interpretation.ofType` Bridge -/

/-- Closed `SynthLean.Expr` for `S1.rec₁_base`:
    `(B : Type 1) → (b : B) → (ℓ : Identity B b b) → Identity B (S1.rec₁ B b ℓ S1.base) b`. -/
def cubicalS1Rec₁BaseExpr {χ : Type*} (cS1 cBase cRec1 : χ) : SynthLean.Expr χ :=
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
  let rApp3 : SynthLean.Expr χ :=
    .app 1 (ePi3.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (rApp2.subst SynthLean.Expr.wk) (.bvar 0)
  let rAtBase : SynthLean.Expr χ :=
    .app 0 (.el (.bvar 3)) rApp3 (.ax cBase eS1)
  .pi 2 1 (.univ 1)
    (.pi 1 1 (.el (.bvar 0))
      (.pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
        (.Id (.el (.bvar 2)) rAtBase (.bvar 1))))

section S1ElimBridgeHelpers

lemma s1e_bvar_zero {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {l : Nat} (hl : l < cubicalUHomSeq.length + 1)
    {Γ : cubicalUHomSeq.CObj} (A : Γ.1 ⟶ cubicalUHomSeq[l].Ty) :
    cubicalUHomSeq[l].var A ∈ I.ofTerm (Γ.snoc hl A) l (.bvar 0) hl := by
  change cubicalUHomSeq[l].var A ∈ (Γ.2.snoc hl A).var hl 0
  simp [UHomSeq.ExtSeq.var]

lemma s1e_bvar_succ {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {l l' : Nat} (hl : l < cubicalUHomSeq.length + 1) (hl' : l' < cubicalUHomSeq.length + 1)
    {Γ : cubicalUHomSeq.CObj} (A : Γ.1 ⟶ cubicalUHomSeq[l].Ty) {i : Nat}
    {t : Γ.1 ⟶ cubicalUHomSeq[l'].Tm} (ht : t ∈ I.ofTerm Γ l' (.bvar i) hl') :
    cubicalUHomSeq[l].disp A ≫ t ∈ I.ofTerm (Γ.snoc hl A) l' (.bvar (i + 1)) hl' :=
  I.mem_ofTerm_wk hl (X := A) ht

lemma s1e_CSb_substWk_disp {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {l l' : Nat} (hl : l < cubicalUHomSeq.length + 1) (hl' : l' < cubicalUHomSeq.length + 1)
    {Γ : cubicalUHomSeq.CObj} (A : Γ.1 ⟶ cubicalUHomSeq[l].Ty) (X : Γ.1 ⟶ cubicalUHomSeq[l'].Ty) :
    ∃ hsb : I.CSb ((Γ.snoc hl' X).snoc hl (cubicalUHomSeq[l'].disp X ≫ A)) (Γ.snoc hl A)
      (cubicalUHomSeq[l].substWk (cubicalUHomSeq[l'].disp X) A (cubicalUHomSeq[l'].disp X ≫ A) rfl) false,
      hsb.toSb = SynthLean.Expr.up SynthLean.Expr.wk := by
  let hwk := Interpretation.CSb.wk (I := I) (Γ := Γ) hl' X false
  let hwk2 := Interpretation.CSb.comp (Interpretation.CSb.wk hl (cubicalUHomSeq[l'].disp X ≫ A) false) hwk
  have hv0 := s1e_bvar_zero I (Γ := Γ.snoc hl' X) hl (cubicalUHomSeq[l'].disp X ≫ A)
  let hsn := Interpretation.CSb.snoc' hwk2 hl A (.bvar 0)
    (fun _ => ⟨0, rfl⟩)
    ((cubicalUHomSeq[l].var_tp (cubicalUHomSeq[l'].disp X ≫ A)).trans (Category.assoc _ _ _).symm) hv0
  have heq : cubicalUHomSeq[l].substCons (cubicalUHomSeq[l].disp (cubicalUHomSeq[l'].disp X ≫ A) ≫ cubicalUHomSeq[l'].disp X) A
      (cubicalUHomSeq[l].var (cubicalUHomSeq[l'].disp X ≫ A))
      ((cubicalUHomSeq[l].var_tp (cubicalUHomSeq[l'].disp X ≫ A)).trans (Category.assoc _ _ _).symm) =
      cubicalUHomSeq[l].substWk (cubicalUHomSeq[l'].disp X) A (cubicalUHomSeq[l'].disp X ≫ A) rfl := by
    apply (cubicalUHomSeq[l].disp_pullback A).hom_ext
    · rw [cubicalUHomSeq[l].substCons_var, cubicalUHomSeq[l].substWk_var]
    · rw [cubicalUHomSeq[l].substCons_disp, cubicalUHomSeq[l].substWk_disp]
  cases heq
  refine ⟨hsn, ?_⟩
  funext n; cases n <;> (rw [SynthLean.Expr.up_eq_snoc]; rfl)

lemma s1e_mem_ofType_substWk_disp {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {l₁ l₂ l₃ : Nat} (hl₁ : l₁ < cubicalUHomSeq.length + 1)
    (hl₂ : l₂ < cubicalUHomSeq.length + 1) (hl₃ : l₃ < cubicalUHomSeq.length + 1)
    {Γ : cubicalUHomSeq.CObj} (A : Γ.1 ⟶ cubicalUHomSeq[l₁].Ty) (C : Γ.1 ⟶ cubicalUHomSeq[l₂].Ty)
    {B : (Γ.snoc hl₁ A).1 ⟶ cubicalUHomSeq[l₃].Ty} {eB : SynthLean.Expr χ}
    (hB : B ∈ I.ofType (Γ.snoc hl₁ A) l₃ eB hl₃) :
    cubicalUHomSeq[l₁].substWk (cubicalUHomSeq[l₂].disp C) A (cubicalUHomSeq[l₂].disp C ≫ A) rfl ≫ B ∈
      I.ofType ((Γ.snoc hl₂ C).snoc hl₁ (cubicalUHomSeq[l₂].disp C ≫ A)) l₃
        (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) hl₃ := by
  obtain ⟨hsb, hto⟩ := s1e_CSb_substWk_disp I hl₁ hl₂ A C
  exact (I.mem_ofType_ofTerm_subst hl₃ hsb hto).1 hB

lemma s1e_app_disp_var_eq_unLam {l₁ l₂ : Nat}
    (hl₁ : l₁ < cubicalUHomSeq.length + 1) (hl₂ : l₂ < cubicalUHomSeq.length + 1)
    {Γ : cSet.{4}} {A : Γ ⟶ cubicalUHomSeq[l₁].Ty}
    (B : cubicalUHomSeq[l₁].ext A ⟶ cubicalUHomSeq[l₂].Ty)
    (f : Γ ⟶ cubicalUHomSeq[max l₁ l₂].Tm)
    (hf : f ≫ cubicalUHomSeq[max l₁ l₂].tp = (cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi B) :
    (cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).app
      (cubicalUHomSeq[l₁].substWk (cubicalUHomSeq[l₁].disp A) A (cubicalUHomSeq[l₁].disp A ≫ A) rfl ≫ B)
      (cubicalUHomSeq[l₁].disp A ≫ f)
      ((Category.assoc (cubicalUHomSeq[l₁].disp A) f _).trans
        ((congrArg (cubicalUHomSeq[l₁].disp A ≫ ·) hf).trans
          ((cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi_comp (cubicalUHomSeq[l₁].disp A) A rfl B).symm))
      (cubicalUHomSeq[l₁].var A) (cubicalUHomSeq[l₁].var_tp A) =
    (cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).unLam B f hf := by
  dsimp only [PolymorphicPi.app]
  rw [(cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).unLam_comp (cubicalUHomSeq[l₁].disp A) rfl f hf]
  have hid : cubicalUHomSeq[l₁].sec (cubicalUHomSeq[l₁].disp A ≫ A) (cubicalUHomSeq[l₁].var A) (cubicalUHomSeq[l₁].var_tp A) ≫
      cubicalUHomSeq[l₁].substWk (cubicalUHomSeq[l₁].disp A) A (cubicalUHomSeq[l₁].disp A ≫ A) rfl =
      𝟙 (cubicalUHomSeq[l₁].ext A) := by
    apply (cubicalUHomSeq[l₁].disp_pullback A).hom_ext
    · rw [Category.assoc, cubicalUHomSeq[l₁].substWk_var, cubicalUHomSeq[l₁].sec_var, Category.id_comp]
    · rw [Category.assoc, cubicalUHomSeq[l₁].substWk_disp, ← Category.assoc, cubicalUHomSeq[l₁].sec_disp,
          Category.id_comp]
  rw [← Category.assoc, hid, Category.id_comp]

lemma s1e_unLam_mem_ofTerm_app {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {l₁ l₂ : Nat} (hl₁ : l₁ < cubicalUHomSeq.length + 1) (hl₂ : l₂ < cubicalUHomSeq.length + 1)
    {Γ : cubicalUHomSeq.CObj} {A : Γ.1 ⟶ cubicalUHomSeq[l₁].Ty}
    {B : (Γ.snoc hl₁ A).1 ⟶ cubicalUHomSeq[l₂].Ty}
    {f : Γ.1 ⟶ cubicalUHomSeq[max l₁ l₂].Tm}
    {eF eB : SynthLean.Expr χ}
    (hf_tp : f ≫ cubicalUHomSeq[max l₁ l₂].tp = (cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi B)
    (hf_mem : f ∈ I.ofTerm Γ (max l₁ l₂) eF (Nat.max_lt.mpr ⟨hl₁, hl₂⟩))
    (hB_mem : B ∈ I.ofType (Γ.snoc hl₁ A) l₂ eB hl₂) :
    (cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).unLam B f hf_tp ∈
      I.ofTerm (Γ.snoc hl₁ A) l₂
        (.app l₁ (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (eF.subst SynthLean.Expr.wk) (.bvar 0)) hl₂ := by
  have hf_wk := I.mem_ofTerm_wk hl₁ (X := A) hf_mem
  have hv := s1e_bvar_zero I hl₁ A
  have hB_wk := s1e_mem_ofType_substWk_disp I hl₁ hl₁ hl₂ A A hB_mem
  refine I.mem_ofTerm_app.2 ⟨hl₁, cubicalUHomSeq[l₁].disp A ≫ f, hf_wk,
    cubicalUHomSeq[l₁].var A, hv, cubicalUHomSeq[l₁].disp A ≫ A, cubicalUHomSeq[l₁].var_tp A,
    _, hB_wk,
    (Category.assoc (cubicalUHomSeq[l₁].disp A) f _).trans <|
      (congrArg (cubicalUHomSeq[l₁].disp A ≫ ·) hf_tp).trans
        ((cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi_comp (cubicalUHomSeq[l₁].disp A) A rfl B).symm,
    (s1e_app_disp_var_eq_unLam hl₁ hl₂ B f hf_tp).symm⟩

lemma s1e_mem_ofTerm_ax {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {l : Nat} (hl : l < cubicalUHomSeq.length + 1)
    {c : χ} {A : SynthLean.Expr χ} {sc : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[l].Tm}
    (hc : I.ax c l hl = some sc) :
    ChosenTerminal.isTerminal.from Γ.1 ≫ sc ∈ I.ofTerm Γ l (.ax c A) hl := by
  simp [Interpretation.ofTerm, hc]

lemma rec₁Ctx_types_mem {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 : χ} (hS1 : I.ax cS1 1 (by get_elem_tactic) = some cubicalS1Code) :
    CubicalS1RecCtx.PiS1_₃₁ ∈ I.ofType CubicalS1RecCtx.Γ₃₁ 1
      (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.el (.bvar 3))) ∧
    CubicalS1RecCtx.T₂₁ ∈ I.ofType CubicalS1RecCtx.Γ₂₁ 1
      (.pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
        (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.el (.bvar 3)))) ∧
    CubicalS1RecCtx.T₁₁ ∈ I.ofType CubicalS1RecCtx.Γ₁₁ 1
      (.pi 1 1 (.el (.bvar 0))
        (.pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
          (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.el (.bvar 3))))) := by
  open CubicalS1RecCtx in
  have hvB₁ : vB₁₁ ∈ I.ofTerm Γ₁₁ 2 (.bvar 0) := s1e_bvar_zero I (by get_elem_tactic) U₁
  have hB₁ : B₁₁ ∈ I.ofType Γ₁₁ 1 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vB₁₁, hvB₁, vB₁₁_tp, rfl⟩
  have hvB₂ : d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₂₁ 2 (.bvar 1) :=
    s1e_bvar_succ I (l := 1) (l' := 2) (by get_elem_tactic) (by get_elem_tactic) B₁₁ hvB₁
  have htp₂ : (d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₂₁ ≫ ·) vB₁₁_tp).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hB₂ : B₂₁ ∈ I.ofType Γ₂₁ 1 (.el (.bvar 1)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, d₂₁ ≫ vB₁₁, hvB₂, htp₂,
      cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) d₂₁ vB₁₁ vB₁₁_tp⟩
  have hb₂ : b₂₁ ∈ I.ofTerm Γ₂₁ 1 (.bvar 0) := s1e_bvar_zero I (by get_elem_tactic) B₁₁
  have hId₂ : Id₂₁ ∈ I.ofType Γ₂₁ 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨B₂₁, hB₂, b₂₁, hb₂, b₂₁, hb₂, b₂₁_tp, b₂₁_tp, rfl⟩
  have hvB₃ : d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₃₁ 2 (.bvar 2) :=
    s1e_bvar_succ I (l := 1) (l' := 2) (by get_elem_tactic) (by get_elem_tactic) Id₂₁ hvB₂
  have htp₃ : (d₃₁ ≫ d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₃₁ ≫ ·) htp₂).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hvB₃S1 : cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₃₁S1 2 (.bvar 3) :=
    s1e_bvar_succ I (l := 0) (l' := 2) (by get_elem_tactic) (by get_elem_tactic) S1_₃₁ hvB₃
  have htp₃S1 : (cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp =
      (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans
      ((congrArg (cubicalUHomSeq[0].disp S1_₃₁ ≫ ·) htp₃).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hB₃S1 : B₃₁S1 ∈ I.ofType Γ₃₁S1 1 (.el (.bvar 3)) := by
    refine I.mem_ofType_el.2 ⟨by get_elem_tactic, cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁,
      hvB₃S1, htp₃S1, ?_⟩
    exact (congrArg (cubicalUHomSeq[0].disp S1_₃₁ ≫ ·)
      ((congrArg (d₃₁ ≫ ·) (cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) d₂₁ vB₁₁ vB₁₁_tp)).trans
        (cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) d₃₁ _ htp₂))).trans
      (cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) (cubicalUHomSeq[0].disp S1_₃₁) _ htp₃)
  have hPi₃ : PiS1_₃₁ ∈ I.ofType Γ₃₁ 1 (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.el (.bvar 3))) :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₃₁, cubicalS1_mem_ofType I hS1, B₃₁S1, hB₃S1, rfl⟩
  have hT₂₁ : T₂₁ ∈ I.ofType Γ₂₁ 1
      (.pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
        (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.el (.bvar 3)))) :=
    I.mem_ofType_pi.2 ⟨rfl, Id₂₁, hId₂, PiS1_₃₁, hPi₃, rfl⟩
  have hT₁₁ : T₁₁ ∈ I.ofType Γ₁₁ 1
      (.pi 1 1 (.el (.bvar 0))
        (.pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
          (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.el (.bvar 3))))) :=
    I.mem_ofType_pi.2 ⟨rfl, B₁₁, hB₁, T₂₁, hT₂₁, rfl⟩
  exact ⟨hPi₃, hT₂₁, hT₁₁⟩

/-- Shared helper: in `CubicalS1RecCtx.Γ₃₁`, `f₃₁ := (polyPi 0 1).lam B₃₁S1 (cubicalS1RecTerm ...) _`
    interprets `rApp3` (i.e. `S1.rec₁ B b ℓ`). -/
lemma rec₁App3_mem_ofTerm {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cRec1 : χ}
    (hS1 : I.ax cS1 1 (by get_elem_tactic) = some cubicalS1Code)
    (hRec1 : I.ax cRec1 2 (by get_elem_tactic) = some CubicalS1RecCtx.rec₁Witness) :
    (cubicalUHomSeq.polyPi 0 1).lam CubicalS1RecCtx.B₃₁S1
        (cubicalS1RecTerm.{1} CubicalS1RecCtx.B₃₁ CubicalS1RecCtx.b₃₁ CubicalS1RecCtx.b₃₁_tp
          CubicalS1RecCtx.ℓ₃₁ CubicalS1RecCtx.ℓ₃₁_tp)
        (cubicalS1RecTerm_tp.{1} CubicalS1RecCtx.B₃₁ CubicalS1RecCtx.b₃₁ CubicalS1RecCtx.b₃₁_tp
          CubicalS1RecCtx.ℓ₃₁ CubicalS1RecCtx.ℓ₃₁_tp) ∈
      I.ofTerm CubicalS1RecCtx.Γ₃₁ 1
        (.app 1
          ((SynthLean.Expr.pi 0 1 (.el (.ax cS1 (.univ 0))) (.el (.bvar 3))).subst
            (SynthLean.Expr.up SynthLean.Expr.wk))
          ((SynthLean.Expr.app 1
            ((SynthLean.Expr.pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
              (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.el (.bvar 3)))).subst
                (SynthLean.Expr.up SynthLean.Expr.wk))
            ((SynthLean.Expr.app 2
              ((SynthLean.Expr.pi 1 1 (.el (.bvar 0))
                (.pi 1 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0))
                  (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.el (.bvar 3))))).subst
                    (SynthLean.Expr.up SynthLean.Expr.wk))
              ((SynthLean.Expr.ax cRec1 (cubicalS1RecExpr 1 cS1)).subst SynthLean.Expr.wk)
              (.bvar 0)).subst SynthLean.Expr.wk)
            (.bvar 0)).subst SynthLean.Expr.wk)
          (.bvar 0)) := by
  open CubicalS1RecCtx in
  obtain ⟨hPi₃, hT₂₁, hT₁₁⟩ := rec₁Ctx_types_mem I hS1
  let body : Γ₃₁S1.1 ⟶ cubicalUHomSeq[1].Tm := cubicalS1RecTerm.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp
  have hbody : body ≫ cubicalUHomSeq[1].tp = B₃₁S1 := cubicalS1RecTerm_tp.{1} B₃₁ b₃₁ b₃₁_tp ℓ₃₁ ℓ₃₁_tp
  let f₃ := (cubicalUHomSeq.polyPi 0 1).lam B₃₁S1 body hbody
  have hf₃_tp : f₃ ≫ cubicalUHomSeq[1].tp = PiS1_₃₁ := (cubicalUHomSeq.polyPi 0 1).lam_tp _ _ _
  let f₂ := (cubicalUHomSeq.polyPi 1 1).lam PiS1_₃₁ f₃ hf₃_tp
  have hf₂_tp : f₂ ≫ cubicalUHomSeq[1].tp = T₂₁ := (cubicalUHomSeq.polyPi 1 1).lam_tp _ _ _
  let f₁ := (cubicalUHomSeq.polyPi 1 1).lam T₂₁ f₂ hf₂_tp
  have hf₁_tp : f₁ ≫ cubicalUHomSeq[1].tp = T₁₁ := (cubicalUHomSeq.polyPi 1 1).lam_tp _ _ _
  have hRecAx : rec₁Witness ∈ I.ofTerm Γ₀ 2 (.ax cRec1 (cubicalS1RecExpr 1 cS1)) := by
    have h := s1e_mem_ofTerm_ax I (Γ := Γ₀) (A := cubicalS1RecExpr 1 cS1) (by get_elem_tactic) hRec1
    have hid : ChosenTerminal.isTerminal.from Γ₀.1 = 𝟙 _ := ChosenTerminal.isTerminal.hom_ext _ _
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ rec₁Witness) hid.symm) ▸ h
  have hf₁_mem := s1e_unLam_mem_ofTerm_app I (l₁ := 2) (l₂ := 1) (by get_elem_tactic) (by get_elem_tactic)
    rec₁Witness_tp hRecAx hT₁₁
  have hf₁_eq : (cubicalUHomSeq.polyPi 2 1).unLam T₁₁ rec₁Witness rec₁Witness_tp = f₁ :=
    (cubicalUHomSeq.polyPi 2 1).unLam_lam T₁₁ f₁ hf₁_tp
  rw [hf₁_eq] at hf₁_mem
  have hf₂_mem := s1e_unLam_mem_ofTerm_app I (l₁ := 1) (l₂ := 1) (by get_elem_tactic) (by get_elem_tactic)
    hf₁_tp hf₁_mem hT₂₁
  have hf₂_eq : (cubicalUHomSeq.polyPi 1 1).unLam T₂₁ f₁ hf₁_tp = f₂ :=
    (cubicalUHomSeq.polyPi 1 1).unLam_lam T₂₁ f₂ hf₂_tp
  rw [hf₂_eq] at hf₂_mem
  have hf₃_mem := s1e_unLam_mem_ofTerm_app I (l₁ := 1) (l₂ := 1) (by get_elem_tactic) (by get_elem_tactic)
    hf₂_tp hf₂_mem hPi₃
  have hf₃_eq : (cubicalUHomSeq.polyPi 1 1).unLam PiS1_₃₁ f₂ hf₂_tp = f₃ :=
    (cubicalUHomSeq.polyPi 1 1).unLam_lam PiS1_₃₁ f₃ hf₃_tp
  rwa [hf₃_eq] at hf₃_mem

/-- `CubicalS1RecCtx.BaseT₀₁` is the semantic interpretation of `cubicalS1Rec₁BaseExpr`. -/
theorem cubicalS1Rec₁Base_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cBase cRec1 : χ}
    (hS1 : I.ax cS1 1 (by get_elem_tactic) = some cubicalS1Code)
    (hBase : I.ax cBase 0 (by get_elem_tactic) = some cubicalS1BaseWitness)
    (hRec1 : I.ax cRec1 2 (by get_elem_tactic) = some CubicalS1RecCtx.rec₁Witness) :
    CubicalS1RecCtx.BaseT₀₁ ∈
      I.ofType cubicalUHomSeq.nilCObj 2 (cubicalS1Rec₁BaseExpr cS1 cBase cRec1) := by
  open CubicalS1RecCtx in
  have hU₁ : U₁ ∈ I.ofType Γ₀ 2 (.univ 1) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvB₁ : vB₁₁ ∈ I.ofTerm Γ₁₁ 2 (.bvar 0) := s1e_bvar_zero I (by get_elem_tactic) U₁
  have hB₁ : B₁₁ ∈ I.ofType Γ₁₁ 1 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vB₁₁, hvB₁, vB₁₁_tp, rfl⟩
  have hvB₂ : d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₂₁ 2 (.bvar 1) :=
    s1e_bvar_succ I (l := 1) (l' := 2) (by get_elem_tactic) (by get_elem_tactic) B₁₁ hvB₁
  have htp₂ : (d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₂₁ ≫ ·) vB₁₁_tp).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hB₂ : B₂₁ ∈ I.ofType Γ₂₁ 1 (.el (.bvar 1)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, d₂₁ ≫ vB₁₁, hvB₂, htp₂,
      cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) d₂₁ vB₁₁ vB₁₁_tp⟩
  have hb₂ : b₂₁ ∈ I.ofTerm Γ₂₁ 1 (.bvar 0) := s1e_bvar_zero I (by get_elem_tactic) B₁₁
  have hId₂ : Id₂₁ ∈ I.ofType Γ₂₁ 1 (.Id (.el (.bvar 1)) (.bvar 0) (.bvar 0)) :=
    I.mem_ofType_Id.2 ⟨B₂₁, hB₂, b₂₁, hb₂, b₂₁, hb₂, b₂₁_tp, b₂₁_tp, rfl⟩
  have hvB₃ : d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₃₁ 2 (.bvar 2) :=
    s1e_bvar_succ I (l := 1) (l' := 2) (by get_elem_tactic) (by get_elem_tactic) Id₂₁ hvB₂
  have htp₃ : (d₃₁ ≫ d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₃₁ ≫ ·) htp₂).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hB₃ : B₃₁ ∈ I.ofType Γ₃₁ 1 (.el (.bvar 2)) := by
    refine I.mem_ofType_el.2 ⟨by get_elem_tactic, d₃₁ ≫ d₂₁ ≫ vB₁₁, hvB₃, htp₃, ?_⟩
    exact (congrArg (d₃₁ ≫ ·) (cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) d₂₁ vB₁₁ vB₁₁_tp)).trans
      (cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) d₃₁ _ htp₂)
  have hvB₃S1 : cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁ ∈ I.ofTerm Γ₃₁S1 2 (.bvar 3) :=
    s1e_bvar_succ I (l := 0) (l' := 2) (by get_elem_tactic) (by get_elem_tactic) S1_₃₁ hvB₃
  have htp₃S1 : (cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁) ≫ cubicalUHomSeq[2].tp =
      (cubicalUHomSeq.homSucc 1).wkU _ :=
    (Category.assoc _ _ _).trans
      ((congrArg (cubicalUHomSeq[0].disp S1_₃₁ ≫ ·) htp₃).trans ((cubicalUHomSeq.homSucc 1).comp_wkU _))
  have hB₃S1 : B₃₁S1 ∈ I.ofType Γ₃₁S1 1 (.el (.bvar 3)) := by
    refine I.mem_ofType_el.2 ⟨by get_elem_tactic, cubicalUHomSeq[0].disp S1_₃₁ ≫ d₃₁ ≫ d₂₁ ≫ vB₁₁,
      hvB₃S1, htp₃S1, ?_⟩
    exact (congrArg (cubicalUHomSeq[0].disp S1_₃₁ ≫ ·)
      ((congrArg (d₃₁ ≫ ·) (cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) d₂₁ vB₁₁ vB₁₁_tp)).trans
        (cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) d₃₁ _ htp₂))).trans
      (cubicalUHomSeq.comp_el (i := 1) (by get_elem_tactic) (cubicalUHomSeq[0].disp S1_₃₁) _ htp₃)
  have hb₃ : b₃₁ ∈ I.ofTerm Γ₃₁ 1 (.bvar 1) :=
    s1e_bvar_succ I (l := 1) (l' := 1) (by get_elem_tactic) (by get_elem_tactic) Id₂₁ hb₂
  have hBase₃₁ : cubicalS1BaseTm.{4} Γ₃₁.1 ∈ I.ofTerm Γ₃₁ 0 (.ax cBase (.el (.ax cS1 (.univ 0)))) := by
    have h := s1e_mem_ofTerm_ax I (Γ := Γ₃₁) (A := .el (.ax cS1 (.univ 0))) (by get_elem_tactic) hBase
    exact cubicalS1BaseTm_comp.{4} (ChosenTerminal.isTerminal.from Γ₃₁.1) ▸ h
  have hf₃_mem := rec₁App3_mem_ofTerm I hS1 hRec1
  have hAtBase : rec₁AppliedAtBase ∈ I.ofTerm Γ₃₁ 1
      (.app 0 (.el (.bvar 3)) _ (.ax cBase (.el (.ax cS1 (.univ 0))))) :=
    I.mem_ofTerm_app.2 ⟨(by get_elem_tactic : 0 < cubicalUHomSeq.length + 1), _, hf₃_mem,
      cubicalS1BaseTm.{4} Γ₃₁.1, hBase₃₁, S1_₃₁, cubicalS1BaseTm_tp.{4} Γ₃₁.1,
      B₃₁S1, hB₃S1, (cubicalUHomSeq.polyPi 0 1).lam_tp _ _ _, rfl⟩
  have hBaseId₃₁ : BaseId₃₁ ∈ I.ofType Γ₃₁ 1 _ :=
    I.mem_ofType_Id.2 ⟨B₃₁, hB₃, rec₁AppliedAtBase, hAtBase, b₃₁, hb₃,
      rec₁AppliedAtBase_tp, b₃₁_tp, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, U₁, hU₁, BaseT₁₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₁₁, hB₁, BaseT₂₁, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, Id₂₁, hId₂, BaseId₃₁, hBaseId₃₁, rfl⟩

end S1ElimBridgeHelpers

/-! ## 2. Kan Open-Box Combinators (`lineSectionPath`, `lineComposeRight`, `swanCoeReflPath`) -/

section OpenBoxCombinators

universe v

/-- Given a fibrant line `M : FibFam.{v} (I × 1)` and two sections `s₀, s₁ : M.fiber (𝟙 (I × 1))`
    agreeing with `b : M.fiber (face0 I)` at `i = 0`, constructs a cubical path in `M.pull (face1 I)`
    from `s₀(1)` to `s₁(1)` by Kan-composing the open box on `∂k = (k = 0) ∨ (k = 1)` along `i`. -/
def lineSectionPath {I : CubeCat} (M : FibFam.{v} (CubeCat.prod I CubeCat.one))
    (b : M.fam.fiber (CubeCat.face0 I))
    (s₀ s₁ : M.fam.fiber (𝟙 (CubeCat.prod I CubeCat.one)))
    (hs₀ : HEq (M.fam.restr (CubeCat.face0 I) (𝟙 _) s₀) b)
    (hs₁ : HEq (M.fam.restr (CubeCat.face0 I) (𝟙 _) s₁) b) :
    (pshPathFam (M.pull (CubeCat.face1 I)).fam
      (cast (congrArg M.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
        (M.fam.restr (CubeCat.face1 I) (𝟙 _) s₀))
      (cast (congrArg M.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
        (M.fam.restr (CubeCat.face1 I) (𝟙 _) s₁))).fiber (𝟙 I) :=
  let J := CubeCat.prod I CubeCat.one
  -- `g : (I × 1) × 1 ⟶ I × 1` sends `(γ, k, i) ↦ (γ, i)`
  let g : CubeCat.prod J CubeCat.one ⟶ CubeCat.prod I CubeCat.one :=
    CubeCat.pair (CubeCat.wk J ≫ CubeCat.wk I) (CubeCat.snd J CubeCat.one)
  let φ0 : Face J.dim := Face.eq0 ((CubeCat.snd I CubeCat.one) 0)
  let φ1 : Face J.dim := Face.eq1 ((CubeCat.snd I CubeCat.one) 0)
  let φ : Face J.dim := Face.or φ0 φ1
  have hf0_g : CubeCat.face0 J ≫ g = CubeCat.wk I ≫ CubeCat.face0 I := by
    apply CubeCat.prod_hom_ext
    · dsimp only [g, CubeCat.wk, CubeCat.face0]
      rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.id_comp,
        Category.assoc, CubeCat.pair_fst, Category.comp_id]
    · dsimp only [g, CubeCat.wk, CubeCat.face0]
      rw [Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd,
        ← Category.assoc]
      exact congrArg (· ≫ CubeCat.i0) (cubeCat_toZero_eq _ _)
  have hf1_g : CubeCat.face1 J ≫ g = CubeCat.wk I ≫ CubeCat.face1 I := by
    apply CubeCat.prod_hom_ext
    · dsimp only [g, CubeCat.wk, CubeCat.face1]
      rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.id_comp,
        Category.assoc, CubeCat.pair_fst, Category.comp_id]
    · dsimp only [g, CubeCat.wk, CubeCat.face1]
      rw [Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd,
        ← Category.assoc]
      exact congrArg (· ≫ CubeCat.i1) (cubeCat_toZero_eq _ _)
  let u0 : PartialElem M.fam g (Face.subst (CubeCat.wk J) φ0) :=
    { val := fun {K} σ _ =>
        cast (congrArg M.fam.fiber (Category.comp_id (σ ≫ g)))
          (M.fam.restr (σ ≫ g) (𝟙 _) s₀)
      nat := fun {L K} h σ _ => by
        refine eq_of_heq ?_
        have hcast : ∀ (g' : K ⟶ CubeCat.prod I CubeCat.one) (hg' : (σ ≫ g) ≫ 𝟙 _ = g')
            (x : M.fam.fiber ((σ ≫ g) ≫ 𝟙 _)),
            HEq (M.fam.restr h g' (cast (congrArg M.fam.fiber hg') x))
              (M.fam.restr h ((σ ≫ g) ≫ 𝟙 _) x) := by rintro _ rfl _; rfl
        refine (hcast (σ ≫ g) (Category.comp_id _) _).trans ?_
        refine (heq_of_eq (M.fam.restr_comp h (σ ≫ g) (𝟙 _) s₀).symm).trans ?_
        exact (M.fam.restr_heq_of_eq (Category.assoc h σ g).symm (𝟙 _) s₀).trans (cast_heq _ _).symm }
  let u1 : PartialElem M.fam g (Face.subst (CubeCat.wk J) φ1) :=
    { val := fun {K} σ _ =>
        cast (congrArg M.fam.fiber (Category.comp_id (σ ≫ g)))
          (M.fam.restr (σ ≫ g) (𝟙 _) s₁)
      nat := fun {L K} h σ _ => by
        refine eq_of_heq ?_
        have hcast : ∀ (g' : K ⟶ CubeCat.prod I CubeCat.one) (hg' : (σ ≫ g) ≫ 𝟙 _ = g')
            (x : M.fam.fiber ((σ ≫ g) ≫ 𝟙 _)),
            HEq (M.fam.restr h g' (cast (congrArg M.fam.fiber hg') x))
              (M.fam.restr h ((σ ≫ g) ≫ 𝟙 _) x) := by rintro _ rfl _; rfl
        refine (hcast (σ ≫ g) (Category.comp_id _) _).trans ?_
        refine (heq_of_eq (M.fam.restr_comp h (σ ≫ g) (𝟙 _) s₁).symm).trans ?_
        exact (M.fam.restr_heq_of_eq (Category.assoc h σ g).symm (𝟙 _) s₁).trans (cast_heq _ _).symm }
  have hcompat : ∀ {K : CubeCat} (σ : K ⟶ CubeCat.prod J CubeCat.one)
      (hL : (Face.subst (CubeCat.wk J) φ0).holds σ)
      (hR : (Face.subst (CubeCat.wk J) φ1).holds σ),
      u0.val σ hL = u1.val σ hR := by
    intro K σ hL hR
    have hand : (Face.and φ0 φ1).holds (σ ≫ CubeCat.wk J) :=
      (Face.holds_and_iff φ0 φ1 _).mpr
        ⟨(Face.holds_subst_iff φ0 _ _).mp hL, (Face.holds_subst_iff φ1 _ _).mp hR⟩
    rw [Face.eq0_and_eq1] at hand
    exact False.elim (Face.not_holds_bot hand)
  let u : Tube M.fam g φ := PartialElem.union u0 u1 hcompat
  let base : M.fam.fiber (CubeCat.face0 J ≫ g) :=
    cast (congrArg M.fam.fiber hf0_g.symm) (M.fam.restr (CubeCat.wk I) (CubeCat.face0 I) b)
  have hagree : ∀ {K : CubeCat} (σ : K ⟶ J) (hσ : φ.holds σ),
      M.fam.restr σ (CubeCat.face0 J ≫ g) base = u.at0.val σ hσ := by
    intro K σ hσ
    rcases (Face.holds_or_iff φ0 φ1 σ).mp hσ with h0 | h1
    · have h0' : (Face.subst (CubeCat.wk J) φ0).holds (σ ≫ CubeCat.face0 J) := by
        rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact h0
      have hu : u.at0.val σ hσ = u0.val (σ ≫ CubeCat.face0 J) h0' :=
        PartialElem.union_left u0 u1 hcompat (σ ≫ CubeCat.face0 J) h0'
      rw [hu]; refine eq_of_heq ?_
      have hcast : ∀ (g' : J ⟶ CubeCat.prod I CubeCat.one) (hg' : CubeCat.wk I ≫ CubeCat.face0 I = g')
          (x : M.fam.fiber (CubeCat.wk I ≫ CubeCat.face0 I)),
          HEq (M.fam.restr σ g' (cast (congrArg M.fam.fiber hg') x))
            (M.fam.restr σ (CubeCat.wk I ≫ CubeCat.face0 I) x) := by rintro _ rfl _; rfl
      refine (hcast _ hf0_g.symm _).trans ?_
      refine (heq_of_eq (M.fam.restr_comp σ (CubeCat.wk I) (CubeCat.face0 I) b).symm).trans ?_
      have hrb : HEq (M.fam.restr (σ ≫ CubeCat.wk I) (CubeCat.face0 I) b)
          (M.fam.restr (σ ≫ CubeCat.wk I) (CubeCat.face0 I ≫ 𝟙 _) (M.fam.restr (CubeCat.face0 I) (𝟙 _) s₀)) := by
        have haux : ∀ (f₁ f₂ : I ⟶ CubeCat.prod I CubeCat.one) (_ : f₁ = f₂)
            (x₁ : M.fam.fiber f₁) (x₂ : M.fam.fiber f₂),
            HEq x₁ x₂ → HEq (M.fam.restr (σ ≫ CubeCat.wk I) f₁ x₁) (M.fam.restr (σ ≫ CubeCat.wk I) f₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact haux _ _ (Category.comp_id _).symm b _ hs₀.symm
      refine hrb.trans ?_
      refine (heq_of_eq (M.fam.restr_comp (σ ≫ CubeCat.wk I) (CubeCat.face0 I) (𝟙 _) s₀).symm).trans ?_
      have hmap : (σ ≫ CubeCat.wk I) ≫ CubeCat.face0 I = (σ ≫ CubeCat.face0 J) ≫ g := by
        rw [Category.assoc, ← hf0_g, Category.assoc]
      exact (M.fam.restr_heq_of_eq hmap (𝟙 _) s₀).trans
        (cast_heq (congrArg M.fam.fiber (Category.comp_id ((σ ≫ CubeCat.face0 J) ≫ g))) _).symm
    · have h1' : (Face.subst (CubeCat.wk J) φ1).holds (σ ≫ CubeCat.face0 J) := by
        rw [Face.holds_subst_iff, Category.assoc, CubeCat.face0_wk, Category.comp_id]; exact h1
      have hu : u.at0.val σ hσ = u1.val (σ ≫ CubeCat.face0 J) h1' :=
        PartialElem.union_right u0 u1 hcompat (σ ≫ CubeCat.face0 J) h1'
      rw [hu]; refine eq_of_heq ?_
      have hcast : ∀ (g' : J ⟶ CubeCat.prod I CubeCat.one) (hg' : CubeCat.wk I ≫ CubeCat.face0 I = g')
          (x : M.fam.fiber (CubeCat.wk I ≫ CubeCat.face0 I)),
          HEq (M.fam.restr σ g' (cast (congrArg M.fam.fiber hg') x))
            (M.fam.restr σ (CubeCat.wk I ≫ CubeCat.face0 I) x) := by rintro _ rfl _; rfl
      refine (hcast _ hf0_g.symm _).trans ?_
      refine (heq_of_eq (M.fam.restr_comp σ (CubeCat.wk I) (CubeCat.face0 I) b).symm).trans ?_
      have hrb : HEq (M.fam.restr (σ ≫ CubeCat.wk I) (CubeCat.face0 I) b)
          (M.fam.restr (σ ≫ CubeCat.wk I) (CubeCat.face0 I ≫ 𝟙 _) (M.fam.restr (CubeCat.face0 I) (𝟙 _) s₁)) := by
        have haux : ∀ (f₁ f₂ : I ⟶ CubeCat.prod I CubeCat.one) (_ : f₁ = f₂)
            (x₁ : M.fam.fiber f₁) (x₂ : M.fam.fiber f₂),
            HEq x₁ x₂ → HEq (M.fam.restr (σ ≫ CubeCat.wk I) f₁ x₁) (M.fam.restr (σ ≫ CubeCat.wk I) f₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact haux _ _ (Category.comp_id _).symm b _ hs₁.symm
      refine hrb.trans ?_
      refine (heq_of_eq (M.fam.restr_comp (σ ≫ CubeCat.wk I) (CubeCat.face0 I) (𝟙 _) s₁).symm).trans ?_
      have hmap : (σ ≫ CubeCat.wk I) ≫ CubeCat.face0 I = (σ ≫ CubeCat.face0 J) ≫ g := by
        rw [Category.assoc, ← hf0_g, Category.assoc]
      exact (M.fam.restr_heq_of_eq hmap (𝟙 _) s₁).trans
        (cast_heq (congrArg M.fam.fiber (Category.comp_id ((σ ≫ CubeCat.face0 J) ≫ g))) _).symm
  let c : M.fam.fiber (CubeCat.face1 J ≫ g) := M.comp.comp g φ u base hagree
  ⟨cast (congrArg M.fam.fiber (by rw [hf1_g, Category.comp_id])) c,
   ⟨by
      have h0J : φ0.holds (CubeCat.face0 I) := by
        have hsnd : FreeDM.subst (CubeCat.face0 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.bot :=
          congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0
        rw [Face.holds_eq0_iff]; exact hsnd
      have hφ0 : φ.holds (CubeCat.face0 I) := (Face.holds_or_iff φ0 φ1 _).mpr (Or.inl h0J)
      have hcf := M.comp.comp_face g φ u base hagree (CubeCat.face0 I) hφ0
      have h0' : (Face.subst (CubeCat.wk J) φ0).holds (CubeCat.face0 I ≫ CubeCat.face1 J) := by
        rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact h0J
      have hu : u.at1.val (CubeCat.face0 I) hφ0 = u0.val (CubeCat.face0 I ≫ CubeCat.face1 J) h0' :=
        PartialElem.union_left u0 u1 hcompat (CubeCat.face0 I ≫ CubeCat.face1 J) h0'
      have hcast : ∀ (g' : J ⟶ CubeCat.prod I CubeCat.one) (hg' : CubeCat.face1 J ≫ g = g')
          (x : M.fam.fiber (CubeCat.face1 J ≫ g)),
          HEq (M.fam.restr (CubeCat.face0 I) g' (cast (congrArg M.fam.fiber hg') x))
            (M.fam.restr (CubeCat.face0 I) (CubeCat.face1 J ≫ g) x) := by rintro _ rfl _; rfl
      refine (hcast _ (by rw [hf1_g, Category.comp_id]) c).trans ?_
      refine (heq_of_eq (hcf.trans hu)).trans ?_
      dsimp only [u0, FibFam.pull, HSFam.pull]
      refine (cast_heq _ _).trans ?_
      have hmap : (CubeCat.face0 I ≫ CubeCat.face1 J) ≫ g = CubeCat.face1 I := by
        rw [Category.assoc, hf1_g, ← Category.assoc, CubeCat.face0_wk, Category.id_comp]
      refine (M.fam.restr_heq_of_eq hmap (𝟙 _) s₀).trans ?_
      have hid : HEq (M.fam.restr (CubeCat.face1 I) (𝟙 _) s₀)
          (M.fam.restr (𝟙 I) (𝟙 I ≫ CubeCat.face1 I)
            (cast (congrArg M.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
              (M.fam.restr (CubeCat.face1 I) (𝟙 _) s₀))) :=
        (cast_heq _ _).symm.trans (heq_of_eq (M.fam.restr_id _ _)).symm
      exact hid,
    by
      have h1J : φ1.holds (CubeCat.face1 I) := by
        have hsnd : FreeDM.subst (CubeCat.face1 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.top :=
          congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0
        rw [Face.holds_eq1_iff]; exact hsnd
      have hφ1 : φ.holds (CubeCat.face1 I) := (Face.holds_or_iff φ0 φ1 _).mpr (Or.inr h1J)
      have hcf := M.comp.comp_face g φ u base hagree (CubeCat.face1 I) hφ1
      have h1' : (Face.subst (CubeCat.wk J) φ1).holds (CubeCat.face1 I ≫ CubeCat.face1 J) := by
        rw [Face.holds_subst_iff, Category.assoc, CubeCat.face1_wk, Category.comp_id]; exact h1J
      have hu : u.at1.val (CubeCat.face1 I) hφ1 = u1.val (CubeCat.face1 I ≫ CubeCat.face1 J) h1' :=
        PartialElem.union_right u0 u1 hcompat (CubeCat.face1 I ≫ CubeCat.face1 J) h1'
      have hcast : ∀ (g' : J ⟶ CubeCat.prod I CubeCat.one) (hg' : CubeCat.face1 J ≫ g = g')
          (x : M.fam.fiber (CubeCat.face1 J ≫ g)),
          HEq (M.fam.restr (CubeCat.face1 I) g' (cast (congrArg M.fam.fiber hg') x))
            (M.fam.restr (CubeCat.face1 I) (CubeCat.face1 J ≫ g) x) := by rintro _ rfl _; rfl
      refine (hcast _ (by rw [hf1_g, Category.comp_id]) c).trans ?_
      refine (heq_of_eq (hcf.trans hu)).trans ?_
      dsimp only [u1, FibFam.pull, HSFam.pull]
      refine (cast_heq _ _).trans ?_
      have hmap : (CubeCat.face1 I ≫ CubeCat.face1 J) ≫ g = CubeCat.face1 I := by
        rw [Category.assoc, hf1_g, ← Category.assoc, CubeCat.face1_wk, Category.id_comp]
      refine (M.fam.restr_heq_of_eq hmap (𝟙 _) s₁).trans ?_
      have hid : HEq (M.fam.restr (CubeCat.face1 I) (𝟙 _) s₁)
          (M.fam.restr (𝟙 I) (𝟙 I ≫ CubeCat.face1 I)
            (cast (congrArg M.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
              (M.fam.restr (CubeCat.face1 I) (𝟙 _) s₁))) :=
        (cast_heq _ _).symm.trans (heq_of_eq (M.fam.restr_id _ _)).symm
      exact hid⟩⟩

/-- Naturality of `lineSectionPath` under cube restriction `f : K ⟶ I`:
    restricting `lineSectionPath M b s₀ s₁` along `cubeLift f` equals `lineSectionPath`
    on the pulled-back line `M.pull (cubeLift f)`! -/
theorem lineSectionPath_natural {K I : CubeCat} (f : K ⟶ I)
    (M : FibFam.{v} (CubeCat.prod I CubeCat.one))
    (b : M.fam.fiber (CubeCat.face0 I))
    (s₀ s₁ : M.fam.fiber (𝟙 (CubeCat.prod I CubeCat.one)))
    (hs₀ : HEq (M.fam.restr (CubeCat.face0 I) (𝟙 _) s₀) b)
    (hs₁ : HEq (M.fam.restr (CubeCat.face0 I) (𝟙 _) s₁) b)
    (M' : FibFam.{v} (CubeCat.prod K CubeCat.one)) (hM' : M' = M.pull (cubeLift f))
    (b' : M'.fam.fiber (CubeCat.face0 K)) (hb' : HEq b' (M.fam.restr f (CubeCat.face0 I) b))
    (s₀' s₁' : M'.fam.fiber (𝟙 (CubeCat.prod K CubeCat.one)))
    (hs₀' : HEq s₀' (M.fam.restr (cubeLift f) (𝟙 _) s₀))
    (hs₁' : HEq s₁' (M.fam.restr (cubeLift f) (𝟙 _) s₁))
    (hs₀_p : HEq (M'.fam.restr (CubeCat.face0 K) (𝟙 _) s₀') b')
    (hs₁_p : HEq (M'.fam.restr (CubeCat.face0 K) (𝟙 _) s₁') b') :
    HEq (lineSectionPath M' b' s₀' s₁' hs₀_p hs₁_p).1
      (M.fam.restr (cubeLift f) (CubeCat.wk I ≫ CubeCat.face1 I)
        (cast (congrArg M.fam.fiber (by rw [Category.comp_id])) (lineSectionPath M b s₀ s₁ hs₀ hs₁).1)) := by
  subst hM'
  dsimp only [lineSectionPath]
  refine (cast_heq _ _).trans ?_
  have hcast_back : ∀ (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.prod I CubeCat.one)
      (hg : g₁ = g₂) (x : M.fam.fiber g₁),
      HEq (M.fam.restr (cubeLift f) g₂ (cast (congrArg M.fam.fiber hg) x))
        (M.fam.restr (cubeLift f) g₁ x) := by rintro _ _ rfl _; rfl
  refine (?_ : HEq _ _).trans (hcast_back _ _ (by rw [Category.comp_id]) _).symm
  refine (?_ : HEq _ _).trans (hcast_back _ _ (by
    apply CubeCat.prod_hom_ext
    · dsimp only [CubeCat.wk, CubeCat.face1]
      rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.id_comp,
        Category.assoc, CubeCat.pair_fst, Category.comp_id, Category.comp_id]
    · dsimp only [CubeCat.wk, CubeCat.face1]
      rw [Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd,
        ← Category.assoc, Category.comp_id]
      exact congrArg (· ≫ CubeCat.i1) (cubeCat_toZero_eq _ _)) _).symm
  refine (?_ : HEq _ _).trans (M.comp.comp_natural (cubeLift f) _ _ _ _ _).symm
  -- Compare the two `M.comp.comp` calls over `CubeCat.prod K CubeCat.one`
  have hg_eq : (CubeCat.pair (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K)
      (CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one)) ≫ cubeLift f =
    cubeLift (cubeLift f) ≫
      CubeCat.pair (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I)
        (CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one) := by
    apply CubeCat.prod_hom_ext
    · dsimp only [cubeLift, CubeCat.wk]
      rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.assoc]
      symm
      rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst,
        Category.assoc, CubeCat.pair_fst]
    · dsimp only [cubeLift, CubeCat.wk]
      rw [Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]
      symm
      rw [Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]
  have hφ_eq : Face.or (Face.eq0 (CubeCat.snd K CubeCat.one 0)) (Face.eq1 (CubeCat.snd K CubeCat.one 0)) =
      Face.subst (cubeLift f)
        (Face.or (Face.eq0 (CubeCat.snd I CubeCat.one 0)) (Face.eq1 (CubeCat.snd I CubeCat.one 0))) := by
    ext ρ
    have hsnd : FreeDM.subst (cubeLift f) (CubeCat.snd I CubeCat.one 0) = CubeCat.snd K CubeCat.one 0 :=
      congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one)) 0
    have hev : K3.eval (CubeCat.snd I CubeCat.one 0) (fun i => K3.eval (cubeLift f i) ρ) =
        K3.eval (CubeCat.snd K CubeCat.one 0) ρ :=
      (K3.eval_subst (cubeLift f) (CubeCat.snd I CubeCat.one 0) ρ).symm.trans (by rw [hsnd])
    simp only [Face.subst, Face.or, Face.eq0, Face.eq1, hev]
  have hcomp_heq : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ CubeCat.prod I CubeCat.one)
      (_ : g₁ = g₂) (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (_ : φ₁ = φ₂)
      (t₁ : Tube M.fam g₁ φ₁) (t₂ : Tube M.fam g₂ φ₂) (_ : HEq t₁ t₂)
      (b₁ : M.fam.fiber (CubeCat.face0 _ ≫ g₁)) (b₂ : M.fam.fiber (CubeCat.face0 _ ≫ g₂))
      (_ : HEq b₁ b₂) ha₁ ha₂,
      HEq (M.comp.comp g₁ φ₁ t₁ b₁ ha₁) (M.comp.comp g₂ φ₂ t₂ b₂ ha₂) := by
    rintro _ _ rfl _ _ rfl _ _ ht _ _ hb _ _; cases eq_of_heq ht; cases eq_of_heq hb; rfl
  refine hcomp_heq _ _ hg_eq _ _ hφ_eq _ _ ?_ _ _ ?_ _ _
  · have htube : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ CubeCat.prod I CubeCat.one)
        (_ : g₁ = g₂) (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (_ : φ₁ = φ₂)
        (t₁ : Tube M.fam g₁ φ₁) (t₂ : Tube M.fam g₂ φ₂),
        (∀ {L} (σ : L ⟶ CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one)
          (h₁ : (Face.subst (CubeCat.wk _) φ₁).holds σ)
          (h₂ : (Face.subst (CubeCat.wk _) φ₂).holds σ),
          HEq (t₁.val σ h₁) (t₂.val σ h₂)) → HEq t₁ t₂ := by
      rintro _ _ rfl _ _ rfl t₁ t₂ ht
      exact heq_of_eq (PartialElem.ext fun σ hσ => eq_of_heq (ht σ hσ hσ))
    refine htube _ _ hg_eq _ _ hφ_eq _ _ ?_
    intro L σ h₁ h₂
    have h1' := (Face.holds_or_iff _ _ _).mp ((Face.holds_subst_iff _ _ _).mp h₁)
    rcases h1' with hL0 | hL1
    · have hL0' : (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd K CubeCat.one 0))).holds σ :=
        (Face.holds_subst_iff _ _ _).mpr hL0
      have hR0' : (Face.subst (CubeCat.wk _) (Face.eq0 (CubeCat.snd I CubeCat.one 0))).holds (σ ≫ cubeLift (cubeLift f)) := by
        rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk]
        rw [Face.holds_eq0_iff] at hL0 ⊢
        have hsnd : FreeDM.subst (cubeLift f) (CubeCat.snd I CubeCat.one 0) = CubeCat.snd K CubeCat.one 0 :=
          congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one)) 0
        exact (FreeDM.subst_comp (σ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one)) (cubeLift f) _).symm.trans
          (by rw [hsnd]; exact hL0)
      rw [PartialElem.union_left _ _ _ σ hL0']
      dsimp only [Tube.pull]
      rw [PartialElem.union_left _ _ _ (σ ≫ cubeLift (cubeLift f)) hR0']
      dsimp only
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      let pK : L ⟶ CubeCat.prod K CubeCat.one :=
        σ ≫ CubeCat.pair (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K)
          (CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one)
      have hs0 : HEq (M.fam.restr pK (𝟙 _ ≫ cubeLift f) s₀')
          (M.fam.restr pK (cubeLift f ≫ 𝟙 _) (M.fam.restr (cubeLift f) (𝟙 _) s₀)) := by
        have haux : ∀ (f₁ f₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (_ : f₁ = f₂)
            (x₁ : M.fam.fiber f₁) (x₂ : M.fam.fiber f₂),
            HEq x₁ x₂ → HEq (M.fam.restr pK f₁ x₁) (M.fam.restr pK f₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact haux _ _ (by rw [Category.id_comp, Category.comp_id]) _ _ hs₀'
      refine hs0.trans ?_
      refine (heq_of_eq (M.fam.restr_comp pK (cubeLift f) (𝟙 _) s₀).symm).trans ?_
      exact M.fam.restr_heq_of_eq (by dsimp only [pK]; rw [Category.assoc, hg_eq, ← Category.assoc]) (𝟙 _) s₀
    · have hL1' : (Face.subst (CubeCat.wk _) (Face.eq1 (CubeCat.snd K CubeCat.one 0))).holds σ :=
        (Face.holds_subst_iff _ _ _).mpr hL1
      have hR1' : (Face.subst (CubeCat.wk _) (Face.eq1 (CubeCat.snd I CubeCat.one 0))).holds (σ ≫ cubeLift (cubeLift f)) := by
        rw [Face.holds_subst_iff, Category.assoc, cubeLift_wk]
        rw [Face.holds_eq1_iff] at hL1 ⊢
        have hsnd : FreeDM.subst (cubeLift f) (CubeCat.snd I CubeCat.one 0) = CubeCat.snd K CubeCat.one 0 :=
          congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one)) 0
        exact (FreeDM.subst_comp (σ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one)) (cubeLift f) _).symm.trans
          (by rw [hsnd]; exact hL1)
      rw [PartialElem.union_right _ _ _ σ hL1']
      dsimp only [Tube.pull]
      rw [PartialElem.union_right _ _ _ (σ ≫ cubeLift (cubeLift f)) hR1']
      dsimp only
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      let pK : L ⟶ CubeCat.prod K CubeCat.one :=
        σ ≫ CubeCat.pair (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K)
          (CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one)
      have hs1 : HEq (M.fam.restr pK (𝟙 _ ≫ cubeLift f) s₁')
          (M.fam.restr pK (cubeLift f ≫ 𝟙 _) (M.fam.restr (cubeLift f) (𝟙 _) s₁)) := by
        have haux : ∀ (f₁ f₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (_ : f₁ = f₂)
            (x₁ : M.fam.fiber f₁) (x₂ : M.fam.fiber f₂),
            HEq x₁ x₂ → HEq (M.fam.restr pK f₁ x₁) (M.fam.restr pK f₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact haux _ _ (by rw [Category.id_comp, Category.comp_id]) _ _ hs₁'
      refine hs1.trans ?_
      refine (heq_of_eq (M.fam.restr_comp pK (cubeLift f) (𝟙 _) s₁).symm).trans ?_
      exact M.fam.restr_heq_of_eq (by dsimp only [pK]; rw [Category.assoc, hg_eq, ← Category.assoc]) (𝟙 _) s₁
  · refine (cast_heq _ _).trans ?_
    have hrb : HEq (M.fam.restr (CubeCat.wk K) (CubeCat.face0 K ≫ cubeLift f) b')
        (M.fam.restr (CubeCat.wk K) (f ≫ CubeCat.face0 I) (M.fam.restr f (CubeCat.face0 I) b)) := by
      have haux : ∀ (f₁ f₂ : K ⟶ CubeCat.prod I CubeCat.one) (_ : f₁ = f₂)
          (x₁ : M.fam.fiber f₁) (x₂ : M.fam.fiber f₂),
          HEq x₁ x₂ → HEq (M.fam.restr (CubeCat.wk K) f₁ x₁) (M.fam.restr (CubeCat.wk K) f₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact haux _ _ (face0_cubeLift f) _ _ hb'
    refine hrb.trans ?_
    refine (heq_of_eq (M.fam.restr_comp (CubeCat.wk K) f (CubeCat.face0 I) b).symm).trans ?_
    have hcast2 : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ CubeCat.prod I CubeCat.one)
        (hg' : CubeCat.wk I ≫ CubeCat.face0 I = g')
        (x : M.fam.fiber (CubeCat.wk I ≫ CubeCat.face0 I)),
        HEq (M.fam.restr (cubeLift f) g' (cast (congrArg M.fam.fiber hg') x))
          (M.fam.restr (cubeLift f) (CubeCat.wk I ≫ CubeCat.face0 I) x) := by rintro _ rfl _; rfl
    refine (?_ : HEq _ _).trans (cast_heq _ _).symm
    refine (?_ : HEq _ _).trans (hcast2 _ (by
      apply CubeCat.prod_hom_ext
      · dsimp only [CubeCat.wk, CubeCat.face0]
        rw [Category.assoc, CubeCat.pair_fst, Category.comp_id, Category.assoc, CubeCat.pair_fst,
          ← Category.assoc, CubeCat.pair_fst, Category.id_comp]
      · dsimp only [CubeCat.wk, CubeCat.face0]
        rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd,
          ← Category.assoc]
        exact congrArg (· ≫ CubeCat.i0) (cubeCat_toZero_eq _ _)) _).symm
    refine (?_ : HEq _ _).trans (heq_of_eq (M.fam.restr_comp (cubeLift f) (CubeCat.wk I) (CubeCat.face0 I) b))
    exact M.fam.restr_heq_of_eq (cubeLift_wk f).symm (CubeCat.face0 I) b

/-- Meet-connection section `i ↦ ⟨j ↦ ℓ(i ∧ j), (i = 0) ∨ φ_ℓ⟩` in the Swan-Id line
    `M(i) := fibSwanIdFam (B.pull (wk I)) b_wk (ℓ i)` over `I × 1`! -/
def swanMeetSection {I : CubeCat} (B : FibFam.{v} I) (b : B.fam.fiber (𝟙 I))
    (ℓ : SwanIdElem B.fam b b (𝟙 I)) :
    (fibSwanIdFam (B.pull (CubeCat.wk I))
      (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
        (B.fam.restr (CubeCat.wk I) (𝟙 I) b))
      (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
        ℓ.1.1.1)).fam.fiber (𝟙 (CubeCat.prod I CubeCat.one)) :=
  let J := CubeCat.prod I CubeCat.one
  -- `meetMap : (I × 1) × 1 ⟶ I × 1` sends `(γ, i, j) ↦ (γ, i ∧ j)`
  let meetMap : CubeCat.prod J CubeCat.one ⟶ J :=
    CubeCat.pair (CubeCat.wk J ≫ CubeCat.wk I)
      (dmToOne (FreeDM.inf (FreeDM.subst (CubeCat.wk J) (CubeCat.snd I CubeCat.one 0))
        (CubeCat.snd J CubeCat.one 0)))
  have hmeet_wk : meetMap ≫ CubeCat.wk I ≫ 𝟙 I = (CubeCat.wk J ≫ 𝟙 J) ≫ CubeCat.wk I := by
    dsimp only [meetMap, CubeCat.wk]
    rw [Category.comp_id, Category.comp_id, CubeCat.pair_fst]
  have hmeet_f0 : CubeCat.face0 J ≫ meetMap = CubeCat.wk I ≫ CubeCat.face0 I := by
    apply CubeCat.prod_hom_ext
    · dsimp only [meetMap, CubeCat.wk, CubeCat.face0]
      rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.id_comp,
        Category.assoc, CubeCat.pair_fst, Category.comp_id]
    · dsimp only [meetMap, CubeCat.face0, dmToOne]
      rw [Category.assoc, CubeCat.pair_snd]; funext k
      rcases k with ⟨k, hk⟩; match k, hk with
      | 0, _ =>
        change FreeDM.subst (CubeCat.face0 J)
            (FreeDM.inf (FreeDM.subst (CubeCat.wk J) (CubeCat.snd I CubeCat.one 0))
              (CubeCat.snd J CubeCat.one 0)) = _
        have h0 : FreeDM.subst (CubeCat.face0 J) (CubeCat.snd J CubeCat.one 0) = FreeDM.bot :=
          congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i0)) 0
        have hrhs : ((CubeCat.wk I ≫ CubeCat.face0 I) ≫ CubeCat.snd I CubeCat.one) 0 = FreeDM.bot := by
          dsimp only [CubeCat.face0]
          rw [Category.assoc, CubeCat.pair_snd]; rfl
        exact (FreeDM.subst_inf _ _ _).trans (by rw [h0, FreeDM.inf_bot]; exact hrhs.symm)
  have hmeet_f1 : CubeCat.face1 J ≫ meetMap = 𝟙 J := by
    apply CubeCat.prod_hom_ext
    · dsimp only [meetMap, CubeCat.wk, CubeCat.face1]
      rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.id_comp]
    · dsimp only [meetMap, CubeCat.face1, dmToOne]
      rw [Category.assoc, CubeCat.pair_snd, Category.id_comp]; funext k
      rcases k with ⟨k, hk⟩; match k, hk with
      | 0, _ =>
        change FreeDM.subst (CubeCat.face1 J)
            (FreeDM.inf (FreeDM.subst (CubeCat.wk J) (CubeCat.snd I CubeCat.one 0))
              (CubeCat.snd J CubeCat.one 0)) = CubeCat.snd I CubeCat.one 0
        have h1 : FreeDM.subst (CubeCat.face1 J) (CubeCat.snd J CubeCat.one 0) = FreeDM.top :=
          congrFun (CubeCat.pair_snd (𝟙 J) (CubeCat.toZero J ≫ CubeCat.i1)) 0
        exact (FreeDM.subst_inf _ _ _).trans (by
          rw [h1, FreeDM.inf_top]
          exact (FreeDM.subst_comp (CubeCat.face1 J) (CubeCat.wk J) _).trans (by
            change FreeDM.subst (CubeCat.face1 J ≫ CubeCat.wk J) _ = _
            rw [CubeCat.face1_wk]; exact FreeDM.ext fun _ => rfl))
  let φ : Face J.dim := Face.or (Face.eq0 (CubeCat.snd I CubeCat.one 0)) (Face.subst (CubeCat.wk I) ℓ.1.2)
  ⟨(⟨cast (congrArg B.fam.fiber hmeet_wk) (B.fam.restr meetMap (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1),
    ⟨by
      dsimp only [FibFam.pull, HSFam.pull]
      have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : meetMap ≫ CubeCat.wk I ≫ 𝟙 I = g')
          (x : B.fam.fiber (meetMap ≫ CubeCat.wk I ≫ 𝟙 I)),
          HEq (B.fam.restr (CubeCat.face0 J) g' (cast (congrArg B.fam.fiber hg') x))
            (B.fam.restr (CubeCat.face0 J) (meetMap ≫ CubeCat.wk I ≫ 𝟙 I) x) := by rintro _ rfl _; rfl
      refine (hcast _ hmeet_wk _).trans ?_
      refine (heq_of_eq (B.fam.restr_comp (CubeCat.face0 J) meetMap (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1).symm).trans ?_
      refine (B.fam.restr_heq_of_eq hmeet_f0 (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1).trans ?_
      refine (heq_of_eq (B.fam.restr_comp (CubeCat.wk I) (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1)).trans ?_
      have haux : ∀ (f₁ f₂ : I ⟶ I) (_ : f₁ = f₂) (x₁ : B.fam.fiber f₁) (x₂ : B.fam.fiber f₂),
          HEq x₁ x₂ → HEq (B.fam.restr (CubeCat.wk I) f₁ x₁) (B.fam.restr (CubeCat.wk I) f₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      refine (haux _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _ b
        (ℓ.1.1.2.1.trans (heq_of_eq (B.fam.restr_id _ b)))).trans ?_
      exact (cast_heq (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id])) _).symm.trans
        (heq_of_eq (B.fam.restr_id _ _)).symm,
     by
      dsimp only [FibFam.pull, HSFam.pull]
      have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : meetMap ≫ CubeCat.wk I ≫ 𝟙 I = g')
          (x : B.fam.fiber (meetMap ≫ CubeCat.wk I ≫ 𝟙 I)),
          HEq (B.fam.restr (CubeCat.face1 J) g' (cast (congrArg B.fam.fiber hg') x))
            (B.fam.restr (CubeCat.face1 J) (meetMap ≫ CubeCat.wk I ≫ 𝟙 I) x) := by rintro _ rfl _; rfl
      refine (hcast _ hmeet_wk _).trans ?_
      refine (heq_of_eq (B.fam.restr_comp (CubeCat.face1 J) meetMap (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1).symm).trans ?_
      refine (B.fam.restr_heq_of_eq hmeet_f1 (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1).trans ?_
      refine (heq_of_eq (B.fam.restr_id (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1)).trans ?_
      exact (cast_heq (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id])) _).symm.trans
        (heq_of_eq (B.fam.restr_id _ _)).symm⟩⟩,
    φ),
   fun {K} σ hσ => by
    dsimp only [FibFam.pull, HSFam.pull]
    have hcast : ∀ (g' : CubeCat.prod J CubeCat.one ⟶ I) (hg' : meetMap ≫ CubeCat.wk I ≫ 𝟙 I = g')
        (x : B.fam.fiber (meetMap ≫ CubeCat.wk I ≫ 𝟙 I)),
        HEq (B.fam.restr (cubeLift σ) g' (cast (congrArg B.fam.fiber hg') x))
          (B.fam.restr (cubeLift σ) (meetMap ≫ CubeCat.wk I ≫ 𝟙 I) x) := by rintro _ rfl _; rfl
    refine (hcast _ hmeet_wk _).trans ?_
    refine (heq_of_eq (B.fam.restr_comp (cubeLift σ) meetMap (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1).symm).trans ?_
    rcases (Face.holds_or_iff _ _ σ).mp hσ with h0 | hℓ
    · -- On `i = 0`: `cubeLift σ ≫ meetMap = CubeCat.wk K ≫ (σ ≫ wk I) ≫ face0 I`
      have hmap0 : cubeLift σ ≫ meetMap = (CubeCat.wk K ≫ σ ≫ CubeCat.wk I) ≫ CubeCat.face0 I := by
        apply CubeCat.prod_hom_ext
        · dsimp only [meetMap, cubeLift, CubeCat.wk, CubeCat.face0]
          rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst,
            Category.assoc, Category.assoc, CubeCat.pair_fst, Category.comp_id]
        · dsimp only [meetMap, cubeLift, CubeCat.wk, CubeCat.face0, dmToOne]
          rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]; funext k
          rcases k with ⟨k, hk⟩; match k, hk with
          | 0, _ =>
            change FreeDM.subst (cubeLift σ)
                (FreeDM.inf (FreeDM.subst (CubeCat.wk J) (CubeCat.snd I CubeCat.one 0))
                  (CubeCat.snd J CubeCat.one 0)) = _
            refine (FreeDM.subst_inf _ _ _).trans ?_
            have hstep1 : FreeDM.subst (cubeLift σ) (FreeDM.subst (CubeCat.wk J) (CubeCat.snd I CubeCat.one 0)) = FreeDM.bot := by
              refine (FreeDM.subst_comp (cubeLift σ) (CubeCat.wk J) _).trans ?_
              change FreeDM.subst (cubeLift σ ≫ CubeCat.wk J) _ = _
              rw [cubeLift_wk σ]
              refine (FreeDM.subst_comp (CubeCat.wk K) σ _).symm.trans ?_
              rw [(Face.holds_eq0_iff _ _).mp h0]; exact FreeDM.ext fun _ => rfl
            rw [hstep1, FreeDM.bot_inf]; rfl
      refine (B.fam.restr_heq_of_eq hmap0 (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1).trans ?_
      refine (heq_of_eq (B.fam.restr_comp (CubeCat.wk K ≫ σ ≫ CubeCat.wk I) (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1)).trans ?_
      have haux : ∀ (f₁ f₂ : I ⟶ I) (_ : f₁ = f₂) (x₁ : B.fam.fiber f₁) (x₂ : B.fam.fiber f₂),
          HEq x₁ x₂ → HEq (B.fam.restr (CubeCat.wk K ≫ σ ≫ CubeCat.wk I) f₁ x₁)
            (B.fam.restr (CubeCat.wk K ≫ σ ≫ CubeCat.wk I) f₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      refine (haux _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _ b
        (ℓ.1.1.2.1.trans (heq_of_eq (B.fam.restr_id _ b)))).trans ?_
      refine (heq_of_eq (B.fam.restr_comp (CubeCat.wk K ≫ σ) (CubeCat.wk I) (𝟙 I) b)).trans ?_
      have hcast2 : ∀ (g' : J ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g') (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
          HEq (B.fam.restr (CubeCat.wk K ≫ σ) (CubeCat.wk I ≫ 𝟙 I) x)
            (B.fam.restr (CubeCat.wk K ≫ σ) g' (cast (congrArg B.fam.fiber hg') x)) := by rintro _ rfl _; rfl
      exact hcast2 _ (by simp only [Category.id_comp, Category.comp_id]) _
    · -- On `φ_ℓ`: `ℓ` is constant in its path variable!
      have hℓ' : ℓ.1.2.holds (σ ≫ CubeCat.wk I) := (Face.holds_subst_iff ℓ.1.2 (CubeCat.wk I) σ).mp hℓ
      let mK : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod K CubeCat.one :=
        CubeCat.pair (CubeCat.wk K) (dmToOne (FreeDM.inf
          (FreeDM.subst (CubeCat.wk K) (FreeDM.subst σ (CubeCat.snd I CubeCat.one 0)))
          (CubeCat.snd K CubeCat.one 0)))
      have hmap : cubeLift σ ≫ meetMap = mK ≫ cubeLift (σ ≫ CubeCat.wk I) := by
        apply CubeCat.prod_hom_ext
        · dsimp only [meetMap, mK, cubeLift, CubeCat.wk]
          rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.assoc]
          symm
          rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst]
        · dsimp only [meetMap, mK, cubeLift, CubeCat.wk, dmToOne]
          rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd]
          funext k; rcases k with ⟨k, hk⟩; match k, hk with
          | 0, _ =>
            change FreeDM.subst (cubeLift σ)
                (FreeDM.inf (FreeDM.subst (CubeCat.wk J) (CubeCat.snd I CubeCat.one 0))
                  (CubeCat.snd J CubeCat.one 0)) = _
            refine (FreeDM.subst_inf _ _ _).trans ?_
            have hstep1 : FreeDM.subst (cubeLift σ) (FreeDM.subst (CubeCat.wk J) (CubeCat.snd I CubeCat.one 0)) =
                FreeDM.subst (CubeCat.wk K) (FreeDM.subst σ (CubeCat.snd I CubeCat.one 0)) := by
              refine (FreeDM.subst_comp (cubeLift σ) (CubeCat.wk J) _).trans ?_
              change FreeDM.subst (cubeLift σ ≫ CubeCat.wk J) _ = _
              rw [cubeLift_wk σ]
              exact (FreeDM.subst_comp (CubeCat.wk K) σ _).symm
            have hsnd : FreeDM.subst (cubeLift σ) (CubeCat.snd J CubeCat.one 0) = CubeCat.snd K CubeCat.one 0 :=
              congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ σ) (CubeCat.snd K CubeCat.one)) 0
            rw [hstep1, hsnd]; rfl
      refine (B.fam.restr_heq_of_eq hmap (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1).trans ?_
      refine (heq_of_eq (B.fam.restr_comp mK (cubeLift (σ ≫ CubeCat.wk I)) (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1)).trans ?_
      have hconst := ℓ.2 (σ ≫ CubeCat.wk I) hℓ'
      have haux : ∀ (f₁ f₂ : CubeCat.prod K CubeCat.one ⟶ I) (_ : f₁ = f₂)
          (x₁ : B.fam.fiber f₁) (x₂ : B.fam.fiber f₂),
          HEq x₁ x₂ → HEq (B.fam.restr mK f₁ x₁) (B.fam.restr mK f₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      refine (haux _ _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc, Category.comp_id, Category.comp_id]) _ _ hconst).trans ?_
      refine (heq_of_eq (B.fam.restr_comp mK (CubeCat.wk K ≫ (σ ≫ CubeCat.wk I) ≫ 𝟙 I) (𝟙 I) b).symm).trans ?_
      have hwk_eq : mK ≫ CubeCat.wk K ≫ (σ ≫ CubeCat.wk I) ≫ 𝟙 I = (CubeCat.wk K ≫ σ) ≫ CubeCat.wk I := by
        dsimp only [mK, CubeCat.wk]
        rw [← Category.assoc, CubeCat.pair_fst, Category.comp_id, Category.assoc]
      refine (B.fam.restr_heq_of_eq hwk_eq (𝟙 I) b).trans ?_
      refine (heq_of_eq (B.fam.restr_comp (CubeCat.wk K ≫ σ) (CubeCat.wk I) (𝟙 I) b)).trans ?_
      have hcast2 : ∀ (g' : J ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g') (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
          HEq (B.fam.restr (CubeCat.wk K ≫ σ) (CubeCat.wk I ≫ 𝟙 I) x)
            (B.fam.restr (CubeCat.wk K ≫ σ) g' (cast (congrArg B.fam.fiber hg') x)) := by rintro _ rfl _; rfl
      exact hcast2 _ (by simp only [Category.id_comp, Category.comp_id]) _⟩

/-- At `i = 0`, `swanMeetSection B b ℓ` restricts to `swanReflElem B.fam b`! -/
theorem swanMeetSection_face0 {I : CubeCat} (B : FibFam.{v} I) (b : B.fam.fiber (𝟙 I))
    (ℓ : SwanIdElem B.fam b b (𝟙 I)) :
    HEq ((fibSwanIdFam (B.pull (CubeCat.wk I))
        (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
          (B.fam.restr (CubeCat.wk I) (𝟙 I) b))
        (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
          ℓ.1.1.1)).fam.restr (CubeCat.face0 I) (𝟙 _) (swanMeetSection B b ℓ))
      (swanReflElem B.fam b) := by
  let M := fibSwanIdFam (B.pull (CubeCat.wk I))
      (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
        (B.fam.restr (CubeCat.wk I) (𝟙 I) b))
      (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id])) ℓ.1.1.1)
  have hB : (B.pull (CubeCat.wk I)).pull (CubeCat.face0 I) = B := by
    rw [← FibFam.pull_comp, CubeCat.face0_wk, FibFam.pull_id]
  have ha0 : HEq ((B.pull (CubeCat.wk I)).fam.restr (CubeCat.face0 I) (𝟙 _)
      (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
        (B.fam.restr (CubeCat.wk I) (𝟙 I) b))) b := by
    dsimp only [FibFam.pull, HSFam.pull]
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
        (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
        HEq (B.fam.restr (CubeCat.face0 I) g' (cast (congrArg B.fam.fiber hg') x))
          (B.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) x) := by rintro _ rfl _; rfl
    refine (hcast _ (by simp only [Category.id_comp, Category.comp_id]) _).trans ?_
    refine (heq_of_eq (B.fam.restr_comp (CubeCat.face0 I) (CubeCat.wk I) (𝟙 I) b).symm).trans ?_
    exact (B.fam.restr_heq_of_eq (CubeCat.face0_wk I) (𝟙 I) b).trans (heq_of_eq (B.fam.restr_id _ b))
  have hc0 : HEq ((B.pull (CubeCat.wk I)).fam.restr (CubeCat.face0 I) (𝟙 _)
      (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id])) ℓ.1.1.1)) b := by
    dsimp only [FibFam.pull, HSFam.pull]
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
        (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
        HEq (B.fam.restr (CubeCat.face0 I) g' (cast (congrArg B.fam.fiber hg') x))
          (B.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) x) := by rintro _ rfl _; rfl
    exact (hcast _ (by simp only [Category.id_comp, Category.comp_id]) _).trans
      (ℓ.1.1.2.1.trans (heq_of_eq (B.fam.restr_id _ b)))
  have hpull_eq := fibSwanIdFam_pull (CubeCat.face0 I) (B.pull (CubeCat.wk I))
    (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
      (B.fam.restr (CubeCat.wk I) (𝟙 I) b))
    (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id])) ℓ.1.1.1)
  let s_cast : SwanIdElem ((B.pull (CubeCat.wk I)).pull (CubeCat.face0 I)).fam _ _ (𝟙 I) :=
    cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) hpull_eq)
      (M.fam.restr (CubeCat.face0 I) (𝟙 _) (swanMeetSection B b ℓ))
  refine (cast_heq (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) hpull_eq) _).symm.trans ?_
  have hsw : ∀ (X₁ X₂ : FibFam.{v} I) (_ : X₁ = X₂)
      (a₁ c₁ : X₁.fam.fiber (𝟙 I)) (a₂ c₂ : X₂.fam.fiber (𝟙 I))
      (_ : HEq a₁ a₂) (_ : HEq c₁ c₂)
      (s₁ : SwanIdElem X₁.fam a₁ c₁ (𝟙 I)) (s₂ : SwanIdElem X₂.fam a₂ c₂ (𝟙 I)),
      HEq s₁.1.1.1 s₂.1.1.1 → s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
    rintro _ _ rfl _ _ _ _ ha hc s₁ s₂ hp hφ
    cases eq_of_heq ha; cases eq_of_heq hc
    exact heq_of_eq (Subtype.ext (Prod.ext (Subtype.ext (eq_of_heq hp)) hφ))
  have hiff := (swanIdElem_pull_heq_iff (CubeCat.face0 I) (B.pull (CubeCat.wk I)).fam _ _ (𝟙 I)
    (M.fam.restr (CubeCat.face0 I) (𝟙 _) (swanMeetSection B b ℓ)) s_cast).mp (cast_heq _ _).symm
  refine hsw _ B hB _ _ b b ha0 hc0 s_cast (swanReflElem B.fam b) ?_ ?_
  · have hsub : ∀ {α β : Type v} {p : α → Prop} {q : β → Prop}
        (hα : α = β) (hpq : ∀ (a : α) (b : β), HEq a b → (p a ↔ q b))
        (x : Subtype p) (y : Subtype q), HEq x y → HEq x.1 y.1 := by
      rintro α _ p q rfl hpq ⟨a, ha⟩ ⟨b, hb⟩ hxy
      have hp : p = q := funext fun z => propext (hpq z z HEq.rfl)
      subst hp; cases eq_of_heq hxy; rfl
    have hpath_cast : HEq s_cast.1.1.1 ((M.fam.restr (CubeCat.face0 I) (𝟙 _) (swanMeetSection B b ℓ)).1.1.1) := by
      refine (hsub (congrArg B.fam.fiber (by simp only [Category.assoc, CubeCat.face0_wk, Category.comp_id]))
        ?_ _ _ hiff.1).symm
      intro x y hxy
      dsimp only [FibFam.pull, HSFam.pull]
      have hstep : ∀ (f : I ⟶ CubeCat.prod I CubeCat.one)
          (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ I) (hg : g₁ = g₂)
          (u : B.fam.fiber g₁) (v : B.fam.fiber g₂), HEq u v →
          HEq (B.fam.restr f g₁ u) (B.fam.restr f g₂ v) := by
        rintro _ _ _ rfl _ _ huv; cases eq_of_heq huv; rfl
      have hbase_eq : ∀ (z : (B.pull (CubeCat.wk I)).fam.fiber (𝟙 _)),
          HEq (B.fam.restr (𝟙 I ≫ CubeCat.face0 I) (𝟙 _ ≫ CubeCat.wk I) z)
              (B.fam.restr (𝟙 I) (CubeCat.face0 I ≫ CubeCat.wk I)
                (B.fam.restr (CubeCat.face0 I) (𝟙 _ ≫ CubeCat.wk I) z)) := fun z =>
        (heq_of_eq (B.fam.restr_comp (𝟙 I) (CubeCat.face0 I) (𝟙 _ ≫ CubeCat.wk I) z))
      exact ⟨fun ⟨h0, h1⟩ =>
        ⟨(hstep (CubeCat.face0 I) _ _ (by simp only [Category.assoc, Category.id_comp]) x y hxy).symm.trans
          (h0.trans (hbase_eq _)),
         (hstep (CubeCat.face1 I) _ _ (by simp only [Category.assoc, Category.id_comp]) x y hxy).symm.trans
          (h1.trans (hbase_eq _))⟩,
        fun ⟨h0, h1⟩ =>
        ⟨(hstep (CubeCat.face0 I) _ _ (by simp only [Category.assoc, Category.id_comp]) x y hxy).trans
          (h0.trans (hbase_eq _).symm),
         (hstep (CubeCat.face1 I) _ _ (by simp only [Category.assoc, Category.id_comp]) x y hxy).trans
          (h1.trans (hbase_eq _).symm)⟩⟩
    refine hpath_cast.trans ?_
    dsimp only [M, swanMeetSection, swanReflElem, fibSwanIdFam, pshSwanIdFam, pshPathFam, FibFam.pull, HSFam.pull]
    have hcast : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
        (hg : g₁ = g₂) (x : B.fam.fiber g₁),
        HEq (B.fam.restr (cubeLift (CubeCat.face0 I)) g₂ (cast (congrArg B.fam.fiber hg) x))
          (B.fam.restr (cubeLift (CubeCat.face0 I)) g₁ x) := by rintro _ _ rfl _; rfl
    refine (cast_heq _ _).trans ((hcast _ _ (by
      dsimp only [CubeCat.wk]; rw [Category.comp_id, Category.comp_id, CubeCat.pair_fst]) _).trans ?_)
    refine (heq_of_eq (B.fam.restr_comp (cubeLift (CubeCat.face0 I)) _ (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1).symm).trans ?_
    have hmap0 : cubeLift (CubeCat.face0 I) ≫
        CubeCat.pair (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I)
          (dmToOne (FreeDM.inf (FreeDM.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (CubeCat.snd I CubeCat.one 0))
            (CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one 0))) =
        CubeCat.wk I ≫ CubeCat.face0 I := by
      apply CubeCat.prod_hom_ext
      · dsimp only [cubeLift, CubeCat.wk, CubeCat.face0]
        rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst,
          Category.assoc, CubeCat.pair_fst]
      · dsimp only [cubeLift, CubeCat.wk, CubeCat.face0, dmToOne]
        rw [Category.assoc, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]; funext k
        rcases k with ⟨k, hk⟩; match k, hk with
        | 0, _ =>
          change FreeDM.subst (cubeLift (CubeCat.face0 I))
              (FreeDM.inf (FreeDM.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (CubeCat.snd I CubeCat.one 0))
                (CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one 0)) = _
          refine (FreeDM.subst_inf _ _ _).trans ?_
          have h0 : FreeDM.subst (CubeCat.face0 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.bot :=
            congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0
          have hstep1 : FreeDM.subst (cubeLift (CubeCat.face0 I))
              (FreeDM.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (CubeCat.snd I CubeCat.one 0)) = FreeDM.bot := by
            refine (FreeDM.subst_comp (cubeLift (CubeCat.face0 I)) (CubeCat.wk (CubeCat.prod I CubeCat.one)) _).trans ?_
            change FreeDM.subst (cubeLift (CubeCat.face0 I) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) _ = _
            rw [cubeLift_wk (CubeCat.face0 I)]
            refine (FreeDM.subst_comp (CubeCat.wk I) (CubeCat.face0 I) _).symm.trans ?_
            rw [h0]; exact FreeDM.ext fun _ => rfl
          rw [hstep1, FreeDM.bot_inf]; rfl
    refine (B.fam.restr_heq_of_eq hmap0 (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1).trans ?_
    refine (heq_of_eq (B.fam.restr_comp (CubeCat.wk I) (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1)).trans ?_
    have haux : ∀ (f₁ f₂ : I ⟶ I) (_ : f₁ = f₂) (x₁ : B.fam.fiber f₁) (x₂ : B.fam.fiber f₂),
        HEq x₁ x₂ → HEq (B.fam.restr (CubeCat.wk I) f₁ x₁) (B.fam.restr (CubeCat.wk I) f₂ x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact haux _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _ b
      (ℓ.1.1.2.1.trans (heq_of_eq (B.fam.restr_id _ b)))
  · rw [← hiff.2]
    dsimp only [M, swanMeetSection, swanReflElem, fibSwanIdFam, pshSwanIdFam, FibFam.pull, HSFam.pull]
    ext ρ
    have h0 : FreeDM.subst (CubeCat.face0 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.bot :=
      congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0
    have hev : K3.eval (CubeCat.snd I CubeCat.one 0) (fun i => K3.eval (CubeCat.face0 I i) ρ) = K3.bot :=
      (K3.eval_subst (CubeCat.face0 I) (CubeCat.snd I CubeCat.one 0) ρ).symm.trans (by rw [h0, K3.eval_bot])
    simp only [Face.subst, Face.or, Face.eq0, Face.top, hev, decide_true, Bool.true_or]

end OpenBoxCombinators

end

end Cubical
