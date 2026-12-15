import HoTTLeanTest.cubical_pi1
import HoTTLean.Cubical.CubicalUnivalenceBridge
import HoTTLean.Cubical.CubicalUaBeta
import HoTTLean.Cubical.CubicalHITsBridge
import HoTTLean.Cubical.CubicalS1ElimBridge
import HoTTLean.Cubical.CubicalS1RecLoopBridge
import HoTTLean.Cubical.CubicalS1IndBridge
import HoTTLean.Model.Unstructured.Interpretation

/-!
# End-to-End Compilation of Synthetic `π₁(S¹) ≃ ℤ` into `Cubical.cubicalUHomSeq`

Establishes **11-axiom joint soundness** (`cubicalPi1Interp_wf_all`) of
`{funext₀₀, ua₀, ua₀_beta, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base, S1.rec₁_loop, S1.ind₀, S1.ind₀_base}`
simultaneously in the 4-level cubical sets model `Cubical.cubicalUHomSeq`, and compiles
the synthetic theorem `CubicalPi1S1.pi1_S1_equiv_ZInt` (`π₁(S¹) ≃ ℤ`) end-to-end into
a semantic morphism `cubical_pi1_S1_equiv_ZInt` in `cSet.{4}`.

Zero `sorry`, zero new custom axioms.
-/

noncomputable section

namespace CubicalPi1S1

/-! ## 11-Axiom Joint Soundness & End-to-End Compilation into `Cubical.cubicalUHomSeq` -/

section Semantics

open SynthLean CategoryTheory MonoidalCategory
open Model Model.UnstructuredUniverse Interpretation
open Cubical

private abbrev axEnv {E : Axioms Lean.Name} (_ : CheckedAx E) : Axioms Lean.Name := E
private abbrev defEnv {E : Axioms Lean.Name} (_ : CheckedDef E) : Axioms Lean.Name := E

/-- Replace the type annotation stored inside `.ax c A` nodes (which `Interpretation.ofType`
    and `Interpretation.ofTerm` ignore, reading only `c` and `l`). -/
private def mapAxTp {χ : Type*} (f : χ → Expr χ → Expr χ) : Expr χ → Expr χ
  | .ax c A => .ax c (f c A)
  | .bvar i => .bvar i
  | .lam i l A t => .lam i l (mapAxTp f A) (mapAxTp f t)
  | .app i B g a => .app i (mapAxTp f B) (mapAxTp f g) (mapAxTp f a)
  | .pair i l B t u => .pair i l (mapAxTp f B) (mapAxTp f t) (mapAxTp f u)
  | .fst i l A B p => .fst i l (mapAxTp f A) (mapAxTp f B) (mapAxTp f p)
  | .snd i l A B p => .snd i l (mapAxTp f A) (mapAxTp f B) (mapAxTp f p)
  | .refl t => .refl (mapAxTp f t)
  | .idRec i t M r u h =>
      .idRec i (mapAxTp f t) (mapAxTp f M) (mapAxTp f r) (mapAxTp f u) (mapAxTp f h)
  | .code A => .code (mapAxTp f A)
  | .emptyRec M e => .emptyRec (mapAxTp f M) (mapAxTp f e)
  | .star => .star
  | .unitRec M u t => .unitRec (mapAxTp f M) (mapAxTp f u) (mapAxTp f t)
  | .btrue => .btrue
  | .bfalse => .bfalse
  | .boolRec M t f' b => .boolRec (mapAxTp f M) (mapAxTp f t) (mapAxTp f f') (mapAxTp f b)
  | .zero => .zero
  | .succ n => .succ (mapAxTp f n)
  | .natRec M z s n => .natRec (mapAxTp f M) (mapAxTp f z) (mapAxTp f s) (mapAxTp f n)
  | .pi i l A B => .pi i l (mapAxTp f A) (mapAxTp f B)
  | .sigma i l A B => .sigma i l (mapAxTp f A) (mapAxTp f B)
  | .Id A t u => .Id (mapAxTp f A) (mapAxTp f t) (mapAxTp f u)
  | .univ l => .univ l
  | .el a => .el (mapAxTp f a)
  | .empty => .empty
  | .unit => .unit
  | .bool => .bool
  | .nat => .nat

private theorem ofType_ofTerm_mapAxTp {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    (f : χ → Expr χ → Expr χ) (e : Expr χ) :
    (∀ Γ l hl, I.ofType Γ l (mapAxTp f e) hl = I.ofType Γ l e hl) ∧
    (∀ Γ l hl, I.ofTerm Γ l (mapAxTp f e) hl = I.ofTerm Γ l e hl) := by
  induction e with
  | ax c A => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | bvar i => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | univ l => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | empty => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | unit => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | star => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | bool => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | btrue => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | bfalse => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | nat => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | el a ih =>
    refine ⟨fun Γ l hl => ?_, fun _ _ _ => rfl⟩
    simp only [mapAxTp, Interpretation.ofType, ih.2]
  | code A ih =>
    refine ⟨fun _ _ _ => rfl, fun Γ l hl => ?_⟩
    simp only [mapAxTp, Interpretation.ofTerm, ih.1]
  | refl t ih =>
    refine ⟨fun _ _ _ => rfl, fun Γ l hl => ?_⟩
    simp only [mapAxTp, Interpretation.ofTerm, ih.2]
  | succ n ih =>
    refine ⟨fun _ _ _ => rfl, fun Γ l hl => ?_⟩
    simp only [mapAxTp, Interpretation.ofTerm, ih.2]
  | pi i l A B ihA ihB =>
    refine ⟨fun Γ l' hl => ?_, fun _ _ _ => rfl⟩
    simp only [mapAxTp, Interpretation.ofType, ihA.1, ihB.1]
  | sigma i l A B ihA ihB =>
    refine ⟨fun Γ l' hl => ?_, fun _ _ _ => rfl⟩
    simp only [mapAxTp, Interpretation.ofType, ihA.1, ihB.1]
  | Id A t u ihA iht ihu =>
    refine ⟨fun Γ l hl => ?_, fun _ _ _ => rfl⟩
    simp only [mapAxTp, Interpretation.ofType, ihA.1, iht.2, ihu.2]
  | lam i l A t ihA iht =>
    refine ⟨fun _ _ _ => rfl, fun Γ l' hl => ?_⟩
    simp only [mapAxTp, Interpretation.ofTerm, ihA.1, iht.2]
  | app i B g a ihB ihg iha =>
    refine ⟨fun _ _ _ => rfl, fun Γ l hl => ?_⟩
    simp only [mapAxTp, Interpretation.ofTerm, ihB.1, ihg.2, iha.2]
  | pair i l B t u ihB iht ihu =>
    refine ⟨fun _ _ _ => rfl, fun Γ l' hl => ?_⟩
    simp only [mapAxTp, Interpretation.ofTerm, ihB.1, iht.2, ihu.2]
  | fst i l A B p ihA ihB ihp =>
    refine ⟨fun _ _ _ => rfl, fun Γ l' hl => ?_⟩
    simp only [mapAxTp, Interpretation.ofTerm, ihA.1, ihB.1, ihp.2]
  | snd i l A B p ihA ihB ihp =>
    refine ⟨fun _ _ _ => rfl, fun Γ l' hl => ?_⟩
    simp only [mapAxTp, Interpretation.ofTerm, ihA.1, ihB.1, ihp.2]
  | idRec i t M r u h iht ihM ihr ihu ihh =>
    refine ⟨fun _ _ _ => rfl, fun Γ l hl => ?_⟩
    simp only [mapAxTp, Interpretation.ofTerm, iht.2, ihM.1, ihr.2, ihu.2, ihh.2]
  | emptyRec M e ihM ihe =>
    refine ⟨fun _ _ _ => rfl, fun Γ l hl => ?_⟩
    simp only [mapAxTp, Interpretation.ofTerm, ihM.1, ihe.2]
  | unitRec M u t ihM ihu iht =>
    refine ⟨fun _ _ _ => rfl, fun Γ l hl => ?_⟩
    simp only [mapAxTp, Interpretation.ofTerm, ihM.1, ihu.2, iht.2]
  | boolRec M t f' b ihM iht ihf ihb =>
    refine ⟨fun _ _ _ => rfl, fun Γ l hl => ?_⟩
    simp only [mapAxTp, Interpretation.ofTerm, ihM.1, iht.2, ihf.2, ihb.2]
  | natRec M z s n ihM ihz ihs ihn =>
    refine ⟨fun _ _ _ => rfl, fun Γ l hl => ?_⟩
    simp only [mapAxTp, Interpretation.ofTerm, ihM.1, ihz.2, ihs.2, ihn.2]

/-- Map each axiom name in `cubical_pi1` to its exact elaborated `CheckedAx.tp`. -/
private noncomputable def fixAxTp (c : Lean.Name) (A : Expr Lean.Name) : Expr Lean.Name :=
  if c == ``funext₀₀ then funext₀₀.tp
  else if c == ``ua₀ then ua₀.tp
  else if c == ``ua₀_beta then ua₀_beta.tp
  else if c == ``S1 then S1.tp
  else if c == ``S1.base then S1.base.tp
  else if c == ``S1.loop then S1.loop.tp
  else if c == ``S1.rec₁ then S1.rec₁.tp
  else if c == ``S1.rec₁_base then S1.rec₁_base.tp
  else if c == ``S1.rec₁_loop then S1.rec₁_loop.tp
  else if c == ``S1.ind₀ then S1.ind₀.tp
  else if c == ``S1.ind₀_base then S1.ind₀_base.tp
  else A

/-- Interpretation into `Cubical.cubicalUHomSeq` simultaneously validating all 11 axioms:
    `{funext₀₀, ua₀, ua₀_beta, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base, S1.rec₁_loop, S1.ind₀, S1.ind₀_base}`. -/
def cubicalPi1Interp : Interpretation Lean.Name cubicalUHomSeq where
  ax := fun c l _ =>
    match c, l with
    | ``funext₀₀, 1 => some cubicalFunextWitness
    | ``ua₀, 1 => some cubicalUaWitness
    | ``ua₀_beta, 1 => some cubicalUaBetaWitness
    | ``S1, 1 => some cubicalS1Code
    | ``S1.base, 0 => some cubicalS1BaseWitness
    | ``S1.loop, 0 => some cubicalS1LoopWitness
    | ``S1.rec₁, 2 => some CubicalS1RecCtx.rec₁Witness
    | ``S1.rec₁_base, 2 => some CubicalS1RecCtx.rec₁BaseWitness
    | ``S1.rec₁_loop, 2 => some CubicalS1RecLoopCtx.rec₁LoopWitness
    | ``S1.ind₀, 1 => some CubicalS1IndCtx.ind₀Witness
    | ``S1.ind₀_base, 1 => some CubicalS1IndCtx.ind₀BaseWitness
    | _, _ => none

open Lean Elab Term Qq SynthLean in
local elab "prove_ax_tp_eq" axStx:term:max wfStx:term:max eTargetStx:term:max : term => do
  let ax ← elabTerm axStx none
  let axTy : Q(Type) ← Meta.whnf (← Meta.inferType ax)
  let ~q(@CheckedAx Lean.Name $E) := axTy | throwError "expected CheckedAx Lean.Name, got {axTy}"
  let wfE : Q(Axioms.Wf $E) ← elabTerm wfStx (some q(Axioms.Wf $E))
  let lExpr : Q(Nat) ← Meta.withTransparency .all <| Meta.reduce (← Meta.mkAppM ``CheckedAx.l #[ax])
  let tp : Q(Expr Lean.Name) ← Meta.mkAppM ``CheckedAx.tp #[ax]
  let v1 : Q(Val Lean.Name) ← Meta.whnf (← Meta.mkAppM ``CheckedAx.nfTp #[ax])
  let t1 : Q(ValEqTp $E [] $lExpr $v1 $tp) ← Meta.mkAppM ``CheckedAx.wf_nfTp #[ax]
  let e2orig : Q(Expr Lean.Name) ← elabTerm eTargetStx (some q(Expr Lean.Name))
  let e2nf : Q(Expr Lean.Name) ← Meta.withTransparency .all <| Meta.reduce e2orig
  let wf2 ← (checkTp (E := E) wfE q([]) lExpr e2nf).run' {}
  let ⟨v2, t2⟩ ← (evalTp q([]) e2nf).run' {}
  let eq ← (equateTp q(0) v1 v2).run' {}
  let t2' : Q(ValEqTp $E [] $lExpr $v2 (Expr.subst Expr.bvar $e2nf)) :=
    q($t2 (E := $E) (Γ := []) (l := $lExpr)
      (EnvEqSb.nil (σ := Expr.bvar) WfCtx.nil) ($wf2 TpEnvEqCtx.nil))
  let res : Q(EqTp $E [] $lExpr $tp (Expr.subst Expr.bvar $e2nf)) :=
    q($eq (E := $E) (Γ := []) (l := $lExpr)
      (T := $tp) (U := Expr.subst Expr.bvar $e2nf) rfl $t1 $t2')
  let res' : Q(EqTp $E [] $lExpr $tp $e2nf) :=
    q(Eq.mp (congrArg (fun U => EqTp $E [] $lExpr $tp U)
      (congrFun (SynthLean.Expr.subst_bvar Lean.Name) $e2nf)) $res)
  let goal : Q(Prop) := q(EqTp $E [] $lExpr $tp $e2orig)
  return mkApp2 (mkConst ``id [Level.zero]) goal res'

private lemma axioms_snoc_eq_some {E : Axioms Lean.Name} {l : Nat} {c₀ : Lean.Name}
    {T : SynthLean.Expr Lean.Name} {hl : l ≤ univMax} {hcl : T.isClosed 0 = true}
    {c : Lean.Name} {Al} (h : E.snoc l c₀ T hl hcl c = some Al) :
    (c = c₀ ∧ Al.1 = (T, l)) ∨ E c = some Al := by
  simp only [Axioms.snoc] at h
  by_cases hc : c = c₀
  · simp only [hc, ↓reduceIte] at h; cases h; exact Or.inl ⟨hc, rfl⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr h

private lemma wf_env_ua_beta : (axEnv ua₀_beta).Wf :=
  ua₀.wf_snocAxioms (Axioms.empty_wf Lean.Name)

private lemma wf_env_S1_base : (axEnv S1.base).Wf :=
  S1.wf_snocAxioms (Axioms.empty_wf Lean.Name)

private lemma wf_env_S1_loop : (axEnv S1.loop).Wf :=
  S1.base.wf_snocAxioms wf_env_S1_base

private lemma wf_env_S1_rec1_base : (axEnv S1.rec₁_base).Wf := by
  intro c Al eq
  obtain ⟨⟨T, l⟩, _⟩ := Al
  have h1 : S1.name ≠ S1.base.name := by decide
  have h2 : S1.name ≠ S1.rec₁.name := by decide
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S1.base.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h2]
      · cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S1.rec₁.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h2]
      · cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S1.wf_tp.of_axioms_le (Axioms.empty_le _)
  cases eq

private lemma wf_env_S1_rec1_loop : (axEnv S1.rec₁_loop).Wf := by
  intro c Al eq
  obtain ⟨⟨T, l⟩, _⟩ := Al
  have h1 : S1.name ≠ S1.rec₁_base.name := by decide
  have h2 : S1.name ≠ S1.loop.name := by decide
  have h3 : S1.name ≠ S1.base.name := by decide
  have h4 : S1.name ≠ S1.rec₁.name := by decide
  have h5 : S1.base.name ≠ S1.rec₁_base.name := by decide
  have h6 : S1.base.name ≠ S1.loop.name := by decide
  have h7 : S1.rec₁.name ≠ S1.rec₁_base.name := by decide
  have h8 : S1.rec₁.name ≠ S1.loop.name := by decide
  have h9 : S1.rec₁.name ≠ S1.base.name := by decide
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S1.rec₁_base.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h5, h6]
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h7, h8, h9]
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h2, h3, h4]
      cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S1.loop.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h5, h6]
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h2, h3, h4]
      cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S1.base.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h2, h3, h4]
      cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S1.rec₁.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h2, h3, h4]
      cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S1.wf_tp.of_axioms_le (Axioms.empty_le _)
  cases eq

private lemma wf_env_S1_ind0 : (axEnv S1.ind₀).Wf :=
  S1.loop.wf_snocAxioms wf_env_S1_loop

private lemma wf_env_S1_ind0_base : (axEnv S1.ind₀_base).Wf :=
  S1.ind₀.wf_snocAxioms wf_env_S1_ind0

theorem funext₀₀_tp_eq_nf :
    axEnv funext₀₀ ∣ [] ⊢[1] funext₀₀.tp ≡ cubicalFunextExpr Lean.Name :=
  prove_ax_tp_eq funext₀₀ (Axioms.empty_wf Lean.Name) (cubicalFunextExpr Lean.Name)

theorem ua₀_tp_eq_nf :
    axEnv ua₀ ∣ [] ⊢[1] ua₀.tp ≡ cubicalUaExpr Lean.Name :=
  prove_ax_tp_eq ua₀ (Axioms.empty_wf Lean.Name) (cubicalUaExpr Lean.Name)

theorem ua₀_beta_tp_eq_nf :
    axEnv ua₀_beta ∣ [] ⊢[1] ua₀_beta.tp ≡ mapAxTp fixAxTp (cubicalUaBetaExpr ``ua₀) :=
  prove_ax_tp_eq ua₀_beta wf_env_ua_beta (mapAxTp fixAxTp (cubicalUaBetaExpr ``ua₀))

theorem S1_tp_eq_nf :
    axEnv S1 ∣ [] ⊢[1] S1.tp ≡ cubicalS1Expr Lean.Name :=
  prove_ax_tp_eq S1 (Axioms.empty_wf Lean.Name) (cubicalS1Expr Lean.Name)

theorem S1_base_tp_eq_nf :
    axEnv S1.base ∣ [] ⊢[0] S1.base.tp ≡ mapAxTp fixAxTp (cubicalS1BaseExpr ``S1) :=
  prove_ax_tp_eq S1.base wf_env_S1_base (mapAxTp fixAxTp (cubicalS1BaseExpr ``S1))

theorem S1_loop_tp_eq_nf :
    axEnv S1.loop ∣ [] ⊢[0] S1.loop.tp ≡ mapAxTp fixAxTp (cubicalS1LoopExpr ``S1 ``S1.base) :=
  prove_ax_tp_eq S1.loop wf_env_S1_loop (mapAxTp fixAxTp (cubicalS1LoopExpr ``S1 ``S1.base))

theorem S1_rec₁_tp_eq_nf :
    axEnv S1.rec₁ ∣ [] ⊢[2] S1.rec₁.tp ≡ mapAxTp fixAxTp (cubicalS1RecExpr 1 ``S1) :=
  prove_ax_tp_eq S1.rec₁ wf_env_S1_base (mapAxTp fixAxTp (cubicalS1RecExpr 1 ``S1))

theorem S1_rec₁_base_tp_eq_nf :
    axEnv S1.rec₁_base ∣ [] ⊢[2] S1.rec₁_base.tp ≡
      mapAxTp fixAxTp (cubicalS1Rec₁BaseExpr ``S1 ``S1.base ``S1.rec₁) :=
  prove_ax_tp_eq S1.rec₁_base wf_env_S1_rec1_base
    (mapAxTp fixAxTp (cubicalS1Rec₁BaseExpr ``S1 ``S1.base ``S1.rec₁))

set_option maxHeartbeats 1000000 in
theorem S1_rec₁_loop_tp_eq_nf :
    axEnv S1.rec₁_loop ∣ [] ⊢[2] S1.rec₁_loop.tp ≡
      mapAxTp fixAxTp (cubicalS1Rec₁LoopExpr ``S1 ``S1.base ``S1.loop ``S1.rec₁ ``S1.rec₁_base) :=
  prove_ax_tp_eq S1.rec₁_loop wf_env_S1_rec1_loop
    (mapAxTp fixAxTp (cubicalS1Rec₁LoopExpr ``S1 ``S1.base ``S1.loop ``S1.rec₁ ``S1.rec₁_base))

theorem S1_ind₀_tp_eq_nf :
    axEnv S1.ind₀ ∣ [] ⊢[1] S1.ind₀.tp ≡
      mapAxTp fixAxTp (cubicalS1Ind₀Expr ``S1 ``S1.base ``S1.loop) :=
  prove_ax_tp_eq S1.ind₀ wf_env_S1_ind0
    (mapAxTp fixAxTp (cubicalS1Ind₀Expr ``S1 ``S1.base ``S1.loop))

set_option maxHeartbeats 1000000 in
theorem S1_ind₀_base_tp_eq_nf :
    axEnv S1.ind₀_base ∣ [] ⊢[1] S1.ind₀_base.tp ≡
      mapAxTp fixAxTp (cubicalS1Ind₀BaseExpr ``S1 ``S1.base ``S1.loop ``S1.ind₀) :=
  prove_ax_tp_eq S1.ind₀_base wf_env_S1_ind0_base
    (mapAxTp fixAxTp (cubicalS1Ind₀BaseExpr ``S1 ``S1.base ``S1.loop ``S1.ind₀))

private lemma cubicalPi1Interp_mem_of_eqTp {E : Axioms Lean.Name}
    (hE : cubicalPi1Interp.Wf E)
    {l : Nat} {hl : l < cubicalUHomSeq.length + 1}
    {T₁ T₂ : SynthLean.Expr Lean.Name} (heq : E ∣ [] ⊢[l] T₁ ≡ T₂)
    {sT : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[l].Ty}
    (hmem : sT ∈ cubicalPi1Interp.ofType cubicalUHomSeq.nilCObj l T₂ hl) :
    sT ∈ cubicalPi1Interp.ofType cubicalUHomSeq.nilCObj l T₁ hl := by
  have : Fact (cubicalPi1Interp.Wf E) := ⟨hE⟩
  have h1 : cubicalPi1Interp.interpTy heq.wf_left =
      cubicalPi1Interp.interpTy heq.wf_right :=
    cubicalPi1Interp.interpTy_eq heq
  have h2 : cubicalPi1Interp.interpTy heq.wf_right = sT :=
    Part.mem_unique (cubicalPi1Interp.interpTy_mem heq.wf_right) hmem
  exact (h1.trans h2) ▸ cubicalPi1Interp.interpTy_mem heq.wf_left

private lemma cubicalPi1Interp_mem_of_eqTp_map {E : Axioms Lean.Name}
    (hE : cubicalPi1Interp.Wf E)
    {l : Nat} {hl : l < cubicalUHomSeq.length + 1}
    {T₁ T₂ : SynthLean.Expr Lean.Name} (heq : E ∣ [] ⊢[l] T₁ ≡ mapAxTp fixAxTp T₂)
    {sT : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[l].Ty}
    (hmem : sT ∈ cubicalPi1Interp.ofType cubicalUHomSeq.nilCObj l T₂ hl) :
    sT ∈ cubicalPi1Interp.ofType cubicalUHomSeq.nilCObj l T₁ hl :=
  cubicalPi1Interp_mem_of_eqTp hE heq
    (((ofType_ofTerm_mapAxTp cubicalPi1Interp fixAxTp T₂).1 cubicalUHomSeq.nilCObj l hl).symm ▸ hmem)

private theorem cubicalPi1Interp_wf_empty : cubicalPi1Interp.Wf (Axioms.empty Lean.Name) :=
  ⟨by simp [Axioms.empty]⟩

private lemma cubical_univ0_mem :
    (cubicalUHomSeq.homSucc 0 (by decide)).wkU cubicalUHomSeq.nilCObj.1 ∈
      cubicalPi1Interp.ofType cubicalUHomSeq.nilCObj 1 (.univ 0) :=
  cubicalPi1Interp.mem_ofType_univ.2 ⟨rfl, rfl⟩

/-- **11-Axiom Joint Soundness**: `cubicalPi1Interp` is well-formed on any axiom environment
    containing a subset of `{funext₀₀, ua₀, ua₀_beta, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base, S1.rec₁_loop, S1.ind₀, S1.ind₀_base}`! -/
theorem cubicalPi1Interp_wf_of_mem {E : Axioms Lean.Name}
    (hE : ∀ c Al, E c = some Al →
      (c = ``funext₀₀ ∧ Al.1 = (funext₀₀.tp, 1)) ∨
      (c = ``ua₀ ∧ Al.1 = (ua₀.tp, 1)) ∨
      (c = ``ua₀_beta ∧ Al.1 = (ua₀_beta.tp, 1)) ∨
      (c = ``S1 ∧ Al.1 = (S1.tp, 1)) ∨
      (c = ``S1.base ∧ Al.1 = (S1.base.tp, 0)) ∨
      (c = ``S1.loop ∧ Al.1 = (S1.loop.tp, 0)) ∨
      (c = ``S1.rec₁ ∧ Al.1 = (S1.rec₁.tp, 2)) ∨
      (c = ``S1.rec₁_base ∧ Al.1 = (S1.rec₁_base.tp, 2)) ∨
      (c = ``S1.rec₁_loop ∧ Al.1 = (S1.rec₁_loop.tp, 2)) ∨
      (c = ``S1.ind₀ ∧ Al.1 = (S1.ind₀.tp, 1)) ∨
      (c = ``S1.ind₀_base ∧ Al.1 = (S1.ind₀_base.tp, 1))) :
    cubicalPi1Interp.Wf E := by
  have hwf_ua : cubicalPi1Interp.Wf (axEnv ua₀_beta) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalPi1Interp_mem_of_eqTp cubicalPi1Interp_wf_empty ua₀_tp_eq_nf
        (cubicalUaT₀_mem_ofType cubicalPi1Interp)
      exact ⟨cubicalUaWitness, rfl, CubicalUaCtx.T₀, hT, cubicalUaWitness_tp⟩
    · cases h
  have hwf_S1 : cubicalPi1Interp.Wf (axEnv S1.base) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalPi1Interp_mem_of_eqTp cubicalPi1Interp_wf_empty S1_tp_eq_nf cubical_univ0_mem
      exact ⟨cubicalS1Code, rfl, (cubicalUHomSeq.homSucc 0 (by decide)).wkU _, hT, cubicalS1Code_tp⟩
    · cases h
  have hwf_base : cubicalPi1Interp.Wf (axEnv S1.loop) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_S1 S1_base_tp_eq_nf
        (cubicalS1Base_mem_ofType cubicalPi1Interp rfl)
      exact ⟨cubicalS1BaseWitness, rfl, cubicalS1Ty.{4} _, hT, cubicalS1BaseWitness_tp⟩
    · exact hwf_S1.1 h
  have hwf_rec1_base : cubicalPi1Interp.Wf (axEnv S1.rec₁_base) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_S1 S1_base_tp_eq_nf
        (cubicalS1Base_mem_ofType cubicalPi1Interp rfl)
      exact ⟨cubicalS1BaseWitness, rfl, cubicalS1Ty.{4} _, hT, cubicalS1BaseWitness_tp⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_S1 S1_rec₁_tp_eq_nf
        (cubicalS1Rec₁_mem_ofType cubicalPi1Interp rfl)
      exact ⟨CubicalS1RecCtx.rec₁Witness, rfl, CubicalS1RecCtx.T₀₁, hT, CubicalS1RecCtx.rec₁Witness_tp⟩
    · exact hwf_S1.1 h
  have hwf_rec1_loop : cubicalPi1Interp.Wf (axEnv S1.rec₁_loop) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_rec1_base S1_rec₁_base_tp_eq_nf
        (cubicalS1Rec₁Base_mem_ofType cubicalPi1Interp rfl rfl rfl)
      exact ⟨CubicalS1RecCtx.rec₁BaseWitness, rfl, CubicalS1RecCtx.BaseT₀₁, hT, CubicalS1RecCtx.rec₁BaseWitness_tp⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_base S1_loop_tp_eq_nf
        (cubicalS1Loop_mem_ofType cubicalPi1Interp rfl rfl)
      exact ⟨cubicalS1LoopWitness, rfl, _, hT, cubicalS1LoopWitness_tp⟩
    · exact hwf_rec1_base.1 h
  have hwf_ind0 : cubicalPi1Interp.Wf (axEnv S1.ind₀) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_base S1_loop_tp_eq_nf
        (cubicalS1Loop_mem_ofType cubicalPi1Interp rfl rfl)
      exact ⟨cubicalS1LoopWitness, rfl, _, hT, cubicalS1LoopWitness_tp⟩
    · exact hwf_base.1 h
  have hwf_ind0_base : cubicalPi1Interp.Wf (axEnv S1.ind₀_base) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_ind0 S1_ind₀_tp_eq_nf
        (cubicalS1Ind₀_mem_ofType cubicalPi1Interp rfl rfl rfl)
      exact ⟨CubicalS1IndCtx.ind₀Witness, rfl, CubicalS1IndCtx.IndT₀, hT, CubicalS1IndCtx.ind₀Witness_tp⟩
    · exact hwf_ind0.1 h
  refine ⟨fun c Al h => ?_⟩
  rcases Al with ⟨⟨A, l⟩, _, _⟩
  rcases hE c _ h with
    ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ |
    ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩
  · cases hAl
    have hT := cubicalPi1Interp_mem_of_eqTp cubicalPi1Interp_wf_empty funext₀₀_tp_eq_nf
      (cubicalFunextT₀_mem_ofType cubicalPi1Interp)
    exact ⟨cubicalFunextWitness, rfl, CubicalFunextCtx.T₀, hT, cubicalFunextWitness_tp⟩
  · cases hAl
    have hT := cubicalPi1Interp_mem_of_eqTp cubicalPi1Interp_wf_empty ua₀_tp_eq_nf
      (cubicalUaT₀_mem_ofType cubicalPi1Interp)
    exact ⟨cubicalUaWitness, rfl, CubicalUaCtx.T₀, hT, cubicalUaWitness_tp⟩
  · cases hAl
    have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_ua ua₀_beta_tp_eq_nf
      (cubicalUaBetaT₀_mem_ofType cubicalPi1Interp ``ua₀ rfl)
    exact ⟨cubicalUaBetaWitness, rfl, CubicalUaBetaCtx.T₀, hT, cubicalUaBetaWitness_tp⟩
  · cases hAl
    have hT := cubicalPi1Interp_mem_of_eqTp cubicalPi1Interp_wf_empty S1_tp_eq_nf cubical_univ0_mem
    exact ⟨cubicalS1Code, rfl, (cubicalUHomSeq.homSucc 0 (by decide)).wkU _, hT, cubicalS1Code_tp⟩
  · cases hAl
    have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_S1 S1_base_tp_eq_nf
      (cubicalS1Base_mem_ofType cubicalPi1Interp rfl)
    exact ⟨cubicalS1BaseWitness, rfl, cubicalS1Ty.{4} _, hT, cubicalS1BaseWitness_tp⟩
  · cases hAl
    have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_base S1_loop_tp_eq_nf
      (cubicalS1Loop_mem_ofType cubicalPi1Interp rfl rfl)
    exact ⟨cubicalS1LoopWitness, rfl, _, hT, cubicalS1LoopWitness_tp⟩
  · cases hAl
    have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_S1 S1_rec₁_tp_eq_nf
      (cubicalS1Rec₁_mem_ofType cubicalPi1Interp rfl)
    exact ⟨CubicalS1RecCtx.rec₁Witness, rfl, CubicalS1RecCtx.T₀₁, hT, CubicalS1RecCtx.rec₁Witness_tp⟩
  · cases hAl
    have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_rec1_base S1_rec₁_base_tp_eq_nf
      (cubicalS1Rec₁Base_mem_ofType cubicalPi1Interp rfl rfl rfl)
    exact ⟨CubicalS1RecCtx.rec₁BaseWitness, rfl, CubicalS1RecCtx.BaseT₀₁, hT, CubicalS1RecCtx.rec₁BaseWitness_tp⟩
  · cases hAl
    have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_rec1_loop S1_rec₁_loop_tp_eq_nf
      (cubicalS1Rec₁Loop_mem_ofType cubicalPi1Interp rfl rfl rfl rfl rfl)
    exact ⟨CubicalS1RecLoopCtx.rec₁LoopWitness, rfl, CubicalS1RecLoopCtx.LoopT₀₁, hT, CubicalS1RecLoopCtx.rec₁LoopWitness_tp⟩
  · cases hAl
    have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_ind0 S1_ind₀_tp_eq_nf
      (cubicalS1Ind₀_mem_ofType cubicalPi1Interp rfl rfl rfl)
    exact ⟨CubicalS1IndCtx.ind₀Witness, rfl, CubicalS1IndCtx.IndT₀, hT, CubicalS1IndCtx.ind₀Witness_tp⟩
  · cases hAl
    have hT := cubicalPi1Interp_mem_of_eqTp_map hwf_ind0_base S1_ind₀_base_tp_eq_nf
      (cubicalS1Ind₀Base_mem_ofType cubicalPi1Interp rfl rfl rfl rfl)
    exact ⟨CubicalS1IndCtx.ind₀BaseWitness, rfl, CubicalS1IndCtx.IndBaseT₀, hT, CubicalS1IndCtx.ind₀BaseWitness_tp⟩

/-- Joint 11-axiom environment of `pi1_S1_equiv_ZInt`, containing all 11 axioms of `cubical_pi1`:
    `{funext₀₀, ua₀, ua₀_beta, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base, S1.rec₁_loop, S1.ind₀, S1.ind₀_base}`. -/
abbrev cubicalPi1AllAxioms : Axioms Lean.Name := defEnv pi1_S1_equiv_ZInt

/-- **11-Axiom Joint Soundness in `Cubical.cubicalUHomSeq`**:
    `{funext₀₀, ua₀, ua₀_beta, S1, S1.base, S1.loop, S1.rec₁, S1.rec₁_base, S1.rec₁_loop, S1.ind₀, S1.ind₀_base}`
    are simultaneously sound in `Cubical.cubicalUHomSeq`! -/
theorem cubicalPi1Interp_wf_all : cubicalPi1Interp.Wf cubicalPi1AllAxioms :=
  cubicalPi1Interp_wf_of_mem fun _ _ h => by
    repeat'
      (rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
       · rw [hAl]
         first
         | exact Or.inl ⟨rfl, rfl⟩
         | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
         | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
         | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
         | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
         | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
         | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
         | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
         | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
         | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
         | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))))
    cases h

instance cubicalPi1Interp_wf_pi1 : Fact (cubicalPi1Interp.Wf (defEnv pi1_S1_equiv_ZInt)) :=
  ⟨cubicalPi1Interp_wf_all⟩

/-- End-to-end compiled semantic morphism in `cSet.{4}` witnessing `π₁(S¹) ≃ ℤ`
    inside `Cubical.cubicalUHomSeq`! -/
def cubical_pi1_S1_equiv_ZInt :
    cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[0].Tm :=
  cubicalPi1Interp.interpTm pi1_S1_equiv_ZInt.wf_val

/-- Typing witness: `cubical_pi1_S1_equiv_ZInt` inhabits the cubical interpretation
    of `isBiInv₀ winding` (`π₁(S¹) ≃ ℤ`) in `Cubical.cubicalUHomSeq`! -/
theorem cubical_pi1_S1_equiv_ZInt_tp :
    cubical_pi1_S1_equiv_ZInt ≫ cubicalUHomSeq[0].tp =
      cubicalPi1Interp.interpTy pi1_S1_equiv_ZInt.wf_tp :=
  cubicalPi1Interp.interpTm_tp pi1_S1_equiv_ZInt.wf_val

end Semantics

end CubicalPi1S1
