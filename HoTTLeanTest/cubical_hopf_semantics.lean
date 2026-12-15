import HoTTLeanTest.cubical_hopf
import HoTTLean.Cubical.CubicalUnivalenceBridge
import HoTTLean.Cubical.CubicalHITsBridge
import HoTTLean.Cubical.CubicalS1IndBridge
import HoTTLean.Cubical.CubicalS2ElimBridge
import HoTTLean.Model.Unstructured.Interpretation

/-!
# End-to-End Compilation of the Synthetic Hopf Fibration & 3-Sphere `S³` into `Cubical.cubicalUHomSeq`

Establishes **18-axiom joint soundness** (`cubicalHopfInterp_wf_all`) of
`{funext₀₀, ua₀, S1, S1.base, S1.loop, S1.ind₀, S1.ind₀_base, S2, S2.north, S2.south, S2.merid, S2.rec₁, S2.rec₁_north, S2.rec₁_south, S3, S3.north, S3.south, S3.merid}`
simultaneously in the 4-level cubical sets model `Cubical.cubicalUHomSeq`, and compiles:
- `cubical_Hopf` & `cubical_Hopf_tp` — the Hopf fibration `Hopf : S2 → Type 0`,
- `cubical_hopfBundleOf` & `cubical_hopfBundleOf_tp` — total space, north/south fiber identifications,
  fiber inclusion $S^1 \hookrightarrow E_{\mathrm{Hopf}}$, and projection section,
- `cubical_s3Cell3` & `cubical_s3Cell3_tp` — 3-dimensional cell in the cubical 3-sphere $S^3$,
- `cubical_joint_cubical_hopf` & `cubical_joint_cubical_hopf_tp` — joint Hopf + $S^3$ witness
directly into `cSet.{4}`.

Zero `sorry`, zero new custom axioms.
-/

noncomputable section

namespace CubicalHopf

section Semantics

open SynthLean CategoryTheory MonoidalCategory
open Model Model.UnstructuredUniverse Interpretation
open Cubical

private abbrev axEnv {E : Axioms Lean.Name} (_ : CheckedAx E) : Axioms Lean.Name := E
private abbrev defEnv {E : Axioms Lean.Name} (_ : CheckedDef E) : Axioms Lean.Name := E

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

private noncomputable def fixAxTp (c : Lean.Name) (A : Expr Lean.Name) : Expr Lean.Name :=
  if c == ``S1 then S1.tp
  else if c == ``S1.base then S1.base.tp
  else if c == ``S1.loop then S1.loop.tp
  else if c == ``S1.ind₀ then S1.ind₀.tp
  else if c == ``S2 then S2.tp
  else if c == ``S2.north then S2.north.tp
  else if c == ``S2.south then S2.south.tp
  else if c == ``S2.rec₁ then S2.rec₁.tp
  else if c == ``S3 then S3.tp
  else if c == ``S3.north then S3.north.tp
  else if c == ``S3.south then S3.south.tp
  else A

/-- Joint 18-axiom interpretation of `cubical_hopf` into `Cubical.cubicalUHomSeq` in `cSet.{4}`. -/
def cubicalHopfInterp : Interpretation Lean.Name cubicalUHomSeq where
  ax c l _ :=
    match c, l with
    | ``funext₀₀, 1 => some cubicalFunextWitness
    | ``ua₀, 1 => some cubicalUaWitness
    | ``S1, 1 => some cubicalS1Code
    | ``S1.base, 0 => some cubicalS1BaseWitness
    | ``S1.loop, 0 => some cubicalS1LoopWitness
    | ``S1.ind₀, 1 => some CubicalS1IndCtx.ind₀Witness
    | ``S1.ind₀_base, 1 => some CubicalS1IndCtx.ind₀BaseWitness
    | ``S2, 1 => some cubicalS2Code
    | ``S2.north, 0 => some cubicalS2NorthWitness
    | ``S2.south, 0 => some cubicalS2SouthWitness
    | ``S2.merid, 0 => some cubicalS2MeridWitness
    | ``S2.rec₁, 2 => some CubicalS2RecCtx.rec₁Witness
    | ``S2.rec₁_north, 2 => some CubicalS2RecCtx.rec₁NorthWitness
    | ``S2.rec₁_south, 2 => some CubicalS2RecCtx.rec₁SouthWitness
    | ``S3, 1 => some cubicalS3Code
    | ``S3.north, 0 => some cubicalS3NorthWitness
    | ``S3.south, 0 => some cubicalS3SouthWitness
    | ``S3.merid, 0 => some cubicalS3MeridWitness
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

private lemma cubicalHopfInterp_wf_empty : cubicalHopfInterp.Wf (Axioms.empty Lean.Name) :=
  ⟨by simp [Axioms.empty]⟩

private lemma cubicalHopfInterp_mem_of_eqTp {E : Axioms Lean.Name}
    (hwf : cubicalHopfInterp.Wf E) {l : Nat} {hl : l < cubicalUHomSeq.length + 1}
    {A B : Expr Lean.Name} {X : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[l].Ty}
    (hEq : E ∣ [] ⊢[l] A ≡ B)
    (hB : X ∈ cubicalHopfInterp.ofType cubicalUHomSeq.nilCObj l B hl) :
    X ∈ cubicalHopfInterp.ofType cubicalUHomSeq.nilCObj l A hl := by
  have : Fact (cubicalHopfInterp.Wf E) := ⟨hwf⟩
  have h1 : cubicalHopfInterp.interpTy hEq.wf_left =
      cubicalHopfInterp.interpTy hEq.wf_right :=
    cubicalHopfInterp.interpTy_eq hEq
  have h2 : cubicalHopfInterp.interpTy hEq.wf_right = X :=
    Part.mem_unique (cubicalHopfInterp.interpTy_mem hEq.wf_right) hB
  exact (h1.trans h2) ▸ cubicalHopfInterp.interpTy_mem hEq.wf_left

private lemma cubicalHopfInterp_mem_of_eqTp_map {E : Axioms Lean.Name}
    (hwf : cubicalHopfInterp.Wf E) {l : Nat} {hl : l < cubicalUHomSeq.length + 1}
    {A B : Expr Lean.Name} {X : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[l].Ty}
    (hEq : E ∣ [] ⊢[l] A ≡ mapAxTp fixAxTp B)
    (hB : X ∈ cubicalHopfInterp.ofType cubicalUHomSeq.nilCObj l B hl) :
    X ∈ cubicalHopfInterp.ofType cubicalUHomSeq.nilCObj l A hl :=
  cubicalHopfInterp_mem_of_eqTp hwf hEq
    (((ofType_ofTerm_mapAxTp cubicalHopfInterp fixAxTp B).1 cubicalUHomSeq.nilCObj l hl).symm ▸ hB)

private lemma wf_env_S1_base : (axEnv S1.base).Wf :=
  S1.wf_snocAxioms (Axioms.empty_wf Lean.Name)

private lemma wf_env_S1_loop : (axEnv S1.loop).Wf :=
  S1.base.wf_snocAxioms wf_env_S1_base

private lemma wf_env_S1_ind0 : (axEnv S1.ind₀).Wf :=
  S1.loop.wf_snocAxioms wf_env_S1_loop

private lemma wf_env_S1_ind0_base : (axEnv S1.ind₀_base).Wf :=
  S1.ind₀.wf_snocAxioms wf_env_S1_ind0

private lemma wf_env_S2_north : (axEnv S2.north).Wf :=
  S2.wf_snocAxioms (Axioms.empty_wf Lean.Name)

private lemma wf_env_S2_south : (axEnv S2.south).Wf :=
  S2.wf_snocAxioms (Axioms.empty_wf Lean.Name)

private lemma wf_env_S2_rec1 : (axEnv S2.rec₁).Wf := by
  intro c Al eq
  obtain ⟨⟨T, l⟩, _⟩ := Al
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S1.wf_tp.of_axioms_le (Axioms.empty_le _)
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S2.wf_tp.of_axioms_le (Axioms.empty_le _)
  cases eq

private lemma wf_env_S2_merid : (axEnv S2.merid).Wf := by
  intro c Al eq
  obtain ⟨⟨T, l⟩, _⟩ := Al
  have h1 : S2.name ≠ S2.north.name := by decide
  have h2 : S2.name ≠ S2.south.name := by decide
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S2.south.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h2]
      cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S2.north.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h2]
      cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S1.wf_tp.of_axioms_le (Axioms.empty_le _)
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S2.wf_tp.of_axioms_le (Axioms.empty_le _)
  cases eq

private lemma wf_env_S2_rec1_north : (axEnv S2.rec₁_north).Wf := by
  intro c Al eq
  obtain ⟨⟨T, l⟩, _⟩ := Al
  have h1 : S2.name ≠ S2.north.name := by decide
  have h2 : S1.name ≠ S2.name := by decide
  have h3 : S2.name ≠ S2.rec₁.name := by decide
  have h4 : S1.name ≠ S2.north.name := by decide
  have h5 : S1.name ≠ S2.rec₁.name := by decide
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S2.north.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h3]
      cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S2.rec₁.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h3]
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h2, h4, h5]
      cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S2.wf_tp.of_axioms_le (Axioms.empty_le _)
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S1.wf_tp.of_axioms_le (Axioms.empty_le _)
  cases eq

private lemma wf_env_S2_rec1_south : (axEnv S2.rec₁_south).Wf := by
  intro c Al eq
  obtain ⟨⟨T, l⟩, _⟩ := Al
  have h1 : S2.name ≠ S2.south.name := by decide
  have h2 : S1.name ≠ S2.name := by decide
  have h3 : S2.name ≠ S2.rec₁.name := by decide
  have h4 : S1.name ≠ S2.south.name := by decide
  have h5 : S1.name ≠ S2.rec₁.name := by decide
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S2.south.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h3]
      cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S2.rec₁.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h3]
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h2, h4, h5]
      cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S2.wf_tp.of_axioms_le (Axioms.empty_le _)
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S1.wf_tp.of_axioms_le (Axioms.empty_le _)
  cases eq

private lemma wf_env_S3_north : (axEnv S3.north).Wf :=
  S3.wf_snocAxioms (Axioms.empty_wf Lean.Name)

private lemma wf_env_S3_south : (axEnv S3.south).Wf :=
  S3.wf_snocAxioms (Axioms.empty_wf Lean.Name)

private lemma wf_env_S3_merid : (axEnv S3.merid).Wf := by
  intro c Al eq
  obtain ⟨⟨T, l⟩, _⟩ := Al
  have h1 : S3.name ≠ S3.north.name := by decide
  have h2 : S3.name ≠ S3.south.name := by decide
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S3.south.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h2]
      cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h
    exact S3.north.wf_tp.of_axioms_le fun d Al' hd => by
      obtain ⟨⟨T', l'⟩, _⟩ := Al'
      rcases axioms_snoc_eq_some hd with ⟨rfl, h'⟩ | hd
      · cases h'; simp [axEnv, Axioms.snoc, h1, h2]
      cases hd
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S2.wf_tp.of_axioms_le (Axioms.empty_le _)
  rcases axioms_snoc_eq_some eq with ⟨rfl, h⟩ | eq
  · cases h; exact S3.wf_tp.of_axioms_le (Axioms.empty_le _)
  cases eq

private theorem funext₀₀_tp_eq_nf :
    axEnv funext₀₀ ∣ [] ⊢[1] funext₀₀.tp ≡ cubicalFunextExpr Lean.Name :=
  prove_ax_tp_eq funext₀₀ (Axioms.empty_wf Lean.Name) (cubicalFunextExpr Lean.Name)

private theorem ua₀_tp_eq_nf :
    axEnv ua₀ ∣ [] ⊢[1] ua₀.tp ≡ cubicalUaExpr Lean.Name :=
  prove_ax_tp_eq ua₀ (Axioms.empty_wf Lean.Name) (cubicalUaExpr Lean.Name)

private theorem S1_tp_eq_nf :
    axEnv S1 ∣ [] ⊢[1] S1.tp ≡ cubicalS1Expr Lean.Name :=
  prove_ax_tp_eq S1 (Axioms.empty_wf Lean.Name) (cubicalS1Expr Lean.Name)

private theorem S1_base_tp_eq_nf :
    axEnv S1.base ∣ [] ⊢[0] S1.base.tp ≡ mapAxTp fixAxTp (cubicalS1BaseExpr ``S1) :=
  prove_ax_tp_eq S1.base wf_env_S1_base (mapAxTp fixAxTp (cubicalS1BaseExpr ``S1))

private theorem S1_loop_tp_eq_nf :
    axEnv S1.loop ∣ [] ⊢[0] S1.loop.tp ≡ mapAxTp fixAxTp (cubicalS1LoopExpr ``S1 ``S1.base) :=
  prove_ax_tp_eq S1.loop wf_env_S1_loop (mapAxTp fixAxTp (cubicalS1LoopExpr ``S1 ``S1.base))

private theorem S1_ind₀_tp_eq_nf :
    axEnv S1.ind₀ ∣ [] ⊢[1] S1.ind₀.tp ≡
      mapAxTp fixAxTp (cubicalS1Ind₀Expr ``S1 ``S1.base ``S1.loop) :=
  prove_ax_tp_eq S1.ind₀ wf_env_S1_ind0
    (mapAxTp fixAxTp (cubicalS1Ind₀Expr ``S1 ``S1.base ``S1.loop))

private theorem S1_ind₀_base_tp_eq_nf :
    axEnv S1.ind₀_base ∣ [] ⊢[1] S1.ind₀_base.tp ≡
      mapAxTp fixAxTp (cubicalS1Ind₀BaseExpr ``S1 ``S1.base ``S1.loop ``S1.ind₀) :=
  prove_ax_tp_eq S1.ind₀_base wf_env_S1_ind0_base
    (mapAxTp fixAxTp (cubicalS1Ind₀BaseExpr ``S1 ``S1.base ``S1.loop ``S1.ind₀))

private theorem S2_tp_eq_nf :
    axEnv S2 ∣ [] ⊢[1] S2.tp ≡ cubicalS2Expr Lean.Name :=
  prove_ax_tp_eq S2 (Axioms.empty_wf Lean.Name) (cubicalS2Expr Lean.Name)

private theorem S2_north_tp_eq_nf :
    axEnv S2.north ∣ [] ⊢[0] S2.north.tp ≡ mapAxTp fixAxTp (cubicalS2PoleExpr ``S2) :=
  prove_ax_tp_eq S2.north wf_env_S2_north (mapAxTp fixAxTp (cubicalS2PoleExpr ``S2))

private theorem S2_south_tp_eq_nf :
    axEnv S2.south ∣ [] ⊢[0] S2.south.tp ≡ mapAxTp fixAxTp (cubicalS2PoleExpr ``S2) :=
  prove_ax_tp_eq S2.south wf_env_S2_south (mapAxTp fixAxTp (cubicalS2PoleExpr ``S2))

private theorem S2_merid_tp_eq_nf :
    axEnv S2.merid ∣ [] ⊢[0] S2.merid.tp ≡
      mapAxTp fixAxTp (cubicalS2MeridExpr ``S1 ``S2 ``S2.north ``S2.south) :=
  prove_ax_tp_eq S2.merid wf_env_S2_merid
    (mapAxTp fixAxTp (cubicalS2MeridExpr ``S1 ``S2 ``S2.north ``S2.south))

private theorem S2_rec₁_tp_eq_nf :
    axEnv S2.rec₁ ∣ [] ⊢[2] S2.rec₁.tp ≡
      mapAxTp fixAxTp (cubicalS2RecExpr 1 ``S1 ``S2) :=
  prove_ax_tp_eq S2.rec₁ wf_env_S2_rec1
    (mapAxTp fixAxTp (cubicalS2RecExpr 1 ``S1 ``S2))

private theorem S2_rec₁_north_tp_eq_nf :
    axEnv S2.rec₁_north ∣ [] ⊢[2] S2.rec₁_north.tp ≡
      mapAxTp fixAxTp (cubicalS2RecNorthExpr 1 ``S1 ``S2 ``S2.north ``S2.rec₁) :=
  prove_ax_tp_eq S2.rec₁_north wf_env_S2_rec1_north
    (mapAxTp fixAxTp (cubicalS2RecNorthExpr 1 ``S1 ``S2 ``S2.north ``S2.rec₁))

private theorem S2_rec₁_south_tp_eq_nf :
    axEnv S2.rec₁_south ∣ [] ⊢[2] S2.rec₁_south.tp ≡
      mapAxTp fixAxTp (cubicalS2RecSouthExpr 1 ``S1 ``S2 ``S2.south ``S2.rec₁) :=
  prove_ax_tp_eq S2.rec₁_south wf_env_S2_rec1_south
    (mapAxTp fixAxTp (cubicalS2RecSouthExpr 1 ``S1 ``S2 ``S2.south ``S2.rec₁))

private theorem S3_tp_eq_nf :
    axEnv S3 ∣ [] ⊢[1] S3.tp ≡ cubicalS3Expr Lean.Name :=
  prove_ax_tp_eq S3 (Axioms.empty_wf Lean.Name) (cubicalS3Expr Lean.Name)

private theorem S3_north_tp_eq_nf :
    axEnv S3.north ∣ [] ⊢[0] S3.north.tp ≡ mapAxTp fixAxTp (cubicalS3PoleExpr ``S3) :=
  prove_ax_tp_eq S3.north wf_env_S3_north (mapAxTp fixAxTp (cubicalS3PoleExpr ``S3))

private theorem S3_south_tp_eq_nf :
    axEnv S3.south ∣ [] ⊢[0] S3.south.tp ≡ mapAxTp fixAxTp (cubicalS3PoleExpr ``S3) :=
  prove_ax_tp_eq S3.south wf_env_S3_south (mapAxTp fixAxTp (cubicalS3PoleExpr ``S3))

private theorem S3_merid_tp_eq_nf :
    axEnv S3.merid ∣ [] ⊢[0] S3.merid.tp ≡
      mapAxTp fixAxTp (cubicalS3MeridExpr ``S2 ``S3 ``S3.north ``S3.south) :=
  prove_ax_tp_eq S3.merid wf_env_S3_merid
    (mapAxTp fixAxTp (cubicalS3MeridExpr ``S2 ``S3 ``S3.north ``S3.south))

private lemma cubical_univ0_mem :
    (cubicalUHomSeq.homSucc 0 s2cub0s).wkU cubicalUHomSeq.nilCObj.1 ∈
      cubicalHopfInterp.ofType cubicalUHomSeq.nilCObj 1 (.univ 0) s2cub1 :=
  cubicalHopfInterp.mem_ofType_univ.2 ⟨rfl, rfl⟩

/-- Membership predicate for the 18 axioms of `cubical_hopf`. -/
private abbrev isHopfAx (c : Lean.Name) (Al : Expr Lean.Name × Nat) : Prop :=
  (c = ``funext₀₀ ∧ Al = (funext₀₀.tp, 1)) ∨
  (c = ``ua₀ ∧ Al = (ua₀.tp, 1)) ∨
  (c = ``S1 ∧ Al = (S1.tp, 1)) ∨
  (c = ``S1.base ∧ Al = (S1.base.tp, 0)) ∨
  (c = ``S1.loop ∧ Al = (S1.loop.tp, 0)) ∨
  (c = ``S1.ind₀ ∧ Al = (S1.ind₀.tp, 1)) ∨
  (c = ``S1.ind₀_base ∧ Al = (S1.ind₀_base.tp, 1)) ∨
  (c = ``S2 ∧ Al = (S2.tp, 1)) ∨
  (c = ``S2.north ∧ Al = (S2.north.tp, 0)) ∨
  (c = ``S2.south ∧ Al = (S2.south.tp, 0)) ∨
  (c = ``S2.merid ∧ Al = (S2.merid.tp, 0)) ∨
  (c = ``S2.rec₁ ∧ Al = (S2.rec₁.tp, 2)) ∨
  (c = ``S2.rec₁_north ∧ Al = (S2.rec₁_north.tp, 2)) ∨
  (c = ``S2.rec₁_south ∧ Al = (S2.rec₁_south.tp, 2)) ∨
  (c = ``S3 ∧ Al = (S3.tp, 1)) ∨
  (c = ``S3.north ∧ Al = (S3.north.tp, 0)) ∨
  (c = ``S3.south ∧ Al = (S3.south.tp, 0)) ∨
  (c = ``S3.merid ∧ Al = (S3.merid.tp, 0))

/-- Unified well-formedness for any subset of the 18 `cubical_hopf` axioms in `Cubical.cubicalUHomSeq`. -/
private theorem cubicalHopfInterp_wf_of_mem {E : Axioms Lean.Name}
    (hE : ∀ c Al, E c = some Al → isHopfAx c Al.1) :
    cubicalHopfInterp.Wf E := by
  have hwf_S1 : cubicalHopfInterp.Wf (axEnv S1.base) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp cubicalHopfInterp_wf_empty S1_tp_eq_nf cubical_univ0_mem
      exact ⟨cubicalS1Code, rfl, (cubicalUHomSeq.homSucc 0 s2cub0s).wkU _, hT, cubicalS1Code_tp⟩
    · cases h
  have hwf_base : cubicalHopfInterp.Wf (axEnv S1.loop) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S1 S1_base_tp_eq_nf
        (cubicalS1Base_mem_ofType cubicalHopfInterp rfl)
      exact ⟨cubicalS1BaseWitness, rfl, cubicalS1Ty.{4} _, hT, cubicalS1BaseWitness_tp⟩
    · exact hwf_S1.1 h
  have hwf_ind0 : cubicalHopfInterp.Wf (axEnv S1.ind₀) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_base S1_loop_tp_eq_nf
        (cubicalS1Loop_mem_ofType cubicalHopfInterp rfl rfl)
      exact ⟨cubicalS1LoopWitness, rfl, _, hT, cubicalS1LoopWitness_tp⟩
    · exact hwf_base.1 h
  have hwf_ind0_base : cubicalHopfInterp.Wf (axEnv S1.ind₀_base) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_ind0 S1_ind₀_tp_eq_nf
        (cubicalS1Ind₀_mem_ofType cubicalHopfInterp rfl rfl rfl)
      exact ⟨CubicalS1IndCtx.ind₀Witness, rfl, CubicalS1IndCtx.IndT₀, hT, CubicalS1IndCtx.ind₀Witness_tp⟩
    · exact hwf_ind0.1 h
  have hwf_S2 : cubicalHopfInterp.Wf (axEnv S2.north) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp cubicalHopfInterp_wf_empty S2_tp_eq_nf cubical_univ0_mem
      exact ⟨cubicalS2Code, rfl, (cubicalUHomSeq.homSucc 0 s2cub0s).wkU _, hT, cubicalS2Code_tp⟩
    · cases h
  have hwf_S2_merid : cubicalHopfInterp.Wf (axEnv S2.merid) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S2 S2_south_tp_eq_nf
        (cubicalS2_mem_ofType cubicalHopfInterp rfl)
      exact ⟨cubicalS2SouthWitness, rfl, cubicalS2Ty _, hT, cubicalS2SouthWitness_tp⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S2 S2_north_tp_eq_nf
        (cubicalS2_mem_ofType cubicalHopfInterp rfl)
      exact ⟨cubicalS2NorthWitness, rfl, cubicalS2Ty _, hT, cubicalS2NorthWitness_tp⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp cubicalHopfInterp_wf_empty S2_tp_eq_nf cubical_univ0_mem
      exact ⟨cubicalS2Code, rfl, (cubicalUHomSeq.homSucc 0 s2cub0s).wkU _, hT, cubicalS2Code_tp⟩
    · exact hwf_S1.1 h
  have hwf_S2_rec1 : cubicalHopfInterp.Wf (axEnv S2.rec₁) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp cubicalHopfInterp_wf_empty S2_tp_eq_nf cubical_univ0_mem
      exact ⟨cubicalS2Code, rfl, (cubicalUHomSeq.homSucc 0 s2cub0s).wkU _, hT, cubicalS2Code_tp⟩
    · exact hwf_S1.1 h
  have hwf_S2_rec1_north : cubicalHopfInterp.Wf (axEnv S2.rec₁_north) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S2 S2_north_tp_eq_nf
        (cubicalS2_mem_ofType cubicalHopfInterp rfl)
      exact ⟨cubicalS2NorthWitness, rfl, cubicalS2Ty _, hT, cubicalS2NorthWitness_tp⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S2_rec1 S2_rec₁_tp_eq_nf
        (cubicalS2Rec₁_mem_ofType cubicalHopfInterp rfl rfl)
      exact ⟨CubicalS2RecCtx.rec₁Witness, rfl, CubicalS2RecCtx.T₀₁, hT, CubicalS2RecCtx.rec₁Witness_tp⟩
    · exact hwf_S2_rec1.1 h
  have hwf_S2_rec1_south : cubicalHopfInterp.Wf (axEnv S2.rec₁_south) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S2 S2_south_tp_eq_nf
        (cubicalS2_mem_ofType cubicalHopfInterp rfl)
      exact ⟨cubicalS2SouthWitness, rfl, cubicalS2Ty _, hT, cubicalS2SouthWitness_tp⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S2_rec1 S2_rec₁_tp_eq_nf
        (cubicalS2Rec₁_mem_ofType cubicalHopfInterp rfl rfl)
      exact ⟨CubicalS2RecCtx.rec₁Witness, rfl, CubicalS2RecCtx.T₀₁, hT, CubicalS2RecCtx.rec₁Witness_tp⟩
    · exact hwf_S2_rec1.1 h
  have hwf_S3 : cubicalHopfInterp.Wf (axEnv S3.north) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp cubicalHopfInterp_wf_empty S3_tp_eq_nf cubical_univ0_mem
      exact ⟨cubicalS3Code, rfl, (cubicalUHomSeq.homSucc 0 s2cub0s).wkU _, hT, cubicalS3Code_tp⟩
    · cases h
  have hwf_S3_merid : cubicalHopfInterp.Wf (axEnv S3.merid) := by
    refine ⟨fun c Al h => ?_⟩
    rcases Al with ⟨⟨A, l⟩, _, _⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S3 S3_south_tp_eq_nf
        (cubicalS3Pole_mem_ofType cubicalHopfInterp rfl)
      exact ⟨cubicalS3SouthWitness, rfl, cubicalS3Ty _, hT, cubicalS3SouthWitness_tp⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S3 S3_north_tp_eq_nf
        (cubicalS3Pole_mem_ofType cubicalHopfInterp rfl)
      exact ⟨cubicalS3NorthWitness, rfl, cubicalS3Ty _, hT, cubicalS3NorthWitness_tp⟩
    rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
    · cases hAl
      have hT := cubicalHopfInterp_mem_of_eqTp cubicalHopfInterp_wf_empty S3_tp_eq_nf cubical_univ0_mem
      exact ⟨cubicalS3Code, rfl, (cubicalUHomSeq.homSucc 0 s2cub0s).wkU _, hT, cubicalS3Code_tp⟩
    · exact hwf_S2.1 h
  refine ⟨fun c Al h => ?_⟩
  rcases Al with ⟨⟨A, l⟩, _, _⟩
  rcases hE c _ h with
    ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ |
    ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ |
    ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ |
    ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩ | ⟨rfl, hAl⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp cubicalHopfInterp_wf_empty funext₀₀_tp_eq_nf
      (cubicalFunextT₀_mem_ofType cubicalHopfInterp)
    exact ⟨cubicalFunextWitness, rfl, CubicalFunextCtx.T₀, hT, cubicalFunextWitness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp cubicalHopfInterp_wf_empty ua₀_tp_eq_nf
      (cubicalUaT₀_mem_ofType cubicalHopfInterp)
    exact ⟨cubicalUaWitness, rfl, CubicalUaCtx.T₀, hT, cubicalUaWitness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp cubicalHopfInterp_wf_empty S1_tp_eq_nf cubical_univ0_mem
    exact ⟨cubicalS1Code, rfl, (cubicalUHomSeq.homSucc 0 s2cub0s).wkU _, hT, cubicalS1Code_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S1 S1_base_tp_eq_nf
      (cubicalS1Base_mem_ofType cubicalHopfInterp rfl)
    exact ⟨cubicalS1BaseWitness, rfl, cubicalS1Ty.{4} _, hT, cubicalS1BaseWitness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_base S1_loop_tp_eq_nf
      (cubicalS1Loop_mem_ofType cubicalHopfInterp rfl rfl)
    exact ⟨cubicalS1LoopWitness, rfl, _, hT, cubicalS1LoopWitness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_ind0 S1_ind₀_tp_eq_nf
      (cubicalS1Ind₀_mem_ofType cubicalHopfInterp rfl rfl rfl)
    exact ⟨CubicalS1IndCtx.ind₀Witness, rfl, CubicalS1IndCtx.IndT₀, hT, CubicalS1IndCtx.ind₀Witness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_ind0_base S1_ind₀_base_tp_eq_nf
      (cubicalS1Ind₀Base_mem_ofType cubicalHopfInterp rfl rfl rfl rfl)
    exact ⟨CubicalS1IndCtx.ind₀BaseWitness, rfl, CubicalS1IndCtx.IndBaseT₀, hT, CubicalS1IndCtx.ind₀BaseWitness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp cubicalHopfInterp_wf_empty S2_tp_eq_nf cubical_univ0_mem
    exact ⟨cubicalS2Code, rfl, (cubicalUHomSeq.homSucc 0 s2cub0s).wkU _, hT, cubicalS2Code_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S2 S2_north_tp_eq_nf
      (cubicalS2_mem_ofType cubicalHopfInterp rfl)
    exact ⟨cubicalS2NorthWitness, rfl, cubicalS2Ty _, hT, cubicalS2NorthWitness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S2 S2_south_tp_eq_nf
      (cubicalS2_mem_ofType cubicalHopfInterp rfl)
    exact ⟨cubicalS2SouthWitness, rfl, cubicalS2Ty _, hT, cubicalS2SouthWitness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S2_merid S2_merid_tp_eq_nf
      (cubicalS2Merid_mem_ofType cubicalHopfInterp rfl rfl rfl rfl)
    exact ⟨cubicalS2MeridWitness, rfl, _, hT, cubicalS2MeridWitness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S2_rec1 S2_rec₁_tp_eq_nf
      (cubicalS2Rec₁_mem_ofType cubicalHopfInterp rfl rfl)
    exact ⟨CubicalS2RecCtx.rec₁Witness, rfl, CubicalS2RecCtx.T₀₁, hT, CubicalS2RecCtx.rec₁Witness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S2_rec1_north S2_rec₁_north_tp_eq_nf
      (cubicalS2Rec₁North_mem_ofType cubicalHopfInterp rfl rfl rfl rfl)
    exact ⟨CubicalS2RecCtx.rec₁NorthWitness, rfl, CubicalS2RecCtx.NorthT₀₁, hT, CubicalS2RecCtx.rec₁NorthWitness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S2_rec1_south S2_rec₁_south_tp_eq_nf
      (cubicalS2Rec₁South_mem_ofType cubicalHopfInterp rfl rfl rfl rfl)
    exact ⟨CubicalS2RecCtx.rec₁SouthWitness, rfl, CubicalS2RecCtx.SouthT₀₁, hT, CubicalS2RecCtx.rec₁SouthWitness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp cubicalHopfInterp_wf_empty S3_tp_eq_nf cubical_univ0_mem
    exact ⟨cubicalS3Code, rfl, (cubicalUHomSeq.homSucc 0 s2cub0s).wkU _, hT, cubicalS3Code_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S3 S3_north_tp_eq_nf
      (cubicalS3Pole_mem_ofType cubicalHopfInterp rfl)
    exact ⟨cubicalS3NorthWitness, rfl, cubicalS3Ty _, hT, cubicalS3NorthWitness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S3 S3_south_tp_eq_nf
      (cubicalS3Pole_mem_ofType cubicalHopfInterp rfl)
    exact ⟨cubicalS3SouthWitness, rfl, cubicalS3Ty _, hT, cubicalS3SouthWitness_tp⟩
  · cases hAl
    have hT := cubicalHopfInterp_mem_of_eqTp_map hwf_S3_merid S3_merid_tp_eq_nf
      (cubicalS3Merid_mem_ofType cubicalHopfInterp rfl rfl rfl rfl)
    exact ⟨cubicalS3MeridWitness, rfl, _, hT, cubicalS3MeridWitness_tp⟩

private lemma isHopfAx_snoc {E : Axioms Lean.Name} {l : Nat} {c₀ : Lean.Name}
    {T : Expr Lean.Name} {hl : l ≤ univMax} {hcl : T.isClosed 0 = true}
    (h0 : isHopfAx c₀ (T, l))
    (hE : ∀ c Al, E c = some Al → isHopfAx c Al.1) :
    ∀ c Al, E.snoc l c₀ T hl hcl c = some Al → isHopfAx c Al.1 := by
  intro c Al h
  rcases axioms_snoc_eq_some h with ⟨rfl, hAl⟩ | h
  · rw [hAl]; exact h0
  · exact hE c Al h

private lemma isHopfAx_empty :
    ∀ c Al, Axioms.empty Lean.Name c = some Al → isHopfAx c Al.1 :=
  fun _ _ h => by cases h

/-- Full 18-axiom environment containing all axioms of `cubical_hopf`. -/
abbrev cubicalHopfAllAxioms : Axioms Lean.Name :=
  ((defEnv joint_cubical_hopf)
    |>.snoc S2.rec₁_north.l S2.rec₁_north.name S2.rec₁_north.tp S2.rec₁_north.wf_tp.le_univMax S2.rec₁_north.wf_tp.isClosed)
    |>.snoc S2.rec₁_south.l S2.rec₁_south.name S2.rec₁_south.tp S2.rec₁_south.wf_tp.le_univMax S2.rec₁_south.wf_tp.isClosed

local macro "solve_isHopfAx" : tactic =>
  `(tactic| first
    | exact Or.inl ⟨Eq.refl _, Eq.refl _⟩
    | exact Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩)))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩)))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩)))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩))))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩)))))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Eq.refl _, Eq.refl _⟩))))))))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Eq.refl _, Eq.refl _⟩)))))))))))))))))

/-- **18-Axiom Joint Soundness in `Cubical.cubicalUHomSeq`**:
    `{funext₀₀, ua₀, S1, S1.base, S1.loop, S1.ind₀, S1.ind₀_base, S2, S2.north, S2.south, S2.merid, S2.rec₁, S2.rec₁_north, S2.rec₁_south, S3, S3.north, S3.south, S3.merid}`
    are simultaneously sound in `Cubical.cubicalUHomSeq`! -/
theorem cubicalHopfInterp_wf_all : cubicalHopfInterp.Wf cubicalHopfAllAxioms :=
  cubicalHopfInterp_wf_of_mem (by
    repeat refine isHopfAx_snoc (by solve_isHopfAx) ?_
    exact isHopfAx_empty)

instance cubicalHopfInterp_wf_Hopf : Fact (cubicalHopfInterp.Wf (defEnv Hopf)) :=
  ⟨cubicalHopfInterp_wf_of_mem (by
    repeat refine isHopfAx_snoc (by solve_isHopfAx) ?_
    exact isHopfAx_empty)⟩

instance cubicalHopfInterp_wf_hopfBundleOf : Fact (cubicalHopfInterp.Wf (defEnv hopfBundleOf)) :=
  ⟨cubicalHopfInterp_wf_of_mem (by
    repeat refine isHopfAx_snoc (by solve_isHopfAx) ?_
    exact isHopfAx_empty)⟩

instance cubicalHopfInterp_wf_s3Cell3 : Fact (cubicalHopfInterp.Wf (defEnv s3Cell3)) :=
  ⟨cubicalHopfInterp_wf_of_mem (by
    repeat refine isHopfAx_snoc (by solve_isHopfAx) ?_
    exact isHopfAx_empty)⟩

instance cubicalHopfInterp_wf_joint : Fact (cubicalHopfInterp.Wf (defEnv joint_cubical_hopf)) :=
  ⟨cubicalHopfInterp_wf_of_mem (by
    repeat refine isHopfAx_snoc (by solve_isHopfAx) ?_
    exact isHopfAx_empty)⟩

/-- End-to-end compiled semantic morphism in `cSet.{4}` for the synthetic Hopf fibration
    `Hopf : S2 → Type 0` inside `Cubical.cubicalUHomSeq`! -/
def cubical_Hopf : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[1].Tm :=
  cubicalHopfInterp.interpTm Hopf.wf_val

theorem cubical_Hopf_tp :
    cubical_Hopf ≫ cubicalUHomSeq[1].tp = cubicalHopfInterp.interpTy Hopf.wf_tp :=
  cubicalHopfInterp.interpTm_tp Hopf.wf_val

/-- End-to-end compiled semantic morphism in `cSet.{4}` for `hopfBundleOf` (total space,
    north & south fiber identifications, fiber inclusion $S^1 \hookrightarrow E_{\mathrm{Hopf}}$,
    and projection section) inside `Cubical.cubicalUHomSeq`! -/
def cubical_hopfBundleOf : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[1].Tm :=
  cubicalHopfInterp.interpTm hopfBundleOf.wf_val

theorem cubical_hopfBundleOf_tp :
    cubical_hopfBundleOf ≫ cubicalUHomSeq[1].tp = cubicalHopfInterp.interpTy hopfBundleOf.wf_tp :=
  cubicalHopfInterp.interpTm_tp hopfBundleOf.wf_val

/-- End-to-end compiled semantic morphism in `cSet.{4}` for the 3-sphere 3-cell `s3Cell3`
    inside `Cubical.cubicalUHomSeq`! -/
def cubical_s3Cell3 : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[0].Tm :=
  cubicalHopfInterp.interpTm s3Cell3.wf_val

theorem cubical_s3Cell3_tp :
    cubical_s3Cell3 ≫ cubicalUHomSeq[0].tp = cubicalHopfInterp.interpTy s3Cell3.wf_tp :=
  cubicalHopfInterp.interpTm_tp s3Cell3.wf_val

/-- End-to-end compiled semantic morphism in `cSet.{4}` for `joint_cubical_hopf`
    (Hopf fibration + 3-sphere 3-cell) inside `Cubical.cubicalUHomSeq`! -/
def cubical_joint_cubical_hopf : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[1].Tm :=
  cubicalHopfInterp.interpTm joint_cubical_hopf.wf_val

theorem cubical_joint_cubical_hopf_tp :
    cubical_joint_cubical_hopf ≫ cubicalUHomSeq[1].tp =
      cubicalHopfInterp.interpTy joint_cubical_hopf.wf_tp :=
  cubicalHopfInterp.interpTm_tp joint_cubical_hopf.wf_val

end Semantics

end CubicalHopf

end
