module

public import HoTTLean.Cubical.CubicalUnivalenceBridge

/-!
# Untruncated Univalence β-Rule (`ua₀_beta`) in `Cubical.cubicalUHomSeq`

Constructs the closed level-1 semantic witness
`cubicalUaBetaWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[1].Tm`
and `Interpretation.ofType` bridge `cubicalUaBetaT₀_mem_ofType` for the
untruncated computational univalence β-rule:
```
∀ (A B : Type 0) (e : Equiv₀ A B) (a : A),
  Identity B (@Identity.rec Type A (fun X _ => X) a B (ua₀ A B e)) (e.1 a)
```
in `Cubical.cubicalUHomSeq`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency true

universe u

/-! ## 1. Cube-Pullback Naturality of `uaCoe`, `uaCoe_path`, and `strictUaCoe_betaPath` -/

private theorem uaIn0_pull_cast_heq {K I : CubeCat} (σ : K ⟶ I)
    {A B : FibFam.{u} I} (e : CubicalEquiv A B) (a : A.fam.fiber (𝟙 I)) :
    let hbase : (B.pull (CubeCat.wk I)).pull (cubeLift σ) = (B.pull σ).pull (CubeCat.wk K) := by
      rw [← FibFam.pull_comp, ← FibFam.pull_comp, cubeLift_wk]
    let hface : Face.subst (cubeLift σ) (bdryCube I) = bdryCube K := bdryCube_subst_cubeLift σ
    let a₀K : GlueElem ((uaGlueData e).pull (cubeLift σ)) (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) :=
      (by
        have h : GlueElem ((uaGlueData e).pull (cubeLift σ)) (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) =
            GlueElem (uaGlueData (e.pull σ)) (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) := by
          have haux : ∀ (B₁ B₂ : FibFam.{u} (CubeCat.prod K CubeCat.one)) (_ : B₁ = B₂)
              (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (_ : φ₁ = φ₂)
              (D₁ : GlueData B₁ φ₁) (D₂ : GlueData B₂ φ₂), HEq D₁ D₂ →
              GlueElem D₁ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) =
              GlueElem D₂ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) := by
            rintro _ _ rfl _ _ rfl _ _ hD; cases eq_of_heq hD; rfl
          exact haux _ _ hbase _ _ hface _ _ (uaGlueData_pull_heq σ e)
        exact cast h.symm (uaIn0 (e.pull σ) (A.fam.restr σ (𝟙 I) a)))
    HEq (GlueElem.unpull (uaGlueData e) (cubeLift σ) a₀K)
        ((uaIn0 e a).restr σ (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one))) := by
  intro hbase hface a₀K
  have hf0 : (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) ≫ cubeLift σ =
      σ ≫ CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one) := by
    rw [Category.comp_id, Category.comp_id, face0_cubeLift]
  have hge_heq : ∀ (g₁ g₂ : K ⟶ CubeCat.prod I CubeCat.one) (_ : g₁ = g₂)
      (x₁ : GlueElem (uaGlueData e) g₁) (x₂ : GlueElem (uaGlueData e) g₂),
      HEq x₁.base x₂.base →
      (∀ {L : CubeCat} (τ : L ⟶ K) (h₁ : (bdryCube I).holds (τ ≫ g₁)) (h₂ : (bdryCube I).holds (τ ≫ g₂)),
        HEq (x₁.face τ h₁) (x₂.face τ h₂)) →
      HEq x₁ x₂ := by
    rintro _ _ rfl x₁ x₂ hb hf
    exact heq_of_eq (GlueElem.ext (eq_of_heq hb) fun τ hτ => eq_of_heq (hf τ hτ hτ))
  have ha₀K_base : HEq a₀K.base (uaIn0 (e.pull σ) (A.fam.restr σ (𝟙 I) a)).base := by
    have haux : ∀ (B₁ B₂ : FibFam.{u} (CubeCat.prod K CubeCat.one)) (_ : B₁ = B₂)
        (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (_ : φ₁ = φ₂)
        (D₁ : GlueData B₁ φ₁) (D₂ : GlueData B₂ φ₂) (_ : HEq D₁ D₂)
        (x₁ : GlueElem D₁ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)))
        (x₂ : GlueElem D₂ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one))),
        HEq x₁ x₂ → HEq x₁.base x₂.base := by
      rintro _ _ rfl _ _ rfl _ _ hD _ _ hx; cases eq_of_heq hD; cases eq_of_heq hx; rfl
    exact haux _ _ hbase _ _ hface _ _ (uaGlueData_pull_heq σ e) a₀K _ (cast_heq _ _)
  have ha₀K_face : ∀ {L : CubeCat} (τ : L ⟶ K)
      (h₁ : (Face.subst (cubeLift σ) (bdryCube I)).holds (τ ≫ CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)))
      (h₂ : (bdryCube K).holds (τ ≫ CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one))),
      HEq (a₀K.face τ h₁) ((uaIn0 (e.pull σ) (A.fam.restr σ (𝟙 I) a)).face τ h₂) := by
    intro L τ h₁ h₂
    have haux : ∀ (B₁ B₂ : FibFam.{u} (CubeCat.prod K CubeCat.one)) (_ : B₁ = B₂)
        (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (_ : φ₁ = φ₂)
        (D₁ : GlueData B₁ φ₁) (D₂ : GlueData B₂ φ₂) (_ : HEq D₁ D₂)
        (x₁ : GlueElem D₁ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)))
        (x₂ : GlueElem D₂ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one))) (_ : HEq x₁ x₂)
        (h₁' : φ₁.holds (τ ≫ CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)))
        (h₂' : φ₂.holds (τ ≫ CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one))),
        HEq (x₁.face τ h₁') (x₂.face τ h₂') := by
      rintro _ _ rfl _ _ rfl _ _ hD _ _ hx _ _; cases eq_of_heq hD; cases eq_of_heq hx; rfl
    exact haux _ _ hbase _ _ hface _ _ (uaGlueData_pull_heq σ e) a₀K _ (cast_heq _ _) h₁ h₂
  refine hge_heq _ _ hf0 _ _ ?_ (fun {L} τ h₁ h₂ => ?_)
  · -- Base: `e.toMap.map σ a` on both sides
    refine ha₀K_base.trans ((uaIn0_base_heq (e.pull σ) (A.fam.restr σ (𝟙 I) a)).trans ?_)
    dsimp only [CubicalEquiv.pull, FamMap.pull, GlueElem.restr, FibFam.pull, HSFam.pull]
    have h1 := e.toMap.map_restr σ (𝟙 I) a
    have h2 : HEq (B.fam.restr σ (𝟙 I) (e.toMap.map (𝟙 I) a))
        (B.fam.restr σ ((CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)) ≫ CubeCat.wk I) (uaIn0 e a).base) := by
      have haux : ∀ (g₁ g₂ : I ⟶ I) (_ : g₁ = g₂) (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂),
          HEq x₁ x₂ → HEq (B.fam.restr σ g₁ x₁) (B.fam.restr σ g₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact haux _ _ (by rw [Category.comp_id, CubeCat.face0_wk]) _ _ (uaIn0_base_heq e a).symm
    have h3 : HEq (e.toMap.map (𝟙 K ≫ σ) (A.fam.restr σ (𝟙 I) a)) (e.toMap.map σ (A.fam.restr σ (𝟙 I) a)) := by
      have haux : ∀ (f₁ f₂ : K ⟶ I) (_ : f₁ = f₂) (x₁ : A.fam.fiber f₁) (x₂ : A.fam.fiber f₂),
          HEq x₁ x₂ → HEq (e.toMap.map f₁ x₁) (e.toMap.map f₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact haux _ _ (Category.id_comp σ) _ _ HEq.rfl
    exact h3.trans ((heq_of_eq (by rw [← Category.comp_id σ]; exact h1.symm)).trans h2)
  · -- Face: both are `A.fam.restr (τ ≫ σ) (𝟙 I) a` inside `uaTFiber` at `isAt0 = true`!
    dsimp only [GlueElem.unpull]
    have h₂K : (bdryCube K).holds (τ ≫ CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) := by
      rw [← hface]; exact (Face.holds_subst_iff _ _ _).mpr h₁
    refine (ha₀K_face τ _ h₂K).trans ?_
    dsimp only [uaIn0, glueOfFace, GlueElem.restr, uaGlueData, uaTRestr]
    have h0K : isAt0 (τ ≫ CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) = true := by
      rw [Category.comp_id]; exact isAt0_comp_of_true τ (CubeCat.face0 K) (isAt0_face0 K)
    have h0I : isAt0 ((τ ≫ σ) ≫ CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)) = true := by
      rw [Category.comp_id]; exact isAt0_comp_of_true (τ ≫ σ) (CubeCat.face0 I) (isAt0_face0 I)
    have h0I_f : isAt0 (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)) = true := by
      rw [Category.comp_id]; exact isAt0_face0 I
    have h0K_f : isAt0 (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) = true := by
      rw [Category.comp_id]; exact isAt0_face0 K
    split_ifs <;> first
      | (exfalso; simp_all [Category.comp_id]; done)
      | (refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm))
    have hcast : ∀ (g₁ g₂ : K ⟶ I) (_ : g₁ = g₂) (x₁ : A.fam.fiber g₁) (x₂ : A.fam.fiber g₂),
        HEq x₁ x₂ → HEq (A.fam.restr τ g₁ x₁) (A.fam.restr τ g₂ x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    refine (hcast ((CubeCat.face0 K ≫ CubeCat.wk K) ≫ σ) (σ ≫ 𝟙 I)
      (by rw [Category.comp_id, CubeCat.face0_wk, Category.id_comp]) _ (A.fam.restr σ (𝟙 I) a)
      ((cast_heq _ _).trans (cast_heq _ _))).trans ?_
    refine (heq_of_eq (A.fam.restr_comp τ σ (𝟙 I) a).symm).trans ?_
    have hcast2 : ∀ (g₁ g₂ : I ⟶ I) (_ : g₁ = g₂) (x₁ : A.fam.fiber g₁) (x₂ : A.fam.fiber g₂),
        HEq x₁ x₂ → HEq (A.fam.restr (τ ≫ σ) g₁ x₁) (A.fam.restr (τ ≫ σ) g₂ x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact (A.fam.restr_heq_of_eq rfl (𝟙 I) a).trans
      (hcast2 (𝟙 I) (CubeCat.face0 I ≫ CubeCat.wk I) (CubeCat.face0_wk I).symm a _
        ((cast_heq _ _).trans (cast_heq _ _)).symm)

theorem uaCoe_pull_heq {K I : CubeCat} (σ : K ⟶ I)
    {A B : FibFam.{u} I} (e : CubicalEquiv A B) (a : A.fam.fiber (𝟙 I)) :
    HEq (B.fam.restr σ (𝟙 I) (uaCoe e a))
        (uaCoe (e.pull σ) (A.fam.restr σ (𝟙 I) a)) := by
  have hbase : (B.pull (CubeCat.wk I)).pull (cubeLift σ) = (B.pull σ).pull (CubeCat.wk K) := by
    rw [← FibFam.pull_comp, ← FibFam.pull_comp, cubeLift_wk]
  have hface : Face.subst (cubeLift σ) (bdryCube I) = bdryCube K := bdryCube_subst_cubeLift σ
  have hge_eq : GlueElem ((uaGlueData e).pull (cubeLift σ)) (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) =
      GlueElem (uaGlueData (e.pull σ)) (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) := by
    have haux : ∀ (B₁ B₂ : FibFam.{u} (CubeCat.prod K CubeCat.one)) (_ : B₁ = B₂)
        (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (_ : φ₁ = φ₂)
        (D₁ : GlueData B₁ φ₁) (D₂ : GlueData B₂ φ₂), HEq D₁ D₂ →
        GlueElem D₁ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) =
        GlueElem D₂ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) := by
      rintro _ _ rfl _ _ rfl _ _ hD; cases eq_of_heq hD; rfl
    exact haux _ _ hbase _ _ hface _ _ (uaGlueData_pull_heq σ e)
  let a₀K : GlueElem ((uaGlueData e).pull (cubeLift σ)) (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) :=
    cast hge_eq.symm (uaIn0 (e.pull σ) (A.fam.restr σ (𝟙 I) a))
  have ha₀K : HEq (GlueElem.unpull (uaGlueData e) (cubeLift σ) a₀K)
      ((uaIn0 e a).restr σ (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one))) :=
    uaIn0_pull_cast_heq σ e a
  -- Step 1: Naturality of `(pshGlueFam_comp (uaGlueData e)).coe` under `σ : K ⟶ I`:
  have hnat := (pshGlueFam_comp (uaGlueData e)).comp_natural σ (𝟙 (CubeCat.prod I CubeCat.one))
    Face.bot (PartialElem.bot (pshGlueFam (uaGlueData e)) (𝟙 _)) (uaIn0 e a)
    (fun _ h => False.elim (Face.not_holds_bot h))
  -- Step 2: Pull back via `pshGlueFam_comp_pull` along `cubeLift σ`:
  have hpull := pshGlueFam_comp_pull (uaGlueData e) (cubeLift σ) (𝟙 (CubeCat.prod K CubeCat.one))
    Face.bot (PartialElem.bot (pshGlueFam ((uaGlueData e).pull (cubeLift σ))) (𝟙 _)) a₀K
    (fun _ h => False.elim (Face.not_holds_bot h))
  -- Compare `comp` at `cubeLift σ ≫ 𝟙` with `comp` at `𝟙 ≫ cubeLift σ`:
  have hcomp_eq : HEq (((pshGlueFam_comp (uaGlueData e)).coe (𝟙 _) (uaIn0 e a)).restr σ (CubeCat.face1 I ≫ 𝟙 _))
      (GlueElem.unpull (uaGlueData e) (cubeLift σ) ((pshGlueFam_comp ((uaGlueData e).pull (cubeLift σ))).coe (𝟙 _) a₀K)) := by
    refine hnat.trans ?_
    refine (?_ : HEq _ _).trans (heq_of_eq hpull.symm)
    have hbot : Face.subst σ Face.bot = Face.bot := by ext ρ; rfl
    have haux : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (_ : g₁ = g₂)
        (ψ₁ : Face K.dim) (_ : ψ₁ = Face.bot)
        (t₁ : Tube (pshGlueFam (uaGlueData e)) g₁ ψ₁)
        (t₂ : Tube (pshGlueFam (uaGlueData e)) g₂ Face.bot)
        (x₁ : GlueElem (uaGlueData e) (CubeCat.face0 K ≫ g₁))
        (x₂ : GlueElem (uaGlueData e) (CubeCat.face0 K ≫ g₂)) (_ : HEq x₁ x₂)
        ha₁ ha₂,
        HEq ((pshGlueFam_comp (uaGlueData e)).comp g₁ ψ₁ t₁ x₁ ha₁)
            ((pshGlueFam_comp (uaGlueData e)).comp g₂ Face.bot t₂ x₂ ha₂) := by
      rintro _ _ rfl _ rfl t₁ t₂ _ _ hx ha₁ ha₂
      cases eq_of_heq hx
      have ht : t₁ = t₂ := PartialElem.ext fun _ h =>
        False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot _ _).mp h))
      subst ht; rfl
    exact haux _ _ rfl _ hbot _ _ _ _
      ((cast_heq _ _).trans ha₀K.symm) _ _
  -- Step 3: Extract `face (𝟙 K)` on both sides = `uaOut1`!
  dsimp only [uaCoe, uaOut1]
  have hf_restr : HEq (B.fam.restr σ (𝟙 I) (uaOut1 e ((pshGlueFam_comp (uaGlueData e)).coe (𝟙 _) (uaIn0 e a))))
      ((((pshGlueFam_comp (uaGlueData e)).coe (𝟙 _) (uaIn0 e a)).restr σ (CubeCat.face1 I ≫ 𝟙 _)).face (𝟙 K)
        (by rw [Category.id_comp, Category.comp_id]; exact Face.holds_comp σ (bdryCube_holds_face1 I))) := by
    have h1 := ((pshGlueFam_comp (uaGlueData e)).coe (𝟙 _) (uaIn0 e a)).face_nat σ (𝟙 I)
      (by rw [Category.id_comp, Category.comp_id]; exact bdryCube_holds_face1 I)
    dsimp only [uaOut1, GlueElem.restr, uaGlueData, uaTRestr] at h1 ⊢
    have h1I : isAt0 (𝟙 I ≫ CubeCat.face1 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)) = false := by
      rw [Category.id_comp, Category.comp_id]; exact isAt0_face1 I
    have h1I' : ¬ isAt0 (𝟙 I ≫ CubeCat.face1 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)) = true := by rw [h1I]; decide
    simp only [h1I'] at h1
    refine (?_ : HEq _ _).trans (heq_of_eq h1)
    refine (?_ : HEq _ _).trans (cast_heq _ _).symm
    have haux : ∀ (g₁ g₂ : I ⟶ I) (_ : g₁ = g₂) (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂),
        HEq x₁ x₂ → HEq (B.fam.restr σ g₁ x₁) (B.fam.restr σ g₂ x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact haux _ _ (by rw [Category.id_comp, Category.comp_id, CubeCat.face1_wk]) _ _ ((cast_heq _ _).trans (cast_heq _ _).symm)
  refine hf_restr.trans ?_
  have hface_heq : ∀ (g₁ g₂ : K ⟶ CubeCat.prod I CubeCat.one) (_ : g₁ = g₂)
      (x₁ : GlueElem (uaGlueData e) g₁) (x₂ : GlueElem (uaGlueData e) g₂), HEq x₁ x₂ →
      ∀ (h₁ : (bdryCube I).holds (𝟙 K ≫ g₁)) (h₂ : (bdryCube I).holds (𝟙 K ≫ g₂)),
      HEq (x₁.face (𝟙 K) h₁) (x₂.face (𝟙 K) h₂) := by
    rintro _ _ rfl _ _ hx _ _; cases eq_of_heq hx; rfl
  refine (hface_heq _ _ (by rw [Category.comp_id, Category.comp_id, face1_cubeLift]) _ _ hcomp_eq
    (by rw [Category.id_comp, Category.comp_id]; exact Face.holds_comp σ (bdryCube_holds_face1 I))
    (by rw [Category.id_comp, Category.comp_id, face1_cubeLift]; exact Face.holds_comp σ (bdryCube_holds_face1 I))).trans ?_
  dsimp only [GlueElem.unpull, uaFam]
  -- Now transport `((pshGlueFam_comp ((uaGlueData e).pull (cubeLift σ))).coe (𝟙 _) a₀K).face (𝟙 K) _`
  -- across `uaGlueData_pull_heq σ e`!
  have htransport : ∀ (B₁ B₂ : FibFam.{u} (CubeCat.prod K CubeCat.one)) (_ : B₁ = B₂)
      (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (_ : φ₁ = φ₂)
      (D₁ : GlueData B₁ φ₁) (D₂ : GlueData B₂ φ₂) (_ : HEq D₁ D₂)
      (x₁ : GlueElem D₁ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)))
      (x₂ : GlueElem D₂ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one))) (_ : HEq x₁ x₂)
      (h₁ : φ₁.holds (𝟙 K ≫ CubeCat.face1 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)))
      (h₂ : φ₂.holds (𝟙 K ≫ CubeCat.face1 K ≫ 𝟙 (CubeCat.prod K CubeCat.one))),
      HEq (((pshGlueFam_comp D₁).coe (𝟙 _) x₁).face (𝟙 K) h₁)
          (((pshGlueFam_comp D₂).coe (𝟙 _) x₂).face (𝟙 K) h₂) := by
    rintro _ _ rfl _ _ rfl _ _ hD _ _ hx _ _; cases eq_of_heq hD; cases eq_of_heq hx; rfl
  exact (htransport _ _ hbase _ _ hface _ _ (uaGlueData_pull_heq σ e) a₀K _ (cast_heq _ _) _ _).trans
    (cast_heq _ _).symm

theorem uaCoe_path_pull_heq {K I : CubeCat} (σ : K ⟶ I)
    {A B : FibFam.{u} I} (e : CubicalEquiv A B) (a : A.fam.fiber (𝟙 I)) :
    HEq (B.fam.restr (cubeLift σ) (CubeCat.wk I ≫ CubeCat.face1 I ≫ CubeCat.wk I) (uaCoe_path e a))
        (uaCoe_path (e.pull σ) (A.fam.restr σ (𝟙 I) a)) := by
  have hbase : (B.pull (CubeCat.wk I)).pull (cubeLift σ) = (B.pull σ).pull (CubeCat.wk K) := by
    rw [← FibFam.pull_comp, ← FibFam.pull_comp, cubeLift_wk]
  have hface : Face.subst (cubeLift σ) (bdryCube I) = bdryCube K := bdryCube_subst_cubeLift σ
  have hge_eq : GlueElem ((uaGlueData e).pull (cubeLift σ)) (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) =
      GlueElem (uaGlueData (e.pull σ)) (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) := by
    have haux : ∀ (B₁ B₂ : FibFam.{u} (CubeCat.prod K CubeCat.one)) (_ : B₁ = B₂)
        (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (_ : φ₁ = φ₂)
        (D₁ : GlueData B₁ φ₁) (D₂ : GlueData B₂ φ₂), HEq D₁ D₂ →
        GlueElem D₁ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) =
        GlueElem D₂ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) := by
      rintro _ _ rfl _ _ rfl _ _ hD; cases eq_of_heq hD; rfl
    exact haux _ _ hbase _ _ hface _ _ (uaGlueData_pull_heq σ e)
  let a₀K : GlueElem ((uaGlueData e).pull (cubeLift σ)) (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)) :=
    cast hge_eq.symm (uaIn0 (e.pull σ) (A.fam.restr σ (𝟙 I) a))
  have ha₀K : HEq (GlueElem.unpull (uaGlueData e) (cubeLift σ) a₀K)
      ((uaIn0 e a).restr σ (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one))) :=
    uaIn0_pull_cast_heq σ e a
  dsimp only [uaCoe_path]
  have hnat := pshGlueFam_coe_base_path_natural (uaGlueData e) σ (𝟙 (CubeCat.prod I CubeCat.one))
    (uaIn0 e a) (by rw [Category.comp_id]; exact bdryCube_holds_face1 I)
    (cast (congrArg (GlueElem (uaGlueData e)) (by simp only [Category.comp_id]))
      (GlueElem.unpull (uaGlueData e) (cubeLift σ) a₀K))
    ((cast_heq _ _).trans ha₀K)
    (by rw [Category.comp_id, face1_cubeLift]; exact Face.holds_comp σ (bdryCube_holds_face1 I))
  have hpull := pshGlueFam_coe_base_path_pull (uaGlueData e) (cubeLift σ)
    (𝟙 (CubeCat.prod K CubeCat.one)) a₀K
    (by rw [hface, Category.comp_id]; exact bdryCube_holds_face1 K)
  have hpath_g : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod I CubeCat.one) (_ : g₁ = g₂)
      (x₁ : GlueElem (uaGlueData e) (CubeCat.face0 K ≫ g₁))
      (x₂ : GlueElem (uaGlueData e) (CubeCat.face0 K ≫ g₂)) (_ : HEq x₁ x₂)
      (h₁ : (bdryCube I).holds (CubeCat.face1 K ≫ g₁))
      (h₂ : (bdryCube I).holds (CubeCat.face1 K ≫ g₂)),
      HEq (pshGlueFam_coe_base_path (uaGlueData e) g₁ x₁ h₁)
          (pshGlueFam_coe_base_path (uaGlueData e) g₂ x₂ h₂) := by
    rintro _ _ rfl _ _ hx _ _; cases eq_of_heq hx; rfl
  have htransport : ∀ (B₁ B₂ : FibFam.{u} (CubeCat.prod K CubeCat.one)) (_ : B₁ = B₂)
      (φ₁ φ₂ : Face (CubeCat.prod K CubeCat.one).dim) (_ : φ₁ = φ₂)
      (D₁ : GlueData B₁ φ₁) (D₂ : GlueData B₂ φ₂) (_ : HEq D₁ D₂)
      (x₁ : GlueElem D₁ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)))
      (x₂ : GlueElem D₂ (CubeCat.face0 K ≫ 𝟙 (CubeCat.prod K CubeCat.one))) (_ : HEq x₁ x₂)
      (h₁ : φ₁.holds (CubeCat.face1 K ≫ 𝟙 (CubeCat.prod K CubeCat.one)))
      (h₂ : φ₂.holds (CubeCat.face1 K ≫ 𝟙 (CubeCat.prod K CubeCat.one))),
      HEq (pshGlueFam_coe_base_path D₁ (𝟙 (CubeCat.prod K CubeCat.one)) x₁ h₁)
          (pshGlueFam_coe_base_path D₂ (𝟙 (CubeCat.prod K CubeCat.one)) x₂ h₂) := by
    rintro _ _ rfl _ _ rfl _ _ hD _ _ hx _ _; cases eq_of_heq hD; cases eq_of_heq hx; rfl
  have hr_eq : ∀ (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ I) (_ : g₁ = g₂)
      (z : B.fam.fiber g₁),
      HEq (B.fam.restr (cubeLift σ) g₂ (cast (congrArg B.fam.fiber ‹g₁ = g₂›) z))
          (B.fam.restr (cubeLift σ) g₁ z) := by
    rintro _ _ rfl _; rfl
  exact (hr_eq _ _ (by rw [Category.comp_id, Category.assoc]) _).trans
    (hnat.trans ((hpath_g _ _ rfl _ _ (cast_heq _ _) _ _).trans
      ((heq_of_eq hpull.symm).trans
        (htransport _ _ hbase _ _ hface _ _ (uaGlueData_pull_heq σ e) a₀K _ (cast_heq _ _) _ _))))

/-- Cube-pullback naturality of `strictUaCoe_betaPath`:
    pulling back the path `strictUaCoe_betaPath e a` along `σ : K ⟶ I` yields
    `strictUaCoe_betaPath (e.pull σ) (A.fam.restr σ (𝟙 I) a)`! -/
theorem strictUaCoe_betaPath_pull_heq {K I : CubeCat} (σ : K ⟶ I)
    {A B : FibFam.{u} I} (e : CubicalEquiv A B) (a : A.fam.fiber (𝟙 I)) :
    HEq (B.fam.restr (cubeLift σ) (CubeCat.wk I ≫ 𝟙 I) (strictUaCoe_betaPath e a).1)
        (strictUaCoe_betaPath (e.pull σ) (A.fam.restr σ (𝟙 I) a)).1 := by
  dsimp only [strictUaCoe_betaPath]
  have hcast : ∀ (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ I) (_ : g₁ = g₂) (z : B.fam.fiber g₁),
      HEq (B.fam.restr (cubeLift σ) g₂ (cast (congrArg B.fam.fiber ‹g₁ = g₂›) z))
          (B.fam.restr (cubeLift σ) g₁ z) := by rintro _ _ rfl _; rfl
  refine (hcast _ _ (by rw [← Category.assoc, CubeCat.face1_wk, Category.id_comp]) _).trans ?_
  refine (?_ : HEq _ _).trans (cast_heq _ _).symm
  -- Apply `B.comp.comp_natural (cubeLift σ)` on the LHS:
  refine (B.comp.comp_natural (cubeLift σ) _ _ _ _ _).trans ?_
  dsimp only [FibFam.pull, CompStruct.pull]
  have hg_eq : cubeLift (cubeLift σ) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I =
      (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K ≫ 𝟙 K) ≫ σ := by
    rw [← Category.assoc (cubeLift (cubeLift σ)), cubeLift_wk, Category.assoc,
      ← Category.assoc (cubeLift σ), cubeLift_wk, Category.comp_id, Category.comp_id, Category.assoc]
  have hface_eq : Face.subst (cubeLift σ) (bdryCube I) = bdryCube K := bdryCube_subst_cubeLift σ
  have hcomp_congr : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ I) (_ : g₁ = g₂)
      (ψ₁ ψ₂ : Face (CubeCat.prod K CubeCat.one).dim) (_ : ψ₁ = ψ₂)
      (t₁ : Tube B.fam g₁ ψ₁) (t₂ : Tube B.fam g₂ ψ₂)
      (b₁ : B.fam.fiber (CubeCat.face0 _ ≫ g₁)) (b₂ : B.fam.fiber (CubeCat.face0 _ ≫ g₂))
      (ha₁ ha₂),
      (∀ {L : CubeCat} (τ : L ⟶ CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one)
        (h₁ : (Face.subst (CubeCat.wk _) ψ₁).holds τ)
        (h₂ : (Face.subst (CubeCat.wk _) ψ₂).holds τ), HEq (t₁.val τ h₁) (t₂.val τ h₂)) →
      HEq b₁ b₂ →
      HEq (B.comp.comp g₁ ψ₁ t₁ b₁ ha₁) (B.comp.comp g₂ ψ₂ t₂ b₂ ha₂) := by
    rintro _ _ rfl _ _ rfl t₁ t₂ b₁ b₂ ha₁ ha₂ ht hb
    cases eq_of_heq hb
    have : t₁ = t₂ := PartialElem.ext fun τ hτ => eq_of_heq (ht τ hτ hτ)
    subst this; rfl
  refine hcomp_congr _ _ hg_eq _ _ hface_eq _ _ _ _ _ _ (fun {L} τ h₁ h₂ => ?_) ?_
  · -- Tube agreement:
    dsimp only [Tube.pull]
    have h0_eq : isAt0 ((τ ≫ cubeLift (cubeLift σ)) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) =
        isAt0 (τ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one)) := by
      rw [Category.assoc, cubeLift_wk, ← Category.assoc]
      exact isAt0_comp_cubeLift σ (τ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one))
    by_cases h0 : isAt0 (τ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one)) = true
    · have h0' : isAt0 ((τ ≫ cubeLift (cubeLift σ)) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) = true :=
        h0_eq.trans h0
      simp only [h0, h0', ↓reduceDIte]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      dsimp only [HSFam.pull]
      have hmap_eq : (τ ≫ cubeLift (cubeLift σ)) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I =
          (τ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K ≫ 𝟙 K) ≫ σ := by
        rw [Category.assoc, hg_eq, ← Category.assoc]
      refine (B.fam.restr_heq_of_eq hmap_eq (𝟙 I) (uaCoe e a)).trans ?_
      refine (heq_of_eq (B.fam.restr_comp _ σ (𝟙 I) (uaCoe e a))).trans ?_
      have haux : ∀ (x₁ : B.fam.fiber (σ ≫ 𝟙 I)) (x₂ : B.fam.fiber (𝟙 K ≫ σ)),
          HEq x₁ x₂ →
          HEq (B.fam.restr (τ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K ≫ 𝟙 K) (σ ≫ 𝟙 I) x₁)
              (B.fam.restr (τ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K ≫ 𝟙 K) (𝟙 K ≫ σ) x₂) := by
        intro x₁ x₂ hx
        have h1 : σ ≫ 𝟙 I = 𝟙 K ≫ σ := by rw [Category.comp_id, Category.id_comp]
        revert x₁; rw [h1]; intro x₁ hx; cases eq_of_heq hx; rfl
      exact haux _ _ (uaCoe_pull_heq σ e a)
    · have h0' : ¬ isAt0 ((τ ≫ cubeLift (cubeLift σ)) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) = true := by
        rw [h0_eq]; exact h0
      simp only [h0, h0']
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      dsimp only [HSFam.pull]
      -- Both sides restrict `fill_rev` along `sec ≫ cubeLift base_map`!
      -- Naturality of `fill_rev` under `cubeLift σ`:
      have hfill_rev : HEq
          (B.fam.restr (cubeLift σ) (CubeCat.wk I ≫ 𝟙 I)
            (cast (congrArg B.fam.fiber (by
                have h1 : CompStruct.cubeRev I ≫ CubeCat.wk I = CubeCat.wk I := CubeCat.pair_fst ..
                rw [Category.comp_id, h1]))
              (B.fam.restr (CompStruct.cubeRev I) (CubeCat.wk I)
                (B.comp.fill (CubeCat.wk I) Face.bot (PartialElem.bot B.fam (CubeCat.wk I)) (uaIn0 e a).base
                  (fun _ h => False.elim (Face.not_holds_bot h))))))
          (cast (congrArg (B.fam.pull σ).fiber (show CompStruct.cubeRev K ≫ CubeCat.wk K = CubeCat.wk K ≫ 𝟙 K by
              rw [Category.comp_id]; exact CubeCat.pair_fst ..))
            ((B.fam.pull σ).restr (CompStruct.cubeRev K) (CubeCat.wk K)
              ((B.comp.pull σ).fill (CubeCat.wk K) Face.bot (PartialElem.bot (B.fam.pull σ) (CubeCat.wk K))
                (uaIn0 (e.pull σ) (A.fam.restr σ (𝟙 I) a)).base
                (fun _ h => False.elim (Face.not_holds_bot h))))) := by
        refine (hcast _ _ (show CompStruct.cubeRev I ≫ CubeCat.wk I = CubeCat.wk I ≫ 𝟙 I by
          rw [Category.comp_id]; exact CubeCat.pair_fst ..) _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
        have hrev_comm : cubeLift σ ≫ CompStruct.cubeRev I = CompStruct.cubeRev K ≫ cubeLift σ := by
          apply CubeCat.prod_hom_ext
          · show (cubeLift σ ≫ CompStruct.cubeRev I) ≫ CubeCat.wk I = (CompStruct.cubeRev K ≫ cubeLift σ) ≫ CubeCat.wk I
            rw [Category.assoc, Category.assoc, cubeLift_wk]
            have h1 : CompStruct.cubeRev I ≫ CubeCat.wk I = CubeCat.wk I := CubeCat.pair_fst ..
            have h2 : CompStruct.cubeRev K ≫ CubeCat.wk K = CubeCat.wk K := CubeCat.pair_fst ..
            rw [h1, ← Category.assoc, h2, cubeLift_wk]
          · simp only [Category.assoc, CompStruct.cubeRev, cubeLift, CubeCat.pair_snd]
            rw [← Category.assoc, CubeCat.pair_snd]
        refine (heq_of_eq (B.fam.restr_comp (cubeLift σ) (CompStruct.cubeRev I) (CubeCat.wk I) _).symm).trans ?_
        refine (B.fam.restr_heq_of_eq hrev_comm (CubeCat.wk I) _).trans ?_
        refine (heq_of_eq (B.fam.restr_comp (CompStruct.cubeRev K) (cubeLift σ) (CubeCat.wk I) _)).trans ?_
        have hfnat := B.comp.fill_natural σ (CubeCat.wk I) Face.bot
          (PartialElem.bot B.fam (CubeCat.wk I)) (uaIn0 e a).base
          (fun _ h => False.elim (Face.not_holds_bot h))
        -- `fill_natural` connects `B.fam.restr (cubeLift σ) (wk I) (fill ...)` to `B.comp.fill (cubeLift σ ≫ wk I) ...`
        have hfill_rhs : HEq
            (B.fam.restr (cubeLift σ) (CubeCat.wk I)
              (B.comp.fill (CubeCat.wk I) Face.bot (PartialElem.bot B.fam (CubeCat.wk I)) (uaIn0 e a).base
                (fun _ h => False.elim (Face.not_holds_bot h))))
            ((B.comp.pull σ).fill (CubeCat.wk K) Face.bot (PartialElem.bot (B.fam.pull σ) (CubeCat.wk K))
              (uaIn0 (e.pull σ) (A.fam.restr σ (𝟙 I) a)).base
              (fun _ h => False.elim (Face.not_holds_bot h))) := by
          refine (heq_of_eq hfnat).trans ?_
          -- `(B.comp.pull σ).fill (wk K) Face.bot ... = B.comp.fill (wk K ≫ σ) Face.bot ...`
          have hfill_pull_eq :
              (B.comp.pull σ).fill (CubeCat.wk K) Face.bot (PartialElem.bot (B.fam.pull σ) (CubeCat.wk K))
                (uaIn0 (e.pull σ) (A.fam.restr σ (𝟙 I) a)).base (fun _ h => False.elim (Face.not_holds_bot h)) =
              B.comp.fill (CubeCat.wk K ≫ σ) Face.bot (PartialElem.bot B.fam (CubeCat.wk K ≫ σ))
                (uaIn0 (e.pull σ) (A.fam.restr σ (𝟙 I) a)).base (fun _ h => False.elim (Face.not_holds_bot h)) := by
            dsimp only [CompStruct.pull, CompStruct.fill]
            refine congrArg (cast _) ?_
            have hcc : ∀ (t₁ t₂ : Tube B.fam (CompStruct.connMeet K ≫ CubeCat.wk K ≫ σ)
                  (Face.or (Face.subst (CubeCat.wk K) Face.bot) (Face.eq0 (CubeCat.snd K CubeCat.one 0))))
                (_ : t₁ = t₂) (b : _) (ha₁ ha₂),
                B.comp.comp (CompStruct.connMeet K ≫ CubeCat.wk K ≫ σ) _ t₁ b ha₁ =
                B.comp.comp (CompStruct.connMeet K ≫ CubeCat.wk K ≫ σ) _ t₂ b ha₂ := by
              rintro _ _ rfl _ _ _; rfl
            exact hcc _ _ (PartialElem.ext fun _ _ => by
              dsimp only [PartialElem.union, CompStruct.fillTubeLeft, CompStruct.fillTubeRight]
              split_ifs <;> rfl) _ _ _
          rw [hfill_pull_eq]
          have hbot : Face.subst σ Face.bot = Face.bot := by ext ρ; rfl
          have hfc : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (_ : g₁ = g₂)
              (ψ₁ : Face K.dim) (_ : ψ₁ = Face.bot)
              (t₁ : Tube B.fam g₁ ψ₁) (t₂ : Tube B.fam g₂ Face.bot)
              (x₁ : B.fam.fiber (CubeCat.face0 K ≫ g₁)) (x₂ : B.fam.fiber (CubeCat.face0 K ≫ g₂))
              (_ : HEq x₁ x₂) ha₁ ha₂,
              HEq (B.comp.fill g₁ ψ₁ t₁ x₁ ha₁) (B.comp.fill g₂ Face.bot t₂ x₂ ha₂) := by
            rintro _ _ rfl _ rfl t₁ t₂ _ _ hx ha₁ ha₂
            cases eq_of_heq hx
            have : t₁ = t₂ := PartialElem.ext fun _ h =>
              False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot _ _).mp h))
            subst this; rfl
          have hbase_eq : HEq (cast (congrArg B.fam.fiber (show σ ≫ CubeCat.face0 I ≫ CubeCat.wk I = CubeCat.face0 K ≫ cubeLift σ ≫ CubeCat.wk I by
                rw [← Category.assoc, ← face0_cubeLift, Category.assoc]))
              (B.fam.restr σ (CubeCat.face0 I ≫ CubeCat.wk I) (uaIn0 e a).base))
              (uaIn0 (e.pull σ) (A.fam.restr σ (𝟙 I) a)).base := by
            refine (cast_heq _ _).trans ?_
            have h1 : HEq (B.fam.restr σ (CubeCat.face0 I ≫ CubeCat.wk I) (uaIn0 e a).base)
                (B.fam.restr σ (𝟙 I) (e.toMap.map (𝟙 I) a)) := by
              have haux : ∀ (g₁ g₂ : I ⟶ I) (_ : g₁ = g₂) (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂),
                  HEq x₁ x₂ → HEq (B.fam.restr σ g₁ x₁) (B.fam.restr σ g₂ x₂) := by
                rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
              exact haux _ _ (CubeCat.face0_wk I) _ _ (uaIn0_base_heq e a)
            refine h1.trans ?_
            refine (heq_of_eq (e.toMap.map_restr σ (𝟙 I) a)).trans ?_
            refine (?_ : HEq _ _).trans (uaIn0_base_heq (e.pull σ) (A.fam.restr σ (𝟙 I) a)).symm
            dsimp only [CubicalEquiv.pull, FamMap.pull]
            have haux : ∀ (f₁ f₂ : K ⟶ I) (_ : f₁ = f₂) (x₁ : A.fam.fiber f₁) (x₂ : A.fam.fiber f₂),
                HEq x₁ x₂ → HEq (e.toMap.map f₁ x₁) (e.toMap.map f₂ x₂) := by
              rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
            exact haux _ _ (by rw [Category.comp_id]) (A.fam.restr σ (𝟙 I) a) (A.fam.restr σ (𝟙 I) a) HEq.rfl
          exact hfc _ _ (cubeLift_wk σ) _ hbot _ _ _ _ hbase_eq _ _
        have hrestr_congr : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (_ : g₁ = g₂)
            (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂), HEq x₁ x₂ →
            HEq (B.fam.restr (CompStruct.cubeRev K) g₁ x₁) (B.fam.restr (CompStruct.cubeRev K) g₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact hrestr_congr _ _ (cubeLift_wk σ) _ _ hfill_rhs
      have hsec_comm :
          CubeCat.pair (𝟙 L) ((τ ≫ cubeLift (cubeLift σ)) ≫ CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one) ≫
            cubeLift ((τ ≫ cubeLift (cubeLift σ)) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I ≫ 𝟙 I) =
          (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one) ≫
            cubeLift (τ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K ≫ 𝟙 K)) ≫ cubeLift σ := by
        apply CubeCat.prod_hom_ext
        · show _ ≫ CubeCat.wk I = _ ≫ CubeCat.wk I
          have hpf1 : CubeCat.pair (𝟙 L) ((τ ≫ cubeLift (cubeLift σ)) ≫ CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one) ≫ L.wk = 𝟙 L :=
            CubeCat.pair_fst ..
          have hpf2 : CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one) ≫ L.wk = 𝟙 L :=
            CubeCat.pair_fst ..
          rw [Category.assoc, cubeLift_wk, ← Category.assoc (CubeCat.pair (𝟙 L) _), hpf1, Category.id_comp]
          rw [Category.assoc, Category.assoc, cubeLift_wk]
          rw [← Category.assoc (CubeCat.pair (𝟙 L) _ ≫ cubeLift _), Category.assoc (CubeCat.pair (𝟙 L) _), cubeLift_wk,
            ← Category.assoc (CubeCat.pair (𝟙 L) _), hpf2, Category.id_comp]
          simp only [Category.assoc, Category.comp_id]
          rw [← Category.assoc (cubeLift (cubeLift σ)), cubeLift_wk, Category.assoc, cubeLift_wk]
        · simp only [Category.assoc, cubeLift, CubeCat.pair_snd]
      refine (B.fam.restr_heq_of_eq hsec_comm (CubeCat.wk I ≫ 𝟙 I) _).trans ?_
      refine (heq_of_eq (B.fam.restr_comp _ (cubeLift σ) (CubeCat.wk I ≫ 𝟙 I) _)).trans ?_
      have haux : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (_ : g₁ = g₂)
          (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂), HEq x₁ x₂ →
          HEq (B.fam.restr (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one) ≫
                cubeLift (τ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K ≫ 𝟙 K)) g₁ x₁)
              (B.fam.restr (CubeCat.pair (𝟙 L) (τ ≫ CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one) ≫
                cubeLift (τ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K ≫ 𝟙 K)) g₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact haux _ _ (by rw [Category.comp_id, Category.comp_id, cubeLift_wk]) _ _ hfill_rev
  · -- Base agreement: `uaCoe_path e a` pulls back to `uaCoe_path (e.pull σ) (A.fam.restr σ (𝟙 I) a)`!
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
    refine (hcast _ _ (by rw [← Category.assoc, CubeCat.face0_wk, Category.id_comp]) _).trans ?_
    refine (hcast _ _ (by rw [Category.comp_id, CubeCat.face1_wk, Category.comp_id]) _).trans ?_
    exact (uaCoe_path_pull_heq σ e a).trans (cast_heq _ _).symm

/-! ## 2. Abstract Semantic `transport₀` over any Context `Γ : cSet.{4}` -/

section AbstractTransport

private lemma el_congr_zero {Γ : cSet.{4}} (u₁ u₂ : Γ ⟶ cubicalUHomSeq[1].Tm) (h : u₁ = u₂)
    (h₁ : u₁ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ)
    (h₂ : u₂ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ) :
    cubicalUHomSeq.el (by get_elem_tactic) u₁ h₁ = cubicalUHomSeq.el (by get_elem_tactic) u₂ h₂ := by
  subst h; rfl

/-- Tautological motive `(X : Type 0) (_ : Identity Type A X) ⊢ X : Type 0` over any `Γ : cSet.{4}`. -/
def transportMotive {Γ : cSet.{4}} (vA : Γ ⟶ cubicalUHomSeq[1].Tm)
    (vA_tp : vA ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ) :
    cubicalUHomSeq[1].ext ((cubicalUHomSeq.idIntro 1).weakenId vA vA_tp) ⟶ cubicalUHomSeq[0].Ty :=
  let U := (cubicalUHomSeq.homSucc 0).wkU Γ
  let vX : cubicalUHomSeq[1].ext U ⟶ cubicalUHomSeq[1].Tm := cubicalUHomSeq[1].var U
  have vX_tp : vX ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU (cubicalUHomSeq[1].ext U) :=
    (cubicalUHomSeq[1].var_tp U).trans ((cubicalUHomSeq.homSucc 0).comp_wkU _)
  cubicalUHomSeq[1].disp ((cubicalUHomSeq.idIntro 1).weakenId vA vA_tp) ≫
    cubicalUHomSeq.el (by get_elem_tactic) vX vX_tp

lemma transportMotive_substCons {Γ : cSet.{4}} (vA vB : Γ ⟶ cubicalUHomSeq[1].Tm)
    (vA_tp : vA ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ)
    (vB_tp : vB ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ)
    (p : Γ ⟶ cubicalUHomSeq[1].Tm)
    (hp : p ≫ cubicalUHomSeq[1].tp =
      cubicalUHomSeq[1].sec ((cubicalUHomSeq.homSucc 0).wkU Γ) vB vB_tp ≫
        (cubicalUHomSeq.idIntro 1).weakenId vA vA_tp) :
    cubicalUHomSeq[1].substCons (cubicalUHomSeq[1].sec ((cubicalUHomSeq.homSucc 0).wkU Γ) vB vB_tp)
      ((cubicalUHomSeq.idIntro 1).weakenId vA vA_tp) p hp ≫
    transportMotive vA vA_tp =
    cubicalUHomSeq.el (by get_elem_tactic) vB vB_tp := by
  dsimp only [transportMotive]
  rw [← Category.assoc, cubicalUHomSeq[1].substCons_disp]
  rw [cubicalUHomSeq.comp_el (by get_elem_tactic)
    (cubicalUHomSeq[1].sec ((cubicalUHomSeq.homSucc 0).wkU Γ) vB vB_tp)
    (cubicalUHomSeq[1].var ((cubicalUHomSeq.homSucc 0).wkU Γ)) _]
  exact el_congr_zero _ _ (cubicalUHomSeq[1].sec_var ((cubicalUHomSeq.homSucc 0).wkU Γ) vB vB_tp) _ _

/-- Semantic `transport₀ A B p a = @Identity.rec Type A (fun X _ => X) a B p` over any `Γ : cSet.{4}`. -/
def cubicalTransport {Γ : cSet.{4}}
    (vA vB : Γ ⟶ cubicalUHomSeq[1].Tm)
    (vA_tp : vA ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ)
    (vB_tp : vB ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ)
    (p : Γ ⟶ cubicalUHomSeq[1].Tm)
    (p_tp : p ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.idIntro 1).Id vA vB vA_tp vB_tp)
    (a : Γ ⟶ cubicalUHomSeq[0].Tm)
    (a_tp : a ≫ cubicalUHomSeq[0].tp = cubicalUHomSeq.el (by get_elem_tactic) vA vA_tp) :
    Γ ⟶ cubicalUHomSeq[0].Tm :=
  (cubicalUHomSeq.idElim 1 0).idRec vA vA_tp ((cubicalUHomSeq.idIntro 1).weakenId vA vA_tp) rfl
    (transportMotive vA vA_tp) a
    (a_tp.trans (transportMotive_substCons vA vA vA_tp vA_tp _ _).symm)
    vB vB_tp p p_tp

theorem cubicalTransport_tp {Γ : cSet.{4}}
    (vA vB : Γ ⟶ cubicalUHomSeq[1].Tm)
    (vA_tp : vA ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ)
    (vB_tp : vB ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ)
    (p : Γ ⟶ cubicalUHomSeq[1].Tm)
    (p_tp : p ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.idIntro 1).Id vA vB vA_tp vB_tp)
    (a : Γ ⟶ cubicalUHomSeq[0].Tm)
    (a_tp : a ≫ cubicalUHomSeq[0].tp = cubicalUHomSeq.el (by get_elem_tactic) vA vA_tp) :
    cubicalTransport vA vB vA_tp vB_tp p p_tp a a_tp ≫ cubicalUHomSeq[0].tp =
      cubicalUHomSeq.el (by get_elem_tactic) vB vB_tp := by
  dsimp only [cubicalTransport]
  rw [(cubicalUHomSeq.idElim 1 0).idRec_tp]
  exact transportMotive_substCons vA vB vA_tp vB_tp p _

private lemma motiveInst_disp_disp {Ctx : Type*} [Category Ctx]
    {U0 U1 : UnstructuredUniverse Ctx} (i : PolymorphicIdIntro U0 U1)
    {Γ : Ctx} {A : Γ ⟶ U0.Ty} (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A)
    (b : Γ ⟶ U0.Tm) (b_tp : b ≫ U0.tp = A)
    (p : Γ ⟶ U1.Tm) (p_tp : p ≫ U1.tp = i.Id a b a_tp b_tp) :
    i.motiveInst a a_tp b b_tp p p_tp ≫ U1.disp (i.weakenId a a_tp) ≫ U0.disp A = 𝟙 Γ := by
  simp [PolymorphicIdIntro.motiveInst]

private lemma motiveInst_disp_var {Ctx : Type*} [Category Ctx]
    {U0 U1 : UnstructuredUniverse Ctx} (i : PolymorphicIdIntro U0 U1)
    {Γ : Ctx} {A : Γ ⟶ U0.Ty} (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A)
    (b : Γ ⟶ U0.Tm) (b_tp : b ≫ U0.tp = A)
    (p : Γ ⟶ U1.Tm) (p_tp : p ≫ U1.tp = i.Id a b a_tp b_tp) :
    i.motiveInst a a_tp b b_tp p p_tp ≫ U1.disp (i.weakenId a a_tp) ≫ U0.var A = b := by
  simp [PolymorphicIdIntro.motiveInst]

private lemma motiveInst_var {Ctx : Type*} [Category Ctx]
    {U0 U1 : UnstructuredUniverse Ctx} (i : PolymorphicIdIntro U0 U1)
    {Γ : Ctx} {A : Γ ⟶ U0.Ty} (a : Γ ⟶ U0.Tm) (a_tp : a ≫ U0.tp = A)
    (b : Γ ⟶ U0.Tm) (b_tp : b ≫ U0.tp = A)
    (p : Γ ⟶ U1.Tm) (p_tp : p ≫ U1.tp = i.Id a b a_tp b_tp) :
    i.motiveInst a a_tp b b_tp p p_tp ≫ U1.var (i.weakenId a a_tp) = p := by
  simp [PolymorphicIdIntro.motiveInst]

/-- Pointwise evaluation of `cubicalTransport` when `p` has cofibration `Face.bot` and line `F`:
    it evaluates strictly to `F.comp.coe (𝟙 (I × 1)) a`! -/
theorem cubicalTransport_app_of_bot {Γ : cSet.{4}}
    (vA vB : Γ ⟶ cubicalUHomSeq[1].Tm)
    (vA_tp : vA ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ)
    (vB_tp : vB ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ)
    (p : Γ ⟶ cubicalUHomSeq[1].Tm)
    (p_tp : p ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.idIntro 1).Id vA vB vA_tp vB_tp)
    (a : Γ ⟶ cubicalUHomSeq[0].Tm)
    (a_tp : a ≫ cubicalUHomSeq[0].tp = cubicalUHomSeq.el (by get_elem_tactic) vA vA_tp)
    {I : CubeCat} (γ : Γ.obj (op I))
    (F : FibFam.{0} (CubeCat.prod I CubeCat.one))
    (hF : (transportMotive vA vA_tp |>.app (op (CubeCat.prod I CubeCat.one))
      (swanJLine vA vA_tp
        (((cubicalUHomSeq.idIntro 1).motiveInst vA vA_tp vB vB_tp p p_tp).app (op I) γ))).down = F)
    (hφ : (motiveCtxSwanElem vA vA_tp
      (((cubicalUHomSeq.idIntro 1).motiveInst vA vA_tp vB vB_tp p p_tp).app (op I) γ)).1.2 = Face.bot)
    (a₀ : F.fam.fiber (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)))
    (ha₀ : HEq (a.app (op I) γ).down.2 a₀) :
    HEq ((cubicalTransport vA vB vA_tp vB_tp p p_tp a a_tp).app (op I) γ).down.2
        (F.comp.coe (𝟙 (CubeCat.prod I CubeCat.one)) a₀) := by
  have htr : cubicalTransport vA vB vA_tp vB_tp p p_tp a a_tp =
      (cubicalUHomSeq.idIntro 1).motiveInst vA vA_tp vB vB_tp p p_tp ≫
        swanJElim.{1, 0, 4} vA vA_tp (transportMotive vA vA_tp) a
          (a_tp.trans (transportMotive_substCons vA vA vA_tp vA_tp _ _).symm) := rfl
  rw [htr]
  dsimp only [swanJElim, NatTrans.comp_app, types_comp_apply]
  refine (cast_heq _ _).trans ?_
  dsimp only [CompStruct.coe]
  have hcomp_heq : ∀ (F₁ F₂ : FibFam.{0} (CubeCat.prod I CubeCat.one)) (_ : F₁ = F₂)
      (φ₁ : Face I.dim) (_ : φ₁ = Face.bot)
      (t₁ : Tube F₁.fam (𝟙 (CubeCat.prod I CubeCat.one)) φ₁)
      (t₂ : Tube F₂.fam (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot)
      (b₁ : F₁.fam.fiber (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)))
      (b₂ : F₂.fam.fiber (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)))
      (_ : HEq b₁ b₂) ha₁ ha₂,
      HEq (F₁.comp.comp (𝟙 (CubeCat.prod I CubeCat.one)) φ₁ t₁ b₁ ha₁)
          (F₂.comp.comp (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot t₂ b₂ ha₂) := by
    rintro _ _ rfl _ rfl t₁ t₂ _ _ hb ha₁ ha₂
    cases eq_of_heq hb
    have : t₁ = t₂ := PartialElem.ext fun _ h =>
      False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot _ _).mp h))
    subst this; rfl
  refine hcomp_heq _ F hF _ hφ _ _ _ a₀ ?_ _ _
  refine (cast_heq _ _).trans ?_
  let x := ((cubicalUHomSeq.idIntro 1).motiveInst vA vA_tp vB vB_tp p p_tp).app (op I) γ
  have hγ_eq : x.1.1 = γ := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (motiveInst_disp_disp (cubicalUHomSeq.idIntro 1) vA vA_tp vB vB_tp p p_tp) (op I)) γ
    dsimp only [NatTrans.comp_app, types_comp_apply,
      CategoryTheory.NatTrans.id_app, types_id_apply, id_eq] at h
    exact h
  have ha_eq : ∀ (γ₁ γ₂ : Γ.obj (op I)), γ₁ = γ₂ → HEq (a.app (op I) γ₁).down.2 (a.app (op I) γ₂).down.2 := by
    rintro _ _ rfl; rfl
  exact (ha_eq x.1.1 γ hγ_eq).trans ha₀

theorem transportMotive_app {Γ : cSet.{4}}
    (vA : Γ ⟶ cubicalUHomSeq[1].Tm)
    (vA_tp : vA ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ)
    {I : CubeCat} (y : ((cubicalUHomSeq.idIntro 1).motiveCtx vA vA_tp).obj (op I)) :
    ((transportMotive vA vA_tp).app (op I) y).down = y.1.2 := by
  dsimp only [transportMotive]
  have h1 := cubicalUHomSeq_el_zero_app
    (cubicalUHomSeq[1].var ((cubicalUHomSeq.homSucc 0).wkU Γ))
    ((cubicalUHomSeq[1].var_tp _).trans ((cubicalUHomSeq.homSucc 0).comp_wkU _))
    ((cubicalUHomSeq[1].disp ((cubicalUHomSeq.idIntro 1).weakenId vA vA_tp)).app (op I) y)
  exact h1.trans (eq_of_heq (cast_heq _ _))

/-- Abstract evaluation of `cubicalTransport` when `p` evaluates to `strictUaSwan e`:
    it evaluates strictly to `strictUaCoe e a`! -/
theorem cubicalTransport_app_of_strictUa {Γ : cSet.{4}}
    (vA vB : Γ ⟶ cubicalUHomSeq[1].Tm)
    (vA_tp : vA ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ)
    (vB_tp : vB ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ)
    (p : Γ ⟶ cubicalUHomSeq[1].Tm)
    (p_tp : p ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.idIntro 1).Id vA vB vA_tp vB_tp)
    (a : Γ ⟶ cubicalUHomSeq[0].Tm)
    (a_tp : a ≫ cubicalUHomSeq[0].tp = cubicalUHomSeq.el (by get_elem_tactic) vA vA_tp)
    {I : CubeCat} (γ : Γ.obj (op I))
    {A B : FibFam.{0} I} (e : CubicalEquiv A B)
    (hA : ((cubicalUHomSeq.el (by get_elem_tactic) vA vA_tp).app (op I) γ).down = A)
    (hB : ((cubicalUHomSeq.el (by get_elem_tactic) vB vB_tp).app (op I) γ).down = B)
    (hp : HEq (p.app (op I) γ).down.2 (strictUaSwan e))
    (aI : A.fam.fiber (𝟙 I)) (haI : HEq (a.app (op I) γ).down.2 aI) :
    HEq ((cubicalTransport vA vB vA_tp vB_tp p p_tp a a_tp).app (op I) γ).down.2
        (strictUaCoe e aI) := by
  let x := ((cubicalUHomSeq.idIntro 1).motiveInst vA vA_tp vB vB_tp p p_tp).app (op I) γ
  have hγ : x.1.1 = γ := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (motiveInst_disp_disp (cubicalUHomSeq.idIntro 1) vA vA_tp vB vB_tp p p_tp) (op I)) γ
    dsimp only [NatTrans.comp_app, types_comp_apply,
      CategoryTheory.NatTrans.id_app, types_id_apply, id_eq] at h
    exact h
  have hsnd : ∀ {z₁ z₂ : ULift (Σ X : FibFam.{1} I, X.fam.fiber (𝟙 I))}, z₁ = z₂ → HEq z₁.down.2 z₂.down.2 := by
    rintro _ _ rfl; rfl
  have hvB_eq : HEq x.1.2 (vB.app (op I) γ).down.2 := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (motiveInst_disp_var (cubicalUHomSeq.idIntro 1) vA vA_tp vB vB_tp p p_tp) (op I)) γ
    exact hsnd h
  have hsw : HEq (motiveCtxSwanElem vA vA_tp x) (strictUaSwan e) := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (motiveInst_var (cubicalUHomSeq.idIntro 1) vA vA_tp vB vB_tp p p_tp) (op I)) γ
    exact (cast_heq _ _).trans ((hsnd h).trans hp)
  have ha1_eq : cast (congrArg (fun X : FibFam.{1} I => X.fam.fiber (𝟙 I))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app vA_tp (op I)) x.1.1)))
      (vA.app (op I) x.1.1).down.2 = A := by
    rw [hγ]; exact (cubicalUHomSeq_el_zero_app vA vA_tp γ).symm.trans hA
  have hb1_eq : x.1.2 = B := by
    have h2 := (cubicalUHomSeq_el_zero_app vB vB_tp γ).symm.trans hB
    exact eq_of_heq (hvB_eq.trans ((cast_heq _ _).symm.trans (heq_of_eq h2)))
  have hsw_proj : ∀ (a₁ b₁ a₂ b₂ : (univFibFam.{0} I).fam.fiber (𝟙 I))
      (_ : a₁ = a₂) (_ : b₁ = b₂)
      (s₁ : SwanIdElem (univFibFam.{0} I).fam a₁ b₁ (𝟙 I))
      (s₂ : SwanIdElem (univFibFam.{0} I).fam a₂ b₂ (𝟙 I)),
      HEq s₁ s₂ → s₁.1.2 = s₂.1.2 ∧ (swanToPath s₁).1 = (swanToPath s₂).1 := by
    rintro _ _ _ _ rfl rfl _ _ hs; cases eq_of_heq hs; exact ⟨rfl, rfl⟩
  have hproj := hsw_proj _ _ A B ha1_eq hb1_eq (motiveCtxSwanElem vA vA_tp x) (strictUaSwan e) hsw
  dsimp only [strictUaCoe]
  refine (cubicalTransport_app_of_bot vA vB vA_tp vB_tp p p_tp a a_tp γ (strictUaFam e) ?_ hproj.1
    (cast (congrArg (fun X : FibFam.{0} I => X.fam.fiber (𝟙 I)) (strictUaFam_face0 e).symm) aI)
    (haI.trans (cast_heq _ _).symm)).trans (cast_heq _ _).symm
  exact (transportMotive_app vA vA_tp (swanJLine vA vA_tp x)).trans hproj.2

/-- First projection `fibUAtSigFst` for `fibUAtSig` at level 0 via `fibUAt_polySigma.{0, 4}.fst`. -/
def fibUAtSigFst {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    (p : Γ ⟶ fibUAt.{0, 4}.Tm) (p_tp : p ≫ fibUAt.{0, 4}.tp = fibUAtSig B) :
    Γ ⟶ fibUAt.{0, 4}.Tm :=
  fibUAt_polySigma.{0, 4}.fst B p p_tp

theorem fibUAtSigFst_tp {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    (p : Γ ⟶ fibUAt.{0, 4}.Tm) (p_tp : p ≫ fibUAt.{0, 4}.tp = fibUAtSig B) :
    fibUAtSigFst B p p_tp ≫ fibUAt.{0, 4}.tp = A :=
  fibUAt_polySigma.{0, 4}.fst_tp B p p_tp

theorem fibUAtSigFst_tp_pt {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    (p : Γ ⟶ fibUAt.{0, 4}.Tm) (p_tp : p ≫ fibUAt.{0, 4}.tp = fibUAtSig B)
    {I : CubeCat} (γ : Γ.obj (op I)) :
    ((fibUAtSigFst B p p_tp).app (op I) γ).down.1 = (A.app (op I) γ).down :=
  congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (fibUAtSigFst_tp B p p_tp) (op I)) γ)

/-- Abstract first-projection application `e.1 a : B` over any `dE : Δ ⟶ Γ`, `A B : Γ ⟶ Ty₀`,
    predicate `P` on `A → B`, and `eVar : Δ ⟶ Tm₀` of type `dE ≫ fibUAtSig P` (never mentions `Eq₂`!). -/
def cubicalFstApply {Γ Δ : cSet.{4}} (dE : Δ ⟶ Γ) (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    (P : fibUAt.{0, 4}.ext (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ⟶ fibUAt.{0, 4}.Ty)
    (eVar : Δ ⟶ fibUAt.{0, 4}.Tm) (heVar : eVar ≫ fibUAt.{0, 4}.tp = dE ≫ fibUAtSig P) :
    fibUAt.{0, 4}.ext (dE ≫ A) ⟶ fibUAt.{0, 4}.Tm :=
  let Arr : Γ ⟶ fibUAt.{0, 4}.Ty := fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)
  have he_tp : eVar ≫ fibUAt.{0, 4}.tp =
      fibUAtSig (fibUAt.{0, 4}.substWk dE Arr (dE ≫ Arr) rfl ≫ P) :=
    heVar.trans (fibUAt_polySigma.{0, 4}.Sig_comp dE Arr rfl P).symm
  let fTm : Δ ⟶ fibUAt.{0, 4}.Tm :=
    fibUAtSigFst (fibUAt.{0, 4}.substWk dE Arr (dE ≫ Arr) rfl ≫ P) eVar he_tp
  have hf_tp : fTm ≫ fibUAt.{0, 4}.tp =
      fibUAtPi (fibUAt.{0, 4}.disp (dE ≫ A) ≫ (dE ≫ B)) := by
    have h1 := fibUAtSigFst_tp
      (fibUAt.{0, 4}.substWk dE Arr (dE ≫ Arr) rfl ≫ P) eVar he_tp
    refine h1.trans ((fibUAt_polyPi.{0, 4}.Pi_comp dE A rfl (fibUAt.{0, 4}.disp A ≫ B)).symm.trans ?_)
    change fibUAtPi _ = fibUAtPi _
    congr 1
    rw [← Category.assoc, fibUAt.{0, 4}.substWk_disp, Category.assoc]
  fibUAtUnLam (fibUAt.{0, 4}.disp (dE ≫ A) ≫ (dE ≫ B)) fTm hf_tp

theorem cubicalFstApply_tp {Γ Δ : cSet.{4}} (dE : Δ ⟶ Γ) (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    (P : fibUAt.{0, 4}.ext (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ⟶ fibUAt.{0, 4}.Ty)
    (eVar : Δ ⟶ fibUAt.{0, 4}.Tm) (heVar : eVar ≫ fibUAt.{0, 4}.tp = dE ≫ fibUAtSig P) :
    cubicalFstApply dE A B P eVar heVar ≫ fibUAt.{0, 4}.tp =
      fibUAt.{0, 4}.disp (dE ≫ A) ≫ (dE ≫ B) := by
  dsimp only [cubicalFstApply]
  exact fibUAtUnLam_tp _ _ _

theorem fibUAt_sec_app {Γ : cSet.{4}} (A : Γ ⟶ fibUAt.{0, 4}.Ty)
    (t : Γ ⟶ fibUAt.{0, 4}.Tm) (ht : t ≫ fibUAt.{0, 4}.tp = A)
    {I : CubeCat} (γ : Γ.obj (op I)) :
    (fibUAt.{0, 4}.sec A t ht).app (op I) γ =
      ⟨γ, cast (congrArg (fun X : FibFam.{0} I => X.fam.fiber (𝟙 I))
        (show ((t ≫ fibUAt.{0, 4}.tp).app (op I) γ).down = (A.app (op I) γ).down from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ht (op I)) γ)))
        (t.app (op I) γ).down.2⟩ := by
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (fibUAt.{0, 4}.sec_disp A t ht) (op I)) γ
  have h2 := congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (fibUAt.{0, 4}.sec_var A t ht) (op I)) γ)
  dsimp only [NatTrans.comp_app, types_comp_apply, NatTrans.id_app, types_id_apply, fibUAt] at h1 h2
  refine Sigma.ext h1 ?_
  have hsnd : ∀ {x y : Σ X : FibFam.{0} I, X.fam.fiber (𝟙 I)}, x = y → HEq x.2 y.2 := by
    rintro _ _ rfl; rfl
  exact (hsnd h2).trans (cast_heq _ _).symm

theorem fibUAtSigFst_app {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    (p : Γ ⟶ fibUAt.{0, 4}.Tm) (p_tp : p ≫ fibUAt.{0, 4}.tp = fibUAtSig B)
    {I : CubeCat} (γ : Γ.obj (op I)) :
    HEq ((fibUAtSigFst B p p_tp).app (op I) γ).down.2
      (cast (congrArg (fun X : FibFam.{0} I => X.fam.fiber (𝟙 I))
        (show ((p ≫ fibUAt.{0, 4}.tp).app (op I) γ).down = ((fibUAtSig B).app (op I) γ).down from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app p_tp (op I)) γ)))
        (p.app (op I) γ).down.2).1 := by
  dsimp only [fibUAtSigFst, fibUAt_polySigma, PolymorphicSigma.mk', PolymorphicSigma.fst,
    NatTrans.comp_app, types_comp_apply]
  rw [fibUAt_sec_app]
  rfl

theorem fibUAtUnLam_app_eq {Γ : cSet.{4}} {A : Γ ⟶ fibUAt.{0, 4}.Ty}
    (B : fibUAt.{0, 4}.ext A ⟶ fibUAt.{0, 4}.Ty)
    (f : Γ ⟶ fibUAt.{0, 4}.Tm) (hf : f ≫ fibUAt.{0, 4}.tp = fibUAtPi B)
    {I : CubeCat} (γ : (fibUAt.{0, 4}.ext A).obj (op I)) :
    HEq ((fibUAtUnLam B f hf).app (op I) γ).down.2
      ((cast (congrArg (fun X : FibFam.{0} I => X.fam.fiber (𝟙 I))
        (show ((f ≫ fibUAt.{0, 4}.tp).app (op I) γ.1).down = ((fibUAtPi B).app (op I) γ.1).down from
          congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op I)) γ.1)))
        (f.app (op I) γ.1).down.2).1 (𝟙 I) γ.2) := by
  dsimp only [fibUAtUnLam]
  exact cast_heq _ _

theorem cubicalFstApply_app_eq {Γ Δ : cSet.{4}} (dE : Δ ⟶ Γ) (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    (P : fibUAt.{0, 4}.ext (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ⟶ fibUAt.{0, 4}.Ty)
    (eVar : Δ ⟶ fibUAt.{0, 4}.Tm) (heVar : eVar ≫ fibUAt.{0, 4}.tp = dE ≫ fibUAtSig P)
    {I : CubeCat}
    (γ : (fibUAt.{0, 4}.ext (dE ≫ A)).obj (op I))
    (f : ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) (dE.app (op I) γ.1)).down.fam.fiber (𝟙 I))
    (hf : HEq ((cast (congrArg (fun X : FibFam.{0} I => X.fam.fiber (𝟙 I))
      (show ((eVar ≫ fibUAt.{0, 4}.tp).app (op I) γ.1).down = ((fibUAtSig P).app (op I) (dE.app (op I) γ.1)).down from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app heVar (op I)) γ.1)))
      (eVar.app (op I) γ.1).down.2).1) f) :
    HEq ((cubicalFstApply dE A B P eVar heVar).app (op I) γ).down.2
        ((famMapOfSemanticFn A B (dE.app (op I) γ.1) f).map (𝟙 I) γ.2) := by
  cases eq_of_heq hf
  dsimp only [cubicalFstApply, famMapOfSemanticFn]
  refine (fibUAtUnLam_app_eq _ _ _ γ).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
  have hBpi_eq : fibUAtDepFibFam (fibUAt.{0, 4}.disp (dE ≫ A) ≫ dE ≫ B) I γ.1 =
      fibUAtDepFibFam (fibUAt.{0, 4}.disp A ≫ B) I (dE.app (op I) γ.1) := by
    have h1 : fibUAt.{0, 4}.disp (dE ≫ A) ≫ dE ≫ B =
        fibUAt.{0, 4}.substWk dE A (dE ≫ A) rfl ≫ fibUAt.{0, 4}.disp A ≫ B := by
      rw [← Category.assoc, ← Category.assoc, fibUAt.{0, 4}.substWk_disp]
    rw [h1]
    exact eq_of_heq (fibUAtDepFibFam_substWk dE rfl (fibUAt.{0, 4}.disp A ≫ B) I γ.1)
  have hfn : ∀ (A₀ : FibFam.{0} I) (B₁ B₂ : DepFibFam.{0} A₀) (_ : B₁ = B₂)
      (T₁ T₂ : FibFam.{0} I) (_ : T₁ = T₂)
      (g₁ : T₁.fam.fiber (𝟙 I)) (g₂ : T₂.fam.fiber (𝟙 I)),
      HEq g₁ g₂ →
      ∀ (h1 : T₁ = fibPiFam A₀ B₁) (h2 : T₂ = fibPiFam A₀ B₂) (a : A₀.fam.fiber (𝟙 I)),
      HEq ((cast (congrArg (fun X : FibFam.{0} I => X.fam.fiber (𝟙 I)) h1) g₁).1 (𝟙 I) a)
          ((cast (congrArg (fun X : FibFam.{0} I => X.fam.fiber (𝟙 I)) h2) g₂).1 (𝟙 I) a) := by
    rintro _ _ _ rfl _ _ rfl _ _ hg h1 h2 a; cases eq_of_heq hg; rfl
  refine hfn _ _ _ hBpi_eq _ _ ?_ _ _ ?_ ?_ rfl γ.2
  · exact fibUAtSigFst_tp_pt _ _ _ γ.1
  · refine (fibUAtSigFst_app _ _ _ γ.1).trans ?_
    have hB_eq : fibUAtDepFibFam
        (fibUAt.{0, 4}.substWk dE (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) _ rfl ≫ P) I γ.1 =
        fibUAtDepFibFam P I (dE.app (op I) γ.1) :=
      eq_of_heq (fibUAtDepFibFam_substWk dE rfl P I γ.1)
    have hcast2 : ∀ (X : FibFam.{0} I) (A₀ : FibFam.{0} I) (B₁ B₂ : DepFibFam.{0} A₀)
        (_ : B₁ = B₂) (h1 : X = fibSigmaFam A₀ B₁) (h2 : X = fibSigmaFam A₀ B₂)
        (z : X.fam.fiber (𝟙 I)),
        (cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (𝟙 I)) h2) z).1 =
        (cast (congrArg (fun Y : FibFam.{0} I => Y.fam.fiber (𝟙 I)) h1) z).1 := by
      rintro _ _ _ _ rfl h1 h2 z; rfl
    have he1 : (eVar.app (op I) γ.1).down.1 =
        fibSigmaFam ((fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)).app (op I) (dE.app (op I) γ.1)).down
          (fibUAtDepFibFam P I (dE.app (op I) γ.1)) :=
      show ((eVar ≫ fibUAt.{0, 4}.tp).app (op I) γ.1).down = _ from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app heVar (op I)) γ.1)
    exact heq_of_eq (hcast2 _ _ _ _ hB_eq.symm he1
      (he1.trans (congrArg (fibSigmaFam _) hB_eq.symm)) (eVar.app (op I) γ.1).down.2)
  · have hPi : dE ≫ fibUAtPi (fibUAt.{0, 4}.disp A ≫ B) =
        fibUAtPi (fibUAt.{0, 4}.disp (dE ≫ A) ≫ dE ≫ B) := by
      refine (fibUAt_polyPi.{0, 4}.Pi_comp dE A rfl
        (fibUAt.{0, 4}.disp A ≫ B)).symm.trans ?_
      change fibUAtPi _ = fibUAtPi _
      congr 1
      rw [← Category.assoc, fibUAt.{0, 4}.substWk_disp, Category.assoc]
    exact (fibUAtSigFst_tp_pt _ _ _ γ.1).trans
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hPi (op I)) γ.1))

/-- Wrapper of `cubicalFstApply` typed directly over `(Δ.snoc _ (dE ≫ A)).1` so callers
    using `CObj.snoc` never unfold `cubicalUHomSeq[0]` against `fibUAt.{0, 4}`. -/
def cubicalFstApply₀ {Γ : cSet.{4}} (Δ : cubicalUHomSeq.CObj) (dE : Δ.1 ⟶ Γ)
    (A B : Γ ⟶ cubicalUHomSeq[0].Ty)
    (P : fibUAt.{0, 4}.ext (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ⟶ fibUAt.{0, 4}.Ty)
    (eVar : Δ.1 ⟶ cubicalUHomSeq[0].Tm) (heVar : eVar ≫ cubicalUHomSeq[0].tp = dE ≫ fibUAtSig P) :
    (Δ.snoc (by get_elem_tactic) (dE ≫ A)).1 ⟶ cubicalUHomSeq[0].Tm :=
  cubicalFstApply dE A B P eVar heVar

theorem cubicalFstApply₀_tp {Γ : cSet.{4}} (Δ : cubicalUHomSeq.CObj) (dE : Δ.1 ⟶ Γ)
    (A B : Γ ⟶ cubicalUHomSeq[0].Ty)
    (P : fibUAt.{0, 4}.ext (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ⟶ fibUAt.{0, 4}.Ty)
    (eVar : Δ.1 ⟶ cubicalUHomSeq[0].Tm) (heVar : eVar ≫ cubicalUHomSeq[0].tp = dE ≫ fibUAtSig P) :
    cubicalFstApply₀ Δ dE A B P eVar heVar ≫ cubicalUHomSeq[0].tp =
      ((cubicalUHomSeq[0].disp (dE ≫ A) : (Δ.snoc (by get_elem_tactic) (dE ≫ A)).1 ⟶ Δ.1) ≫ (dE ≫ B)) :=
  cubicalFstApply_tp dE A B P eVar heVar

theorem cubicalFstApply₀_app_eq_of {Γ : cSet.{4}} (Δ : cubicalUHomSeq.CObj) (dE : Δ.1 ⟶ Γ)
    (A B : Γ ⟶ cubicalUHomSeq[0].Ty)
    (P : fibUAt.{0, 4}.ext (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ⟶ fibUAt.{0, 4}.Ty)
    (eVar : Δ.1 ⟶ cubicalUHomSeq[0].Tm) (heVar : eVar ≫ cubicalUHomSeq[0].tp = dE ≫ fibUAtSig P)
    {I : CubeCat}
    (γ : (Δ.snoc (by get_elem_tactic) (dE ≫ A)).1.obj (op I))
    {δ : Δ.1.obj (op I)} (hδ : γ.1 = δ)
    {x : Γ.obj (op I)} (hx : dE.app (op I) δ = x)
    {e : ((fibUAtSig P).app (op I) x).down.fam.fiber (𝟙 I)}
    (he : HEq (eVar.app (op I) δ).down.2 e)
    {a : (A.app (op I) x).down.fam.fiber (𝟙 I)}
    (ha : HEq γ.2 a) :
    HEq ((cubicalFstApply₀ Δ dE A B P eVar heVar).app (op I) γ).down.2
        ((famMapOfSemanticFn A B x e.1).map (𝟙 I) a) := by
  subst hδ
  subst hx
  cases eq_of_heq ha
  refine cubicalFstApply_app_eq dE A B P eVar heVar γ e.1 ?_
  have hcast_eq : cast (congrArg (fun X : FibFam.{0} I => X.fam.fiber (𝟙 I))
      (show ((eVar ≫ cubicalUHomSeq[0].tp).app (op I) γ.1).down =
            ((fibUAtSig P).app (op I) (dE.app (op I) γ.1)).down from
        congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app heVar (op I)) γ.1)))
      (eVar.app (op I) γ.1).down.2 = e :=
    eq_of_heq ((cast_heq _ _).trans he)
  exact heq_of_eq (congrArg Sigma.fst hcast_eq)

attribute [local irreducible] fibUAtEquivBody in
theorem cubicalFstApply₀_equiv_app_eq {Γ : cSet.{4}} (Δ : cubicalUHomSeq.CObj) (dE : Δ.1 ⟶ Γ)
    (A B F : Γ ⟶ cubicalUHomSeq[0].Ty) (hF : F = fibUAtEquiv A B)
    (eVar : Δ.1 ⟶ cubicalUHomSeq[0].Tm)
    (heVar : eVar ≫ cubicalUHomSeq[0].tp = dE ≫ fibUAtSig (fibUAtEquivBody A B))
    {I : CubeCat}
    (γ : (Δ.snoc (by get_elem_tactic) (dE ≫ A)).1.obj (op I))
    {x : Γ.obj (op I)} (hx : dE.app (op I) γ.1 = x)
    {e : (F.app (op I) x).down.fam.fiber (𝟙 I)}
    (he : HEq (eVar.app (op I) γ.1).down.2 e)
    {a : (A.app (op I) x).down.fam.fiber (𝟙 I)}
    (ha : HEq γ.2 a) :
    HEq ((cubicalFstApply₀ Δ dE A B (fibUAtEquivBody A B) eVar heVar).app (op I) γ).down.2
        ((cubicalEquivOfSemanticEquiv A B x
            (cast (congrArg (fun X : FibFam.{0} I => X.fam.fiber (𝟙 I))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op I)) x))) e)).toMap.map (𝟙 I) a) := by
  subst hF
  dsimp only [cubicalEquivOfSemanticEquiv]
  exact cubicalFstApply₀_app_eq_of Δ dE A B (fibUAtEquivBody A B) eVar heVar γ rfl hx he ha

theorem cubicalUHomSeq0_disp_app (Γ : cubicalUHomSeq.CObj) (A : Γ.1 ⟶ cubicalUHomSeq[0].Ty)
    {I : CubeCat} (γ : (Γ.snoc (by get_elem_tactic) A).1.obj (op I)) :
    (cubicalUHomSeq[0].disp A).app (op I) γ = γ.1 := rfl

theorem cubicalUHomSeq0_var_app (Γ : cubicalUHomSeq.CObj) (A : Γ.1 ⟶ cubicalUHomSeq[0].Ty)
    {I : CubeCat} (γ : (Γ.snoc (by get_elem_tactic) A).1.obj (op I)) :
    ((cubicalUHomSeq[0].var A).app (op I) γ).down.2 = γ.2 := rfl

theorem cubicalUHomSeq0_var_tp_pt (Γ : cubicalUHomSeq.CObj) (A : Γ.1 ⟶ cubicalUHomSeq[0].Ty)
    {I : CubeCat} (γ : (Γ.snoc (l := 0) (by get_elem_tactic) A).1.obj (op I)) :
    ((cubicalUHomSeq[0].var A).app (op I) γ).down.1 = (A.app (op I) γ.1).down := rfl

theorem fibUAtToCubical0ExtHom_app {Γ : cubicalUHomSeq.CObj} (F : Γ.1 ⟶ fibUAt.{0, 4}.Ty)
    (t : fibUAt.{0, 4}.ext F ⟶ fibUAt.{1, 4}.Tm)
    {I : CubeCat} (γ : (Γ.snoc (l := 0) (by get_elem_tactic) F).1.obj (op I)) :
    (CubicalUaCtx.fibUAtToCubical0ExtHom F t).app (op I) γ = t.app (op I) γ := rfl

def cubical0ExtSnd (Γ : cubicalUHomSeq.CObj) (F : Γ.1 ⟶ cubicalUHomSeq[0].Ty)
    {I : CubeCat} (γ : (Γ.snoc (l := 0) (by get_elem_tactic) F).1.obj (op I)) :
    (F.app (op I) γ.1).down.fam.fiber (𝟙 I) := γ.2

theorem cubical0ExtSnd_map_heq (Γ : cubicalUHomSeq.CObj) (F : Γ.1 ⟶ cubicalUHomSeq[0].Ty)
    {I K : CubeCat} (σ : K ⟶ I) (δ : (Γ.snoc (l := 0) (by get_elem_tactic) F).1.obj (op I)) :
    HEq ((F.app (op I) δ.1).down.fam.restr σ (𝟙 I) (cubical0ExtSnd Γ F δ))
        (cubical0ExtSnd Γ F ((Γ.snoc (l := 0) (by get_elem_tactic) F).1.map σ.op δ)) :=
  (cast_heq _ _).symm

theorem cubicalUHomSeq0_var_app_heq (Γ : cubicalUHomSeq.CObj) (A : Γ.1 ⟶ cubicalUHomSeq[0].Ty)
    {I : CubeCat} (γ : (Γ.snoc (l := 0) (by get_elem_tactic) A).1.obj (op I)) :
    HEq ((cubicalUHomSeq[0].var A).app (op I) γ).down.2 (cubical0ExtSnd Γ A γ) :=
  HEq.rfl

theorem cubicalUHomSeq0_snoc_map_fst (Γ : cubicalUHomSeq.CObj) (F : Γ.1 ⟶ cubicalUHomSeq[0].Ty)
    {I K : CubeCat} (σ : K ⟶ I) (δ : (Γ.snoc (l := 0) (by get_elem_tactic) F).1.obj (op I)) :
    ((Γ.snoc (l := 0) (by get_elem_tactic) F).1.map σ.op δ).1 = Γ.1.map σ.op δ.1 := rfl

theorem cubicalEquivOfSemanticEquiv_pull_heq {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I K : CubeCat} (σ : K ⟶ I) (γ : Γ.obj (op I)) (γ' : Γ.obj (op K)) (hγ : Γ.map σ.op γ = γ')
    (e₁ : ((fibUAtEquiv A B).app (op I) γ).down.fam.fiber (𝟙 I))
    (e₂ : ((fibUAtEquiv A B).app (op K) γ').down.fam.fiber (𝟙 K))
    (he : HEq (((fibUAtEquiv A B).app (op I) γ).down.fam.restr σ (𝟙 I) e₁) e₂) :
    HEq ((cubicalEquivOfSemanticEquiv A B γ e₁).pull σ) (cubicalEquivOfSemanticEquiv A B γ' e₂) := by
  subst hγ
  exact cubicalEquivOfSemanticEquiv_pull A B σ γ e₁ e₂ he

theorem fibUAtToCubical0ExtHom_strictUa_app {Γ : cubicalUHomSeq.CObj}
    (A B F : Γ.1 ⟶ fibUAt.{0, 4}.Ty)
    (toEquiv : ∀ {I : CubeCat} (γ : Γ.1.obj (op I)),
      (F.app (op I) γ).down.fam.fiber (𝟙 I) →
      CubicalEquiv (A.app (op I) γ).down (B.app (op I) γ).down)
    (toEquiv_pull : ∀ {I J : CubeCat} (σ : J ⟶ I) (γ : Γ.1.obj (op I))
      (e₁ : (F.app (op I) γ).down.fam.fiber (𝟙 I))
      (e₂ : (F.app (op J) (Γ.1.map σ.op γ)).down.fam.fiber (𝟙 J)),
      HEq ((F.app (op I) γ).down.fam.restr σ (𝟙 I) e₁) e₂ →
      HEq ((toEquiv γ e₁).pull σ) (toEquiv (Γ.1.map σ.op γ) e₂))
    {I : CubeCat} (γ : (Γ.snoc (l := 0) (by get_elem_tactic) F).1.obj (op I)) :
    ((CubicalUaCtx.fibUAtToCubical0ExtHom F (fibUAtStrictUaOfMap A B F toEquiv toEquiv_pull)).app (op I) γ).down.2 =
      strictUaSwan (toEquiv γ.1 (cubical0ExtSnd Γ F γ)) := rfl

theorem cubicalEquivOfSemanticEquiv_toMap_cast {Γ : cSet.{4}} (A B : Γ ⟶ fibUAt.{0, 4}.Ty)
    {I : CubeCat} (γ : Γ.obj (op I))
    (e : ((fibUAtEquiv A B).app (op I) γ).down.fam.fiber (𝟙 I))
    (h : ((fibUAtEquiv A B).app (op I) γ).down = ((fibUAtSig (fibUAtEquivBody A B)).app (op I) γ).down) :
    (cubicalEquivOfSemanticEquiv A B γ e).toMap =
      famMapOfSemanticFn A B γ (cast (congrArg (fun X : FibFam.{0} I => X.fam.fiber (𝟙 I)) h) e).1 := rfl

theorem cubicalIdIntro0_Id_app {Γ : cSet.{4}} {B : Γ ⟶ cubicalUHomSeq[0].Ty}
    (a b : Γ ⟶ cubicalUHomSeq[0].Tm)
    (ha : a ≫ cubicalUHomSeq[0].tp = B) (hb : b ≫ cubicalUHomSeq[0].tp = B)
    {I : CubeCat} (γ : Γ.obj (op I))
    {B' : FibFam.{0} I} (hB : (B.app (op I) γ).down = B')
    {x y : B'.fam.fiber (𝟙 I)}
    (hx : HEq (a.app (op I) γ).down.2 x) (hy : HEq (b.app (op I) γ).down.2 y) :
    (((cubicalUHomSeq.idIntro 0).Id a b ha hb).app (op I) γ).down = fibSwanIdFam B' x y := by
  have hfib_congr : ∀ (B₁ B₂ : FibFam.{0} I) (_ : B₁ = B₂)
      (x₁ : B₁.fam.fiber (𝟙 I)) (x₂ : B₂.fam.fiber (𝟙 I)) (_ : HEq x₁ x₂)
      (y₁ : B₁.fam.fiber (𝟙 I)) (y₂ : B₂.fam.fiber (𝟙 I)) (_ : HEq y₁ y₂),
      fibSwanIdFam B₁ x₁ y₁ = fibSwanIdFam B₂ x₂ y₂ := by
    rintro _ _ rfl _ _ hx _ _ hy; cases eq_of_heq hx; cases eq_of_heq hy; rfl
  exact hfib_congr (B.app (op I) γ).down B' hB
    _ x ((cast_heq _ _).trans hx) _ y ((cast_heq _ _).trans hy)

/-- Abstract `ua₀_beta` term over any `Δ : CObj`, `dE : Δ.1 ⟶ Γ`, `A B : Γ ⟶ Ty₀`, and
    natural `toEquiv : Δ.1(I) → CubicalEquiv A(dE δ) B(dE δ)`, typed directly over
    `(Δ.snoc _ (dE ≫ A)).1` so callers using `Γ₄ = Γ₃.snoc _ A₃` never unfold `Γ₃` or `Eq₂`! -/
def cubicalBetaOfMap {Γ : cSet.{4}} (Δ : cubicalUHomSeq.CObj) (dE : Δ.1 ⟶ Γ)
    (A B : Γ ⟶ cubicalUHomSeq[0].Ty)
    (toEquiv : ∀ {I : CubeCat} (δ : Δ.1.obj (op I)),
      CubicalEquiv (A.app (op I) (dE.app (op I) δ)).down (B.app (op I) (dE.app (op I) δ)).down)
    (toEquiv_pull : ∀ {I K : CubeCat} (σ : K ⟶ I) (δ : Δ.1.obj (op I)),
      HEq ((toEquiv δ).pull σ) (toEquiv (Δ.1.map σ.op δ))) :
    (Δ.snoc (l := 0) (by get_elem_tactic) (dE ≫ A)).1 ⟶ cubicalUHomSeq[0].Tm where
  app := fun ⟨I⟩ => TypeCat.ofHom fun γ =>
    let e := toEquiv γ.1
    let Bγ := (B.app (op I) (dE.app (op I) γ.1)).down
    ULift.up ⟨fibSwanIdFam Bγ (strictUaCoe e γ.2) (e.toMap.map (𝟙 I) γ.2),
      pathToSwan (strictUaCoe_betaPath e γ.2)⟩
  naturality := fun {I K} σ => by
    cases I with | op I =>
    cases K with | op K =>
    apply ConcreteCategory.hom_ext
    intro γ
    dsimp only [types_comp_apply, fibUAt]
    apply ULift.ext
    let eI := toEquiv γ.1
    let γ' := (Δ.snoc (l := 0) (by get_elem_tactic) (dE ≫ A)).1.map σ γ
    let eK := toEquiv γ'.1
    have hd_nat : dE.app (op K) γ'.1 = Γ.map σ (dE.app (op I) γ.1) :=
      ConcreteCategory.congr_hom (dE.naturality σ) γ.1
    have hA_nat : (A.app (op K) (dE.app (op K) γ'.1)).down = (A.app (op I) (dE.app (op I) γ.1)).down.pull σ.unop :=
      (congrArg (fun x => (A.app (op K) x).down) hd_nat).trans
        (congrArg ULift.down (ConcreteCategory.congr_hom (A.naturality σ) (dE.app (op I) γ.1)))
    have hB_nat : (B.app (op K) (dE.app (op K) γ'.1)).down = (B.app (op I) (dE.app (op I) γ.1)).down.pull σ.unop :=
      (congrArg (fun x => (B.app (op K) x).down) hd_nat).trans
        (congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality σ) (dE.app (op I) γ.1)))
    have he_pull : HEq (eI.pull σ.unop) eK := toEquiv_pull σ.unop γ.1
    have ha_pull : HEq ((A.app (op I) (dE.app (op I) γ.1)).down.fam.restr σ.unop (𝟙 I) γ.2) γ'.2 :=
      (cast_heq _ _).symm
    have hcoe_eq : HEq ((B.app (op I) (dE.app (op I) γ.1)).down.fam.restr σ.unop (𝟙 I) (strictUaCoe eI γ.2))
        (strictUaCoe eK γ'.2) := by
      rw [strictUaCoe_eq_uaCoe, strictUaCoe_eq_uaCoe]
      refine (uaCoe_pull_heq σ.unop eI γ.2).trans ?_
      have haux : ∀ (X₁ X₂ Y₁ Y₂ : FibFam.{0} K) (_ : X₁ = X₂) (_ : Y₁ = Y₂)
          (e₁ : CubicalEquiv X₁ Y₁) (e₂ : CubicalEquiv X₂ Y₂) (_ : HEq e₁ e₂)
          (u₁ : X₁.fam.fiber (𝟙 K)) (u₂ : X₂.fam.fiber (𝟙 K)) (_ : HEq u₁ u₂),
          HEq (uaCoe e₁ u₁) (uaCoe e₂ u₂) := by
        rintro _ _ _ _ rfl rfl _ _ he _ _ ha; cases eq_of_heq he; cases eq_of_heq ha; rfl
      exact haux _ _ _ _ hA_nat.symm hB_nat.symm (eI.pull σ.unop) eK he_pull _ γ'.2 ha_pull
    have hmap_eq : HEq ((B.app (op I) (dE.app (op I) γ.1)).down.fam.restr σ.unop (𝟙 I) (eI.toMap.map (𝟙 I) γ.2))
        (eK.toMap.map (𝟙 K) γ'.2) := by
      refine (heq_of_eq (eI.toMap.map_restr σ.unop (𝟙 I) γ.2)).trans ?_
      have haux : ∀ (X₁ X₂ Y₁ Y₂ : FibFam.{0} K) (_ : X₁ = X₂) (_ : Y₁ = Y₂)
          (e₁ : CubicalEquiv X₁ Y₁) (e₂ : CubicalEquiv X₂ Y₂) (_ : HEq e₁ e₂)
          (u₁ : X₁.fam.fiber (𝟙 K)) (u₂ : X₂.fam.fiber (𝟙 K)) (_ : HEq u₁ u₂),
          HEq (e₁.toMap.map (𝟙 K) u₁) (e₂.toMap.map (𝟙 K) u₂) := by
        rintro _ _ _ _ rfl rfl _ _ he _ _ ha; cases eq_of_heq he; cases eq_of_heq ha; rfl
      have hpull_map : HEq (eI.toMap.map (σ.unop ≫ 𝟙 I) ((A.app (op I) (dE.app (op I) γ.1)).down.fam.restr σ.unop (𝟙 I) γ.2))
          ((eI.pull σ.unop).toMap.map (𝟙 K) ((A.app (op I) (dE.app (op I) γ.1)).down.fam.restr σ.unop (𝟙 I) γ.2)) := by
        dsimp only [CubicalEquiv.pull, FamMap.pull]
        have h1 : ∀ (f₁ f₂ : K ⟶ I) (_ : f₁ = f₂)
            (x₁ : (A.app (op I) (dE.app (op I) γ.1)).down.fam.fiber f₁)
            (x₂ : (A.app (op I) (dE.app (op I) γ.1)).down.fam.fiber f₂),
            HEq x₁ x₂ → HEq (eI.toMap.map f₁ x₁) (eI.toMap.map f₂ x₂) := by
          rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
        exact h1 _ _ (by rw [Category.comp_id, Category.id_comp]) _ _ HEq.rfl
      exact hpull_map.trans (haux _ _ _ _ hA_nat.symm hB_nat.symm (eI.pull σ.unop) eK he_pull _ γ'.2 ha_pull)
    refine Sigma.ext ?_ ?_
    · have hfib_congr : ∀ (Y₁ Y₂ : FibFam.{0} K) (_ : Y₁ = Y₂)
          (x₁ : Y₁.fam.fiber (𝟙 K)) (x₂ : Y₂.fam.fiber (𝟙 K)) (_ : HEq x₁ x₂)
          (y₁ : Y₁.fam.fiber (𝟙 K)) (y₂ : Y₂.fam.fiber (𝟙 K)) (_ : HEq y₁ y₂),
          fibSwanIdFam Y₁ x₁ y₁ = fibSwanIdFam Y₂ x₂ y₂ := by
        rintro _ _ rfl _ _ hx _ _ hy; cases eq_of_heq hx; cases eq_of_heq hy; rfl
      exact (hfib_congr _ _ hB_nat _ _ hcoe_eq.symm _ _ hmap_eq.symm).trans
        (fibSwanIdFam_pull σ.unop (B.app (op I) (dE.app (op I) γ.1)).down (strictUaCoe eI γ.2) (eI.toMap.map (𝟙 I) γ.2)).symm
    · have hpath_pull : HEq
          ((B.app (op I) (dE.app (op I) γ.1)).down.fam.restr (cubeLift σ.unop) (CubeCat.wk I ≫ 𝟙 I)
            (strictUaCoe_betaPath eI γ.2).1)
          (strictUaCoe_betaPath eK γ'.2).1 := by
        refine (strictUaCoe_betaPath_pull_heq σ.unop eI γ.2).trans ?_
        have haux : ∀ (X₁ X₂ Y₁ Y₂ : FibFam.{0} K) (_ : X₁ = X₂) (_ : Y₁ = Y₂)
            (e₁ : CubicalEquiv X₁ Y₁) (e₂ : CubicalEquiv X₂ Y₂) (_ : HEq e₁ e₂)
            (u₁ : X₁.fam.fiber (𝟙 K)) (u₂ : X₂.fam.fiber (𝟙 K)) (_ : HEq u₁ u₂),
            HEq (strictUaCoe_betaPath e₁ u₁).1 (strictUaCoe_betaPath e₂ u₂).1 := by
          rintro _ _ _ _ rfl rfl _ _ he _ _ ha; cases eq_of_heq he; cases eq_of_heq ha; rfl
        exact haux _ _ _ _ hA_nat.symm hB_nat.symm (eI.pull σ.unop) eK he_pull _ γ'.2 ha_pull
      have hsw_ext : ∀ (Y₁ Y₂ : HSFam.{0} K) (_ : Y₁ = Y₂)
          (x₁ : Y₁.fiber (𝟙 K)) (x₂ : Y₂.fiber (𝟙 K))
          (y₁ : Y₁.fiber (𝟙 K)) (y₂ : Y₂.fiber (𝟙 K))
          (_ : HEq x₁ x₂) (_ : HEq y₁ y₂)
          (s₁ : SwanIdElem Y₁ x₁ y₁ (𝟙 K)) (s₂ : SwanIdElem Y₂ x₂ y₂ (𝟙 K)),
          HEq s₁.1.1.1 s₂.1.1.1 → s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
        rintro _ _ rfl _ _ _ _ hx hy s₁ s₂ hp hc
        cases eq_of_heq hx; cases eq_of_heq hy
        exact heq_of_eq (SwanIdElem.ext (eq_of_heq hp) hc)
      let lhs_cast : SwanIdElem ((B.app (op I) (dE.app (op I) γ.1)).down.fam.pull σ.unop)
          ((B.app (op I) (dE.app (op I) γ.1)).down.fam.restr σ.unop (𝟙 I) (strictUaCoe eI γ.2))
          ((B.app (op I) (dE.app (op I) γ.1)).down.fam.restr σ.unop (𝟙 I) (eI.toMap.map (𝟙 I) γ.2))
          (𝟙 K) :=
        cast (congrArg (fun F : HSFam.{0} K => F.fiber (𝟙 K))
            (pull_pshSwanIdFam σ.unop (B.app (op I) (dE.app (op I) γ.1)).down.fam
              (strictUaCoe eI γ.2) (eI.toMap.map (𝟙 I) γ.2)))
          ((pshSwanIdFam (B.app (op I) (dE.app (op I) γ.1)).down.fam
              (strictUaCoe eI γ.2) (eI.toMap.map (𝟙 I) γ.2)).restr σ.unop (𝟙 I)
            (pathToSwan (strictUaCoe_betaPath eI γ.2)))
      have hpair := (swanIdElem_pull_heq_iff σ.unop (B.app (op I) (dE.app (op I) γ.1)).down.fam
        (strictUaCoe eI γ.2) (eI.toMap.map (𝟙 I) γ.2) (𝟙 K)
        ((pshSwanIdFam (B.app (op I) (dE.app (op I) γ.1)).down.fam (strictUaCoe eI γ.2) (eI.toMap.map (𝟙 I) γ.2)).restr
          σ.unop (𝟙 I) (pathToSwan (strictUaCoe_betaPath eI γ.2)))
        lhs_cast).mp (cast_heq _ _).symm
      have hval := pshPathFam_restr_val_heq σ.unop rfl HEq.rfl HEq.rfl
        (strictUaCoe_betaPath eI γ.2) lhs_cast.1.1 hpair.1
      exact (hsw_ext _ _ (congrArg FibFam.fam hB_nat.symm) _ _ _ _ hcoe_eq hmap_eq lhs_cast
          (pathToSwan (strictUaCoe_betaPath eK γ'.2))
          (hval.symm.trans hpath_pull) (by rw [← hpair.2]; ext ρ; rfl)).symm.trans (cast_heq _ _)

theorem cubicalBetaOfMap_tp_app {Γ : cSet.{4}} (Δ : cubicalUHomSeq.CObj) (dE : Δ.1 ⟶ Γ)
    (A B : Γ ⟶ cubicalUHomSeq[0].Ty)
    (toEquiv : ∀ {I : CubeCat} (δ : Δ.1.obj (op I)),
      CubicalEquiv (A.app (op I) (dE.app (op I) δ)).down (B.app (op I) (dE.app (op I) δ)).down)
    (toEquiv_pull : ∀ {I K : CubeCat} (σ : K ⟶ I) (δ : Δ.1.obj (op I)),
      HEq ((toEquiv δ).pull σ) (toEquiv (Δ.1.map σ.op δ)))
    {I : CubeCat} (γ : (Δ.snoc (l := 0) (by get_elem_tactic) (dE ≫ A)).1.obj (op I)) :
    ((cubicalBetaOfMap Δ dE A B toEquiv toEquiv_pull ≫ cubicalUHomSeq[0].tp).app (op I) γ).down =
      fibSwanIdFam (B.app (op I) (dE.app (op I) γ.1)).down
        (strictUaCoe (toEquiv γ.1) γ.2)
        ((toEquiv γ.1).toMap.map (𝟙 I) γ.2) := rfl

def cubicalBetaOfSnoc (Γ : cubicalUHomSeq.CObj) (A B F : Γ.1 ⟶ cubicalUHomSeq[0].Ty)
    (toEquiv : ∀ {I : CubeCat} (δ : (Γ.snoc (l := 0) (by get_elem_tactic) F).1.obj (op I)),
      CubicalEquiv (A.app (op I) δ.1).down (B.app (op I) δ.1).down)
    (toEquiv_pull : ∀ {I K : CubeCat} (σ : K ⟶ I)
      (δ : (Γ.snoc (l := 0) (by get_elem_tactic) F).1.obj (op I)),
      HEq ((toEquiv δ).pull σ) (toEquiv ((Γ.snoc (l := 0) (by get_elem_tactic) F).1.map σ.op δ))) :
    ((Γ.snoc (l := 0) (by get_elem_tactic) F).snoc (l := 0) (by get_elem_tactic)
      ((cubicalUHomSeq[0].disp F : (Γ.snoc (l := 0) (by get_elem_tactic) F).1 ⟶ Γ.1) ≫ A)).1 ⟶
      cubicalUHomSeq[0].Tm :=
  cubicalBetaOfMap (Γ.snoc (l := 0) (by get_elem_tactic) F) (cubicalUHomSeq[0].disp F) A B toEquiv toEquiv_pull

theorem cubicalBetaOfSnoc_tp_app (Γ : cubicalUHomSeq.CObj) (A B F : Γ.1 ⟶ cubicalUHomSeq[0].Ty)
    (toEquiv : ∀ {I : CubeCat} (δ : (Γ.snoc (l := 0) (by get_elem_tactic) F).1.obj (op I)),
      CubicalEquiv (A.app (op I) δ.1).down (B.app (op I) δ.1).down)
    (toEquiv_pull : ∀ {I K : CubeCat} (σ : K ⟶ I)
      (δ : (Γ.snoc (l := 0) (by get_elem_tactic) F).1.obj (op I)),
      HEq ((toEquiv δ).pull σ) (toEquiv ((Γ.snoc (l := 0) (by get_elem_tactic) F).1.map σ.op δ)))
    {I : CubeCat}
    (γ : ((Γ.snoc (l := 0) (by get_elem_tactic) F).snoc (l := 0) (by get_elem_tactic)
      ((cubicalUHomSeq[0].disp F : (Γ.snoc (l := 0) (by get_elem_tactic) F).1 ⟶ Γ.1) ≫ A)).1.obj (op I)) :
    ((cubicalBetaOfSnoc Γ A B F toEquiv toEquiv_pull ≫ cubicalUHomSeq[0].tp).app (op I) γ).down =
      fibSwanIdFam (B.app (op I) γ.1.1).down
        (strictUaCoe (toEquiv γ.1) γ.2)
        ((toEquiv γ.1).toMap.map (𝟙 I) γ.2) := rfl

end AbstractTransport

/-! ## 3. Abstract `ua₀_beta` Construction over Arbitrary `UaBetaInput` -/

namespace AbstractUaBeta

structure UaBetaInput (Γ : cubicalUHomSeq.CObj) where
  vA : Γ.1 ⟶ cubicalUHomSeq[1].Tm
  vB : Γ.1 ⟶ cubicalUHomSeq[1].Tm
  hvA : vA ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ.1
  hvB : vB ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ.1
  A : Γ.1 ⟶ fibUAt.{0, 4}.Ty
  B : Γ.1 ⟶ fibUAt.{0, 4}.Ty
  hA : A = cubicalUHomSeq.el (by get_elem_tactic) vA hvA
  hB : B = cubicalUHomSeq.el (by get_elem_tactic) vB hvB
  P : fibUAt.{0, 4}.ext (fibUAtPi (fibUAt.{0, 4}.disp A ≫ B)) ⟶ fibUAt.{0, 4}.Ty
  F : Γ.1 ⟶ fibUAt.{0, 4}.Ty
  hF : F = fibUAtSig P
  toEquiv : ∀ {I : CubeCat} (γ : Γ.1.obj (op I)),
    (F.app (op I) γ).down.fam.fiber (𝟙 I) →
    CubicalEquiv (A.app (op I) γ).down (B.app (op I) γ).down
  toEquiv_pull : ∀ {I K : CubeCat} (σ : K ⟶ I) (γ : Γ.1.obj (op I))
    (e₁ : (F.app (op I) γ).down.fam.fiber (𝟙 I))
    (e₂ : (F.app (op K) (Γ.1.map σ.op γ)).down.fam.fiber (𝟙 K)),
    HEq ((F.app (op I) γ).down.fam.restr σ (𝟙 I) e₁) e₂ →
    HEq ((toEquiv γ e₁).pull σ) (toEquiv (Γ.1.map σ.op γ) e₂)
  toEquiv_toMap : ∀ {I : CubeCat} (γ : Γ.1.obj (op I))
    (e : (F.app (op I) γ).down.fam.fiber (𝟙 I)),
    (toEquiv γ e).toMap = famMapOfSemanticFn A B γ
      (cast (congrArg (fun X : FibFam.{0} I => X.fam.fiber (𝟙 I))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op I)) γ))) e).1

section

variable {Γ : cubicalUHomSeq.CObj} (ctx : UaBetaInput Γ)

abbrev Γ₃ : cubicalUHomSeq.CObj := Γ.snoc (l := 0) (by get_elem_tactic) ctx.F
abbrev d₃ : (Γ₃ ctx).1 ⟶ Γ.1 := cubicalUHomSeq[0].disp ctx.F
abbrev vA₃ : (Γ₃ ctx).1 ⟶ cubicalUHomSeq[1].Tm := d₃ ctx ≫ ctx.vA
abbrev vB₃ : (Γ₃ ctx).1 ⟶ cubicalUHomSeq[1].Tm := d₃ ctx ≫ ctx.vB

lemma vA₃_tp : vA₃ ctx ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU (Γ₃ ctx).1 := by
  dsimp only [vA₃]; rw [Category.assoc, ctx.hvA, UHom.comp_wkU]

lemma vB₃_tp : vB₃ ctx ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU (Γ₃ ctx).1 := by
  dsimp only [vB₃]; rw [Category.assoc, ctx.hvB, UHom.comp_wkU]

abbrev K₃ : (Γ₃ ctx).1 ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.idIntro 1).Id (vA₃ ctx) (vB₃ ctx) (vA₃_tp ctx) (vB₃_tp ctx)

def ua₃ : (Γ₃ ctx).1 ⟶ cubicalUHomSeq[1].Tm :=
  @CubicalUaCtx.fibUAtToCubical0ExtHom Γ ctx.F
    (fibUAtStrictUaOfMap ctx.A ctx.B ctx.F (fun γ e => ctx.toEquiv γ e) (fun σ γ e₁ e₂ he => ctx.toEquiv_pull σ γ e₁ e₂ he))

lemma ua₃_tp : ua₃ ctx ≫ cubicalUHomSeq[1].tp = K₃ ctx := by
  apply NatTrans.ext; funext J; cases J with | op I =>
  apply ConcreteCategory.hom_ext; intro γ
  apply ULift.ext
  have h1 : ((ua₃ ctx ≫ cubicalUHomSeq[1].tp).app (op I) γ).down =
      fibSwanIdFam (univFibFam.{0} I) (ctx.A.app (op I) γ.1).down (ctx.B.app (op I) γ.1).down :=
    congrArg ULift.down
      ((@CubicalUaCtx.fibUAtToCubical0ExtHom_tp_app Γ ctx.F
        (fibUAtStrictUaOfMap ctx.A ctx.B ctx.F (fun γ e => ctx.toEquiv γ e) (fun σ γ e₁ e₂ he => ctx.toEquiv_pull σ γ e₁ e₂ he)) I γ).trans
        (fibUAtStrictUaOfMap_tp_app ctx.A ctx.B ctx.F (fun γ e => ctx.toEquiv γ e) (fun σ γ e₁ e₂ he => ctx.toEquiv_pull σ γ e₁ e₂ he) γ))
  have hA3 : cubicalUHomSeq.el (by get_elem_tactic) (vA₃ ctx) (vA₃_tp ctx) = d₃ ctx ≫ ctx.A := by
    rw [ctx.hA]; exact (cubicalUHomSeq.comp_el (by get_elem_tactic) (d₃ ctx) ctx.vA ctx.hvA).symm
  have hB3 : cubicalUHomSeq.el (by get_elem_tactic) (vB₃ ctx) (vB₃_tp ctx) = d₃ ctx ≫ ctx.B := by
    rw [ctx.hB]; exact (cubicalUHomSeq.comp_el (by get_elem_tactic) (d₃ ctx) ctx.vB ctx.hvB).symm
  have hvA3 : cast (congrArg (fun X : FibFam.{1} I => X.fam.fiber (𝟙 I))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (vA₃_tp ctx) (op I)) γ)))
      ((vA₃ ctx).app (op I) γ).down.2 = (ctx.A.app (op I) γ.1).down := by
    have hel := cubicalUHomSeq_el_zero_app (vA₃ ctx) (vA₃_tp ctx) γ
    rw [← hel, hA3]; rfl
  have hvB3 : cast (congrArg (fun X : FibFam.{1} I => X.fam.fiber (𝟙 I))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (vB₃_tp ctx) (op I)) γ)))
      ((vB₃ ctx).app (op I) γ).down.2 = (ctx.B.app (op I) γ.1).down := by
    have hel := cubicalUHomSeq_el_zero_app (vB₃ ctx) (vB₃_tp ctx) γ
    rw [← hel, hB3]; rfl
  have hK3 : ((K₃ ctx).app (op I) γ).down =
      fibSwanIdFam (univFibFam.{0} I) (ctx.A.app (op I) γ.1).down (ctx.B.app (op I) γ.1).down :=
    congrArg₂ (fibSwanIdFam (univFibFam.{0} I))
      ((eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)).trans hvA3)
      ((eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)).trans hvB3)
  exact h1.trans hK3.symm

abbrev A₃ : (Γ₃ ctx).1 ⟶ cubicalUHomSeq[0].Ty := d₃ ctx ≫ ctx.A
abbrev B₃ : (Γ₃ ctx).1 ⟶ cubicalUHomSeq[0].Ty := d₃ ctx ≫ ctx.B

abbrev Γ₄ : cubicalUHomSeq.CObj := (Γ₃ ctx).snoc (l := 0) (by get_elem_tactic) (A₃ ctx)
abbrev d₄ : (Γ₄ ctx).1 ⟶ (Γ₃ ctx).1 := cubicalUHomSeq[0].disp (A₃ ctx)
abbrev A₄ : (Γ₄ ctx).1 ⟶ cubicalUHomSeq[0].Ty := d₄ ctx ≫ A₃ ctx
abbrev B₄ : (Γ₄ ctx).1 ⟶ cubicalUHomSeq[0].Ty := d₄ ctx ≫ B₃ ctx
def vA₄ : (Γ₄ ctx).1 ⟶ cubicalUHomSeq[1].Tm := d₄ ctx ≫ vA₃ ctx
def vB₄ : (Γ₄ ctx).1 ⟶ cubicalUHomSeq[1].Tm := d₄ ctx ≫ vB₃ ctx

lemma vA₄_tp : vA₄ ctx ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU (Γ₄ ctx).1 := by
  dsimp only [vA₄]; rw [Category.assoc, vA₃_tp ctx, UHom.comp_wkU]

lemma vB₄_tp : vB₄ ctx ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU (Γ₄ ctx).1 := by
  dsimp only [vB₄]; rw [Category.assoc, vB₃_tp ctx, UHom.comp_wkU]

def a₄ : (Γ₄ ctx).1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var (A₃ ctx)
lemma a₄_tp : a₄ ctx ≫ cubicalUHomSeq[0].tp = A₄ ctx := cubicalUHomSeq[0].var_tp (A₃ ctx)

def ua₄ : (Γ₄ ctx).1 ⟶ cubicalUHomSeq[1].Tm := d₄ ctx ≫ ua₃ ctx
lemma ua₄_tp : ua₄ ctx ≫ cubicalUHomSeq[1].tp =
    (cubicalUHomSeq.idIntro 1).Id (vA₄ ctx) (vB₄ ctx) (vA₄_tp ctx) (vB₄_tp ctx) := by
  dsimp only [ua₄]; rw [Category.assoc, ua₃_tp ctx]
  exact ((cubicalUHomSeq.idIntro 1).Id_comp (d₄ ctx) (vA₃ ctx) (vB₃ ctx) (vA₃_tp ctx) (vB₃_tp ctx)).symm

lemma el_vA₄_eq_A₄ : cubicalUHomSeq.el (by get_elem_tactic) (vA₄ ctx) (vA₄_tp ctx) = A₄ ctx := by
  have ha3 : A₃ ctx = cubicalUHomSeq.el (by get_elem_tactic) (vA₃ ctx) (vA₃_tp ctx) := by
    change d₃ ctx ≫ ctx.A = _; rw [ctx.hA]
    exact cubicalUHomSeq.comp_el (by get_elem_tactic) (d₃ ctx) ctx.vA ctx.hvA
  change cubicalUHomSeq.el _ (d₄ ctx ≫ vA₃ ctx) _ = d₄ ctx ≫ A₃ ctx; rw [ha3]
  exact (cubicalUHomSeq.comp_el (by get_elem_tactic) (d₄ ctx) (vA₃ ctx) (vA₃_tp ctx)).symm

lemma el_vB₄_eq_B₄ : cubicalUHomSeq.el (by get_elem_tactic) (vB₄ ctx) (vB₄_tp ctx) = B₄ ctx := by
  have hb3 : B₃ ctx = cubicalUHomSeq.el (by get_elem_tactic) (vB₃ ctx) (vB₃_tp ctx) := by
    change d₃ ctx ≫ ctx.B = _; rw [ctx.hB]
    exact cubicalUHomSeq.comp_el (by get_elem_tactic) (d₃ ctx) ctx.vB ctx.hvB
  change cubicalUHomSeq.el _ (d₄ ctx ≫ vB₃ ctx) _ = d₄ ctx ≫ B₃ ctx; rw [hb3]
  exact (cubicalUHomSeq.comp_el (by get_elem_tactic) (d₄ ctx) (vB₃ ctx) (vB₃_tp ctx)).symm

def transport₄ : (Γ₄ ctx).1 ⟶ cubicalUHomSeq[0].Tm :=
  cubicalTransport (vA₄ ctx) (vB₄ ctx) (vA₄_tp ctx) (vB₄_tp ctx)
    (ua₄ ctx) (ua₄_tp ctx) (a₄ ctx) ((a₄_tp ctx).trans (el_vA₄_eq_A₄ ctx).symm)

theorem transport₄_tp : transport₄ ctx ≫ cubicalUHomSeq[0].tp = B₄ ctx :=
  (cubicalTransport_tp _ _ _ _ _ _ _ _).trans (el_vB₄_eq_B₄ ctx)

def eVar₃ : (Γ₃ ctx).1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var ctx.F

lemma eVar₃_tp :
    eVar₃ ctx ≫ cubicalUHomSeq[0].tp = d₃ ctx ≫ fibUAtSig ctx.P :=
  (cubicalUHomSeq[0].var_tp ctx.F).trans (congrArg (d₃ ctx ≫ ·) ctx.hF)

lemma eVar₃_app {I : CubeCat} (δ : (Γ₃ ctx).1.obj (op I)) :
    HEq ((eVar₃ ctx).app (op I) δ).down.2 (cubical0ExtSnd Γ ctx.F δ) := by
  dsimp only [eVar₃]
  exact cubicalUHomSeq0_var_app_heq Γ ctx.F δ

def ea₄ : (Γ₄ ctx).1 ⟶ cubicalUHomSeq[0].Tm :=
  cubicalFstApply₀ (Γ₃ ctx) (d₃ ctx) ctx.A ctx.B ctx.P (eVar₃ ctx) (eVar₃_tp ctx)

theorem ea₄_tp : ea₄ ctx ≫ cubicalUHomSeq[0].tp = B₄ ctx :=
  cubicalFstApply₀_tp (Γ₃ ctx) (d₃ ctx) ctx.A ctx.B ctx.P (eVar₃ ctx) (eVar₃_tp ctx)

abbrev Id₄ : (Γ₄ ctx).1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.idIntro 0).Id (transport₄ ctx) (ea₄ ctx) (transport₄_tp ctx) (ea₄_tp ctx)

abbrev γ₄_e {I : CubeCat} (γ : (Γ₄ ctx).1.obj (op I)) :
    CubicalEquiv (ctx.A.app (op I) γ.1.1).down (ctx.B.app (op I) γ.1.1).down :=
  ctx.toEquiv γ.1.1 (cubical0ExtSnd Γ ctx.F γ.1)

theorem transport₄_app_eq {I : CubeCat} (γ : (Γ₄ ctx).1.obj (op I)) :
    HEq ((transport₄ ctx).app (op I) γ).down.2 (strictUaCoe (γ₄_e ctx γ) γ.2) := by
  have hua : HEq ((ua₄ ctx).app (op I) γ).down.2 (strictUaSwan (γ₄_e ctx γ)) :=
    heq_of_eq (@fibUAtToCubical0ExtHom_strictUa_app Γ ctx.A ctx.B ctx.F
      (fun γ e => ctx.toEquiv γ e)
      (fun σ γ e₁ e₂ he => ctx.toEquiv_pull σ γ e₁ e₂ he) I γ.1)
  have haI : HEq ((a₄ ctx).app (op I) γ).down.2 γ.2 :=
    heq_of_eq (cubicalUHomSeq0_var_app (Γ₃ ctx) (A₃ ctx) γ)
  have hA_pt : ((cubicalUHomSeq.el (by get_elem_tactic) (vA₄ ctx) (vA₄_tp ctx)).app (op I) γ).down =
      (ctx.A.app (op I) γ.1.1).down :=
    congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (el_vA₄_eq_A₄ ctx) (op I)) γ)
  have hB_pt : ((cubicalUHomSeq.el (by get_elem_tactic) (vB₄ ctx) (vB₄_tp ctx)).app (op I) γ).down =
      (ctx.B.app (op I) γ.1.1).down :=
    congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app (el_vB₄_eq_B₄ ctx) (op I)) γ)
  dsimp only [transport₄]
  exact cubicalTransport_app_of_strictUa _ _ _ _ _ _ _ _ γ (γ₄_e ctx γ) hA_pt hB_pt hua γ.2 haI

theorem ea₄_app_eq {I : CubeCat} (γ : (Γ₄ ctx).1.obj (op I)) :
    HEq ((ea₄ ctx).app (op I) γ).down.2 ((γ₄_e ctx γ).toMap.map (𝟙 I) γ.2) := by
  have hF_pt : (ctx.F.app (op I) γ.1.1).down = ((fibUAtSig ctx.P).app (op I) γ.1.1).down :=
    congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ctx.hF (op I)) γ.1.1)
  have h1 := cubicalFstApply₀_app_eq_of (Γ₃ ctx) (d₃ ctx) ctx.A ctx.B ctx.P (eVar₃ ctx) (eVar₃_tp ctx) γ
    rfl rfl
    (e := cast (congrArg (fun X : FibFam.{0} I => X.fam.fiber (𝟙 I)) hF_pt) (cubical0ExtSnd Γ ctx.F γ.1))
    ((eVar₃_app ctx γ.1).trans (cast_heq _ _).symm)
    HEq.rfl
  dsimp only [ea₄]
  exact h1.trans (heq_of_eq (congrArg (fun m => m.map (𝟙 I) γ.2)
    (ctx.toEquiv_toMap γ.1.1 (cubical0ExtSnd Γ ctx.F γ.1)).symm))

def β₄ : (Γ₄ ctx).1 ⟶ cubicalUHomSeq[0].Tm :=
  cubicalBetaOfSnoc Γ ctx.A ctx.B ctx.F
    (fun δ => ctx.toEquiv δ.1 (cubical0ExtSnd Γ ctx.F δ))
    (fun σ δ => ctx.toEquiv_pull σ δ.1
      (cubical0ExtSnd Γ ctx.F δ)
      (cubical0ExtSnd Γ ctx.F ((Γ₃ ctx).1.map σ.op δ))
      (cubical0ExtSnd_map_heq Γ ctx.F σ δ))

theorem β₄_tp : β₄ ctx ≫ cubicalUHomSeq[0].tp = Id₄ ctx := by
  apply NatTrans.ext; funext J; cases J with | op I =>
  apply ConcreteCategory.hom_ext; intro γ
  apply ULift.ext
  have h1 := cubicalBetaOfSnoc_tp_app Γ ctx.A ctx.B ctx.F
    (fun δ => ctx.toEquiv δ.1 (cubical0ExtSnd Γ ctx.F δ))
    (fun σ δ => ctx.toEquiv_pull σ δ.1
      (cubical0ExtSnd Γ ctx.F δ)
      (cubical0ExtSnd Γ ctx.F ((Γ₃ ctx).1.map σ.op δ))
      (cubical0ExtSnd_map_heq Γ ctx.F σ δ)) γ
  have h2 := cubicalIdIntro0_Id_app (transport₄ ctx) (ea₄ ctx)
    (transport₄_tp ctx) (ea₄_tp ctx) γ rfl
    (transport₄_app_eq ctx γ) (ea₄_app_eq ctx γ)
  exact h1.trans h2.symm

def T₃ : (Γ₃ ctx).1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0).Pi (Id₄ ctx)
def T₂ : Γ.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0).Pi (T₃ ctx)

def w₃ : (Γ₃ ctx).1 ⟶ cubicalUHomSeq[0].Tm :=
  (cubicalUHomSeq.polyPi 0 0).lam (Id₄ ctx) (β₄ ctx) (β₄_tp ctx)
theorem w₃_tp : w₃ ctx ≫ cubicalUHomSeq[0].tp = T₃ ctx :=
  (cubicalUHomSeq.polyPi 0 0).lam_tp _ _ _

def w₂ : Γ.1 ⟶ cubicalUHomSeq[0].Tm :=
  (cubicalUHomSeq.polyPi 0 0).lam (T₃ ctx) (w₃ ctx) (w₃_tp ctx)
theorem w₂_tp : w₂ ctx ≫ cubicalUHomSeq[0].tp = T₂ ctx :=
  (cubicalUHomSeq.polyPi 0 0).lam_tp _ _ _

end

theorem cubicalEquivOfSemanticEquiv_pull_for (Γ : cubicalUHomSeq.CObj)
    (A B : Γ.1 ⟶ fibUAt.{0, 4}.Ty) :
    ∀ {I K : CubeCat} (σ : K ⟶ I) (γ : Γ.1.obj (op I))
      (e₁ : ((fibUAtEquiv A B).app (op I) γ).down.fam.fiber (𝟙 I))
      (e₂ : ((fibUAtEquiv A B).app (op K) (Γ.1.map σ.op γ)).down.fam.fiber (𝟙 K)),
      HEq (((fibUAtEquiv A B).app (op I) γ).down.fam.restr σ (𝟙 I) e₁) e₂ →
      HEq ((cubicalEquivOfSemanticEquiv A B γ e₁).pull σ)
          (cubicalEquivOfSemanticEquiv A B (Γ.1.map σ.op γ) e₂) :=
  @cubicalEquivOfSemanticEquiv_pull Γ.1 A B

/-- Construct a `UaBetaInput Γ` from any `(vA, vB, A, B)` using `fibUAtEquiv A B`,
    proved once over abstract `(Γ, A, B)` so callers never unfold `fibUAtEquiv` in the kernel. -/
def UaBetaInput.ofEquiv (Γ : cubicalUHomSeq.CObj)
    (vA vB : Γ.1 ⟶ cubicalUHomSeq[1].Tm)
    (hvA : vA ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ.1)
    (hvB : vB ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ.1)
    (A B : Γ.1 ⟶ fibUAt.{0, 4}.Ty)
    (hA : A = cubicalUHomSeq.el (by get_elem_tactic) vA hvA)
    (hB : B = cubicalUHomSeq.el (by get_elem_tactic) vB hvB) : UaBetaInput Γ :=
  UaBetaInput.mk vA vB hvA hvB A B hA hB
    (fibUAtEquivBody A B) (fibUAtEquiv A B) rfl
    (fun γ e => cubicalEquivOfSemanticEquiv A B γ e)
    (cubicalEquivOfSemanticEquiv_pull_for Γ A B)
    (fun γ e => cubicalEquivOfSemanticEquiv_toMap_cast A B γ e rfl)

end AbstractUaBeta

/-! ## 4. Context `CubicalUaBetaCtx` & Closed Witness `cubicalUaBetaWitness` -/

namespace CubicalUaBetaCtx

open CubicalUaCtx

lemma hA₂ : A₂ = cubicalUHomSeq.el (by get_elem_tactic) vA₂ vA₂_tp :=
  cubicalUHomSeq.comp_el (by get_elem_tactic) d₂ vA₁ vA₁_tp

lemma hB₂ : B₂ = cubicalUHomSeq.el (by get_elem_tactic) vB₂ vB₂_tp := rfl

def input₂ : AbstractUaBeta.UaBetaInput Γ₂ :=
  AbstractUaBeta.UaBetaInput.ofEquiv Γ₂ vA₂ vB₂ vA₂_tp vB₂_tp A₂ B₂ hA₂ hB₂

abbrev T₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty := AbstractUaBeta.T₂ input₂
def T₁ : Γ₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 0).Pi T₂
def T₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1).Pi T₁

def w₂ : Γ₂.1 ⟶ cubicalUHomSeq[0].Tm := AbstractUaBeta.w₂ input₂
theorem w₂_tp : w₂ ≫ cubicalUHomSeq[0].tp = T₂ := AbstractUaBeta.w₂_tp input₂

def w₁ : Γ₁.1 ⟶ cubicalUHomSeq[1].Tm := (cubicalUHomSeq.polyPi 1 0).lam T₂ w₂ w₂_tp
theorem w₁_tp : w₁ ≫ cubicalUHomSeq[1].tp = T₁ :=
  (cubicalUHomSeq.polyPi 1 0).lam_tp T₂ w₂ w₂_tp

def w₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Tm := (cubicalUHomSeq.polyPi 1 1).lam T₁ w₁ w₁_tp
theorem w₀_tp : w₀ ≫ cubicalUHomSeq[1].tp = T₀ :=
  (cubicalUHomSeq.polyPi 1 1).lam_tp T₁ w₁ w₁_tp

end CubicalUaBetaCtx

/-- Closed semantic witness in `Cubical.cubicalUHomSeq` for untruncated univalence β-rule `ua₀_beta`. -/
def cubicalUaBetaWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[1].Tm :=
  CubicalUaBetaCtx.w₀

theorem cubicalUaBetaWitness_tp :
    cubicalUaBetaWitness ≫ cubicalUHomSeq[1].tp = CubicalUaBetaCtx.T₀ :=
  CubicalUaBetaCtx.w₀_tp

/-! ## 5. Syntactic Expression & `Interpretation.ofType` Bridge for `ua₀_beta` -/

/-- Closed `SynthLean.Expr` for untruncated univalence β-rule:
    `∀ (A B : Type 0) (e : Equiv₀ A B) (a : A),
      Identity B (@Identity.rec Type A (fun X _ => X) a B (ua₀ A B e)) (e.1 a)`. -/
def cubicalUaBetaExpr {χ : Type*} (cUa : χ) : SynthLean.Expr χ :=
  let eT1 : SynthLean.Expr χ :=
    .pi 1 1 (.univ 0) (.pi 0 1 (cubicalEquivExpr χ) (.Id (.univ 0) (.bvar 2) (.bvar 1)))
  let eT2 : SynthLean.Expr χ :=
    .pi 0 1 (cubicalEquivExpr χ) (.Id (.univ 0) (.bvar 2) (.bvar 1))
  let eK3 : SynthLean.Expr χ :=
    .Id (.univ 0) (.bvar 2) (.bvar 1)
  let uaApp₁ : SynthLean.Expr χ :=
    .app 1 (eT1.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      ((SynthLean.Expr.ax cUa (cubicalUaExpr χ)).subst SynthLean.Expr.wk) (.bvar 0)
  let uaApp₂ : SynthLean.Expr χ :=
    .app 1 (eT2.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (uaApp₁.subst SynthLean.Expr.wk) (.bvar 0)
  let uaApp₃ : SynthLean.Expr χ :=
    .app 0 (eK3.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (uaApp₂.subst SynthLean.Expr.wk) (.bvar 0)
  let uaApp₄ : SynthLean.Expr χ := uaApp₃.subst SynthLean.Expr.wk
  let transportExpr : SynthLean.Expr χ :=
    .idRec 1 (.bvar 3) (.el (.bvar 1)) (.bvar 0) (.bvar 2) uaApp₄
  let eArr₃ : SynthLean.Expr χ :=
    (SynthLean.Expr.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))).subst SynthLean.Expr.wk
  let eBody₃ : SynthLean.Expr χ :=
    (SynthLean.Expr.pi 0 0 (.el (.bvar 1)) (cubicalIsContrExpr (cubicalFiberExpr χ))).subst
      (SynthLean.Expr.up SynthLean.Expr.wk)
  let eFst₃ : SynthLean.Expr χ :=
    .fst 0 0 eArr₃ eBody₃ (.bvar 0)
  let eaExpr : SynthLean.Expr χ :=
    .app 0 ((SynthLean.Expr.el (.bvar 2)).subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (eFst₃.subst SynthLean.Expr.wk) (.bvar 0)
  .pi 1 1 (.univ 0)
    (.pi 1 0 (.univ 0)
      (.pi 0 0 (cubicalEquivExpr χ)
        (.pi 0 0 (.el (.bvar 2))
          (.Id (.el (.bvar 2)) transportExpr eaExpr))))

section UaBetaSynthBridge

private lemma ub_bvar_zero_mem {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {l : Nat} (llen : l < cubicalUHomSeq.length + 1)
    {Γ : cubicalUHomSeq.CObj} (A : Γ.1 ⟶ cubicalUHomSeq[l].Ty) :
    cubicalUHomSeq[l].var A ∈ I.ofTerm (Γ.snoc llen A) l (.bvar 0) llen := by
  change cubicalUHomSeq[l].var A ∈ (Γ.2.snoc llen A).var llen 0
  simp [UHomSeq.ExtSeq.var]

private lemma ub_bvar_succ_mem {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {l l' : Nat} (llen : l < cubicalUHomSeq.length + 1) (l'len : l' < cubicalUHomSeq.length + 1)
    {Γ : cubicalUHomSeq.CObj} (A : Γ.1 ⟶ cubicalUHomSeq[l].Ty) {i : Nat} {t : Γ.1 ⟶ cubicalUHomSeq[l'].Tm}
    (ht : t ∈ I.ofTerm Γ l' (.bvar i) l'len) :
    cubicalUHomSeq[l].disp A ≫ t ∈ I.ofTerm (Γ.snoc llen A) l' (.bvar (i + 1)) l'len :=
  I.mem_ofTerm_wk llen (X := A) ht

private lemma ub_CSb_substWk_disp {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {l l' : Nat} (llen : l < cubicalUHomSeq.length + 1) (l'len : l' < cubicalUHomSeq.length + 1)
    {Γ : cubicalUHomSeq.CObj} (A : Γ.1 ⟶ cubicalUHomSeq[l].Ty) (X : Γ.1 ⟶ cubicalUHomSeq[l'].Ty) :
    ∃ hsb : I.CSb ((Γ.snoc l'len X).snoc llen (cubicalUHomSeq[l'].disp X ≫ A)) (Γ.snoc llen A)
      (cubicalUHomSeq[l].substWk (cubicalUHomSeq[l'].disp X) A (cubicalUHomSeq[l'].disp X ≫ A) rfl) false,
      hsb.toSb = SynthLean.Expr.up SynthLean.Expr.wk := by
  let hwk := Interpretation.CSb.wk (I := I) (Γ := Γ) l'len X false
  let hwk2 := Interpretation.CSb.comp (Interpretation.CSb.wk llen (cubicalUHomSeq[l'].disp X ≫ A) false) hwk
  have hv0 : cubicalUHomSeq[l].var (cubicalUHomSeq[l'].disp X ≫ A) ∈
      I.ofTerm ((Γ.snoc l'len X).snoc llen (cubicalUHomSeq[l'].disp X ≫ A)) l (.bvar 0) llen :=
    ub_bvar_zero_mem I (Γ := Γ.snoc l'len X) llen (cubicalUHomSeq[l'].disp X ≫ A)
  let hsn := Interpretation.CSb.snoc' hwk2 llen A (.bvar 0)
    (fun _ => ⟨0, rfl⟩) ((cubicalUHomSeq[l].var_tp (cubicalUHomSeq[l'].disp X ≫ A)).trans (Category.assoc _ _ _).symm) hv0
  have heq : cubicalUHomSeq[l].substCons (cubicalUHomSeq[l].disp (cubicalUHomSeq[l'].disp X ≫ A) ≫ cubicalUHomSeq[l'].disp X) A
      (cubicalUHomSeq[l].var (cubicalUHomSeq[l'].disp X ≫ A))
      ((cubicalUHomSeq[l].var_tp (cubicalUHomSeq[l'].disp X ≫ A)).trans (Category.assoc _ _ _).symm) =
      cubicalUHomSeq[l].substWk (cubicalUHomSeq[l'].disp X) A (cubicalUHomSeq[l'].disp X ≫ A) rfl := by
    apply (cubicalUHomSeq[l].disp_pullback A).hom_ext
    · rw [substCons_var, substWk_var]
    · rw [substCons_disp, substWk_disp]
  cases heq
  refine ⟨hsn, ?_⟩
  funext n; cases n <;> (rw [SynthLean.Expr.up_eq_snoc]; rfl)

private lemma ub_mem_ofType_substWk_disp {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {l₁ l₂ l₃ : Nat} (hl₁ : l₁ < cubicalUHomSeq.length + 1) (hl₂ : l₂ < cubicalUHomSeq.length + 1)
    (hl₃ : l₃ < cubicalUHomSeq.length + 1) {Γ : cubicalUHomSeq.CObj}
    (A : Γ.1 ⟶ cubicalUHomSeq[l₁].Ty) (C : Γ.1 ⟶ cubicalUHomSeq[l₂].Ty)
    {B : (Γ.snoc hl₁ A).1 ⟶ cubicalUHomSeq[l₃].Ty} {eB : SynthLean.Expr χ}
    (hB : B ∈ I.ofType (Γ.snoc hl₁ A) l₃ eB hl₃) :
    cubicalUHomSeq[l₁].substWk (cubicalUHomSeq[l₂].disp C) A (cubicalUHomSeq[l₂].disp C ≫ A) rfl ≫ B ∈
      I.ofType ((Γ.snoc hl₂ C).snoc hl₁ (cubicalUHomSeq[l₂].disp C ≫ A)) l₃
        (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) hl₃ := by
  obtain ⟨hsb, hto⟩ := ub_CSb_substWk_disp I hl₁ hl₂ A C
  exact (I.mem_ofType_ofTerm_subst hl₃ hsb hto).1 hB

private lemma ub_app_disp_var_eq_unLam {l₁ l₂ : Nat} (hl₁ : l₁ < cubicalUHomSeq.length + 1)
    (hl₂ : l₂ < cubicalUHomSeq.length + 1) {Γ : cSet.{4}} {A : Γ ⟶ cubicalUHomSeq[l₁].Ty}
    (B : cubicalUHomSeq[l₁].ext A ⟶ cubicalUHomSeq[l₂].Ty)
    (f : Γ ⟶ cubicalUHomSeq[max l₁ l₂].Tm)
    (hf : f ≫ cubicalUHomSeq[max l₁ l₂].tp = (cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi B) :
    (cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).app
      (cubicalUHomSeq[l₁].substWk (cubicalUHomSeq[l₁].disp A) A (cubicalUHomSeq[l₁].disp A ≫ A) rfl ≫ B)
      (cubicalUHomSeq[l₁].disp A ≫ f)
      ((Category.assoc ..).trans <|
        (congrArg (cubicalUHomSeq[l₁].disp A ≫ ·) hf).trans
          ((cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi_comp (cubicalUHomSeq[l₁].disp A) A rfl B).symm)
      (cubicalUHomSeq[l₁].var A) (cubicalUHomSeq[l₁].var_tp A) =
    (cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).unLam B f hf := by
  dsimp only [PolymorphicPi.app]
  rw [(cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).unLam_comp (cubicalUHomSeq[l₁].disp A) rfl f hf]
  have hid : cubicalUHomSeq[l₁].sec (cubicalUHomSeq[l₁].disp A ≫ A) (cubicalUHomSeq[l₁].var A) (cubicalUHomSeq[l₁].var_tp A) ≫
      cubicalUHomSeq[l₁].substWk (cubicalUHomSeq[l₁].disp A) A (cubicalUHomSeq[l₁].disp A ≫ A) rfl =
      𝟙 (cubicalUHomSeq[l₁].ext A) := by
    apply (cubicalUHomSeq[l₁].disp_pullback A).hom_ext
    · rw [Category.assoc, substWk_var, cubicalUHomSeq[l₁].sec_var, Category.id_comp]
    · rw [Category.assoc, substWk_disp, ← Category.assoc, cubicalUHomSeq[l₁].sec_disp,
          Category.id_comp]
  rw [← Category.assoc, hid, Category.id_comp]

private lemma ub_unLam_mem_ofTerm_app {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {l₁ l₂ : Nat} (hl₁ : l₁ < cubicalUHomSeq.length + 1) (hl₂ : l₂ < cubicalUHomSeq.length + 1)
    {Γ : cubicalUHomSeq.CObj} {A : Γ.1 ⟶ cubicalUHomSeq[l₁].Ty} {B : (Γ.snoc hl₁ A).1 ⟶ cubicalUHomSeq[l₂].Ty}
    {eB eF : SynthLean.Expr χ}
    {f : Γ.1 ⟶ cubicalUHomSeq[max l₁ l₂].Tm}
    (hf_tp : f ≫ cubicalUHomSeq[max l₁ l₂].tp = (cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi B)
    (hf_mem : f ∈ I.ofTerm Γ (max l₁ l₂) eF (Nat.max_lt.mpr ⟨hl₁, hl₂⟩))
    (hB_mem : B ∈ I.ofType (Γ.snoc hl₁ A) l₂ eB hl₂) :
    (cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).unLam B f hf_tp ∈
      I.ofTerm (Γ.snoc hl₁ A) l₂
        (.app l₁ (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (eF.subst SynthLean.Expr.wk) (.bvar 0)) hl₂ := by
  have hf_wk : cubicalUHomSeq[l₁].disp A ≫ f ∈ I.ofTerm (Γ.snoc hl₁ A) (max l₁ l₂) (eF.subst SynthLean.Expr.wk)
      (Nat.max_lt.mpr ⟨hl₁, hl₂⟩) := I.mem_ofTerm_wk hl₁ (X := A) hf_mem
  have hv : cubicalUHomSeq[l₁].var A ∈ I.ofTerm (Γ.snoc hl₁ A) l₁ (.bvar 0) hl₁ := ub_bvar_zero_mem I hl₁ A
  have hB_wk : cubicalUHomSeq[l₁].substWk (cubicalUHomSeq[l₁].disp A) A (cubicalUHomSeq[l₁].disp A ≫ A) rfl ≫ B ∈
      I.ofType ((Γ.snoc hl₁ A).snoc hl₁ (cubicalUHomSeq[l₁].disp A ≫ A)) l₂
        (eB.subst (SynthLean.Expr.up SynthLean.Expr.wk)) hl₂ :=
    ub_mem_ofType_substWk_disp I hl₁ hl₁ hl₂ A A hB_mem
  refine I.mem_ofTerm_app.2 ⟨hl₁, cubicalUHomSeq[l₁].disp A ≫ f, hf_wk,
    cubicalUHomSeq[l₁].var A, hv, cubicalUHomSeq[l₁].disp A ≫ A, cubicalUHomSeq[l₁].var_tp A,
    _, hB_wk,
    (Category.assoc (cubicalUHomSeq[l₁].disp A) f _).trans <|
      (congrArg (cubicalUHomSeq[l₁].disp A ≫ ·) hf_tp).trans
        ((cubicalUHomSeq.polyPi l₁ l₂ hl₁ hl₂).Pi_comp (cubicalUHomSeq[l₁].disp A) A rfl B).symm,
    (ub_app_disp_var_eq_unLam hl₁ hl₂ B f hf_tp).symm⟩

private lemma ua₃_input₂_eq :
    AbstractUaBeta.ua₃ CubicalUaBetaCtx.input₂ = CubicalUaCtx.ua₃ := by
  apply NatTrans.ext; funext J; cases J with | op I =>
  apply ConcreteCategory.hom_ext; intro γ
  rfl

private lemma transportMotive_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj}
    (vA : Γ.1 ⟶ cubicalUHomSeq[1].Tm)
    (vA_tp : vA ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ.1) :
    transportMotive vA vA_tp ∈
      I.ofType ((Γ.snoc (by get_elem_tactic) ((cubicalUHomSeq.homSucc 0).wkU Γ.1)).snoc
        (by get_elem_tactic) ((cubicalUHomSeq.idIntro 1).weakenId vA vA_tp)) 0 (.el (.bvar 1)) := by
  let U : Γ.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.homSucc 0).wkU Γ.1
  let I_A := (cubicalUHomSeq.idIntro 1).weakenId vA vA_tp
  have hM_var : cubicalUHomSeq[1].disp I_A ≫ cubicalUHomSeq[1].var U ∈
      I.ofTerm ((Γ.snoc (by get_elem_tactic) U).snoc (by get_elem_tactic) I_A) 1 (.bvar 1) :=
    ub_bvar_succ_mem I (l := 1) (l' := 1) (by get_elem_tactic) (by get_elem_tactic) I_A
      (ub_bvar_zero_mem I (by get_elem_tactic) U)
  have hM_tp : (cubicalUHomSeq[1].disp I_A ≫ cubicalUHomSeq[1].var U) ≫ cubicalUHomSeq[1].tp =
      (cubicalUHomSeq.homSucc 0).wkU _ := by
    rw [Category.assoc, cubicalUHomSeq[1].var_tp, UHom.comp_wkU, UHom.comp_wkU]
  exact I.mem_ofType_el.2 ⟨by get_elem_tactic, cubicalUHomSeq[1].disp I_A ≫ cubicalUHomSeq[1].var U,
    hM_var, hM_tp,
    cubicalUHomSeq.comp_el (by get_elem_tactic) (cubicalUHomSeq[1].disp I_A)
      (cubicalUHomSeq[1].var U) ((cubicalUHomSeq[1].var_tp U).trans ((cubicalUHomSeq.homSucc 0).comp_wkU _))⟩

private lemma cubicalTransport_mem_ofTerm {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {ivA ivB : Nat} {ea ep : SynthLean.Expr χ}
    (vA vB : Γ.1 ⟶ cubicalUHomSeq[1].Tm)
    (vA_tp : vA ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ.1)
    (vB_tp : vB ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0).wkU Γ.1)
    (p : Γ.1 ⟶ cubicalUHomSeq[1].Tm)
    (p_tp : p ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.idIntro 1).Id vA vB vA_tp vB_tp)
    (a : Γ.1 ⟶ cubicalUHomSeq[0].Tm)
    (a_tp : a ≫ cubicalUHomSeq[0].tp = cubicalUHomSeq.el (by get_elem_tactic) vA vA_tp)
    (hvA : vA ∈ I.ofTerm Γ 1 (.bvar ivA))
    (hvB : vB ∈ I.ofTerm Γ 1 (.bvar ivB))
    (ha : a ∈ I.ofTerm Γ 0 ea)
    (hp : p ∈ I.ofTerm Γ 1 ep) :
    cubicalTransport vA vB vA_tp vB_tp p p_tp a a_tp ∈
      I.ofTerm Γ 0 (.idRec 1 (.bvar ivA) (.el (.bvar 1)) ea (.bvar ivB) ep) :=
  I.mem_ofTerm_idRec.2 ⟨by get_elem_tactic, vA, hvA, (cubicalUHomSeq.homSucc 0).wkU Γ.1, vA_tp,
    (cubicalUHomSeq.idIntro 1).weakenId vA vA_tp, rfl,
    transportMotive vA vA_tp, transportMotive_mem_ofType I vA vA_tp, a, ha,
    a_tp.trans (transportMotive_substCons vA vA vA_tp vA_tp _ _).symm,
    vB, hvB, vB_tp, p, hp, p_tp, rfl⟩

private lemma abstractUaBeta_transport₄_mem {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} (ctx : AbstractUaBeta.UaBetaInput Γ)
    {eUa₃ : SynthLean.Expr χ} {ivA ivB : Nat}
    (hvA : ctx.vA ∈ I.ofTerm Γ 1 (.bvar ivA))
    (hvB : ctx.vB ∈ I.ofTerm Γ 1 (.bvar ivB))
    (hua₃ : AbstractUaBeta.ua₃ ctx ∈ I.ofTerm (AbstractUaBeta.Γ₃ ctx) 1 eUa₃) :
    AbstractUaBeta.transport₄ ctx ∈ I.ofTerm (AbstractUaBeta.Γ₄ ctx) 0
      (.idRec 1 (.bvar (ivA + 2)) (.el (.bvar 1)) (.bvar 0) (.bvar (ivB + 2))
        (eUa₃.subst SynthLean.Expr.wk)) := by
  let Γ₃ := AbstractUaBeta.Γ₃ ctx
  let A₃ := AbstractUaBeta.A₃ ctx
  let Γ₄ := AbstractUaBeta.Γ₄ ctx
  have hvA₃ : AbstractUaBeta.vA₃ ctx ∈ I.ofTerm Γ₃ 1 (.bvar (ivA + 1)) :=
    ub_bvar_succ_mem I (l := 0) (l' := 1) (by get_elem_tactic) (by get_elem_tactic) ctx.F hvA
  have hvB₃ : AbstractUaBeta.vB₃ ctx ∈ I.ofTerm Γ₃ 1 (.bvar (ivB + 1)) :=
    ub_bvar_succ_mem I (l := 0) (l' := 1) (by get_elem_tactic) (by get_elem_tactic) ctx.F hvB
  have hvA₄ : AbstractUaBeta.vA₄ ctx ∈ I.ofTerm Γ₄ 1 (.bvar (ivA + 2)) :=
    ub_bvar_succ_mem I (l := 0) (l' := 1) (by get_elem_tactic) (by get_elem_tactic) A₃ hvA₃
  have hvB₄ : AbstractUaBeta.vB₄ ctx ∈ I.ofTerm Γ₄ 1 (.bvar (ivB + 2)) :=
    ub_bvar_succ_mem I (l := 0) (l' := 1) (by get_elem_tactic) (by get_elem_tactic) A₃ hvB₃
  have ha₄ : AbstractUaBeta.a₄ ctx ∈ I.ofTerm Γ₄ 0 (.bvar 0) :=
    ub_bvar_zero_mem I (by get_elem_tactic) A₃
  have hua₄ : AbstractUaBeta.ua₄ ctx ∈ I.ofTerm Γ₄ 1 (eUa₃.subst SynthLean.Expr.wk) :=
    I.mem_ofTerm_wk (by get_elem_tactic) (X := A₃) hua₃
  exact cubicalTransport_mem_ofTerm I
    (AbstractUaBeta.vA₄ ctx) (AbstractUaBeta.vB₄ ctx)
    (AbstractUaBeta.vA₄_tp ctx) (AbstractUaBeta.vB₄_tp ctx)
    (AbstractUaBeta.ua₄ ctx) (AbstractUaBeta.ua₄_tp ctx)
    (AbstractUaBeta.a₄ ctx) ((AbstractUaBeta.a₄_tp ctx).trans (AbstractUaBeta.el_vA₄_eq_A₄ ctx).symm)
    hvA₄ hvB₄ ha₄ hua₄

private lemma cubicalPolySig00_fst {Γ : cSet.{4}} {A : Γ ⟶ cubicalUHomSeq[0].Ty}
    (B : cubicalUHomSeq[0].ext A ⟶ cubicalUHomSeq[0].Ty)
    (p : Γ ⟶ cubicalUHomSeq[0].Tm)
    (hp : p ≫ cubicalUHomSeq[0].tp = (cubicalUHomSeq.polySig 0 0).Sig B) :
    (cubicalUHomSeq.polySig 0 0).fst B p hp =
      fibUAtSigFst B p (hp.trans (cubicalPolySig00_Sig B)) := by
  have h0 : ∀ (h : Hom cubicalUHomSeq[0] cubicalUHomSeq[0]), h = Hom.id cubicalUHomSeq[0] →
      ∀ (hp' : p ≫ cubicalUHomSeq[0].tp = (polySigmaOfMonomorphic fibUAt_polySigma.{0, 4} h h).Sig B),
      (polySigmaOfMonomorphic fibUAt_polySigma.{0, 4} h h).fst B p hp' =
        fibUAtSigFst B p (hp.trans (cubicalPolySig00_Sig B)) := by
    rintro _ rfl hp'
    have h1 : (polySigmaOfMonomorphic fibUAt_polySigma.{0, 4} (Hom.id cubicalUHomSeq[0]) (Hom.id cubicalUHomSeq[0])).fst B p hp' =
        fibUAtSigFst (PolySigmaOfMono.B2 (Hom.id cubicalUHomSeq[0]) (Hom.id cubicalUHomSeq[0]) B) p hp' := by
      have hpb := (Hom.id cubicalUHomSeq[0]).pb.lift_fst
        (fibUAt_polySigma.{0, 4}.fst (PolySigmaOfMono.B2 (Hom.id cubicalUHomSeq[0]) (Hom.id cubicalUHomSeq[0]) B) p hp')
        A (fibUAt_polySigma.{0, 4}.fst_tp ..)
      exact (Category.comp_id _).symm.trans hpb
    rw [h1]
    have haux : ∀ (A₁ A₂ : Γ ⟶ fibUAt.{0, 4}.Ty) (_ : A₁ = A₂)
        (B₁ : fibUAt.{0, 4}.ext A₁ ⟶ fibUAt.{0, 4}.Ty) (B₂ : fibUAt.{0, 4}.ext A₂ ⟶ fibUAt.{0, 4}.Ty)
        (_ : HEq B₁ B₂)
        (hp₁ : p ≫ fibUAt.{0, 4}.tp = fibUAtSig B₁) (hp₂ : p ≫ fibUAt.{0, 4}.tp = fibUAtSig B₂),
        fibUAtSigFst B₁ p hp₁ = fibUAtSigFst B₂ p hp₂ := by
      rintro _ _ rfl _ _ hB _ _; cases eq_of_heq hB; rfl
    refine haux _ _ (Category.comp_id A) _ B ?_ _ _
    have hcomp : ∀ (A₁ : Γ ⟶ cubicalUHomSeq[0].Ty) (_ : A₁ = A)
        (f : cubicalUHomSeq[0].ext A₁ ⟶ cubicalUHomSeq[0].ext A),
        HEq f (𝟙 (cubicalUHomSeq[0].ext A)) →
        HEq (f ≫ B ≫ (Hom.id cubicalUHomSeq[0]).mapTy) B := by
      rintro _ rfl f hf
      cases eq_of_heq hf
      exact heq_of_eq (by simp [Hom.id])
    have hext : HEq ((Hom.id cubicalUHomSeq[0]).extCompMapTyIsoExt A).hom (𝟙 (cubicalUHomSeq[0].ext A)) := by
      have hsub : ∀ (A₁ : Γ ⟶ cubicalUHomSeq[0].Ty) (_ : A₁ = A)
          (f : cubicalUHomSeq[0].ext A₁ ⟶ cubicalUHomSeq[0].ext A),
          f ≫ cubicalUHomSeq[0].disp A = cubicalUHomSeq[0].disp A₁ →
          f ≫ cubicalUHomSeq[0].var A = cubicalUHomSeq[0].var A₁ →
          HEq f (𝟙 (cubicalUHomSeq[0].ext A)) := by
        rintro A₁ rfl f hd hv
        exact heq_of_eq ((cubicalUHomSeq[0].disp_pullback A₁).hom_ext
          (by simpa using hv) (by simpa using hd))
      exact hsub _ (Category.comp_id A) _
        (by simp [Hom.extCompMapTyIsoExt, Hom.id])
        (by simp [Hom.extCompMapTyIsoExt, Hom.id])
    exact hcomp _ (Category.comp_id A) _ hext
  have hid : cubicalUHomSeq.homOfLe 0 0 = Hom.id cubicalUHomSeq[0] := by
    simp [UHomSeq.homOfLe]
  exact h0 (cubicalUHomSeq.homOfLe 0 0) hid hp

private lemma abstractUaBeta_ea₄_mem {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} (ctx : AbstractUaBeta.UaBetaInput Γ)
    {eB eArr eBody : SynthLean.Expr χ}
    (hB : ctx.B ∈ I.ofType Γ 0 eB)
    (hArr : (fibUAtPi (fibUAt.{0, 4}.disp ctx.A ≫ ctx.B) : Γ.1 ⟶ cubicalUHomSeq[0].Ty) ∈ I.ofType Γ 0 eArr)
    (hBody : (ctx.P : (Γ.snoc (l := 0) (by get_elem_tactic) (fibUAtPi (fibUAt.{0, 4}.disp ctx.A ≫ ctx.B))).1 ⟶ cubicalUHomSeq[0].Ty) ∈
      I.ofType (Γ.snoc (l := 0) (by get_elem_tactic) (fibUAtPi (fibUAt.{0, 4}.disp ctx.A ≫ ctx.B))) 0 eBody) :
    AbstractUaBeta.ea₄ ctx ∈ I.ofTerm (AbstractUaBeta.Γ₄ ctx) 0
      (.app 0 (((eB.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst (SynthLean.Expr.up SynthLean.Expr.wk))
        ((SynthLean.Expr.fst 0 0 (eArr.subst SynthLean.Expr.wk)
          (eBody.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (.bvar 0)).subst SynthLean.Expr.wk)
        (.bvar 0)) := by
  let Γ₃ := AbstractUaBeta.Γ₃ ctx
  let d₃ := AbstractUaBeta.d₃ ctx
  let A₃ := AbstractUaBeta.A₃ ctx
  let B₃ := AbstractUaBeta.B₃ ctx
  let Arr : Γ.1 ⟶ cubicalUHomSeq[0].Ty := fibUAtPi (fibUAt.{0, 4}.disp ctx.A ≫ ctx.B)
  have hB₃ : B₃ ∈ I.ofType Γ₃ 0 (eB.subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (by get_elem_tactic) hB
  have hB₄ : AbstractUaBeta.B₄ ctx ∈ I.ofType (AbstractUaBeta.Γ₄ ctx) 0
      ((eB.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (by get_elem_tactic) hB₃
  have hArr₃ : d₃ ≫ Arr ∈ I.ofType Γ₃ 0 (eArr.subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (by get_elem_tactic) hArr
  have hBody₃ := ub_mem_ofType_substWk_disp I (l₁ := 0) (l₂ := 0) (l₃ := 0)
    (by get_elem_tactic) (by get_elem_tactic) (by get_elem_tactic)
    Arr ctx.F hBody
  have heVar₃ : AbstractUaBeta.eVar₃ ctx ∈ I.ofTerm Γ₃ 0 (.bvar 0) :=
    ub_bvar_zero_mem I (l := 0) (by get_elem_tactic) ctx.F
  have hfst_tp : AbstractUaBeta.eVar₃ ctx ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.polySig 0 0).Sig
        (cubicalUHomSeq[0].substWk d₃ Arr (d₃ ≫ Arr) rfl ≫ ctx.P) :=
    (AbstractUaBeta.eVar₃_tp ctx).trans
      ((congrArg (d₃ ≫ ·) (cubicalPolySig00_Sig ctx.P).symm).trans
        ((cubicalUHomSeq.polySig 0 0).Sig_comp d₃ Arr rfl ctx.P).symm)
  have hfst_mem : (cubicalUHomSeq.polySig 0 0).fst
      (cubicalUHomSeq[0].substWk d₃ Arr (d₃ ≫ Arr) rfl ≫ ctx.P)
      (AbstractUaBeta.eVar₃ ctx) hfst_tp ∈
      I.ofTerm Γ₃ 0 (.fst 0 0 (eArr.subst SynthLean.Expr.wk)
        (eBody.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (.bvar 0)) :=
    I.mem_ofTerm_fst.2 ⟨by get_elem_tactic, d₃ ≫ Arr, hArr₃, _, hBody₃, _, heVar₃, hfst_tp, rfl⟩
  have hfst_pi_tp : (cubicalUHomSeq.polySig 0 0).fst
      (cubicalUHomSeq[0].substWk d₃ Arr (d₃ ≫ Arr) rfl ≫ ctx.P)
      (AbstractUaBeta.eVar₃ ctx) hfst_tp ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.polyPi 0 0).Pi (AbstractUaBeta.B₄ ctx) := by
    refine ((cubicalUHomSeq.polySig 0 0).fst_tp _ _ hfst_tp).trans ?_
    refine (congrArg (d₃ ≫ ·) (cubicalPolyPi00_Pi (cubicalUHomSeq[0].disp ctx.A ≫ ctx.B)).symm).trans ?_
    refine ((cubicalUHomSeq.polyPi 0 0).Pi_comp d₃ ctx.A rfl (cubicalUHomSeq[0].disp ctx.A ≫ ctx.B)).symm.trans ?_
    congr 1
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ ctx.B) (cubicalUHomSeq[0].substWk_disp d₃ ctx.A (d₃ ≫ ctx.A) rfl))).trans
      (Category.assoc _ _ _)
  have hea_mem := ub_unLam_mem_ofTerm_app I (l₁ := 0) (l₂ := 0) (by get_elem_tactic) (by get_elem_tactic)
    hfst_pi_tp hfst_mem hB₄
  have hea_eq : (cubicalUHomSeq.polyPi 0 0).unLam (AbstractUaBeta.B₄ ctx)
      ((cubicalUHomSeq.polySig 0 0).fst
        (cubicalUHomSeq[0].substWk d₃ Arr (d₃ ≫ Arr) rfl ≫ ctx.P)
        (AbstractUaBeta.eVar₃ ctx) hfst_tp) hfst_pi_tp =
      AbstractUaBeta.ea₄ ctx := by
    refine (cubicalPolyPi00_unLam (AbstractUaBeta.B₄ ctx) _ hfst_pi_tp).trans ?_
    have hfst_eq := cubicalPolySig00_fst
      (cubicalUHomSeq[0].substWk d₃ Arr (d₃ ≫ Arr) rfl ≫ ctx.P)
      (AbstractUaBeta.eVar₃ ctx) hfst_tp
    have hcongr : ∀ (f₁ f₂ : Γ₃.1 ⟶ fibUAt.{0, 4}.Tm) (_ : f₁ = f₂)
        (hf₁ : f₁ ≫ fibUAt.{0, 4}.tp = fibUAtPi (AbstractUaBeta.B₄ ctx))
        (hf₂ : f₂ ≫ fibUAt.{0, 4}.tp = fibUAtPi (AbstractUaBeta.B₄ ctx)),
        fibUAtUnLam (AbstractUaBeta.B₄ ctx) f₁ hf₁ = fibUAtUnLam (AbstractUaBeta.B₄ ctx) f₂ hf₂ := by
      rintro _ _ rfl _ _; rfl
    exact hcongr _ _ hfst_eq _ (hfst_eq.symm ▸ hfst_pi_tp.trans (cubicalPolyPi00_Pi _))
  rwa [hea_eq] at hea_mem

/-- Abstract `Interpretation.ofType` bridge for `AbstractUaBeta.T₂ ctx` over any `ctx : UaBetaInput Γ`,
    keeping `ctx.F` and `ctx.P` opaque so the kernel never unfolds `fibUAtEquiv`. -/
private lemma abstractUaBeta_T₂_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} (ctx : AbstractUaBeta.UaBetaInput Γ)
    {eEq eA eB eUa₃ eArr eBody : SynthLean.Expr χ}
    {ivA ivB : Nat}
    (hvA : ctx.vA ∈ I.ofTerm Γ 1 (.bvar ivA))
    (hvB : ctx.vB ∈ I.ofTerm Γ 1 (.bvar ivB))
    (hA : ctx.A ∈ I.ofType Γ 0 eA)
    (hB : ctx.B ∈ I.ofType Γ 0 eB)
    (hEq : (ctx.F : Γ.1 ⟶ cubicalUHomSeq[0].Ty) ∈ I.ofType Γ 0 eEq)
    (hArr : (fibUAtPi (fibUAt.{0, 4}.disp ctx.A ≫ ctx.B) : Γ.1 ⟶ cubicalUHomSeq[0].Ty) ∈ I.ofType Γ 0 eArr)
    (hBody : (ctx.P : (Γ.snoc (l := 0) (by get_elem_tactic) (fibUAtPi (fibUAt.{0, 4}.disp ctx.A ≫ ctx.B))).1 ⟶ cubicalUHomSeq[0].Ty) ∈
      I.ofType (Γ.snoc (l := 0) (by get_elem_tactic) (fibUAtPi (fibUAt.{0, 4}.disp ctx.A ≫ ctx.B))) 0 eBody)
    (hua₃ : AbstractUaBeta.ua₃ ctx ∈ I.ofTerm (AbstractUaBeta.Γ₃ ctx) 1 eUa₃) :
    AbstractUaBeta.T₂ ctx ∈ I.ofType Γ 0
      (.pi 0 0 eEq
        (.pi 0 0 (eA.subst SynthLean.Expr.wk)
          (.Id ((eB.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk)
            (.idRec 1 (.bvar (ivA + 2)) (.el (.bvar 1)) (.bvar 0) (.bvar (ivB + 2))
              (eUa₃.subst SynthLean.Expr.wk))
            (.app 0 (((eB.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk).subst (SynthLean.Expr.up SynthLean.Expr.wk))
              ((SynthLean.Expr.fst 0 0 (eArr.subst SynthLean.Expr.wk)
                (eBody.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (.bvar 0)).subst SynthLean.Expr.wk)
              (.bvar 0))))) := by
  have hA₃ : AbstractUaBeta.A₃ ctx ∈ I.ofType (AbstractUaBeta.Γ₃ ctx) 0 (eA.subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (by get_elem_tactic) hA
  have hB₃ : AbstractUaBeta.B₃ ctx ∈ I.ofType (AbstractUaBeta.Γ₃ ctx) 0 (eB.subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (by get_elem_tactic) hB
  have hB₄ : AbstractUaBeta.B₄ ctx ∈ I.ofType (AbstractUaBeta.Γ₄ ctx) 0
      ((eB.subst SynthLean.Expr.wk).subst SynthLean.Expr.wk) :=
    I.mem_ofType_wk (by get_elem_tactic) hB₃
  have htr_mem := abstractUaBeta_transport₄_mem I ctx hvA hvB hua₃
  have hea_mem := abstractUaBeta_ea₄_mem I ctx hB hArr hBody
  have hId₄ : AbstractUaBeta.Id₄ ctx ∈ I.ofType (AbstractUaBeta.Γ₄ ctx) 0 _ :=
    I.mem_ofType_Id.2 ⟨AbstractUaBeta.B₄ ctx, hB₄,
      AbstractUaBeta.transport₄ ctx, htr_mem,
      AbstractUaBeta.ea₄ ctx, hea_mem,
      AbstractUaBeta.transport₄_tp ctx,
      AbstractUaBeta.ea₄_tp ctx, rfl⟩
  have hT₃ : AbstractUaBeta.T₃ ctx ∈ I.ofType (AbstractUaBeta.Γ₃ ctx) 0 _ :=
    I.mem_ofType_pi.2 ⟨rfl, AbstractUaBeta.A₃ ctx, hA₃, _, hId₄, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, ctx.F, hEq, _, hT₃, rfl⟩

private lemma cubicalUaBeta_ua₃_mem {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    (cUa : χ) (hUa : I.ax cUa 1 = some cubicalUaWitness)
    (hEq₂ : CubicalUaCtx.Eq₂ ∈ I.ofType CubicalUaCtx.Γ₂ 0 (cubicalEquivExpr χ)) :
    CubicalUaCtx.ua₃ ∈ I.ofTerm CubicalUaCtx.Γ₃ 1
      (.app 0 ((SynthLean.Expr.Id (.univ 0) (.bvar 2) (.bvar 1)).subst (SynthLean.Expr.up SynthLean.Expr.wk))
        ((SynthLean.Expr.app 1 ((SynthLean.Expr.pi 0 1 (cubicalEquivExpr χ) (.Id (.univ 0) (.bvar 2) (.bvar 1))).subst (SynthLean.Expr.up SynthLean.Expr.wk))
          ((SynthLean.Expr.app 1 ((SynthLean.Expr.pi 1 1 (.univ 0) (.pi 0 1 (cubicalEquivExpr χ) (.Id (.univ 0) (.bvar 2) (.bvar 1)))).subst (SynthLean.Expr.up SynthLean.Expr.wk))
            ((SynthLean.Expr.ax cUa (cubicalUaExpr χ)).subst SynthLean.Expr.wk) (.bvar 0)).subst SynthLean.Expr.wk)
          (.bvar 0)).subst SynthLean.Expr.wk)
        (.bvar 0)) := by
  open CubicalUaCtx in
  have hBty₁ : Bty₁ ∈ I.ofType Γ₁ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvA₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := ub_bvar_zero_mem I (by get_elem_tactic) A₀
  have hvA₂ : vA₂ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := ub_bvar_succ_mem I (by get_elem_tactic) (by get_elem_tactic) Bty₁ hvA₁
  have hvB₂ : vB₂ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := ub_bvar_zero_mem I (by get_elem_tactic) Bty₁
  have hvA₃ : vA₃ ∈ I.ofTerm Γ₃ 1 (.bvar 2) := ub_bvar_succ_mem I (by get_elem_tactic) (by get_elem_tactic) Eq₂ hvA₂
  have hvB₃ : vB₃ ∈ I.ofTerm Γ₃ 1 (.bvar 1) := ub_bvar_succ_mem I (by get_elem_tactic) (by get_elem_tactic) Eq₂ hvB₂
  have hU₃ : (cubicalUHomSeq.homSucc 0).wkU Γ₃.1 ∈ I.ofType Γ₃ 1 (.univ 0) :=
    I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hK₃ : K₃ ∈ I.ofType Γ₃ 1 (.Id (.univ 0) (.bvar 2) (.bvar 1)) :=
    I.mem_ofType_Id.2 ⟨_, hU₃, vA₃, hvA₃, vB₃, hvB₃, vA₃_tp, vB₃_tp, rfl⟩
  have hUaT₂ : T₂ ∈ I.ofType Γ₂ 1 (.pi 0 1 (cubicalEquivExpr χ) (.Id (.univ 0) (.bvar 2) (.bvar 1))) :=
    I.mem_ofType_pi.2 ⟨rfl, Eq₂, hEq₂, K₃, hK₃, rfl⟩
  have hUaT₁ : T₁ ∈ I.ofType Γ₁ 1 (.pi 1 1 (.univ 0)
      (.pi 0 1 (cubicalEquivExpr χ) (.Id (.univ 0) (.bvar 2) (.bvar 1)))) :=
    I.mem_ofType_pi.2 ⟨rfl, Bty₁, hBty₁, T₂, hUaT₂, rfl⟩
  have hUaAx : w₀ ∈ I.ofTerm Γ₀ 1 (.ax cUa (cubicalUaExpr χ)) := by
    refine I.mem_ofTerm_ax.2 ⟨cubicalUaWitness, hUa, ?_⟩
    have hid : cSetChosenTerminal.isTerminal.from Γ₀.1 = 𝟙 Γ₀.1 :=
      cSetChosenTerminal.isTerminal.hom_ext _ _
    exact ((Category.id_comp w₀).symm).trans (congrArg (· ≫ cubicalUaWitness) hid.symm)
  have hw₁_mem := ub_unLam_mem_ofTerm_app I (l₁ := 1) (l₂ := 1) (by get_elem_tactic) (by get_elem_tactic)
    w₀_tp hUaAx hUaT₁
  have hw₁_eq : (cubicalUHomSeq.polyPi 1 1).unLam T₁ w₀ w₀_tp = w₁ :=
    (cubicalUHomSeq.polyPi 1 1).unLam_lam T₁ w₁ w₁_tp
  rw [hw₁_eq] at hw₁_mem
  have hw₂_mem := ub_unLam_mem_ofTerm_app I (l₁ := 1) (l₂ := 1) (by get_elem_tactic) (by get_elem_tactic)
    w₁_tp hw₁_mem hUaT₂
  have hw₂_eq : (cubicalUHomSeq.polyPi 1 1).unLam T₂ w₁ w₁_tp = w₂ :=
    (cubicalUHomSeq.polyPi 1 1).unLam_lam T₂ w₂ w₂_tp
  rw [hw₂_eq] at hw₂_mem
  have hua₃_mem := ub_unLam_mem_ofTerm_app I (l₁ := 0) (l₂ := 1) (by get_elem_tactic) (by get_elem_tactic)
    w₂_tp hw₂_mem hK₃
  have hua₃_eq : (cubicalUHomSeq.polyPi 0 1).unLam K₃ w₂ w₂_tp = ua₃ :=
    (cubicalUHomSeq.polyPi 0 1).unLam_lam K₃ ua₃ ua₃_tp
  rwa [hua₃_eq] at hua₃_mem

attribute [local irreducible] fibUAtEquiv fibUAtEquivBody in
/-- `CubicalUaBetaCtx.T₀` is the semantic interpretation of `cubicalUaBetaExpr cUa` under any
    interpretation into `Cubical.cubicalUHomSeq` that interprets `cUa` as `cubicalUaWitness`. -/
theorem cubicalUaBetaT₀_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    (cUa : χ)
    (hUa : I.ax cUa 1 = some cubicalUaWitness) :
    CubicalUaBetaCtx.T₀ ∈ I.ofType cubicalUHomSeq.nilCObj 1 (cubicalUaBetaExpr cUa) := by
  open CubicalUaCtx in
  have hA₀ : A₀ ∈ I.ofType Γ₀ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hBty₁ : Bty₁ ∈ I.ofType Γ₁ 1 (.univ 0) := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hEq₂ : Eq₂ ∈ I.ofType Γ₂ 0 (cubicalEquivExpr χ) := ua_Eq₂_mem_ofType I
  have hvA₁ : vA₁ ∈ I.ofTerm Γ₁ 1 (.bvar 0) := ub_bvar_zero_mem I (by get_elem_tactic) A₀
  have hvA₂ : vA₂ ∈ I.ofTerm Γ₂ 1 (.bvar 1) := ub_bvar_succ_mem I (by get_elem_tactic) (by get_elem_tactic) Bty₁ hvA₁
  have hvB₂ : vB₂ ∈ I.ofTerm Γ₂ 1 (.bvar 0) := ub_bvar_zero_mem I (by get_elem_tactic) Bty₁
  have hA₂ : A₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 1)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vA₂, hvA₂, vA₂_tp, CubicalUaBetaCtx.hA₂⟩
  have hB₂ : B₂ ∈ I.ofType Γ₂ 0 (.el (.bvar 0)) :=
    I.mem_ofType_el.2 ⟨by get_elem_tactic, vB₂, hvB₂, vB₂_tp, rfl⟩
  have hB₂A : cubicalUHomSeq[0].disp A₂ ≫ B₂ ∈ I.ofType (Γ₂.snoc (by get_elem_tactic) A₂) 0 (.el (.bvar 1)) :=
    I.mem_ofType_wk (by get_elem_tactic) hB₂
  have hArr₂ : (fibUAtPi (fibUAt.{0, 4}.disp A₂ ≫ B₂) : Γ₂.1 ⟶ cubicalUHomSeq[0].Ty) ∈
      I.ofType Γ₂ 0 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) :=
    I.mem_ofType_pi.2 ⟨rfl, A₂, hA₂, _, hB₂A, (cubicalPolyPi00_Pi _).symm⟩
  have hBody₂ := ua_EquivBody_mem_ofType I
  have hua₃_mem := cubicalUaBeta_ua₃_mem I cUa hUa hEq₂
  rw [← ua₃_input₂_eq] at hua₃_mem
  have hT₂ := abstractUaBeta_T₂_mem_ofType I CubicalUaBetaCtx.input₂
    hvA₂ hvB₂ hA₂ hB₂ hEq₂ hArr₂ hBody₂ hua₃_mem
  have hT₁ : CubicalUaBetaCtx.T₁ ∈ I.ofType Γ₁ 1 _ :=
    I.mem_ofType_pi.2 ⟨rfl, Bty₁, hBty₁, _, hT₂, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, A₀, hA₀, _, hT₁, rfl⟩

end UaBetaSynthBridge

end

end Cubical
