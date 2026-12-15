module

public import HoTTLean.Cubical.CubicalS1ElimBridge

/-!
# Cubical `S¹.rec₁_loop` Semantic Witness & Syntactic Bridge

Proves the loop computation rule for `S1.rec₁ : (B : Type 1) → (b : B) → Identity B b b → S1 → B`
in `Cubical.cubicalUHomSeq`:

```
S1.rec₁_loop : (B : Type 1) → (b : B) → (ℓ : Identity B b b) →
  Identity (Identity B b b)
    (transport₁ (fun x => Identity B x x) (S1.rec₁_base B b ℓ) (ap₀₁ (S1.rec₁ B b ℓ) S1.loop))
    ℓ
```

Key steps:
1. `swanMeetSection_face1` & `swanMeetSection_natural`: at `i = 1`, `swanMeetSection B b ℓ`
   restricts to `ℓ`, and it is natural under cube restriction `f : K ⟶ I`.
2. `swanCoeReflPath` & `swanCoeReflPath_natural`: applies `lineSectionPath` to the Kan filler
   of `swanReflElem B.fam b` and `swanMeetSection B b ℓ` along `M(i) = fibSwanIdFam B b (ℓ i)`,
   yielding a natural `SwanIdElem` in `fibSwanIdFam B b b` from `coe (i ↦ Id B b (ℓ i)) refl` to `ℓ`.
3. `CubicalS1RecLoopCtx`: defines `apLoop₃₁`, `conjLoop₃₁` (which strictly equals `apLoop₃₁` by
   strict J-computation on `rec₁BaseWitness = refl`), `rec₁LoopWitness`, `rec₁LoopWitness_tp`,
   `cubicalS1Rec₁LoopExpr`, and `cubicalS1Rec₁Loop_mem_ofType`.

Zero `sorry`, zero custom axioms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency true

/-! ## 1. `swanMeetSection` at `i = 1`, Naturality, and `swanCoeReflPath` -/

section SwanCoeRefl

universe v

/-- The Swan-Id line `M(i) := fibSwanIdFam (B.pull (wk I)) b_wk (ℓ i)` over `I × 1`. -/
def swanLoopLine {I : CubeCat} (B : FibFam.{v} I) (b : B.fam.fiber (𝟙 I))
    (ℓ : SwanIdElem B.fam b b (𝟙 I)) : FibFam.{v} (CubeCat.prod I CubeCat.one) :=
  fibSwanIdFam (B.pull (CubeCat.wk I))
    (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
      (B.fam.restr (CubeCat.wk I) (𝟙 I) b))
    (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
      ℓ.1.1.1)

theorem swanLoopLine_pull_face0 {I : CubeCat} (B : FibFam.{v} I) (b : B.fam.fiber (𝟙 I))
    (ℓ : SwanIdElem B.fam b b (𝟙 I)) :
    (swanLoopLine B b ℓ).pull (CubeCat.face0 I) = fibSwanIdFam B b b := by
  dsimp only [swanLoopLine]
  rw [fibSwanIdFam_pull]
  have hB : (B.pull (CubeCat.wk I)).pull (CubeCat.face0 I) = B := by
    rw [← FibFam.pull_comp, CubeCat.face0_wk, FibFam.pull_id]
  have haux : ∀ (B₁ B₂ : FibFam.{v} I) (_ : B₁ = B₂)
      (a₁ c₁ : B₁.fam.fiber (𝟙 I)) (a₂ c₂ : B₂.fam.fiber (𝟙 I)),
      HEq a₁ a₂ → HEq c₁ c₂ → fibSwanIdFam B₁ a₁ c₁ = fibSwanIdFam B₂ a₂ c₂ := by
    rintro _ _ rfl _ _ _ _ ha hc; cases eq_of_heq ha; cases eq_of_heq hc; rfl
  refine haux _ _ hB _ _ b b ?_ ?_
  · dsimp only [FibFam.pull, HSFam.pull]
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
        (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
        HEq (B.fam.restr (CubeCat.face0 I) g' (cast (congrArg B.fam.fiber hg') x))
          (B.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) x) := by rintro _ rfl _; rfl
    refine (hcast _ (by simp only [Category.id_comp, Category.comp_id]) _).trans ?_
    refine (heq_of_eq (B.fam.restr_comp (CubeCat.face0 I) (CubeCat.wk I) (𝟙 I) b).symm).trans ?_
    exact (B.fam.restr_heq_of_eq (CubeCat.face0_wk I) (𝟙 I) b).trans (heq_of_eq (B.fam.restr_id _ b))
  · dsimp only [FibFam.pull, HSFam.pull]
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
        (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
        HEq (B.fam.restr (CubeCat.face0 I) g' (cast (congrArg B.fam.fiber hg') x))
          (B.fam.restr (CubeCat.face0 I) (CubeCat.wk I ≫ 𝟙 I) x) := by rintro _ rfl _; rfl
    exact (hcast _ (by simp only [Category.id_comp, Category.comp_id]) _).trans
      (ℓ.1.1.2.1.trans (heq_of_eq (B.fam.restr_id _ b)))

theorem swanLoopLine_pull_face1 {I : CubeCat} (B : FibFam.{v} I) (b : B.fam.fiber (𝟙 I))
    (ℓ : SwanIdElem B.fam b b (𝟙 I)) :
    (swanLoopLine B b ℓ).pull (CubeCat.face1 I) = fibSwanIdFam B b b := by
  dsimp only [swanLoopLine]
  rw [fibSwanIdFam_pull]
  have hB : (B.pull (CubeCat.wk I)).pull (CubeCat.face1 I) = B := by
    rw [← FibFam.pull_comp, CubeCat.face1_wk, FibFam.pull_id]
  have haux : ∀ (B₁ B₂ : FibFam.{v} I) (_ : B₁ = B₂)
      (a₁ c₁ : B₁.fam.fiber (𝟙 I)) (a₂ c₂ : B₂.fam.fiber (𝟙 I)),
      HEq a₁ a₂ → HEq c₁ c₂ → fibSwanIdFam B₁ a₁ c₁ = fibSwanIdFam B₂ a₂ c₂ := by
    rintro _ _ rfl _ _ _ _ ha hc; cases eq_of_heq ha; cases eq_of_heq hc; rfl
  refine haux _ _ hB _ _ b b ?_ ?_
  · dsimp only [FibFam.pull, HSFam.pull]
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
        (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
        HEq (B.fam.restr (CubeCat.face1 I) g' (cast (congrArg B.fam.fiber hg') x))
          (B.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) x) := by rintro _ rfl _; rfl
    refine (hcast _ (by simp only [Category.id_comp, Category.comp_id]) _).trans ?_
    refine (heq_of_eq (B.fam.restr_comp (CubeCat.face1 I) (CubeCat.wk I) (𝟙 I) b).symm).trans ?_
    exact (B.fam.restr_heq_of_eq (CubeCat.face1_wk I) (𝟙 I) b).trans (heq_of_eq (B.fam.restr_id _ b))
  · dsimp only [FibFam.pull, HSFam.pull]
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
        (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
        HEq (B.fam.restr (CubeCat.face1 I) g' (cast (congrArg B.fam.fiber hg') x))
          (B.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) x) := by rintro _ rfl _; rfl
    exact (hcast _ (by simp only [Category.id_comp, Category.comp_id]) _).trans
      (ℓ.1.1.2.2.trans (heq_of_eq (B.fam.restr_id _ b)))

/-- At `i = 1`, `swanMeetSection B b ℓ` restricts to `ℓ`! -/
theorem swanMeetSection_face1 {I : CubeCat} (B : FibFam.{v} I) (b : B.fam.fiber (𝟙 I))
    (ℓ : SwanIdElem B.fam b b (𝟙 I)) :
    HEq ((swanLoopLine B b ℓ).fam.restr (CubeCat.face1 I) (𝟙 _) (swanMeetSection B b ℓ)) ℓ := by
  let M := swanLoopLine B b ℓ
  have hB : (B.pull (CubeCat.wk I)).pull (CubeCat.face1 I) = B := by
    rw [← FibFam.pull_comp, CubeCat.face1_wk, FibFam.pull_id]
  have ha1 : HEq ((B.pull (CubeCat.wk I)).fam.restr (CubeCat.face1 I) (𝟙 _)
      (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
        (B.fam.restr (CubeCat.wk I) (𝟙 I) b))) b := by
    dsimp only [FibFam.pull, HSFam.pull]
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
        (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
        HEq (B.fam.restr (CubeCat.face1 I) g' (cast (congrArg B.fam.fiber hg') x))
          (B.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) x) := by rintro _ rfl _; rfl
    refine (hcast _ (by simp only [Category.id_comp, Category.comp_id]) _).trans ?_
    refine (heq_of_eq (B.fam.restr_comp (CubeCat.face1 I) (CubeCat.wk I) (𝟙 I) b).symm).trans ?_
    exact (B.fam.restr_heq_of_eq (CubeCat.face1_wk I) (𝟙 I) b).trans (heq_of_eq (B.fam.restr_id _ b))
  have hc1 : HEq ((B.pull (CubeCat.wk I)).fam.restr (CubeCat.face1 I) (𝟙 _)
      (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id])) ℓ.1.1.1)) b := by
    dsimp only [FibFam.pull, HSFam.pull]
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
        (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
        HEq (B.fam.restr (CubeCat.face1 I) g' (cast (congrArg B.fam.fiber hg') x))
          (B.fam.restr (CubeCat.face1 I) (CubeCat.wk I ≫ 𝟙 I) x) := by rintro _ rfl _; rfl
    exact (hcast _ (by simp only [Category.id_comp, Category.comp_id]) _).trans
      (ℓ.1.1.2.2.trans (heq_of_eq (B.fam.restr_id _ b)))
  have hpull_eq := fibSwanIdFam_pull (CubeCat.face1 I) (B.pull (CubeCat.wk I))
    (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
      (B.fam.restr (CubeCat.wk I) (𝟙 I) b))
    (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id])) ℓ.1.1.1)
  let s_cast : SwanIdElem ((B.pull (CubeCat.wk I)).pull (CubeCat.face1 I)).fam _ _ (𝟙 I) :=
    cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) hpull_eq)
      (M.fam.restr (CubeCat.face1 I) (𝟙 _) (swanMeetSection B b ℓ))
  refine (cast_heq (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) hpull_eq) _).symm.trans ?_
  have hsw : ∀ (X₁ X₂ : FibFam.{v} I) (_ : X₁ = X₂)
      (a₁ c₁ : X₁.fam.fiber (𝟙 I)) (a₂ c₂ : X₂.fam.fiber (𝟙 I))
      (_ : HEq a₁ a₂) (_ : HEq c₁ c₂)
      (s₁ : SwanIdElem X₁.fam a₁ c₁ (𝟙 I)) (s₂ : SwanIdElem X₂.fam a₂ c₂ (𝟙 I)),
      HEq s₁.1.1.1 s₂.1.1.1 → s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
    rintro _ _ rfl _ _ _ _ ha hc s₁ s₂ hp hφ
    cases eq_of_heq ha; cases eq_of_heq hc
    exact heq_of_eq (Subtype.ext (Prod.ext (Subtype.ext (eq_of_heq hp)) hφ))
  have hiff := (swanIdElem_pull_heq_iff (CubeCat.face1 I) (B.pull (CubeCat.wk I)).fam _ _ (𝟙 I)
    (M.fam.restr (CubeCat.face1 I) (𝟙 _) (swanMeetSection B b ℓ)) s_cast).mp (cast_heq _ _).symm
  refine hsw _ B hB _ _ b b ha1 hc1 s_cast ℓ ?_ ?_
  · have hsub : ∀ {α β : Type v} {p : α → Prop} {q : β → Prop}
        (hα : α = β) (hpq : ∀ (a : α) (b : β), HEq a b → (p a ↔ q b))
        (x : Subtype p) (y : Subtype q), HEq x y → HEq x.1 y.1 := by
      rintro α _ p q rfl hpq ⟨a, ha⟩ ⟨b, hb⟩ hxy
      have hp : p = q := funext fun z => propext (hpq z z HEq.rfl)
      subst hp; cases eq_of_heq hxy; rfl
    have hpath_cast : HEq s_cast.1.1.1 ((M.fam.restr (CubeCat.face1 I) (𝟙 _) (swanMeetSection B b ℓ)).1.1.1) := by
      refine (hsub (congrArg B.fam.fiber (by simp only [Category.assoc, CubeCat.face1_wk, Category.comp_id]))
        ?_ _ _ hiff.1).symm
      intro x y hxy
      dsimp only [FibFam.pull, HSFam.pull]
      have hstep : ∀ (f : I ⟶ CubeCat.prod I CubeCat.one)
          (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ I) (hg : g₁ = g₂)
          (u : B.fam.fiber g₁) (v : B.fam.fiber g₂), HEq u v →
          HEq (B.fam.restr f g₁ u) (B.fam.restr f g₂ v) := by
        rintro _ _ _ rfl _ _ huv; cases eq_of_heq huv; rfl
      have hbase_eq : ∀ (z : (B.pull (CubeCat.wk I)).fam.fiber (𝟙 _)),
          HEq (B.fam.restr (𝟙 I ≫ CubeCat.face1 I) (𝟙 _ ≫ CubeCat.wk I) z)
              (B.fam.restr (𝟙 I) (CubeCat.face1 I ≫ CubeCat.wk I)
                (B.fam.restr (CubeCat.face1 I) (𝟙 _ ≫ CubeCat.wk I) z)) := fun z =>
        heq_of_eq (B.fam.restr_comp (𝟙 I) (CubeCat.face1 I) (𝟙 _ ≫ CubeCat.wk I) z)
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
    dsimp only [M, swanLoopLine, swanMeetSection, fibSwanIdFam, pshSwanIdFam, pshPathFam, FibFam.pull, HSFam.pull]
    have hcast : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
        (hg : g₁ = g₂) (x : B.fam.fiber g₁),
        HEq (B.fam.restr (cubeLift (CubeCat.face1 I)) g₂ (cast (congrArg B.fam.fiber hg) x))
          (B.fam.restr (cubeLift (CubeCat.face1 I)) g₁ x) := by rintro _ _ rfl _; rfl
    refine (cast_heq _ _).trans ((hcast _ _ (by
      dsimp only [CubeCat.wk]; rw [Category.comp_id, Category.comp_id, CubeCat.pair_fst]) _).trans ?_)
    refine (heq_of_eq (B.fam.restr_comp (cubeLift (CubeCat.face1 I)) _ (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1).symm).trans ?_
    have hmap1 : cubeLift (CubeCat.face1 I) ≫
        CubeCat.pair (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I)
          (dmToOne (FreeDM.inf (FreeDM.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (CubeCat.snd I CubeCat.one 0))
            (CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one 0))) =
        𝟙 (CubeCat.prod I CubeCat.one) := by
      apply CubeCat.prod_hom_ext
      · dsimp only [cubeLift, CubeCat.wk, CubeCat.face1]
        rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst,
          Category.assoc, CubeCat.pair_fst, Category.comp_id, Category.id_comp]
      · dsimp only [cubeLift, CubeCat.wk, CubeCat.face1, dmToOne]
        rw [Category.assoc, CubeCat.pair_snd, Category.id_comp]; funext k
        rcases k with ⟨k, hk⟩; match k, hk with
        | 0, _ =>
          change FreeDM.subst (cubeLift (CubeCat.face1 I))
              (FreeDM.inf (FreeDM.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (CubeCat.snd I CubeCat.one 0))
                (CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one 0)) = CubeCat.snd I CubeCat.one 0
          refine (FreeDM.subst_inf _ _ _).trans ?_
          have h1 : FreeDM.subst (CubeCat.face1 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.top :=
            congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0
          have hstep1 : FreeDM.subst (cubeLift (CubeCat.face1 I))
              (FreeDM.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (CubeCat.snd I CubeCat.one 0)) = FreeDM.top := by
            refine (FreeDM.subst_comp (cubeLift (CubeCat.face1 I)) (CubeCat.wk (CubeCat.prod I CubeCat.one)) _).trans ?_
            change FreeDM.subst (cubeLift (CubeCat.face1 I) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) _ = _
            rw [cubeLift_wk (CubeCat.face1 I)]
            refine (FreeDM.subst_comp (CubeCat.wk I) (CubeCat.face1 I) _).symm.trans ?_
            rw [h1]; exact FreeDM.ext fun _ => rfl
          have hsnd : FreeDM.subst (cubeLift (CubeCat.face1 I))
              (CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one 0) = CubeCat.snd I CubeCat.one 0 :=
            congrFun (CubeCat.pair_snd (CubeCat.wk I ≫ CubeCat.face1 I) (CubeCat.snd I CubeCat.one)) 0
          rw [hstep1, hsnd, FreeDM.top_inf]
    exact (B.fam.restr_heq_of_eq hmap1 (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1).trans
      (heq_of_eq (B.fam.restr_id _ ℓ.1.1.1))
  · rw [← hiff.2]
    dsimp only [M, swanLoopLine, swanMeetSection, fibSwanIdFam, pshSwanIdFam, FibFam.pull, HSFam.pull]
    ext ρ
    have h1 : FreeDM.subst (CubeCat.face1 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.top :=
      congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0
    have hev : K3.eval (CubeCat.snd I CubeCat.one 0) (fun i => K3.eval (CubeCat.face1 I i) ρ) = K3.top :=
      (K3.eval_subst (CubeCat.face1 I) (CubeCat.snd I CubeCat.one 0) ρ).symm.trans (by rw [h1, K3.eval_top])
    have hwk : (fun i => K3.eval (CubeCat.wk I i) (fun j => K3.eval (CubeCat.face1 I j) ρ)) = ρ := by
      funext i
      refine (K3.eval_subst (CubeCat.face1 I) (CubeCat.wk I i) ρ).symm.trans ?_
      change K3.eval ((CubeCat.face1 I ≫ CubeCat.wk I) i) ρ = ρ i
      rw [CubeCat.face1_wk]; exact K3.eval_var i ρ
    simp only [Face.subst, Face.or, Face.eq0, hev, hwk]
    rfl

/-- The Kan-transported `refl` along `swanLoopLine B b ℓ`, i.e. `coe (i ↦ Id B b (ℓ i)) refl`. -/
def swanCoeReflElem {I : CubeCat} (B : FibFam.{v} I) (b : B.fam.fiber (𝟙 I))
    (ℓ : SwanIdElem B.fam b b (𝟙 I)) :
    SwanIdElem B.fam b b (𝟙 I) :=
  cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) (swanLoopLine_pull_face1 B b ℓ))
    (cast (congrArg (swanLoopLine B b ℓ).fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
      ((swanLoopLine B b ℓ).comp.coe (𝟙 (CubeCat.prod I CubeCat.one))
        (cast (congrArg (swanLoopLine B b ℓ).fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
          (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) (swanLoopLine_pull_face0 B b ℓ).symm)
            (swanReflElem B.fam b)))))

/-- Empty tube over `Face.bot` (for `CompStruct.fill` / `CompStruct.coe`). -/
def botTube {I J : CubeCat} (A : HSFam.{v} I) (g : CubeCat.prod J CubeCat.one ⟶ I) :
    Tube A g Face.bot where
  val _ h := False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot _ _).mp h))
  nat _ _ h := False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot _ _).mp h))

/-- **Core cubical β-path for `ap (S1.rec₁ B b ℓ) S1.loop`**:
    for any `B : FibFam.{v} I`, `b : B`, and `ℓ : SwanIdElem B b b`, constructs a
    `SwanIdElem (fibSwanIdFam B b b).fam (swanCoeReflElem B b ℓ) ℓ (𝟙 I)` with `φ = Face.bot`
    by applying `lineSectionPath` to the Kan filler of `swanReflElem` and `swanMeetSection B b ℓ`! -/
def swanCoeReflPath {I : CubeCat} (B : FibFam.{v} I) (b : B.fam.fiber (𝟙 I))
    (ℓ : SwanIdElem B.fam b b (𝟙 I)) :
    SwanIdElem (fibSwanIdFam B b b).fam (swanCoeReflElem B b ℓ) ℓ (𝟙 I) :=
  let M := swanLoopLine B b ℓ
  let b₀ : M.fam.fiber (CubeCat.face0 I ≫ 𝟙 (CubeCat.prod I CubeCat.one)) :=
    cast (congrArg M.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
      (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) (swanLoopLine_pull_face0 B b ℓ).symm)
        (swanReflElem B.fam b))
  let s₀ : M.fam.fiber (𝟙 (CubeCat.prod I CubeCat.one)) :=
    M.comp.fill (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot (botTube M.fam _) b₀
      (fun _ h => False.elim (Face.not_holds_bot h))
  let s₁ : M.fam.fiber (𝟙 (CubeCat.prod I CubeCat.one)) := swanMeetSection B b ℓ
  have hs₀ : HEq (M.fam.restr (CubeCat.face0 I) (𝟙 _) s₀)
      (cast (congrArg M.fam.fiber (Category.comp_id (CubeCat.face0 I))) b₀) :=
    (heq_of_eq (M.comp.fill_face0 (𝟙 _) Face.bot _ b₀ _)).trans (cast_heq _ _).symm
  have hs₁ : HEq (M.fam.restr (CubeCat.face0 I) (𝟙 _) s₁)
      (cast (congrArg M.fam.fiber (Category.comp_id (CubeCat.face0 I))) b₀) :=
    (swanMeetSection_face0 B b ℓ).trans
      ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
  let p := lineSectionPath M (cast (congrArg M.fam.fiber (Category.comp_id (CubeCat.face0 I))) b₀)
    s₀ s₁ hs₀ hs₁
  let h1 := swanLoopLine_pull_face1 B b ℓ
  -- Transport `p` along `h1 : M.pull (face1 I) = fibSwanIdFam B b b`
  have hp0 : HEq (cast (congrArg M.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
      (M.fam.restr (CubeCat.face1 I) (𝟙 _) s₀)) (swanCoeReflElem B b ℓ) := by
    dsimp only [swanCoeReflElem, s₀]
    rw [M.comp.fill_face1]
    exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
  have hp1 : HEq (cast (congrArg M.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
      (M.fam.restr (CubeCat.face1 I) (𝟙 _) s₁)) ℓ :=
    (cast_heq _ _).trans (swanMeetSection_face1 B b ℓ)
  have htr : ∀ (Y₁ Y₂ : FibFam.{v} I) (_ : Y₁ = Y₂)
      (x₁ y₁ : Y₁.fam.fiber (𝟙 I)) (x₂ y₂ : Y₂.fam.fiber (𝟙 I))
      (_ : HEq x₁ x₂) (_ : HEq y₁ y₂),
      (pshPathFam Y₁.fam x₁ y₁).fiber (𝟙 I) → (pshPathFam Y₂.fam x₂ y₂).fiber (𝟙 I) := by
    rintro _ _ rfl _ _ _ _ hx hy q; cases eq_of_heq hx; cases eq_of_heq hy; exact q
  ⟨(htr (M.pull (CubeCat.face1 I)) (fibSwanIdFam B b b) h1 _ _ (swanCoeReflElem B b ℓ) ℓ hp0 hp1 p,
    Face.bot), fun _ h => False.elim (Face.not_holds_bot h)⟩

theorem swanLoopLine_pull_lift {K I : CubeCat} (f : K ⟶ I)
    (B : FibFam.{v} I) (b : B.fam.fiber (𝟙 I)) (ℓ : SwanIdElem B.fam b b (𝟙 I))
    (B' : FibFam.{v} K) (hB' : B' = B.pull f)
    (b' : B'.fam.fiber (𝟙 K)) (hb' : HEq b' (B.fam.restr f (𝟙 I) b))
    (ℓ' : SwanIdElem B'.fam b' b' (𝟙 K))
    (hℓ' : HEq ℓ'.1.1.1 (B.fam.restr (cubeLift f) (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1)) :
    swanLoopLine B' b' ℓ' = (swanLoopLine B b ℓ).pull (cubeLift f) := by
  subst hB'
  dsimp only [swanLoopLine]
  rw [fibSwanIdFam_pull]
  have hB : (B.pull f).pull (CubeCat.wk K) = (B.pull (CubeCat.wk I)).pull (cubeLift f) := by
    rw [← FibFam.pull_comp, ← FibFam.pull_comp, cubeLift_wk]
  have haux : ∀ (B₁ B₂ : FibFam.{v} (CubeCat.prod K CubeCat.one)) (_ : B₁ = B₂)
      (a₁ c₁ : B₁.fam.fiber (𝟙 _)) (a₂ c₂ : B₂.fam.fiber (𝟙 _)),
      HEq a₁ a₂ → HEq c₁ c₂ → fibSwanIdFam B₁ a₁ c₁ = fibSwanIdFam B₂ a₂ c₂ := by
    rintro _ _ rfl _ _ _ _ ha hc; cases eq_of_heq ha; cases eq_of_heq hc; rfl
  refine haux _ _ hB _ _ _ _ ?_ ?_
  · refine (cast_heq _ _).trans ?_
    dsimp only [FibFam.pull, HSFam.pull]
    have hrb : HEq (B.fam.restr (CubeCat.wk K) (𝟙 K ≫ f) b')
        (B.fam.restr (CubeCat.wk K) (f ≫ 𝟙 I) (B.fam.restr f (𝟙 I) b)) := by
      have h := fun (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂)
        (hx : HEq x₁ x₂) => show HEq (B.fam.restr (CubeCat.wk K) g₁ x₁) (B.fam.restr (CubeCat.wk K) g₂ x₂) by
          subst hg; cases eq_of_heq hx; rfl
      exact h _ _ (by rw [Category.id_comp, Category.comp_id]) _ _ hb'
    refine hrb.trans ?_
    refine (heq_of_eq (B.fam.restr_comp (CubeCat.wk K) f (𝟙 I) b).symm).trans ?_
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
        (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
        HEq (B.fam.restr (cubeLift f) (CubeCat.wk I ≫ 𝟙 I) x)
          (B.fam.restr (cubeLift f) g' (cast (congrArg B.fam.fiber hg') x)) := by rintro _ rfl _; rfl
    refine (?_ : HEq _ _).trans (hcast _ (by simp only [Category.id_comp, Category.comp_id]) _)
    refine (?_ : HEq _ _).trans (heq_of_eq (B.fam.restr_comp (cubeLift f) (CubeCat.wk I) (𝟙 I) b))
    exact B.fam.restr_heq_of_eq (cubeLift_wk f).symm (𝟙 I) b
  · refine (cast_heq _ _).trans ?_
    refine hℓ'.trans ?_
    dsimp only [FibFam.pull, HSFam.pull]
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
        (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
        HEq (B.fam.restr (cubeLift f) (CubeCat.wk I ≫ 𝟙 I) x)
          (B.fam.restr (cubeLift f) g' (cast (congrArg B.fam.fiber hg') x)) := by rintro _ rfl _; rfl
    exact hcast _ (by simp only [Category.id_comp, Category.comp_id]) _

theorem swanMeetSection_natural {K I : CubeCat} (f : K ⟶ I)
    (B : FibFam.{v} I) (b : B.fam.fiber (𝟙 I)) (ℓ : SwanIdElem B.fam b b (𝟙 I))
    (B' : FibFam.{v} K) (hB' : B' = B.pull f)
    (b' : B'.fam.fiber (𝟙 K)) (hb' : HEq b' (B.fam.restr f (𝟙 I) b))
    (ℓ' : SwanIdElem B'.fam b' b' (𝟙 K))
    (hℓ'_p : HEq ℓ'.1.1.1 (B.fam.restr (cubeLift f) (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1))
    (hℓ'_c : ℓ'.1.2 = Face.subst f ℓ.1.2) :
    HEq (swanMeetSection B' b' ℓ')
      ((swanLoopLine B b ℓ).fam.restr (cubeLift f) (𝟙 _) (swanMeetSection B b ℓ)) := by
  subst hB'
  let M := swanLoopLine B b ℓ
  let M' := swanLoopLine (B.pull f) b' ℓ'
  have hM' : M' = M.pull (cubeLift f) := swanLoopLine_pull_lift f B b ℓ (B.pull f) rfl b' hb' ℓ' hℓ'_p
  have hpull := fibSwanIdFam_pull (cubeLift f) (B.pull (CubeCat.wk I))
    (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
      (B.fam.restr (CubeCat.wk I) (𝟙 I) b))
    (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id])) ℓ.1.1.1)
  let s_cast : SwanIdElem ((B.pull (CubeCat.wk I)).pull (cubeLift f)).fam _ _ (𝟙 _) :=
    cast (congrArg (fun Y : FibFam.{v} (CubeCat.prod K CubeCat.one) => Y.fam.fiber (𝟙 _)) hpull)
      (M.fam.restr (cubeLift f) (𝟙 _) (swanMeetSection B b ℓ))
  refine (?_ : HEq (swanMeetSection (B.pull f) b' ℓ') s_cast).trans (cast_heq _ _)
  have hB : (B.pull f).pull (CubeCat.wk K) = (B.pull (CubeCat.wk I)).pull (cubeLift f) := by
    rw [← FibFam.pull_comp, ← FibFam.pull_comp, cubeLift_wk]
  have hsw : ∀ (X₁ X₂ : FibFam.{v} (CubeCat.prod K CubeCat.one)) (_ : X₁ = X₂)
      (a₁ c₁ : X₁.fam.fiber (𝟙 _)) (a₂ c₂ : X₂.fam.fiber (𝟙 _))
      (_ : HEq a₁ a₂) (_ : HEq c₁ c₂)
      (s₁ : SwanIdElem X₁.fam a₁ c₁ (𝟙 _)) (s₂ : SwanIdElem X₂.fam a₂ c₂ (𝟙 _)),
      HEq s₁.1.1.1 s₂.1.1.1 → s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
    rintro _ _ rfl _ _ _ _ ha hc s₁ s₂ hp hφ
    cases eq_of_heq ha; cases eq_of_heq hc
    exact heq_of_eq (Subtype.ext (Prod.ext (Subtype.ext (eq_of_heq hp)) hφ))
  have ha_eq : HEq (cast (congrArg (B.pull f).fam.fiber
        (by simp only [Category.id_comp, Category.comp_id] : CubeCat.wk K ≫ 𝟙 K = 𝟙 _ ≫ CubeCat.wk K))
        ((B.pull f).fam.restr (CubeCat.wk K) (𝟙 K) b'))
      ((B.pull (CubeCat.wk I)).fam.restr (cubeLift f) (𝟙 _)
        (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
          (B.fam.restr (CubeCat.wk I) (𝟙 I) b))) := by
    refine (cast_heq _ _).trans ?_
    dsimp only [FibFam.pull, HSFam.pull]
    have hrb : HEq (B.fam.restr (CubeCat.wk K) (𝟙 K ≫ f) b')
        (B.fam.restr (CubeCat.wk K) (f ≫ 𝟙 I) (B.fam.restr f (𝟙 I) b)) := by
      have h := fun (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂)
        (hx : HEq x₁ x₂) => show HEq (B.fam.restr (CubeCat.wk K) g₁ x₁) (B.fam.restr (CubeCat.wk K) g₂ x₂) by
          subst hg; cases eq_of_heq hx; rfl
      exact h _ _ (by rw [Category.id_comp, Category.comp_id]) _ _ hb'
    refine hrb.trans ((heq_of_eq (B.fam.restr_comp (CubeCat.wk K) f (𝟙 I) b).symm).trans ?_)
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
        (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
        HEq (B.fam.restr (cubeLift f) (CubeCat.wk I ≫ 𝟙 I) x)
          (B.fam.restr (cubeLift f) g' (cast (congrArg B.fam.fiber hg') x)) := by rintro _ rfl _; rfl
    exact ((B.fam.restr_heq_of_eq (cubeLift_wk f).symm (𝟙 I) b).trans
      (heq_of_eq (B.fam.restr_comp (cubeLift f) (CubeCat.wk I) (𝟙 I) b))).trans
      (hcast _ (by simp only [Category.id_comp, Category.comp_id]) _)
  have hc_eq : HEq (cast (congrArg (B.pull f).fam.fiber
        (by simp only [Category.id_comp, Category.comp_id] : CubeCat.wk K ≫ 𝟙 K = 𝟙 _ ≫ CubeCat.wk K)) ℓ'.1.1.1)
      ((B.pull (CubeCat.wk I)).fam.restr (cubeLift f) (𝟙 _)
        (cast (congrArg B.fam.fiber (by simp only [Category.id_comp, Category.comp_id])) ℓ.1.1.1)) := by
    refine (cast_heq _ _).trans (hℓ'_p.trans ?_)
    dsimp only [FibFam.pull, HSFam.pull]
    have hcast : ∀ (g' : CubeCat.prod I CubeCat.one ⟶ I) (hg' : CubeCat.wk I ≫ 𝟙 I = g')
        (x : B.fam.fiber (CubeCat.wk I ≫ 𝟙 I)),
        HEq (B.fam.restr (cubeLift f) (CubeCat.wk I ≫ 𝟙 I) x)
          (B.fam.restr (cubeLift f) g' (cast (congrArg B.fam.fiber hg') x)) := by rintro _ rfl _; rfl
    exact hcast _ (by simp only [Category.id_comp, Category.comp_id]) _
  have hiff := (swanIdElem_pull_heq_iff (cubeLift f) (B.pull (CubeCat.wk I)).fam _ _ (𝟙 _)
    (M.fam.restr (cubeLift f) (𝟙 _) (swanMeetSection B b ℓ)) s_cast).mp (cast_heq _ _).symm
  refine hsw _ _ hB _ _ _ _ ha_eq hc_eq (swanMeetSection (B.pull f) b' ℓ') s_cast ?_ ?_
  · have hsub : ∀ {α β : Type v} {p : α → Prop} {q : β → Prop}
        (hα : α = β) (hpq : ∀ (a : α) (b : β), HEq a b → (p a ↔ q b))
        (x : Subtype p) (y : Subtype q), HEq x y → HEq x.1 y.1 := by
      rintro α _ p q rfl hpq ⟨a, ha⟩ ⟨b, hb⟩ hxy
      have hp : p = q := funext fun z => propext (hpq z z HEq.rfl)
      subst hp; cases eq_of_heq hxy; rfl
    have hpath_cast : HEq ((M.fam.restr (cubeLift f) (𝟙 _) (swanMeetSection B b ℓ)).1.1.1) s_cast.1.1.1 := by
      refine hsub (congrArg B.fam.fiber (by simp only [Category.assoc, cubeLift_wk, Category.comp_id]))
        ?_ _ _ hiff.1
      intro x y hxy
      dsimp only [FibFam.pull, HSFam.pull]
      have hstep : ∀ (g : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one)
          (g₁ g₂ : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ I) (hg : g₁ = g₂)
          (u : B.fam.fiber g₁) (v : B.fam.fiber g₂), HEq u v →
          HEq (B.fam.restr g g₁ u) (B.fam.restr g g₂ v) := by
        rintro _ _ _ rfl _ _ huv; cases eq_of_heq huv; rfl
      have hbase_eq : ∀ (z : (B.pull (CubeCat.wk I)).fam.fiber (𝟙 _)),
          HEq (B.fam.restr (𝟙 _ ≫ cubeLift f) (𝟙 _ ≫ CubeCat.wk I) z)
              (B.fam.restr (𝟙 _) (cubeLift f ≫ CubeCat.wk I)
                (B.fam.restr (cubeLift f) (𝟙 _ ≫ CubeCat.wk I) z)) := fun z =>
        heq_of_eq (B.fam.restr_comp (𝟙 _) (cubeLift f) (𝟙 _ ≫ CubeCat.wk I) z)
      exact ⟨fun ⟨h0, h1⟩ =>
        ⟨(hstep (CubeCat.face0 _) _ _ (by simp only [Category.assoc, Category.id_comp]) x y hxy).symm.trans
          (h0.trans (hbase_eq _)),
         (hstep (CubeCat.face1 _) _ _ (by simp only [Category.assoc, Category.id_comp]) x y hxy).symm.trans
          (h1.trans (hbase_eq _))⟩,
        fun ⟨h0, h1⟩ =>
        ⟨(hstep (CubeCat.face0 _) _ _ (by simp only [Category.assoc, Category.id_comp]) x y hxy).trans
          (h0.trans (hbase_eq _).symm),
         (hstep (CubeCat.face1 _) _ _ (by simp only [Category.assoc, Category.id_comp]) x y hxy).trans
          (h1.trans (hbase_eq _).symm)⟩⟩
    refine (?_ : HEq (swanMeetSection (B.pull f) b' ℓ').1.1.1 _).trans hpath_cast
    dsimp only [M, swanLoopLine, swanMeetSection, fibSwanIdFam, pshSwanIdFam, pshPathFam, FibFam.pull, HSFam.pull]
    refine (cast_heq _ _).trans ?_
    let meetK : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ CubeCat.prod K CubeCat.one :=
      CubeCat.pair (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ CubeCat.wk K)
        (dmToOne (FreeDM.inf (FreeDM.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) (CubeCat.snd K CubeCat.one 0))
          (CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one 0)))
    let meetI : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ CubeCat.prod I CubeCat.one :=
      CubeCat.pair (CubeCat.wk (CubeCat.prod I CubeCat.one) ≫ CubeCat.wk I)
        (dmToOne (FreeDM.inf (FreeDM.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (CubeCat.snd I CubeCat.one 0))
          (CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one 0)))
    have hmeet_nat : meetK ≫ cubeLift f = cubeLift (cubeLift f) ≫ meetI := by
      apply CubeCat.prod_hom_ext
      · dsimp only [meetK, meetI, cubeLift, CubeCat.wk]
        rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst, Category.assoc]
        symm
        rw [Category.assoc, CubeCat.pair_fst, ← Category.assoc, CubeCat.pair_fst,
          Category.assoc, CubeCat.pair_fst]
      · dsimp only [meetK, meetI, cubeLift, CubeCat.wk, dmToOne]
        rw [Category.assoc, CubeCat.pair_snd, CubeCat.pair_snd, Category.assoc, CubeCat.pair_snd]; funext k
        rcases k with ⟨k, hk⟩; match k, hk with
        | 0, _ =>
          symm
          change FreeDM.subst (cubeLift (cubeLift f))
              (FreeDM.inf (FreeDM.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (CubeCat.snd I CubeCat.one 0))
                (CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one 0)) = _
          refine (FreeDM.subst_inf _ _ _).trans ?_
          have hstep1 : FreeDM.subst (cubeLift (cubeLift f))
              (FreeDM.subst (CubeCat.wk (CubeCat.prod I CubeCat.one)) (CubeCat.snd I CubeCat.one 0)) =
              FreeDM.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) (CubeCat.snd K CubeCat.one 0) := by
            refine (FreeDM.subst_comp (cubeLift (cubeLift f)) (CubeCat.wk (CubeCat.prod I CubeCat.one)) _).trans ?_
            change FreeDM.subst (cubeLift (cubeLift f) ≫ CubeCat.wk (CubeCat.prod I CubeCat.one)) _ = _
            rw [cubeLift_wk (cubeLift f)]
            refine (FreeDM.subst_comp (CubeCat.wk (CubeCat.prod K CubeCat.one)) (cubeLift f) _).symm.trans ?_
            have hsnd : FreeDM.subst (cubeLift f) (CubeCat.snd I CubeCat.one 0) = CubeCat.snd K CubeCat.one 0 :=
              congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one)) 0
            rw [hsnd]
          have hsnd2 : FreeDM.subst (cubeLift (cubeLift f))
              (CubeCat.snd (CubeCat.prod I CubeCat.one) CubeCat.one 0) =
              CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one 0 :=
            congrFun (CubeCat.pair_snd (CubeCat.wk (CubeCat.prod K CubeCat.one) ≫ cubeLift f)
              (CubeCat.snd (CubeCat.prod K CubeCat.one) CubeCat.one)) 0
          rw [hstep1, hsnd2]; rfl
    have haux : ∀ (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (_ : g₁ = g₂)
        (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂),
        HEq x₁ x₂ → HEq (B.fam.restr meetK g₁ x₁) (B.fam.restr meetK g₂ x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    refine (haux _ _ (by rw [Category.comp_id, ← Category.assoc, cubeLift_wk, Category.assoc, Category.comp_id])
      ℓ'.1.1.1 _ hℓ'_p).trans ?_
    refine (heq_of_eq (B.fam.restr_comp meetK (cubeLift f) (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1).symm).trans ?_
    refine (B.fam.restr_heq_of_eq hmeet_nat (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1).trans ?_
    refine (heq_of_eq (B.fam.restr_comp (cubeLift (cubeLift f)) meetI (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1)).trans ?_
    have hcast2 : ∀ (g₁ g₂ : CubeCat.prod (CubeCat.prod I CubeCat.one) CubeCat.one ⟶ I)
        (hg : g₁ = g₂) (x : B.fam.fiber g₁),
        HEq (B.fam.restr (cubeLift (cubeLift f)) g₁ x)
          (B.fam.restr (cubeLift (cubeLift f)) g₂ (cast (congrArg B.fam.fiber hg) x)) := by
      rintro _ _ rfl _; rfl
    exact (hcast2 _ _ (by dsimp only [meetI, CubeCat.wk]; rw [Category.comp_id, Category.comp_id, CubeCat.pair_fst]) _).trans
      (cast_heq _ _).symm
  · rw [← hiff.2]
    dsimp only [M, swanLoopLine, swanMeetSection, fibSwanIdFam, pshSwanIdFam, FibFam.pull, HSFam.pull]
    ext ρ
    have hsnd : FreeDM.subst (cubeLift f) (CubeCat.snd I CubeCat.one 0) = CubeCat.snd K CubeCat.one 0 :=
      congrFun (CubeCat.pair_snd (CubeCat.wk K ≫ f) (CubeCat.snd K CubeCat.one)) 0
    have hev : K3.eval (CubeCat.snd I CubeCat.one 0) (fun i => K3.eval (cubeLift f i) ρ) =
        K3.eval (CubeCat.snd K CubeCat.one 0) ρ :=
      (K3.eval_subst (cubeLift f) _ ρ).symm.trans (by rw [hsnd])
    have hwk : (fun i => K3.eval (CubeCat.wk I i) (fun j => K3.eval (cubeLift f j) ρ)) =
        (fun i => K3.eval (f i) (fun j => K3.eval (CubeCat.wk K j) ρ)) := by
      funext i
      refine (K3.eval_subst (cubeLift f) (CubeCat.wk I i) ρ).symm.trans ?_
      change K3.eval ((cubeLift f ≫ CubeCat.wk I) i) ρ = _
      rw [cubeLift_wk f]
      exact K3.eval_subst (CubeCat.wk K) (f i) ρ
    simp only [Face.subst, Face.or, Face.eq0, hℓ'_c, hev, hwk]

theorem swanCoeReflPath_natural {K I : CubeCat} (f : K ⟶ I)
    (B : FibFam.{v} I) (b : B.fam.fiber (𝟙 I)) (ℓ : SwanIdElem B.fam b b (𝟙 I))
    (B' : FibFam.{v} K) (hB' : B' = B.pull f)
    (b' : B'.fam.fiber (𝟙 K)) (hb' : HEq b' (B.fam.restr f (𝟙 I) b))
    (ℓ' : SwanIdElem B'.fam b' b' (𝟙 K))
    (hℓ'_p : HEq ℓ'.1.1.1 (B.fam.restr (cubeLift f) (CubeCat.wk I ≫ 𝟙 I) ℓ.1.1.1))
    (hℓ'_c : ℓ'.1.2 = Face.subst f ℓ.1.2) :
    HEq (swanCoeReflPath B' b' ℓ')
      ((fibSwanIdFam (fibSwanIdFam B b b) (swanCoeReflElem B b ℓ) ℓ).fam.restr f (𝟙 I)
        (swanCoeReflPath B b ℓ)) := by
  subst hB'
  have hM' : swanLoopLine (B.pull f) b' ℓ' = (swanLoopLine B b ℓ).pull (cubeLift f) :=
    swanLoopLine_pull_lift f B b ℓ (B.pull f) rfl b' hb' ℓ' hℓ'_p
  have hbase_nat : HEq
      (cast (congrArg (swanLoopLine (B.pull f) b' ℓ').fam.fiber (Category.comp_id (CubeCat.face0 K)))
        (cast (congrArg (swanLoopLine (B.pull f) b' ℓ').fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
          (cast (congrArg (fun Y : FibFam.{v} K => Y.fam.fiber (𝟙 K)) (swanLoopLine_pull_face0 (B.pull f) b' ℓ').symm)
            (swanReflElem (B.pull f).fam b'))))
      ((swanLoopLine B b ℓ).fam.restr f (CubeCat.face0 I)
        (cast (congrArg (swanLoopLine B b ℓ).fam.fiber (Category.comp_id (CubeCat.face0 I)))
          (cast (congrArg (swanLoopLine B b ℓ).fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
            (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) (swanLoopLine_pull_face0 B b ℓ).symm)
              (swanReflElem B.fam b))))) := by
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ((cast_heq _ _).trans ?_))
    have hcast : ∀ (g₁ g₂ : I ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂)
        (x : (swanLoopLine B b ℓ).fam.fiber g₁),
        HEq ((swanLoopLine B b ℓ).fam.restr f g₂ (cast (congrArg (swanLoopLine B b ℓ).fam.fiber hg) x))
          ((swanLoopLine B b ℓ).fam.restr f g₁ x) := by rintro _ _ rfl _; rfl
    refine (?_ : HEq _ _).trans (hcast _ _ (Category.comp_id (CubeCat.face0 I)) _).symm
    refine (?_ : HEq _ _).trans (hcast _ _ (by simp only [Category.id_comp, Category.comp_id]) _).symm
    have hcast2 : ∀ (Y₁ Y₂ : FibFam.{v} I) (hY : Y₁ = Y₂) (x : Y₁.fam.fiber (𝟙 I)),
        HEq (Y₂.fam.restr f (𝟙 I) (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) hY) x))
          (Y₁.fam.restr f (𝟙 I) x) := by rintro _ _ rfl _; rfl
    refine (?_ : HEq _ _).trans (hcast2 _ _ (swanLoopLine_pull_face0 B b ℓ).symm _).symm
    -- `swanReflElem (B.pull f).fam b' ≍ (fibSwanIdFam B b b).fam.restr f (𝟙 I) (swanReflElem B.fam b)`
    have hpull := fibSwanIdFam_pull f B b b
    let r_cast : SwanIdElem (B.pull f).fam _ _ (𝟙 K) :=
      cast (congrArg (fun Y : FibFam.{v} K => Y.fam.fiber (𝟙 K)) hpull)
        ((fibSwanIdFam B b b).fam.restr f (𝟙 I) (swanReflElem B.fam b))
    refine (?_ : HEq (swanReflElem (B.pull f).fam b') r_cast).trans (cast_heq _ _)
    have hsw : ∀ (a₁ c₁ a₂ c₂ : (B.pull f).fam.fiber (𝟙 K)) (_ : HEq a₁ a₂) (_ : HEq c₁ c₂)
        (s₁ : SwanIdElem (B.pull f).fam a₁ c₁ (𝟙 K)) (s₂ : SwanIdElem (B.pull f).fam a₂ c₂ (𝟙 K)),
        HEq s₁.1.1.1 s₂.1.1.1 → s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
      rintro _ _ _ _ ha hc s₁ s₂ hp hφ; cases eq_of_heq ha; cases eq_of_heq hc
      exact heq_of_eq (Subtype.ext (Prod.ext (Subtype.ext (eq_of_heq hp)) hφ))
    have hiff := (swanIdElem_pull_heq_iff f B.fam b b (𝟙 K)
      ((fibSwanIdFam B b b).fam.restr f (𝟙 I) (swanReflElem B.fam b)) r_cast).mp (cast_heq _ _).symm
    refine hsw _ _ _ _ hb' hb' (swanReflElem (B.pull f).fam b') r_cast ?_ ?_
    · have hsub : ∀ {α β : Type v} {p : α → Prop} {q : β → Prop}
          (hα : α = β) (hpq : ∀ (a : α) (b : β), HEq a b → (p a ↔ q b))
          (x : Subtype p) (y : Subtype q), HEq x y → HEq x.1 y.1 := by
        rintro α _ p q rfl hpq ⟨a, ha⟩ ⟨b, hb⟩ hxy
        have hp : p = q := funext fun z => propext (hpq z z HEq.rfl)
        subst hp; cases eq_of_heq hxy; rfl
      have hpc : HEq (((fibSwanIdFam B b b).fam.restr f (𝟙 I) (swanReflElem B.fam b)).1.1.1) r_cast.1.1.1 := by
        refine hsub (congrArg B.fam.fiber (by simp only [Category.comp_id])) ?_ _ _ hiff.1
        intro x y hxy
        dsimp only [FibFam.pull, HSFam.pull]
        have hstep : ∀ (g : K ⟶ CubeCat.prod K CubeCat.one)
            (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
            (u : B.fam.fiber g₁) (v : B.fam.fiber g₂), HEq u v →
            HEq (B.fam.restr g g₁ u) (B.fam.restr g g₂ v) := by
          rintro _ _ _ rfl _ _ huv; cases eq_of_heq huv; rfl
        have hbe : HEq (B.fam.restr (𝟙 K ≫ f) (𝟙 I) b) (B.fam.restr (𝟙 K) (f ≫ 𝟙 I) (B.fam.restr f (𝟙 I) b)) :=
          heq_of_eq (B.fam.restr_comp (𝟙 K) f (𝟙 I) b)
        exact ⟨fun ⟨h0, h1⟩ =>
          ⟨(hstep (CubeCat.face0 K) _ _ (by simp only [Category.comp_id]) x y hxy).symm.trans (h0.trans hbe),
           (hstep (CubeCat.face1 K) _ _ (by simp only [Category.comp_id]) x y hxy).symm.trans (h1.trans hbe)⟩,
          fun ⟨h0, h1⟩ =>
          ⟨(hstep (CubeCat.face0 K) _ _ (by simp only [Category.comp_id]) x y hxy).trans (h0.trans hbe.symm),
           (hstep (CubeCat.face1 K) _ _ (by simp only [Category.comp_id]) x y hxy).trans (h1.trans hbe.symm)⟩⟩
      refine (?_ : HEq (swanReflElem (B.pull f).fam b').1.1.1 _).trans hpc
      dsimp only [swanReflElem, fibSwanIdFam, pshSwanIdFam, pshPathFam, FibFam.pull, HSFam.pull]
      have hrb : HEq (B.fam.restr (CubeCat.wk K) (𝟙 K ≫ f) b')
          (B.fam.restr (CubeCat.wk K) (f ≫ 𝟙 I) (B.fam.restr f (𝟙 I) b)) := by
        have h := fun (g₁ g₂ : K ⟶ I) (hg : g₁ = g₂) (x₁ : B.fam.fiber g₁) (x₂ : B.fam.fiber g₂)
          (hx : HEq x₁ x₂) => show HEq (B.fam.restr (CubeCat.wk K) g₁ x₁) (B.fam.restr (CubeCat.wk K) g₂ x₂) by
            subst hg; cases eq_of_heq hx; rfl
        exact h _ _ (by rw [Category.id_comp, Category.comp_id]) _ _ hb'
      exact hrb.trans ((heq_of_eq (B.fam.restr_comp (CubeCat.wk K) f (𝟙 I) b).symm).trans
        ((B.fam.restr_heq_of_eq (cubeLift_wk f).symm (𝟙 I) b).trans
          ((heq_of_eq (B.fam.restr_comp (cubeLift f) (CubeCat.wk I) (𝟙 I) b)).trans (cast_heq _ _).symm)))
    · rw [← hiff.2]; rfl
  have hfill_nat : HEq
      ((swanLoopLine (B.pull f) b' ℓ').comp.fill (𝟙 (CubeCat.prod K CubeCat.one)) Face.bot
        (botTube (swanLoopLine (B.pull f) b' ℓ').fam _)
        (cast (congrArg (swanLoopLine (B.pull f) b' ℓ').fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
          (cast (congrArg (fun Y : FibFam.{v} K => Y.fam.fiber (𝟙 K)) (swanLoopLine_pull_face0 (B.pull f) b' ℓ').symm)
            (swanReflElem (B.pull f).fam b')))
        (fun _ h => False.elim (Face.not_holds_bot h)))
      ((swanLoopLine B b ℓ).fam.restr (cubeLift f) (𝟙 _)
        ((swanLoopLine B b ℓ).comp.fill (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot
          (botTube (swanLoopLine B b ℓ).fam _)
          (cast (congrArg (swanLoopLine B b ℓ).fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
            (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) (swanLoopLine_pull_face0 B b ℓ).symm)
              (swanReflElem B.fam b)))
          (fun _ h => False.elim (Face.not_holds_bot h)))) := by
    have hnat := (swanLoopLine B b ℓ).comp.fill_natural f (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot
      (botTube (swanLoopLine B b ℓ).fam _)
      (cast (congrArg (swanLoopLine B b ℓ).fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
        (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) (swanLoopLine_pull_face0 B b ℓ).symm)
          (swanReflElem B.fam b)))
      (fun _ h => False.elim (Face.not_holds_bot h))
    refine (?_ : HEq _ _).trans (heq_of_eq hnat.symm)
    have haux : ∀ (M₁ M₂ : FibFam.{v} (CubeCat.prod K CubeCat.one)) (_ : M₁ = M₂)
        (g₁ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod K CubeCat.one)
        (g₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod I CubeCat.one)
        (_ : g₁ ≫ cubeLift f = g₂) (φ₁ φ₂ : Face K.dim) (_ : φ₁ = φ₂)
        (t₁ : Tube M₁.fam g₁ φ₁) (t₂ : Tube (swanLoopLine B b ℓ).fam g₂ φ₂)
        (b₁ : M₁.fam.fiber (CubeCat.face0 K ≫ g₁))
        (b₂ : (swanLoopLine B b ℓ).fam.fiber (CubeCat.face0 K ≫ g₂))
        (_ : M₂ = (swanLoopLine B b ℓ).pull (cubeLift f))
        (_ : φ₁ = Face.bot) (_ : HEq b₁ b₂) ha₁ ha₂,
        HEq (M₁.comp.fill g₁ φ₁ t₁ b₁ ha₁) ((swanLoopLine B b ℓ).comp.fill g₂ φ₂ t₂ b₂ ha₂) := by
      rintro _ _ rfl g₁ _ rfl _ _ rfl t₁ t₂ b₁ b₂ rfl rfl hb ha₁ ha₂
      cases eq_of_heq hb
      dsimp only [FibFam.pull, CompStruct.pull, CompStruct.fill]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hcomp_eq : ∀ (h₁ h₂ : CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one ⟶ CubeCat.prod I CubeCat.one)
          (_ : h₁ = h₂) (φ : Face (CubeCat.prod K CubeCat.one).dim)
          (u₁ : Tube (swanLoopLine B b ℓ).fam h₁ φ) (u₂ : Tube (swanLoopLine B b ℓ).fam h₂ φ)
          (_ : ∀ {L : CubeCat} (σ : L ⟶ CubeCat.prod (CubeCat.prod K CubeCat.one) CubeCat.one)
            (hσ : (Face.subst (CubeCat.wk (CubeCat.prod K CubeCat.one)) φ).holds σ),
            HEq (u₁.val σ hσ) (u₂.val σ hσ))
          (a₁ : (swanLoopLine B b ℓ).fam.fiber (CubeCat.face0 _ ≫ h₁))
          (a₂ : (swanLoopLine B b ℓ).fam.fiber (CubeCat.face0 _ ≫ h₂))
          (_ : HEq a₁ a₂) ha₁' ha₂',
          HEq ((swanLoopLine B b ℓ).comp.comp h₁ φ u₁ a₁ ha₁')
              ((swanLoopLine B b ℓ).comp.comp h₂ φ u₂ a₂ ha₂') := by
        rintro _ _ rfl _ u₁ u₂ hu a₁ a₂ ha ha₁' ha₂'
        cases eq_of_heq ha
        have : u₁ = u₂ := PartialElem.ext fun σ hσ => eq_of_heq (hu σ hσ)
        subst this; rfl
      refine hcomp_eq _ _ (Category.assoc _ _ _) _ _ _ ?_ _ _ (cast_heq _ _ |>.trans (cast_heq _ _).symm) _ _
      intro L σ hσ
      have hσ' : (Face.eq0 (CubeCat.snd K CubeCat.one 0)).holds (σ ≫ CubeCat.wk (CubeCat.prod K CubeCat.one)) := by
        have hdisj := (Face.holds_subst_iff _ _ _).mp hσ
        rcases (Face.holds_or_iff _ _ _).mp hdisj with hbot | h0
        · exact False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot _ _).mp hbot))
        · exact h0
      have hu1 : ∀ hcompat, (PartialElem.union (CompStruct.fillTubeLeft (A := ((swanLoopLine B b ℓ).pull (cubeLift f)).fam) g₁ Face.bot t₁)
            (CompStruct.fillTubeRight (A := ((swanLoopLine B b ℓ).pull (cubeLift f)).fam) g₁ b₂) hcompat).val σ _ =
          (CompStruct.fillTubeRight (A := ((swanLoopLine B b ℓ).pull (cubeLift f)).fam) g₁ b₂).val σ
            ((Face.holds_subst_iff _ _ _).mpr hσ') := fun hcompat =>
        PartialElem.union_right _ _ hcompat _ _
      have hu2 : ∀ hcompat, (PartialElem.union (CompStruct.fillTubeLeft (A := (swanLoopLine B b ℓ).fam) (g₁ ≫ cubeLift f) Face.bot t₂)
            (CompStruct.fillTubeRight (A := (swanLoopLine B b ℓ).fam) (g₁ ≫ cubeLift f) b₂) hcompat).val σ _ =
          (CompStruct.fillTubeRight (A := (swanLoopLine B b ℓ).fam) (g₁ ≫ cubeLift f) b₂).val σ
            ((Face.holds_subst_iff _ _ _).mpr hσ') := fun hcompat =>
        PartialElem.union_right _ _ hcompat _ _
      refine (heq_of_eq (hu1 (fun _ hφ _ => False.elim (Face.not_holds_bot
        ((Face.holds_subst_iff Face.bot _ _).mp ((Face.holds_subst_iff _ _ _).mp hφ)))))).trans
        ((?_ : HEq _ _).trans (heq_of_eq (hu2 (fun _ hφ _ => False.elim (Face.not_holds_bot
          ((Face.holds_subst_iff Face.bot _ _).mp ((Face.holds_subst_iff _ _ _).mp hφ)))))).symm)
      dsimp only [CompStruct.fillTubeRight, FibFam.pull, HSFam.pull]
      exact (cast_heq _ _).trans (cast_heq _ _).symm
    refine haux _ _ hM' (𝟙 _) (cubeLift f ≫ 𝟙 _) (by rw [Category.id_comp, Category.comp_id])
      Face.bot (Face.subst f Face.bot) rfl _ _ _ _ rfl rfl ?_ _ _
    refine (cast_heq _ _).symm.trans (hbase_nat.trans ?_)
    have hcast : ∀ (g₁ g₂ : I ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂)
        (x : (swanLoopLine B b ℓ).fam.fiber g₁),
        HEq ((swanLoopLine B b ℓ).fam.restr f g₂ (cast (congrArg (swanLoopLine B b ℓ).fam.fiber hg) x))
          ((swanLoopLine B b ℓ).fam.restr f g₁ x) := by rintro _ _ rfl _; rfl
    exact (hcast _ _ (Category.comp_id (CubeCat.face0 I)) _).trans (cast_heq _ _).symm
  -- Combine via `lineSectionPath_natural`!
  have hlp := lineSectionPath_natural f (swanLoopLine B b ℓ) _ _ _
    ((heq_of_eq ((swanLoopLine B b ℓ).comp.fill_face0 (𝟙 _) Face.bot _ _ _)).trans (cast_heq _ _).symm)
    ((swanMeetSection_face0 B b ℓ).trans ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
    (swanLoopLine (B.pull f) b' ℓ') hM' _ hbase_nat _ _ hfill_nat
    (swanMeetSection_natural f B b ℓ (B.pull f) rfl b' hb' ℓ' hℓ'_p hℓ'_c)
    ((heq_of_eq ((swanLoopLine (B.pull f) b' ℓ').comp.fill_face0 (𝟙 _) Face.bot _ _ _)).trans (cast_heq _ _).symm)
    ((swanMeetSection_face0 (B.pull f) b' ℓ').trans ((cast_heq _ _).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
  have hcoe_nat : HEq (swanCoeReflElem (B.pull f) b' ℓ')
      ((fibSwanIdFam B b b).fam.restr f (𝟙 I) (swanCoeReflElem B b ℓ)) := by
    dsimp only [swanCoeReflElem]
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    have hcomp_nat := (swanLoopLine B b ℓ).comp.comp_natural f (𝟙 (CubeCat.prod I CubeCat.one)) Face.bot
      (botTube (swanLoopLine B b ℓ).fam _)
      (cast (congrArg (swanLoopLine B b ℓ).fam.fiber (by simp only [Category.id_comp, Category.comp_id]))
        (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) (swanLoopLine_pull_face0 B b ℓ).symm)
          (swanReflElem B.fam b)))
      (fun _ h => False.elim (Face.not_holds_bot h))
    have hcast2 : ∀ (Y₁ Y₂ : FibFam.{v} I) (hY : Y₁ = Y₂) (x : Y₁.fam.fiber (𝟙 I)),
        HEq (Y₂.fam.restr f (𝟙 I) (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I)) hY) x))
          (Y₁.fam.restr f (𝟙 I) x) := by rintro _ _ rfl _; rfl
    refine (?_ : HEq _ _).trans (hcast2 _ _ (swanLoopLine_pull_face1 B b ℓ) _).symm
    have hcast3 : ∀ (g₁ g₂ : I ⟶ CubeCat.prod I CubeCat.one) (hg : g₁ = g₂)
        (x : (swanLoopLine B b ℓ).fam.fiber g₁),
        HEq ((swanLoopLine B b ℓ).fam.restr f g₂ (cast (congrArg (swanLoopLine B b ℓ).fam.fiber hg) x))
          ((swanLoopLine B b ℓ).fam.restr f g₁ x) := by rintro _ _ rfl _; rfl
    refine (?_ : HEq _ _).trans (hcast3 _ _ (by simp only [Category.id_comp, Category.comp_id]) _).symm
    refine (?_ : HEq _ _).trans hcomp_nat.symm
    have haux : ∀ (M₁ M₂ : FibFam.{v} (CubeCat.prod K CubeCat.one)) (_ : M₁ = M₂)
        (g₁ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod K CubeCat.one)
        (g₂ : CubeCat.prod K CubeCat.one ⟶ CubeCat.prod I CubeCat.one)
        (_ : g₁ ≫ cubeLift f = g₂) (φ₁ φ₂ : Face K.dim) (_ : φ₁ = φ₂)
        (t₁ : Tube M₁.fam g₁ φ₁) (t₂ : Tube (swanLoopLine B b ℓ).fam g₂ φ₂)
        (b₁ : M₁.fam.fiber (CubeCat.face0 K ≫ g₁))
        (b₂ : (swanLoopLine B b ℓ).fam.fiber (CubeCat.face0 K ≫ g₂))
        (_ : M₂ = (swanLoopLine B b ℓ).pull (cubeLift f))
        (_ : φ₁ = Face.bot) (_ : HEq b₁ b₂) ha₁ ha₂,
        HEq (M₁.comp.comp g₁ φ₁ t₁ b₁ ha₁) ((swanLoopLine B b ℓ).comp.comp g₂ φ₂ t₂ b₂ ha₂) := by
      rintro _ _ rfl g₁ _ rfl _ _ rfl t₁ t₂ b₁ b₂ rfl rfl hb ha₁ ha₂
      cases eq_of_heq hb
      dsimp only [FibFam.pull, CompStruct.pull]
      refine heq_of_eq (congrArg (fun u => (swanLoopLine B b ℓ).comp.comp _ _ u _ (fun _ h => False.elim (Face.not_holds_bot h))) ?_)
      exact PartialElem.ext fun _ h =>
        False.elim (Face.not_holds_bot ((Face.holds_subst_iff Face.bot _ _).mp h))
    refine haux _ _ hM' (𝟙 _) (cubeLift f ≫ 𝟙 _) (by rw [Category.id_comp, Category.comp_id])
      Face.bot (Face.subst f Face.bot) rfl _ _ _ _ rfl rfl ?_ _ _
    refine (cast_heq _ _).symm.trans (hbase_nat.trans ?_)
    exact (hcast3 _ _ (Category.comp_id (CubeCat.face0 I)) _).trans (cast_heq _ _).symm
  -- Final `SwanIdElem` comparison in `fibSwanIdFam (fibSwanIdFam B b b) ...`
  have hℓ_nat : HEq ℓ' ((fibSwanIdFam B b b).fam.restr f (𝟙 I) ℓ) := by
    have hpull := fibSwanIdFam_pull f B b b
    let l_cast : SwanIdElem (B.pull f).fam _ _ (𝟙 K) :=
      cast (congrArg (fun Y : FibFam.{v} K => Y.fam.fiber (𝟙 K)) hpull)
        ((fibSwanIdFam B b b).fam.restr f (𝟙 I) ℓ)
    refine (?_ : HEq ℓ' l_cast).trans (cast_heq _ _)
    have hsw : ∀ (a₁ c₁ a₂ c₂ : (B.pull f).fam.fiber (𝟙 K)) (_ : HEq a₁ a₂) (_ : HEq c₁ c₂)
        (s₁ : SwanIdElem (B.pull f).fam a₁ c₁ (𝟙 K)) (s₂ : SwanIdElem (B.pull f).fam a₂ c₂ (𝟙 K)),
        HEq s₁.1.1.1 s₂.1.1.1 → s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
      rintro _ _ _ _ ha hc s₁ s₂ hp hφ; cases eq_of_heq ha; cases eq_of_heq hc
      exact heq_of_eq (Subtype.ext (Prod.ext (Subtype.ext (eq_of_heq hp)) hφ))
    have hiff := (swanIdElem_pull_heq_iff f B.fam b b (𝟙 K)
      ((fibSwanIdFam B b b).fam.restr f (𝟙 I) ℓ) l_cast).mp (cast_heq _ _).symm
    refine hsw _ _ _ _ hb' hb' ℓ' l_cast ?_ ?_
    · have hsub : ∀ {α β : Type v} {p : α → Prop} {q : β → Prop}
          (hα : α = β) (hpq : ∀ (a : α) (b : β), HEq a b → (p a ↔ q b))
          (x : Subtype p) (y : Subtype q), HEq x y → HEq x.1 y.1 := by
        rintro α _ p q rfl hpq ⟨a, ha⟩ ⟨b, hb⟩ hxy
        have hp : p = q := funext fun z => propext (hpq z z HEq.rfl)
        subst hp; cases eq_of_heq hxy; rfl
      have hpc : HEq (((fibSwanIdFam B b b).fam.restr f (𝟙 I) ℓ).1.1.1) l_cast.1.1.1 := by
        refine hsub (congrArg B.fam.fiber (by simp only [Category.comp_id])) ?_ _ _ hiff.1
        intro x y hxy
        dsimp only [FibFam.pull, HSFam.pull]
        have hstep : ∀ (g : K ⟶ CubeCat.prod K CubeCat.one)
            (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
            (u : B.fam.fiber g₁) (v : B.fam.fiber g₂), HEq u v →
            HEq (B.fam.restr g g₁ u) (B.fam.restr g g₂ v) := by
          rintro _ _ _ rfl _ _ huv; cases eq_of_heq huv; rfl
        have hbe : HEq (B.fam.restr (𝟙 K ≫ f) (𝟙 I) b) (B.fam.restr (𝟙 K) (f ≫ 𝟙 I) (B.fam.restr f (𝟙 I) b)) :=
          heq_of_eq (B.fam.restr_comp (𝟙 K) f (𝟙 I) b)
        exact ⟨fun ⟨h0, h1⟩ =>
          ⟨(hstep (CubeCat.face0 K) _ _ (by simp only [Category.comp_id]) x y hxy).symm.trans (h0.trans hbe),
           (hstep (CubeCat.face1 K) _ _ (by simp only [Category.comp_id]) x y hxy).symm.trans (h1.trans hbe)⟩,
          fun ⟨h0, h1⟩ =>
          ⟨(hstep (CubeCat.face0 K) _ _ (by simp only [Category.comp_id]) x y hxy).trans (h0.trans hbe.symm),
           (hstep (CubeCat.face1 K) _ _ (by simp only [Category.comp_id]) x y hxy).trans (h1.trans hbe.symm)⟩⟩
      exact hℓ'_p.trans ((cast_heq _ _).symm.trans hpc)
    · rw [← hiff.2]; exact hℓ'_c
  have hpull2 := fibSwanIdFam_pull f (fibSwanIdFam B b b) (swanCoeReflElem B b ℓ) ℓ
  let p_cast : SwanIdElem ((fibSwanIdFam B b b).pull f).fam _ _ (𝟙 K) :=
    cast (congrArg (fun Y : FibFam.{v} K => Y.fam.fiber (𝟙 K)) hpull2)
      ((fibSwanIdFam (fibSwanIdFam B b b) (swanCoeReflElem B b ℓ) ℓ).fam.restr f (𝟙 I)
        (swanCoeReflPath B b ℓ))
  refine (?_ : HEq (swanCoeReflPath (B.pull f) b' ℓ') p_cast).trans (cast_heq _ _)
  have hX_eq : fibSwanIdFam (B.pull f) b' b' = (fibSwanIdFam B b b).pull f := by
    rw [fibSwanIdFam_pull]
    have haux : ∀ (a₁ c₁ a₂ c₂ : (B.pull f).fam.fiber (𝟙 K)),
        HEq a₁ a₂ → HEq c₁ c₂ → fibSwanIdFam (B.pull f) a₁ c₁ = fibSwanIdFam (B.pull f) a₂ c₂ := by
      rintro _ _ _ _ ha hc; cases eq_of_heq ha; cases eq_of_heq hc; rfl
    exact haux _ _ _ _ hb' hb'
  have hsw2 : ∀ (X₁ X₂ : FibFam.{v} K) (_ : X₁ = X₂)
      (a₁ c₁ : X₁.fam.fiber (𝟙 K)) (a₂ c₂ : X₂.fam.fiber (𝟙 K))
      (_ : HEq a₁ a₂) (_ : HEq c₁ c₂)
      (s₁ : SwanIdElem X₁.fam a₁ c₁ (𝟙 K)) (s₂ : SwanIdElem X₂.fam a₂ c₂ (𝟙 K)),
      HEq s₁.1.1.1 s₂.1.1.1 → s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
    rintro _ _ rfl _ _ _ _ ha hc s₁ s₂ hp hφ
    cases eq_of_heq ha; cases eq_of_heq hc
    exact heq_of_eq (Subtype.ext (Prod.ext (Subtype.ext (eq_of_heq hp)) hφ))
  have hiff2 := (swanIdElem_pull_heq_iff f (fibSwanIdFam B b b).fam (swanCoeReflElem B b ℓ) ℓ (𝟙 K)
    ((fibSwanIdFam (fibSwanIdFam B b b) (swanCoeReflElem B b ℓ) ℓ).fam.restr f (𝟙 I)
      (swanCoeReflPath B b ℓ)) p_cast).mp (cast_heq _ _).symm
  refine hsw2 _ _ hX_eq _ _ _ _ hcoe_nat hℓ_nat (swanCoeReflPath (B.pull f) b' ℓ') p_cast ?_ ?_
  · have hsub : ∀ {α β : Type v} {p : α → Prop} {q : β → Prop}
        (hα : α = β) (hpq : ∀ (a : α) (b : β), HEq a b → (p a ↔ q b))
        (x : Subtype p) (y : Subtype q), HEq x y → HEq x.1 y.1 := by
      rintro α _ p q rfl hpq ⟨a, ha⟩ ⟨b, hb⟩ hxy
      have hp : p = q := funext fun z => propext (hpq z z HEq.rfl)
      subst hp; cases eq_of_heq hxy; rfl
    have hpc2 : HEq (((fibSwanIdFam (fibSwanIdFam B b b) (swanCoeReflElem B b ℓ) ℓ).fam.restr f (𝟙 I)
        (swanCoeReflPath B b ℓ)).1.1.1) p_cast.1.1.1 := by
      refine hsub (congrArg (fibSwanIdFam B b b).fam.fiber (by simp only [Category.comp_id]))
        ?_ _ _ hiff2.1
      intro x y hxy
      dsimp only [FibFam.pull, HSFam.pull]
      have hstep : ∀ (g : K ⟶ CubeCat.prod K CubeCat.one)
          (g₁ g₂ : CubeCat.prod K CubeCat.one ⟶ I) (hg : g₁ = g₂)
          (u : (fibSwanIdFam B b b).fam.fiber g₁) (v : (fibSwanIdFam B b b).fam.fiber g₂), HEq u v →
          HEq ((fibSwanIdFam B b b).fam.restr g g₁ u) ((fibSwanIdFam B b b).fam.restr g g₂ v) := by
        rintro _ _ _ rfl _ _ huv; cases eq_of_heq huv; rfl
      have hbe : ∀ (z : (fibSwanIdFam B b b).fam.fiber (𝟙 I)),
          HEq ((fibSwanIdFam B b b).fam.restr (𝟙 K ≫ f) (𝟙 I) z)
              ((fibSwanIdFam B b b).fam.restr (𝟙 K) (f ≫ 𝟙 I) ((fibSwanIdFam B b b).fam.restr f (𝟙 I) z)) := fun z =>
        heq_of_eq ((fibSwanIdFam B b b).fam.restr_comp (𝟙 K) f (𝟙 I) z)
      exact ⟨fun ⟨h0, h1⟩ =>
        ⟨(hstep (CubeCat.face0 K) _ _ (by simp only [Category.comp_id]) x y hxy).symm.trans (h0.trans (hbe _)),
         (hstep (CubeCat.face1 K) _ _ (by simp only [Category.comp_id]) x y hxy).symm.trans (h1.trans (hbe _))⟩,
        fun ⟨h0, h1⟩ =>
        ⟨(hstep (CubeCat.face0 K) _ _ (by simp only [Category.comp_id]) x y hxy).trans (h0.trans (hbe _).symm),
         (hstep (CubeCat.face1 K) _ _ (by simp only [Category.comp_id]) x y hxy).trans (h1.trans (hbe _).symm)⟩⟩
    refine (?_ : HEq (swanCoeReflPath (B.pull f) b' ℓ').1.1.1 _).trans hpc2
    -- Both sides are `htr ... (lineSectionPath ...)`!
    have htr_heq : ∀ (Y₁ Y₂ : FibFam.{v} K) (hY : Y₁ = Y₂)
        (x₁ y₁ : Y₁.fam.fiber (𝟙 K)) (x₂ y₂ : Y₂.fam.fiber (𝟙 K))
        (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) (q : (pshPathFam Y₁.fam x₁ y₁).fiber (𝟙 K)),
        HEq ((by rintro _ _ rfl _ _ _ _ hx hy q; cases eq_of_heq hx; cases eq_of_heq hy; exact q :
          ∀ (Y₁ Y₂ : FibFam.{v} K) (_ : Y₁ = Y₂) (x₁ y₁ : Y₁.fam.fiber (𝟙 K)) (x₂ y₂ : Y₂.fam.fiber (𝟙 K))
            (_ : HEq x₁ x₂) (_ : HEq y₁ y₂),
            (pshPathFam Y₁.fam x₁ y₁).fiber (𝟙 K) → (pshPathFam Y₂.fam x₂ y₂).fiber (𝟙 K))
          Y₁ Y₂ hY x₁ y₁ x₂ y₂ hx hy q).1 q.1 := by
      rintro _ _ rfl _ _ _ _ hx hy q; cases eq_of_heq hx; cases eq_of_heq hy; rfl
    dsimp only [swanCoeReflPath]
    refine (htr_heq _ _ (swanLoopLine_pull_face1 (B.pull f) b' ℓ') _ _ _ _ _ _ _).trans ?_
    refine hlp.trans ?_
    -- Compare `(swanLoopLine B b ℓ).fam.restr (cubeLift f) ... (lineSectionPath ...).1` with
    -- `(fibSwanIdFam B b b).fam.restr (cubeLift f) ... (htr ... (lineSectionPath ...)).1`
    dsimp only [fibSwanIdFam, pshSwanIdFam, pshPathFam, FibFam.pull, HSFam.pull]
    have hcast_r : ∀ (Y₁ Y₂ : FibFam.{v} I) (hY : Y₁ = Y₂)
        (x₁ y₁ : Y₁.fam.fiber (𝟙 I)) (x₂ y₂ : Y₂.fam.fiber (𝟙 I))
        (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) (q : (pshPathFam Y₁.fam x₁ y₁).fiber (𝟙 I)),
        HEq (Y₁.fam.restr (cubeLift f) (CubeCat.wk I ≫ 𝟙 I) q.1)
          (Y₂.fam.restr (cubeLift f) (CubeCat.wk I ≫ 𝟙 I)
            ((by rintro _ _ rfl _ _ _ _ hx hy q; cases eq_of_heq hx; cases eq_of_heq hy; exact q :
              ∀ (Y₁ Y₂ : FibFam.{v} I) (_ : Y₁ = Y₂) (x₁ y₁ : Y₁.fam.fiber (𝟙 I)) (x₂ y₂ : Y₂.fam.fiber (𝟙 I))
                (_ : HEq x₁ x₂) (_ : HEq y₁ y₂),
                (pshPathFam Y₁.fam x₁ y₁).fiber (𝟙 I) → (pshPathFam Y₂.fam x₂ y₂).fiber (𝟙 I))
              Y₁ Y₂ hY x₁ y₁ x₂ y₂ hx hy q).1) := by
      rintro _ _ rfl _ _ _ _ hx hy q; cases eq_of_heq hx; cases eq_of_heq hy; rfl
    have hstep_c : ∀ (g₁ g₂ : CubeCat.prod I CubeCat.one ⟶ CubeCat.prod I CubeCat.one)
        (hg : g₁ = g₂) (x : (swanLoopLine B b ℓ).fam.fiber g₁),
        HEq ((swanLoopLine B b ℓ).fam.restr (cubeLift f) g₂ (cast (congrArg (swanLoopLine B b ℓ).fam.fiber hg) x))
          ((swanLoopLine B b ℓ).fam.restr (cubeLift f) g₁ x) := by rintro _ _ rfl _; rfl
    exact (hstep_c _ _ (by rw [Category.comp_id]) _).trans
      ((hcast_r ((swanLoopLine B b ℓ).pull (CubeCat.face1 I)) (fibSwanIdFam B b b)
        (swanLoopLine_pull_face1 B b ℓ) _ _ _ _ _ _ _).trans (cast_heq _ _).symm)
  · rw [← hiff2.2]; rfl

end SwanCoeRefl

end

end Cubical
