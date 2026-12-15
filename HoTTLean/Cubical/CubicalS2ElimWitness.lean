module

public import HoTTLean.Cubical.CubicalHITsBridge

/-!
# Cubical `S²` Eliminators (`S2.rec₀`, `S2.rec₁`, `north`/`south` β-Rules) & 3-Sphere `S³`

Constructs in `Cubical.cubicalUHomSeq`:
1. `cubicalSuspRec_restr` and `cubicalSuspRec_pull`: naturality & pullback laws for `cubicalSuspRec`.
2. `cubicalS2RecTerm.{v}` (`v ∈ {0, 1}`) with strict `cubicalS2RecTerm_north` and `cubicalS2RecTerm_south`.
3. Closed semantic witnesses in `CubicalS2RecCtx`:
   - Level 0: `rec₀Witness`, `rec₀NorthWitness`, `rec₀SouthWitness`
   - Level 1: `rec₁Witness`, `rec₁NorthWitness`, `rec₁SouthWitness` (enabling `Hopf : S2 → Type 0`!).
4. The Kan-fibrant cubical 3-sphere `cubicalS3 := cubicalSusp cubicalS2.fam` (a genuine 3-dimensional HIT)
   with closed witnesses `cubicalS3Code`, `cubicalS3NorthWitness`, `cubicalS3SouthWitness`,
   and `cubicalS3MeridWitness`.

Zero `sorry`, zero custom axioms.
-/

set_option backward.isDefEq.respectTransparency true

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

universe u v

@[expose] public section

theorem s2cub0 : 0 < cubicalUHomSeq.length + 1 := by decide
theorem s2cub1 : 1 < cubicalUHomSeq.length + 1 := by decide
theorem s2cub2 : 2 < cubicalUHomSeq.length + 1 := by decide
theorem s2cub0s : 0 < cubicalUHomSeq.length := by decide
theorem s2cub1s : 1 < cubicalUHomSeq.length := by decide

/-! ## 1. Naturality & Pullback of `cubicalSuspRec` -/

theorem cubicalSuspRec_restr {A : HSFam.{0} CubeCat.zero} {K : CubeCat} (Y : FibFam.{u} K)
    (n s : Y.fam.fiber (𝟙 K)) (m hm)
    {L J : CubeCat} (σ : L ⟶ J) (f : J ⟶ K)
    (x : (cubicalSusp A).fam.fiber (f ≫ CubeCat.toZero K)) :
    Y.fam.restr σ f (cubicalSuspRec (A := A) Y n s m hm f x) =
      cubicalSuspRec (A := A) Y n s m hm (σ ≫ f)
        ((cubicalSusp A).fam.restr σ (f ≫ CubeCat.toZero K) x) := by
  dsimp only [cubicalSuspRec]
  exact fibReplRecOverZero_restr (SuspPre A) Y _ _ σ f x

theorem cubicalSuspRec_pull {A : HSFam.{0} CubeCat.zero} {K' K : CubeCat} (τ : K' ⟶ K)
    (Y : FibFam.{u} K) (n s : Y.fam.fiber (𝟙 K)) (m hm)
    (n' s' : (Y.pull τ).fam.fiber (𝟙 K'))
    (hn' : HEq n' (Y.fam.restr τ (𝟙 K) n))
    (hs' : HEq s' (Y.fam.restr τ (𝟙 K) s))
    (m' : ∀ {L : CubeCat} (g : L ⟶ K'), A.fiber (CubeCat.toZero L) → (pshPathFam (Y.pull τ).fam n' s').fiber g)
    (hm' : ∀ {M L : CubeCat} (σ : M ⟶ L) (g : L ⟶ K') (a : A.fiber (CubeCat.toZero L)),
      (Y.pull τ).fam.restr (cubeLift σ) (CubeCat.wk L ≫ g) (m' g a).1 =
        cast (congrArg (Y.pull τ).fam.fiber (by rw [← Category.assoc, cubeLift_wk, Category.assoc] :
            cubeLift σ ≫ CubeCat.wk L ≫ g = CubeCat.wk M ≫ σ ≫ g).symm)
          (m' (σ ≫ g) (cast (congrArg A.fiber (cubeCat_toZero_eq (σ ≫ CubeCat.toZero L) (CubeCat.toZero M)))
            (A.restr σ (CubeCat.toZero L) a))).1)
    (hm_eq : ∀ {L : CubeCat} (g : L ⟶ K') (a : A.fiber (CubeCat.toZero L)),
      HEq (m' g a).1 (m (g ≫ τ) a).1)
    {J : CubeCat} (f : J ⟶ K')
    (x : (cubicalSusp A).fam.fiber (f ≫ CubeCat.toZero K')) :
    cubicalSuspRec (A := A) (Y.pull τ) n' s' m' hm' f x =
      cubicalSuspRec (A := A) Y n s m hm (f ≫ τ)
        (cast (congrArg (cubicalSusp A).fam.fiber (cubeCat_toZero_eq _ _)) x) := by
  dsimp only [cubicalSuspRec]
  symm
  refine fibReplRecOverZero_pull τ (SuspPre A) Y _ _ _ _ ?_ f x
  intro L g r
  symm
  induction r using Quot.ind with
  | _ r =>
    cases r with
    | north =>
      apply eq_of_heq
      refine (cast_heq _ _).trans ?_
      change HEq (Y.fam.restr g (𝟙 K' ≫ τ) n') _
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have hr : ∀ (h₁ h₂ : K' ⟶ K) (_ : h₁ = h₂) (u₁ : Y.fam.fiber h₁) (u₂ : Y.fam.fiber h₂) (_ : HEq u₁ u₂),
          HEq (Y.fam.restr g h₁ u₁) (Y.fam.restr g h₂ u₂) := by
        rintro _ _ rfl _ _ hu; cases eq_of_heq hu; rfl
      exact (hr (𝟙 K' ≫ τ) (τ ≫ 𝟙 K) (by rw [Category.id_comp, Category.comp_id]) n' (Y.fam.restr τ (𝟙 K) n) hn').trans
        (heq_of_eq (Y.fam.restr_comp g τ (𝟙 K) n).symm)
    | south =>
      apply eq_of_heq
      refine (cast_heq _ _).trans ?_
      change HEq (Y.fam.restr g (𝟙 K' ≫ τ) s') _
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have hr : ∀ (h₁ h₂ : K' ⟶ K) (_ : h₁ = h₂) (u₁ : Y.fam.fiber h₁) (u₂ : Y.fam.fiber h₂) (_ : HEq u₁ u₂),
          HEq (Y.fam.restr g h₁ u₁) (Y.fam.restr g h₂ u₂) := by
        rintro _ _ rfl _ _ hu; cases eq_of_heq hu; rfl
      exact (hr (𝟙 K' ≫ τ) (τ ≫ 𝟙 K) (by rw [Category.id_comp, Category.comp_id]) s' (Y.fam.restr τ (𝟙 K) s) hs').trans
        (heq_of_eq (Y.fam.restr_comp g τ (𝟙 K) s).symm)
    | merid a t =>
      apply eq_of_heq
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      change HEq (Y.fam.restr (CubeCat.pair (𝟙 L) (dmToOne t)) ((CubeCat.wk L ≫ g) ≫ τ) (m' g a).1)
        (Y.fam.restr (CubeCat.pair (𝟙 L) (dmToOne t)) (CubeCat.wk L ≫ g ≫ τ) (m (g ≫ τ) a).1)
      have hr : ∀ (h₁ h₂ : CubeCat.prod L CubeCat.one ⟶ K) (_ : h₁ = h₂)
          (u₁ : Y.fam.fiber h₁) (u₂ : Y.fam.fiber h₂) (_ : HEq u₁ u₂),
          HEq (Y.fam.restr (CubeCat.pair (𝟙 L) (dmToOne t)) h₁ u₁)
              (Y.fam.restr (CubeCat.pair (𝟙 L) (dmToOne t)) h₂ u₂) := by
        rintro _ _ rfl _ _ hu; cases eq_of_heq hu; rfl
      exact hr _ _ (Category.assoc _ _ _) _ _ (hm_eq g a)

/-! ## 2. Universe-Polymorphic `cubicalS2RecTerm.{v}` (`v ∈ {0, 1}`) -/

theorem fibUAt_tm_restr_heq {Γ : cSet.{max (v + 1) 4}}
    {X : Γ ⟶ fibUAt.{v, 4}.Ty}
    (t : Γ ⟶ fibUAt.{v, 4}.Tm) (ht : t ≫ fibUAt.{v, 4}.tp = X)
    {I J : CubeCatᵒᵖ} (f : I ⟶ J) (γ : Γ.obj I) :
    HEq (cast (congrArg (fun Y : FibFam.{v} J.unop => Y.fam.fiber (𝟙 J.unop))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ht J) (Γ.map f γ))))
          (t.app J (Γ.map f γ)).down.2)
        ((X.app I γ).down.fam.restr f.unop (𝟙 I.unop)
          (cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ht I) γ)))
            (t.app I γ).down.2)) := by
  have hnat := congrArg ULift.down (ConcreteCategory.congr_hom (t.naturality f) γ)
  have htpI : (t.app I γ).down.1 = (X.app I γ).down :=
    show ((t ≫ fibUAt.{v, 4}.tp).app I γ).down = (X.app I γ).down from
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app ht I) γ)
  have hsnd : ∀ {p q : Σ Y : FibFam.{v} J.unop, Y.fam.fiber (𝟙 J.unop)}, p = q → HEq p.2 q.2 := by
    rintro _ _ rfl; rfl
  have haux : ∀ (X₁ X₂ : FibFam.{v} I.unop) (_ : X₁ = X₂) (z : X₁.fam.fiber (𝟙 I.unop)),
      HEq (X₁.fam.restr f.unop (𝟙 I.unop) z)
        (X₂.fam.restr f.unop (𝟙 I.unop)
          (cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop)) ‹X₁ = X₂›) z)) := by
    rintro _ _ rfl _; rfl
  exact (cast_heq _ _).trans ((hsnd hnat).trans (haux _ _ htpI _))

/-- Fiberwise meridian extractor for `cubicalS2RecTerm.{v}`: given a meridian body
    `mBody : ext (cubicalS1Ty Γ) ⟶ Tm[v]` of type `disp S1 ≫ Id n s`, evaluates it at
    `(g : L ⟶ I, a : S1(L))` into `(pshPathFam (B γ).fam nγ sγ).fiber g`. -/
def s2RecMeridPath {Γ : cSet.{max (v + 1) 4}}
    (B : Γ ⟶ fibUAt.{v, 4}.Ty)
    (n s : Γ ⟶ fibUAt.{v, 4}.Tm) (hn : n ≫ fibUAt.{v, 4}.tp = B) (hs : s ≫ fibUAt.{v, 4}.tp = B)
    (mBody : fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ) ⟶ fibUAt.{v, 4}.Tm)
    (hmBody : mBody ≫ fibUAt.{v, 4}.tp =
      fibUAt.{0, max (v + 1) 4}.disp (cubicalS1Ty.{max (v + 1) 4} Γ) ≫ fibUAtId n s hn hs)
    {I : CubeCat} (γ : Γ.obj (op I))
    {L : CubeCat} (g : L ⟶ I) (a : cubicalS1.fam.fiber (CubeCat.toZero L)) :
    (pshPathFam (B.app (op I) γ).down.fam
      (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hn (op I)) γ)))
        (n.app (op I) γ).down.2)
      (cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op I)) γ)))
        (s.app (op I) γ).down.2)).fiber g := by
  let Bγ : FibFam.{v} I := (B.app (op I) γ).down
  let nγ : Bγ.fam.fiber (𝟙 I) :=
    cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hn (op I)) γ)))
      (n.app (op I) γ).down.2
  let sγ : Bγ.fam.fiber (𝟙 I) :=
    cast (congrArg (fun Y : FibFam.{v} I => Y.fam.fiber (𝟙 I))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op I)) γ)))
      (s.app (op I) γ).down.2
  let γL : Γ.obj (op L) := Γ.map g.op γ
  let pt : (fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).obj (op L) :=
    ⟨γL, cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) a⟩
  have hB : (B.app (op L) γL).down = Bγ.pull g :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality g.op) γ)
  let BγL : FibFam.{v} L := (B.app (op L) γL).down
  let nγL : BγL.fam.fiber (𝟙 L) :=
    cast (congrArg (fun Y : FibFam.{v} L => Y.fam.fiber (𝟙 L))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hn (op L)) γL)))
      (n.app (op L) γL).down.2
  let sγL : BγL.fam.fiber (𝟙 L) :=
    cast (congrArg (fun Y : FibFam.{v} L => Y.fam.fiber (𝟙 L))
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op L)) γL)))
      (s.app (op L) γL).down.2
  have htp_m : (mBody.app (op L) pt).down.1 = fibSwanIdFam BγL nγL sγL :=
    show ((mBody ≫ fibUAt.{v, 4}.tp).app (op L) pt).down =
        ((fibUAt.{0, max (v + 1) 4}.disp (cubicalS1Ty.{max (v + 1) 4} Γ) ≫ fibUAtId n s hn hs).app (op L) pt).down from
      congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hmBody (op L)) pt)
  let sw : SwanIdElem BγL.fam nγL sγL (𝟙 L) :=
    cast (congrArg (fun Y : FibFam.{v} L => Y.fam.fiber (𝟙 L)) htp_m) (mBody.app (op L) pt).down.2
  let pL : (pshPathFam BγL.fam nγL sγL).fiber (𝟙 L) := swanToPath sw
  -- Transport `pL.1 : BγL.fam.fiber (wk L ≫ 𝟙 L)` along `hB : BγL = Bγ.pull g` into `Bγ.fam.fiber (wk L ≫ g)`!
  have hfib_eq : BγL.fam.fiber (CubeCat.wk L ≫ 𝟙 L) = Bγ.fam.fiber (CubeCat.wk L ≫ g) := by
    rw [show BγL = Bγ.pull g from hB]; dsimp only [FibFam.pull, HSFam.pull]; rw [Category.comp_id]
  refine ⟨cast hfib_eq pL.1, ?_, ?_⟩
  · -- Endpoint at `face0`: equals `Bγ.fam.restr g (𝟙 I) nγ`
    have hn_nat := fibUAt_tm_restr_heq n hn g.op γ
    have h0 := pL.2.1
    have h1 : HEq (Bγ.fam.restr (CubeCat.face0 L) (CubeCat.wk L ≫ g) (cast hfib_eq pL.1))
        (BγL.fam.restr (CubeCat.face0 L) (CubeCat.wk L ≫ 𝟙 L) pL.1) := by
      have hgen : ∀ (X₁ X₂ : FibFam.{v} L) (_ : X₁ = X₂)
          (h₁ h₂ : CubeCat.prod L CubeCat.one ⟶ L) (_ : h₁ = h₂)
          (y₁ : X₁.fam.fiber h₁) (y₂ : X₂.fam.fiber h₂) (_ : HEq y₁ y₂),
          HEq (X₁.fam.restr (CubeCat.face0 L) h₁ y₁) (X₂.fam.restr (CubeCat.face0 L) h₂ y₂) := by
        rintro _ _ rfl _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
      exact hgen (Bγ.pull g) BγL hB.symm (CubeCat.wk L) (CubeCat.wk L ≫ 𝟙 L)
        (Category.comp_id _).symm (cast hfib_eq pL.1) pL.1 (cast_heq _ _)
    refine h1.trans (h0.trans ?_)
    have hrid : HEq (BγL.fam.restr (𝟙 L) (𝟙 L) nγL) nγL := heq_of_eq (BγL.fam.restr_id (𝟙 L) nγL)
    exact hrid.trans hn_nat
  · -- Endpoint at `face1`: equals `Bγ.fam.restr g (𝟙 I) sγ`
    have hs_nat := fibUAt_tm_restr_heq s hs g.op γ
    have h0 := pL.2.2
    have h1 : HEq (Bγ.fam.restr (CubeCat.face1 L) (CubeCat.wk L ≫ g) (cast hfib_eq pL.1))
        (BγL.fam.restr (CubeCat.face1 L) (CubeCat.wk L ≫ 𝟙 L) pL.1) := by
      have hgen : ∀ (X₁ X₂ : FibFam.{v} L) (_ : X₁ = X₂)
          (h₁ h₂ : CubeCat.prod L CubeCat.one ⟶ L) (_ : h₁ = h₂)
          (y₁ : X₁.fam.fiber h₁) (y₂ : X₂.fam.fiber h₂) (_ : HEq y₁ y₂),
          HEq (X₁.fam.restr (CubeCat.face1 L) h₁ y₁) (X₂.fam.restr (CubeCat.face1 L) h₂ y₂) := by
        rintro _ _ rfl _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
      exact hgen (Bγ.pull g) BγL hB.symm (CubeCat.wk L) (CubeCat.wk L ≫ 𝟙 L)
        (Category.comp_id _).symm (cast hfib_eq pL.1) pL.1 (cast_heq _ _)
    refine h1.trans (h0.trans ?_)
    have hrid : HEq (BγL.fam.restr (𝟙 L) (𝟙 L) sγL) sγL := heq_of_eq (BγL.fam.restr_id (𝟙 L) sγL)
    exact hrid.trans hs_nat

/-- Naturality of `s2RecMeridPath` in `σ : M ⟶ L`. -/
theorem s2RecMeridPath_nat {Γ : cSet.{max (v + 1) 4}}
    (B : Γ ⟶ fibUAt.{v, 4}.Ty)
    (n s : Γ ⟶ fibUAt.{v, 4}.Tm) (hn : n ≫ fibUAt.{v, 4}.tp = B) (hs : s ≫ fibUAt.{v, 4}.tp = B)
    (mBody : fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ) ⟶ fibUAt.{v, 4}.Tm)
    (hmBody : mBody ≫ fibUAt.{v, 4}.tp =
      fibUAt.{0, max (v + 1) 4}.disp (cubicalS1Ty.{max (v + 1) 4} Γ) ≫ fibUAtId n s hn hs)
    {I : CubeCat} (γ : Γ.obj (op I))
    {M L : CubeCat} (σ : M ⟶ L) (g : L ⟶ I) (a : cubicalS1.fam.fiber (CubeCat.toZero L)) :
    (B.app (op I) γ).down.fam.restr (cubeLift σ) (CubeCat.wk L ≫ g)
        (s2RecMeridPath B n s hn hs mBody hmBody γ g a).1 =
      cast (congrArg (B.app (op I) γ).down.fam.fiber (by rw [← Category.assoc, cubeLift_wk, Category.assoc] :
          cubeLift σ ≫ CubeCat.wk L ≫ g = CubeCat.wk M ≫ σ ≫ g).symm)
        (s2RecMeridPath B n s hn hs mBody hmBody γ (σ ≫ g)
          (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq (σ ≫ CubeCat.toZero L) (CubeCat.toZero M)))
            (cubicalS1.fam.restr σ (CubeCat.toZero L) a))).1 := by
  let Bγ : FibFam.{v} I := (B.app (op I) γ).down
  let γL : Γ.obj (op L) := Γ.map g.op γ
  let ptL : (fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).obj (op L) :=
    ⟨γL, cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) a⟩
  let ptM : (fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).obj (op M) :=
    ⟨Γ.map (σ ≫ g).op γ, cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _))
      (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq (σ ≫ CubeCat.toZero L) (CubeCat.toZero M)))
        (cubicalS1.fam.restr σ (CubeCat.toZero L) a))⟩
  have hpt : (fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).map σ.op ptL = ptM := by
    refine Sigma.ext (ConcreteCategory.congr_hom (Γ.map_comp g.op σ.op).symm γ) ?_
    dsimp only [ptL, ptM, fibUAt]
    refine (cast_heq _ _).trans ((?_ : HEq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm))
    have hc : ∀ (u₁ u₂ : L ⟶ CubeCat.zero) (_ : u₁ = u₂)
        (x₁ : cubicalS1.fam.fiber u₁) (x₂ : cubicalS1.fam.fiber u₂) (_ : HEq x₁ x₂),
        HEq (cubicalS1.fam.restr σ u₁ x₁) (cubicalS1.fam.restr σ u₂ x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact hc _ _ (cubeCat_toZero_eq _ _) _ _ (by dsimp only; exact cast_heq _ _)
  have hnat_m := fibUAt_tm_restr_heq mBody hmBody σ.op ptL
  apply eq_of_heq
  refine (?_ : HEq _ _).trans (cast_heq _ _).symm
  have hB_L : (B.app (op L) γL).down = Bγ.pull g :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality g.op) γ)
  have hL : HEq (Bγ.fam.restr (cubeLift σ) (CubeCat.wk L ≫ g) (s2RecMeridPath B n s hn hs mBody hmBody γ g a).1)
      ((B.app (op L) γL).down.fam.restr (cubeLift σ) (CubeCat.wk L ≫ 𝟙 L)
        (cast (congrArg (fun Y : FibFam.{v} L => Y.fam.fiber (𝟙 L))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hmBody (op L)) ptL)))
          (mBody.app (op L) ptL).down.2).1.1.1) := by
    dsimp only [s2RecMeridPath, swanToPath]
    have hgen : ∀ (X₁ X₂ : FibFam.{v} L) (_ : X₁ = X₂)
        (h₁ h₂ : CubeCat.prod L CubeCat.one ⟶ L) (_ : h₁ = h₂)
        (y₁ : X₁.fam.fiber h₁) (y₂ : X₂.fam.fiber h₂) (_ : HEq y₁ y₂),
        HEq (X₁.fam.restr (cubeLift σ) h₁ y₁) (X₂.fam.restr (cubeLift σ) h₂ y₂) := by
      rintro _ _ rfl _ _ rfl _ _ hy; cases eq_of_heq hy; rfl
    exact hgen (Bγ.pull g) (B.app (op L) γL).down hB_L.symm (CubeCat.wk L) (CubeCat.wk L ≫ 𝟙 L)
      (Category.comp_id _).symm _ _ (cast_heq _ _)
  refine hL.trans ?_
  dsimp only [s2RecMeridPath, swanToPath]
  have hproj : ∀ {X₁ : FibFam.{v} M} {X₂ : FibFam.{v} L} (_ : X₁ = X₂.pull σ)
      {a₁ b₁ : X₁.fam.fiber (𝟙 M)} {a₂ b₂ : X₂.fam.fiber (𝟙 L)}
      (_ : HEq a₁ (X₂.fam.restr σ (𝟙 L) a₂)) (_ : HEq b₁ (X₂.fam.restr σ (𝟙 L) b₂))
      (s₁ : SwanIdElem X₁.fam a₁ b₁ (𝟙 M)) (s₂ : SwanIdElem X₂.fam a₂ b₂ (σ ≫ 𝟙 L)),
      HEq s₁ s₂ → HEq s₁.1.1.1 s₂.1.1.1 := by
    rintro _ X₂ rfl a₁ b₁ a₂ b₂ ha hb s₁ s₂ hs
    cases eq_of_heq ha; cases eq_of_heq hb
    have hsub : ∀ {α β : Type v} (hα : α = β)
        {P : α → Prop} {Q : β → Prop} (hP : HEq P Q)
        {γ : Type} {R₁ : { x : α // P x } × γ → Prop} {R₂ : { y : β // Q y } × γ → Prop} (hR : HEq R₁ R₂)
        (u₁ : { p : { x : α // P x } × γ // R₁ p }) (u₂ : { p : { y : β // Q y } × γ // R₂ p }),
        HEq u₁ u₂ → HEq u₁.1.1.1 u₂.1.1.1 := by
      rintro _ _ rfl _ _ hP _ _ _ hR u₁ u₂ hu
      cases eq_of_heq hP; cases eq_of_heq hR; cases eq_of_heq hu; rfl
    have hα_f : (CubeCat.wk M ≫ 𝟙 M) ≫ σ = CubeCat.wk M ≫ σ ≫ 𝟙 L := by
      rw [Category.comp_id, Category.comp_id]
    have hα : (X₂.pull σ).fam.fiber (CubeCat.wk M ≫ 𝟙 M) = X₂.fam.fiber (CubeCat.wk M ≫ σ ≫ 𝟙 L) :=
      congrArg X₂.fam.fiber hα_f
    have hrestr_eq : ∀ {N : CubeCat} (τ : N ⟶ CubeCat.prod M CubeCat.one)
        (x : X₂.fam.fiber ((CubeCat.wk M ≫ 𝟙 M) ≫ σ)) (y : X₂.fam.fiber (CubeCat.wk M ≫ σ ≫ 𝟙 L)),
        HEq x y → HEq (X₂.fam.restr τ ((CubeCat.wk M ≫ 𝟙 M) ≫ σ) x) (X₂.fam.restr τ (CubeCat.wk M ≫ σ ≫ 𝟙 L) y) := by
      intro N τ x y hxy
      have hc : ∀ (h₁ h₂ : CubeCat.prod M CubeCat.one ⟶ L) (_ : h₁ = h₂)
          (x₁ : X₂.fam.fiber h₁) (x₂ : X₂.fam.fiber h₂), HEq x₁ x₂ →
          HEq (X₂.fam.restr τ h₁ x₁) (X₂.fam.restr τ h₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact hc _ _ hα_f x y hxy
    have hend : ∀ (z : X₂.fam.fiber (𝟙 L)),
        HEq ((X₂.pull σ).fam.restr (𝟙 M) (𝟙 M) (X₂.fam.restr σ (𝟙 L) z))
            (X₂.fam.restr (σ ≫ 𝟙 L) (𝟙 L) z) := by
      intro z
      refine (heq_of_eq ((X₂.pull σ).fam.restr_id (𝟙 M) _)).trans ?_
      have hc : ∀ (h₁ h₂ : M ⟶ L) (_ : h₁ = h₂), HEq (X₂.fam.restr h₁ (𝟙 L) z) (X₂.fam.restr h₂ (𝟙 L) z) := by
        rintro _ _ rfl; rfl
      exact hc σ (σ ≫ 𝟙 L) (Category.comp_id σ).symm
    have hP : HEq (fun p : (X₂.pull σ).fam.fiber (CubeCat.wk M ≫ 𝟙 M) =>
          HEq ((X₂.pull σ).fam.restr (CubeCat.face0 M) (CubeCat.wk M ≫ 𝟙 M) p)
            ((X₂.pull σ).fam.restr (𝟙 M) (𝟙 M) (X₂.fam.restr σ (𝟙 L) a₂)) ∧
          HEq ((X₂.pull σ).fam.restr (CubeCat.face1 M) (CubeCat.wk M ≫ 𝟙 M) p)
            ((X₂.pull σ).fam.restr (𝟙 M) (𝟙 M) (X₂.fam.restr σ (𝟙 L) b₂)))
        (fun q : X₂.fam.fiber (CubeCat.wk M ≫ σ ≫ 𝟙 L) =>
          HEq (X₂.fam.restr (CubeCat.face0 M) (CubeCat.wk M ≫ σ ≫ 𝟙 L) q) (X₂.fam.restr (σ ≫ 𝟙 L) (𝟙 L) a₂) ∧
          HEq (X₂.fam.restr (CubeCat.face1 M) (CubeCat.wk M ≫ σ ≫ 𝟙 L) q) (X₂.fam.restr (σ ≫ 𝟙 L) (𝟙 L) b₂)) := by
      refine Function.hfunext hα fun x y hxy => heq_of_eq (propext ?_)
      have h0 := hrestr_eq (CubeCat.face0 M) x y hxy
      have h1 := hrestr_eq (CubeCat.face1 M) x y hxy
      have hae := hend a₂
      have hbe := hend b₂
      constructor <;> rintro ⟨p0, p1⟩
      · exact ⟨h0.symm.trans (p0.trans hae), h1.symm.trans (p1.trans hbe)⟩
      · exact ⟨h0.trans (p0.trans hae.symm), h1.trans (p1.trans hbe.symm)⟩
    have hpath_eq : (pshPathFam (X₂.pull σ).fam (X₂.fam.restr σ (𝟙 L) a₂) (X₂.fam.restr σ (𝟙 L) b₂)).fiber (𝟙 M) =
        (pshPathFam X₂.fam a₂ b₂).fiber (σ ≫ 𝟙 L) := by
      have hc : ∀ {α β : Type v} (hα : α = β) {P : α → Prop} {Q : β → Prop}, HEq P Q →
          { x : α // P x } = { y : β // Q y } := by
        rintro _ _ rfl _ _ h; cases eq_of_heq h; rfl
      exact hc hα hP
    have hR : HEq (fun p : (pshPathFam (X₂.pull σ).fam (X₂.fam.restr σ (𝟙 L) a₂) (X₂.fam.restr σ (𝟙 L) b₂)).fiber (𝟙 M) × Face M.dim =>
          ∀ {N : CubeCat} (τ : N ⟶ M), p.2.holds τ →
            HEq ((X₂.pull σ).fam.restr (cubeLift τ) (CubeCat.wk M ≫ 𝟙 M) p.1.1)
              ((X₂.pull σ).fam.restr (CubeCat.wk N ≫ τ) (𝟙 M) (X₂.fam.restr σ (𝟙 L) a₂)))
        (fun q : (pshPathFam X₂.fam a₂ b₂).fiber (σ ≫ 𝟙 L) × Face M.dim =>
          ∀ {N : CubeCat} (τ : N ⟶ M), q.2.holds τ →
            HEq (X₂.fam.restr (cubeLift τ) (CubeCat.wk M ≫ σ ≫ 𝟙 L) q.1.1)
              (X₂.fam.restr (CubeCat.wk N ≫ τ ≫ σ ≫ 𝟙 L) (𝟙 L) a₂)) := by
      refine Function.hfunext (congrArg (· × Face M.dim) hpath_eq) fun p q hpq => heq_of_eq (propext ?_)
      have hp1 : HEq p.1.1 q.1.1 := by
        have hc : ∀ {α β : Type v} (hα : α = β) {P : α → Prop} {Q : β → Prop} (hP : HEq P Q)
            (u : { x : α // P x } × Face M.dim) (v : { y : β // Q y } × Face M.dim),
            HEq u v → HEq u.1.1 v.1.1 := by
          rintro _ _ rfl _ _ h _ _ huv; cases eq_of_heq h; cases eq_of_heq huv; rfl
        exact hc hα hP p q hpq
      have hp2 : p.2 = q.2 := by
        have hc : ∀ {A B : Type v} (_ : A = B) (u : A × Face M.dim) (v : B × Face M.dim),
            HEq u v → u.2 = v.2 := by
          rintro _ _ rfl _ _ huv; cases eq_of_heq huv; rfl
        exact hc hpath_eq p q hpq
      have hconst : ∀ {N : CubeCat} (τ : N ⟶ M),
          HEq ((X₂.pull σ).fam.restr (CubeCat.wk N ≫ τ) (𝟙 M) (X₂.fam.restr σ (𝟙 L) a₂))
              (X₂.fam.restr (CubeCat.wk N ≫ τ ≫ σ ≫ 𝟙 L) (𝟙 L) a₂) := by
        intro N τ
        change HEq (X₂.fam.restr (CubeCat.wk N ≫ τ) (𝟙 M ≫ σ) (X₂.fam.restr σ (𝟙 L) a₂)) _
        have hc1 : HEq (X₂.fam.restr (CubeCat.wk N ≫ τ) (𝟙 M ≫ σ) (X₂.fam.restr σ (𝟙 L) a₂))
            (X₂.fam.restr (CubeCat.wk N ≫ τ) σ (X₂.fam.restr σ (𝟙 L) a₂)) := by
          have hc : ∀ (h₁ h₂ : M ⟶ L) (_ : h₁ = h₂) (z₁ : X₂.fam.fiber h₁) (z₂ : X₂.fam.fiber h₂),
              HEq z₁ z₂ → HEq (X₂.fam.restr (CubeCat.wk N ≫ τ) h₁ z₁) (X₂.fam.restr (CubeCat.wk N ≫ τ) h₂ z₂) := by
            rintro _ _ rfl _ _ hz; cases eq_of_heq hz; rfl
          exact hc (𝟙 M ≫ σ) σ (Category.id_comp σ) _ _ HEq.rfl
        refine hc1.trans ((heq_of_eq (X₂.fam.restr_comp (CubeCat.wk N ≫ τ) σ (𝟙 L) a₂).symm).trans ?_)
        have hc : ∀ (h₁ h₂ : CubeCat.prod N CubeCat.one ⟶ L) (_ : h₁ = h₂),
            HEq (X₂.fam.restr h₁ (𝟙 L) a₂) (X₂.fam.restr h₂ (𝟙 L) a₂) := by rintro _ _ rfl; rfl
        exact hc ((CubeCat.wk N ≫ τ) ≫ σ) (CubeCat.wk N ≫ τ ≫ σ ≫ 𝟙 L) (by rw [Category.comp_id, Category.assoc])
      constructor <;> intro h N τ hτ
      · have hτ' : p.2.holds τ := by rw [hp2]; exact hτ
        exact (hrestr_eq (cubeLift τ) p.1.1 q.1.1 hp1).symm.trans ((h τ hτ').trans (hconst τ))
      · have hτ' : q.2.holds τ := by rw [← hp2]; exact hτ
        exact (hrestr_eq (cubeLift τ) p.1.1 q.1.1 hp1).trans ((h τ hτ').trans (hconst τ).symm)
    exact hsub hα hP hR s₁ s₂ hs
  have hB_M : (B.app (op M) (Γ.map σ.op γL)).down = (B.app (op L) γL).down.pull σ :=
    congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality σ.op) γL)
  have hstep1 : HEq
      ((B.app (op L) γL).down.fam.restr (cubeLift σ) (CubeCat.wk L ≫ 𝟙 L)
        (cast (congrArg (fun Y : FibFam.{v} L => Y.fam.fiber (𝟙 L))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hmBody (op L)) ptL)))
          (mBody.app (op L) ptL).down.2).1.1.1)
      (cast (congrArg (fun Y : FibFam.{v} M => Y.fam.fiber (𝟙 M))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hmBody (op M))
          ((fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).map σ.op ptL))))
        (mBody.app (op M) ((fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).map σ.op ptL)).down.2).1.1.1 := by
    have hsw := hproj hB_M (fibUAt_tm_restr_heq n hn σ.op γL) (fibUAt_tm_restr_heq s hs σ.op γL)
      (cast (congrArg (fun Y : FibFam.{v} M => Y.fam.fiber (𝟙 M))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hmBody (op M))
          ((fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).map σ.op ptL))))
        (mBody.app (op M) ((fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).map σ.op ptL)).down.2)
      ((fibSwanIdFam (B.app (op L) γL).down
        (cast (congrArg (fun Y : FibFam.{v} L => Y.fam.fiber (𝟙 L))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hn (op L)) γL)))
          (n.app (op L) γL).down.2)
        (cast (congrArg (fun Y : FibFam.{v} L => Y.fam.fiber (𝟙 L))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op L)) γL)))
          (s.app (op L) γL).down.2)).fam.restr σ (𝟙 L)
        (cast (congrArg (fun Y : FibFam.{v} L => Y.fam.fiber (𝟙 L))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hmBody (op L)) ptL)))
          (mBody.app (op L) ptL).down.2))
      hnat_m
    refine (?_ : HEq _ _).trans hsw.symm
    dsimp only [fibSwanIdFam, pshSwanIdFam, pshPathFam, FibFam.pull, HSFam.pull]
    exact (cast_heq _ _).symm
  refine hstep1.trans ?_
  have hpt_heq : ∀ (p₁ p₂ : (fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ)).obj (op M))
      (_ : p₁ = p₂),
      HEq (cast (congrArg (fun Y : FibFam.{v} M => Y.fam.fiber (𝟙 M))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hmBody (op M)) p₁)))
            (mBody.app (op M) p₁).down.2).1.1.1
          (cast (congrArg (fun Y : FibFam.{v} M => Y.fam.fiber (𝟙 M))
            (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hmBody (op M)) p₂)))
            (mBody.app (op M) p₂).down.2).1.1.1 := by
    rintro _ _ rfl; rfl
  exact (hpt_heq _ ptM hpt).trans (cast_heq _ _).symm

/-- Universe-polymorphic `S²` type over `Γ : cSet.{max (v + 1) 4}` (equals `cubicalS2Ty Γ` for `v ∈ {0, 1}`). -/
def cubicalS2TyAt (Γ : cSet.{max (v + 1) 4}) : Γ ⟶ fibUAt.{0, max (v + 1) 4}.Ty where
  app I := TypeCat.ofHom fun _ => ULift.up (cubicalS2.pull (CubeCat.toZero I.unop))
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro _
    apply congrArg ULift.up
    change cubicalS2.pull (CubeCat.toZero J.unop) = (cubicalS2.pull (CubeCat.toZero I.unop)).pull f.unop
    rw [← FibFam.pull_comp]; exact congrArg cubicalS2.pull (cubeCat_toZero_eq _ _)

def cubicalS2NorthTmAt (Γ : cSet.{max (v + 1) 4}) : Γ ⟶ fibUAt.{0, max (v + 1) 4}.Tm where
  app I := TypeCat.ofHom fun _ => ULift.up ⟨cubicalS2.pull (CubeCat.toZero I.unop), cubicalS2North⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro _
    apply congrArg ULift.up
    have hty : cubicalS2.pull (CubeCat.toZero J.unop) =
        (cubicalS2.pull (CubeCat.toZero I.unop)).pull f.unop := by
      rw [← FibFam.pull_comp]; exact congrArg cubicalS2.pull (cubeCat_toZero_eq _ _)
    refine Sigma.ext hty ?_
    change HEq (cubicalSuspNorth (A := cubicalS1.fam) (f := 𝟙 J.unop ≫ CubeCat.toZero J.unop))
      (cubicalS2.fam.restr f.unop (𝟙 I.unop ≫ CubeCat.toZero I.unop) cubicalS2North)
    dsimp only [cubicalS2North, cubicalS2]; rw [cubicalSuspNorth_restr]
    have hc : ∀ (u₁ u₂ : J.unop ⟶ CubeCat.zero), u₁ = u₂ →
        HEq (cubicalSuspNorth (A := cubicalS1.fam) (f := u₁))
            (cubicalSuspNorth (A := cubicalS1.fam) (f := u₂)) := by rintro _ _ rfl; rfl
    exact hc _ _ (cubeCat_toZero_eq _ _)

theorem cubicalS2NorthTmAt_tp (Γ : cSet.{max (v + 1) 4}) :
    cubicalS2NorthTmAt.{v} Γ ≫ fibUAt.{0, max (v + 1) 4}.tp = cubicalS2TyAt.{v} Γ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro _; rfl

def cubicalS2SouthTmAt (Γ : cSet.{max (v + 1) 4}) : Γ ⟶ fibUAt.{0, max (v + 1) 4}.Tm where
  app I := TypeCat.ofHom fun _ => ULift.up ⟨cubicalS2.pull (CubeCat.toZero I.unop), cubicalS2South⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro _
    apply congrArg ULift.up
    have hty : cubicalS2.pull (CubeCat.toZero J.unop) =
        (cubicalS2.pull (CubeCat.toZero I.unop)).pull f.unop := by
      rw [← FibFam.pull_comp]; exact congrArg cubicalS2.pull (cubeCat_toZero_eq _ _)
    refine Sigma.ext hty ?_
    change HEq (cubicalSuspSouth (A := cubicalS1.fam) (f := 𝟙 J.unop ≫ CubeCat.toZero J.unop))
      (cubicalS2.fam.restr f.unop (𝟙 I.unop ≫ CubeCat.toZero I.unop) cubicalS2South)
    dsimp only [cubicalS2South, cubicalS2]; rw [cubicalSuspSouth_restr]
    have hc : ∀ (u₁ u₂ : J.unop ⟶ CubeCat.zero), u₁ = u₂ →
        HEq (cubicalSuspSouth (A := cubicalS1.fam) (f := u₁))
            (cubicalSuspSouth (A := cubicalS1.fam) (f := u₂)) := by rintro _ _ rfl; rfl
    exact hc _ _ (cubeCat_toZero_eq _ _)

theorem cubicalS2SouthTmAt_tp (Γ : cSet.{max (v + 1) 4}) :
    cubicalS2SouthTmAt.{v} Γ ≫ fibUAt.{0, max (v + 1) 4}.tp = cubicalS2TyAt.{v} Γ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro _; rfl

/-- Semantic `S²` non-dependent recursor term at universe level `v` (`v ∈ {0, 1}`). -/
def cubicalS2RecTerm {Γ : cSet.{max (v + 1) 4}}
    (B : Γ ⟶ fibUAt.{v, 4}.Ty)
    (n s : Γ ⟶ fibUAt.{v, 4}.Tm) (hn : n ≫ fibUAt.{v, 4}.tp = B) (hs : s ≫ fibUAt.{v, 4}.tp = B)
    (mBody : fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ) ⟶ fibUAt.{v, 4}.Tm)
    (hmBody : mBody ≫ fibUAt.{v, 4}.tp =
      fibUAt.{0, max (v + 1) 4}.disp (cubicalS1Ty.{max (v + 1) 4} Γ) ≫ fibUAtId n s hn hs) :
    fibUAt.{0, max (v + 1) 4}.ext (cubicalS2TyAt.{v} Γ) ⟶ fibUAt.{v, 4}.Tm where
  app I := TypeCat.ofHom fun p =>
    let Bγ : FibFam.{v} I.unop := (B.app I p.1).down
    let nγ : Bγ.fam.fiber (𝟙 I.unop) :=
      cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hn I) p.1)))
        (n.app I p.1).down.2
    let sγ : Bγ.fam.fiber (𝟙 I.unop) :=
      cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hs I) p.1)))
        (s.app I p.1).down.2
    ULift.up ⟨Bγ, cubicalSuspRec (A := cubicalS1.fam) Bγ nγ sγ
      (fun g a => s2RecMeridPath B n s hn hs mBody hmBody p.1 g a)
      (fun σ g a => s2RecMeridPath_nat B n s hn hs mBody hmBody p.1 σ g a)
      (𝟙 I.unop) p.2⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro p
    apply congrArg ULift.up
    let Bγ : FibFam.{v} I.unop := (B.app I p.1).down
    let γ' : Γ.obj J := Γ.map f p.1
    let Bγ' : FibFam.{v} J.unop := (B.app J γ').down
    have hB : Bγ' = Bγ.pull f.unop :=
      congrArg ULift.down (ConcreteCategory.congr_hom (B.naturality f) p.1)
    refine Sigma.ext hB ?_
    let nγ : Bγ.fam.fiber (𝟙 I.unop) :=
      cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hn I) p.1)))
        (n.app I p.1).down.2
    let sγ : Bγ.fam.fiber (𝟙 I.unop) :=
      cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hs I) p.1)))
        (s.app I p.1).down.2
    let nγ' : Bγ'.fam.fiber (𝟙 J.unop) :=
      cast (congrArg (fun Y : FibFam.{v} J.unop => Y.fam.fiber (𝟙 J.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hn J) γ')))
        (n.app J γ').down.2
    let sγ' : Bγ'.fam.fiber (𝟙 J.unop) :=
      cast (congrArg (fun Y : FibFam.{v} J.unop => Y.fam.fiber (𝟙 J.unop))
        (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hs J) γ')))
        (s.app J γ').down.2
    have hn_eq : HEq nγ' (Bγ.fam.restr f.unop (𝟙 I.unop) nγ) := fibUAt_tm_restr_heq n hn f p.1
    have hs_eq : HEq sγ' (Bγ.fam.restr f.unop (𝟙 I.unop) sγ) := fibUAt_tm_restr_heq s hs f p.1
    -- Pull back `cubicalSuspRec Bγ` along `f.unop` and compare with `cubicalSuspRec Bγ'`
    have hgen : ∀ (Y₁ Y₂ : FibFam.{v} J.unop) (_ : Y₁ = Y₂)
        (n₁ s₁ : Y₁.fam.fiber (𝟙 J.unop)) (n₂ s₂ : Y₂.fam.fiber (𝟙 J.unop))
        (_ : HEq n₁ n₂) (_ : HEq s₁ s₂)
        (m₁ : ∀ {L : CubeCat} (g : L ⟶ J.unop), cubicalS1.fam.fiber (CubeCat.toZero L) → (pshPathFam Y₁.fam n₁ s₁).fiber g)
        (m₂ : ∀ {L : CubeCat} (g : L ⟶ J.unop), cubicalS1.fam.fiber (CubeCat.toZero L) → (pshPathFam Y₂.fam n₂ s₂).fiber g)
        (_ : ∀ {L : CubeCat} (g : L ⟶ J.unop) (a : cubicalS1.fam.fiber (CubeCat.toZero L)), HEq (m₁ g a).1 (m₂ g a).1)
        hm₁ hm₂ (x : cubicalS2.fam.fiber (𝟙 J.unop ≫ CubeCat.toZero J.unop)),
        HEq (cubicalSuspRec (A := cubicalS1.fam) Y₁ n₁ s₁ m₁ hm₁ (𝟙 J.unop) x)
            (cubicalSuspRec (A := cubicalS1.fam) Y₂ n₂ s₂ m₂ hm₂ (𝟙 J.unop) x) := by
      rintro _ _ rfl _ _ _ _ hn₀ hs₀ m₁ m₂ hm₀ _ _ _
      cases eq_of_heq hn₀; cases eq_of_heq hs₀
      have hmeq : @m₁ = @m₂ := by
        funext L g a; exact Subtype.ext (eq_of_heq (hm₀ g a))
      subst hmeq; rfl
    have hpull_m : ∀ {L : CubeCat} (g : L ⟶ J.unop) (a : cubicalS1.fam.fiber (CubeCat.toZero L)),
        HEq (s2RecMeridPath B n s hn hs mBody hmBody γ' g a).1
            (s2RecMeridPath B n s hn hs mBody hmBody p.1 (g ≫ f.unop) a).1 := by
      intro L g a
      dsimp only [s2RecMeridPath]
      refine (cast_heq _ _).trans ((?_ : HEq _ _).trans (cast_heq _ _).symm)
      have hγL : Γ.map g.op γ' = Γ.map (g ≫ f.unop).op p.1 :=
        ConcreteCategory.congr_hom (Γ.map_comp f g.op).symm p.1
      have hcongr_γ : ∀ (u₁ u₂ : Γ.obj (op L)) (_ : u₁ = u₂),
          HEq (swanToPath (cast (congrArg (fun Y : FibFam.{v} L => Y.fam.fiber (𝟙 L))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hmBody (op L))
                ⟨u₁, cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) a⟩)))
              (mBody.app (op L) ⟨u₁, cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) a⟩).down.2)).1
            (swanToPath (cast (congrArg (fun Y : FibFam.{v} L => Y.fam.fiber (𝟙 L))
              (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hmBody (op L))
                ⟨u₂, cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) a⟩)))
              (mBody.app (op L) ⟨u₂, cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq _ _)) a⟩).down.2)).1 := by
        rintro _ _ rfl; rfl
      exact hcongr_γ _ _ hγL
    let hm_pull_data : ∀ {L : CubeCat} (g : L ⟶ J.unop) (a : cubicalS1.fam.fiber (CubeCat.toZero L)),
        (pshPathFam (Bγ.pull f.unop).fam
          (cast (congrArg (fun Y : FibFam.{v} J.unop => Y.fam.fiber (𝟙 J.unop)) hB) nγ')
          (cast (congrArg (fun Y : FibFam.{v} J.unop => Y.fam.fiber (𝟙 J.unop)) hB) sγ')).fiber g :=
      fun g a =>
        ⟨cast (by rw [← hB]) (s2RecMeridPath B n s hn hs mBody hmBody γ' g a).1,
         by
           have h0 := (s2RecMeridPath B n s hn hs mBody hmBody γ' g a).2.1
           have haux : ∀ (Y₁ Y₂ : FibFam.{v} J.unop) (_ : Y₁ = Y₂)
               (u₁ : Y₁.fam.fiber (CubeCat.wk _ ≫ g)) (u₂ : Y₂.fam.fiber (CubeCat.wk _ ≫ g)) (_ : HEq u₁ u₂),
               HEq (Y₁.fam.restr (CubeCat.face0 _) (CubeCat.wk _ ≫ g) u₁)
                   (Y₂.fam.restr (CubeCat.face0 _) (CubeCat.wk _ ≫ g) u₂) := by
             rintro _ _ rfl _ _ hu; cases eq_of_heq hu; rfl
           refine (haux (Bγ.pull f.unop) Bγ' hB.symm _ _ (cast_heq _ _)).trans (h0.trans ?_)
           have hr : ∀ (Y₁ Y₂ : FibFam.{v} J.unop) (_ : Y₁ = Y₂)
               (x₁ : Y₁.fam.fiber (𝟙 J.unop)) (x₂ : Y₂.fam.fiber (𝟙 J.unop)) (_ : HEq x₁ x₂),
               HEq (Y₁.fam.restr g (𝟙 J.unop) x₁) (Y₂.fam.restr g (𝟙 J.unop) x₂) := by
             rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
           exact hr Bγ' (Bγ.pull f.unop) hB _ _ (cast_heq _ _).symm,
         by
           have h1 := (s2RecMeridPath B n s hn hs mBody hmBody γ' g a).2.2
           have haux : ∀ (Y₁ Y₂ : FibFam.{v} J.unop) (_ : Y₁ = Y₂)
               (u₁ : Y₁.fam.fiber (CubeCat.wk _ ≫ g)) (u₂ : Y₂.fam.fiber (CubeCat.wk _ ≫ g)) (_ : HEq u₁ u₂),
               HEq (Y₁.fam.restr (CubeCat.face1 _) (CubeCat.wk _ ≫ g) u₁)
                   (Y₂.fam.restr (CubeCat.face1 _) (CubeCat.wk _ ≫ g) u₂) := by
             rintro _ _ rfl _ _ hu; cases eq_of_heq hu; rfl
           refine (haux (Bγ.pull f.unop) Bγ' hB.symm _ _ (cast_heq _ _)).trans (h1.trans ?_)
           have hr : ∀ (Y₁ Y₂ : FibFam.{v} J.unop) (_ : Y₁ = Y₂)
               (x₁ : Y₁.fam.fiber (𝟙 J.unop)) (x₂ : Y₂.fam.fiber (𝟙 J.unop)) (_ : HEq x₁ x₂),
               HEq (Y₁.fam.restr g (𝟙 J.unop) x₁) (Y₂.fam.restr g (𝟙 J.unop) x₂) := by
             rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
           exact hr Bγ' (Bγ.pull f.unop) hB _ _ (cast_heq _ _).symm⟩
    have hm_pull_nat : ∀ {M L : CubeCat} (σ : M ⟶ L) (g : L ⟶ J.unop) (a : cubicalS1.fam.fiber (CubeCat.toZero L)),
        (Bγ.pull f.unop).fam.restr (cubeLift σ) (CubeCat.wk L ≫ g) (hm_pull_data g a).1 =
          cast (congrArg (Bγ.pull f.unop).fam.fiber (by rw [← Category.assoc, cubeLift_wk, Category.assoc] :
              cubeLift σ ≫ CubeCat.wk L ≫ g = CubeCat.wk M ≫ σ ≫ g).symm)
            (hm_pull_data (σ ≫ g) (cast (congrArg cubicalS1.fam.fiber (cubeCat_toZero_eq (σ ≫ CubeCat.toZero L) (CubeCat.toZero M)))
              (cubicalS1.fam.restr σ (CubeCat.toZero L) a))).1 := by
      intro M L σ g a
      apply eq_of_heq
      have haux : ∀ (Y₁ Y₂ : FibFam.{v} J.unop) (_ : Y₁ = Y₂)
          (u₁ : Y₁.fam.fiber (CubeCat.wk L ≫ g)) (u₂ : Y₂.fam.fiber (CubeCat.wk L ≫ g)) (_ : HEq u₁ u₂),
          HEq (Y₁.fam.restr (cubeLift σ) (CubeCat.wk L ≫ g) u₁)
              (Y₂.fam.restr (cubeLift σ) (CubeCat.wk L ≫ g) u₂) := by
        rintro _ _ rfl _ _ hu; cases eq_of_heq hu; rfl
      dsimp only [hm_pull_data]
      refine (haux (Bγ.pull f.unop) Bγ' hB.symm _ _ (cast_heq _ _)).trans ?_
      rw [s2RecMeridPath_nat B n s hn hs mBody hmBody γ' σ g a]
      exact (cast_heq _ _).trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)
    have h1 := hgen Bγ' (Bγ.pull f.unop) hB nγ' sγ' _ _ (cast_heq _ _).symm (cast_heq _ _).symm
      (fun g a => s2RecMeridPath B n s hn hs mBody hmBody γ' g a) hm_pull_data
      (fun _ _ => (cast_heq _ _).symm)
      (fun σ g a => s2RecMeridPath_nat B n s hn hs mBody hmBody γ' σ g a) hm_pull_nat
      ((fibUAt.{0, max (v + 1) 4}.ext (cubicalS2TyAt.{v} Γ)).map f p).2
    have h2 := cubicalSuspRec_pull (A := cubicalS1.fam) f.unop Bγ nγ sγ
      (fun g a => s2RecMeridPath B n s hn hs mBody hmBody p.1 g a)
      (fun σ g a => s2RecMeridPath_nat B n s hn hs mBody hmBody p.1 σ g a)
      _ _ ((cast_heq _ _).trans hn_eq) ((cast_heq _ _).trans hs_eq)
      hm_pull_data hm_pull_nat (fun g a => (cast_heq _ _).trans (hpull_m g a))
      (𝟙 J.unop) ((fibUAt.{0, max (v + 1) 4}.ext (cubicalS2TyAt.{v} Γ)).map f p).2
    have hnat_rec := cubicalSuspRec_restr (A := cubicalS1.fam) Bγ nγ sγ
      (fun g a => s2RecMeridPath B n s hn hs mBody hmBody p.1 g a)
      (fun σ g a => s2RecMeridPath_nat B n s hn hs mBody hmBody p.1 σ g a)
      f.unop (𝟙 I.unop) p.2
    refine (h1.trans (heq_of_eq h2)).trans ((?_ : HEq _ _).trans (heq_of_eq hnat_rec.symm))
    have hrec_eq : ∀ (g₁ g₂ : J.unop ⟶ I.unop) (_ : g₁ = g₂)
        (x₁ : cubicalS2.fam.fiber (g₁ ≫ CubeCat.toZero I.unop))
        (x₂ : cubicalS2.fam.fiber (g₂ ≫ CubeCat.toZero I.unop)) (_ : HEq x₁ x₂),
        HEq (cubicalSuspRec (A := cubicalS1.fam) Bγ nγ sγ
              (fun g a => s2RecMeridPath B n s hn hs mBody hmBody p.1 g a)
              (fun σ g a => s2RecMeridPath_nat B n s hn hs mBody hmBody p.1 σ g a) g₁ x₁)
            (cubicalSuspRec (A := cubicalS1.fam) Bγ nγ sγ
              (fun g a => s2RecMeridPath B n s hn hs mBody hmBody p.1 g a)
              (fun σ g a => s2RecMeridPath_nat B n s hn hs mBody hmBody p.1 σ g a) g₂ x₂) := by
      rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
    exact hrec_eq (𝟙 J.unop ≫ f.unop) (f.unop ≫ 𝟙 I.unop)
      (by rw [Category.id_comp, Category.comp_id]) _ _ ((cast_heq _ _).trans (cast_heq _ _))

theorem cubicalS2RecTerm_tp {Γ : cSet.{max (v + 1) 4}}
    (B : Γ ⟶ fibUAt.{v, 4}.Ty)
    (n s : Γ ⟶ fibUAt.{v, 4}.Tm) (hn : n ≫ fibUAt.{v, 4}.tp = B) (hs : s ≫ fibUAt.{v, 4}.tp = B)
    (mBody : fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ) ⟶ fibUAt.{v, 4}.Tm)
    (hmBody : mBody ≫ fibUAt.{v, 4}.tp =
      fibUAt.{0, max (v + 1) 4}.disp (cubicalS1Ty.{max (v + 1) 4} Γ) ≫ fibUAtId n s hn hs) :
    cubicalS2RecTerm B n s hn hs mBody hmBody ≫ fibUAt.{v, 4}.tp =
      fibUAt.{0, max (v + 1) 4}.disp (cubicalS2TyAt.{v} Γ) ≫ B := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro p
  apply ULift.ext; rfl

/-- **Strict `north` β-rule** for `cubicalS2RecTerm`: equals `n` on the nose! -/
theorem cubicalS2RecTerm_north {Γ : cSet.{max (v + 1) 4}}
    (B : Γ ⟶ fibUAt.{v, 4}.Ty)
    (n s : Γ ⟶ fibUAt.{v, 4}.Tm) (hn : n ≫ fibUAt.{v, 4}.tp = B) (hs : s ≫ fibUAt.{v, 4}.tp = B)
    (mBody : fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ) ⟶ fibUAt.{v, 4}.Tm)
    (hmBody : mBody ≫ fibUAt.{v, 4}.tp =
      fibUAt.{0, max (v + 1) 4}.disp (cubicalS1Ty.{max (v + 1) 4} Γ) ≫ fibUAtId n s hn hs) :
    fibUAt.{0, max (v + 1) 4}.sec (cubicalS2TyAt.{v} Γ)
        (cubicalS2NorthTmAt.{v} Γ) (cubicalS2NorthTmAt_tp.{v} Γ) ≫
        cubicalS2RecTerm B n s hn hs mBody hmBody = n := by
  let secN := fibUAt.{0, max (v + 1) 4}.sec (cubicalS2TyAt.{v} Γ)
    (cubicalS2NorthTmAt.{v} Γ) (cubicalS2NorthTmAt_tp.{v} Γ)
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ
  apply congrArg ULift.up
  have hfst : (secN.app I γ).1 = γ :=
    show ((secN ≫ fibUAt.{0, max (v + 1) 4}.disp _).app I γ) = (NatTrans.app (𝟙 Γ) I γ) from
      ConcreteCategory.congr_hom (NatTrans.congr_app (fibUAt.{0, max (v + 1) 4}.sec_disp ..) I) γ
  have hsnd : HEq (secN.app I γ).2 (cubicalS2North (f := 𝟙 I.unop ≫ CubeCat.toZero I.unop)) := by
    have hvar := congrArg ULift.down
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (fibUAt.{0, max (v + 1) 4}.sec_var (cubicalS2TyAt.{v} Γ) (cubicalS2NorthTmAt.{v} Γ) (cubicalS2NorthTmAt_tp.{v} Γ)) I) γ)
    exact (Sigma.ext_iff.mp hvar).2
  have hty : (B.app I (secN.app I γ).1).down = (n.app I γ).down.1 :=
    (congrArg (fun x => (B.app I x).down) hfst).trans
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hn I) γ)).symm
  refine Sigma.ext hty ?_
  have hpt : secN.app I γ = ⟨γ, cubicalS2North⟩ := Sigma.ext hfst hsnd
  have hcongr : ∀ (p₁ p₂ : (fibUAt.{0, max (v + 1) 4}.ext (cubicalS2TyAt.{v} Γ)).obj I)
      (_ : p₁ = p₂),
      HEq ((cubicalS2RecTerm B n s hn hs mBody hmBody).app I p₁).down.2
          ((cubicalS2RecTerm B n s hn hs mBody hmBody).app I p₂).down.2 := by
    rintro _ _ rfl; rfl
  refine (hcongr _ _ hpt).trans ?_
  have heval : ((cubicalS2RecTerm B n s hn hs mBody hmBody).app I ⟨γ, cubicalS2North⟩).down.2 =
      cubicalSuspRec (A := cubicalS1.fam) (B.app I γ).down
        (cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hn I) γ)))
          (n.app I γ).down.2)
        (cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hs I) γ)))
          (s.app I γ).down.2)
        (fun g a => s2RecMeridPath B n s hn hs mBody hmBody γ g a)
        (fun σ g a => s2RecMeridPath_nat B n s hn hs mBody hmBody γ σ g a)
        (𝟙 I.unop) cubicalS2North := rfl
  exact (heq_of_eq (heval.trans (cubicalSuspRec_north (A := cubicalS1.fam) _ _ _ _ _))).trans (cast_heq _ _)

/-- **Strict `south` β-rule** for `cubicalS2RecTerm`: equals `s` on the nose! -/
theorem cubicalS2RecTerm_south {Γ : cSet.{max (v + 1) 4}}
    (B : Γ ⟶ fibUAt.{v, 4}.Ty)
    (n s : Γ ⟶ fibUAt.{v, 4}.Tm) (hn : n ≫ fibUAt.{v, 4}.tp = B) (hs : s ≫ fibUAt.{v, 4}.tp = B)
    (mBody : fibUAt.{0, max (v + 1) 4}.ext (cubicalS1Ty.{max (v + 1) 4} Γ) ⟶ fibUAt.{v, 4}.Tm)
    (hmBody : mBody ≫ fibUAt.{v, 4}.tp =
      fibUAt.{0, max (v + 1) 4}.disp (cubicalS1Ty.{max (v + 1) 4} Γ) ≫ fibUAtId n s hn hs) :
    fibUAt.{0, max (v + 1) 4}.sec (cubicalS2TyAt.{v} Γ)
        (cubicalS2SouthTmAt.{v} Γ) (cubicalS2SouthTmAt_tp.{v} Γ) ≫
        cubicalS2RecTerm B n s hn hs mBody hmBody = s := by
  let secS := fibUAt.{0, max (v + 1) 4}.sec (cubicalS2TyAt.{v} Γ)
    (cubicalS2SouthTmAt.{v} Γ) (cubicalS2SouthTmAt_tp.{v} Γ)
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro γ
  apply congrArg ULift.up
  have hfst : (secS.app I γ).1 = γ :=
    show ((secS ≫ fibUAt.{0, max (v + 1) 4}.disp _).app I γ) = (NatTrans.app (𝟙 Γ) I γ) from
      ConcreteCategory.congr_hom (NatTrans.congr_app (fibUAt.{0, max (v + 1) 4}.sec_disp ..) I) γ
  have hsnd : HEq (secS.app I γ).2 (cubicalS2South (f := 𝟙 I.unop ≫ CubeCat.toZero I.unop)) := by
    have hvar := congrArg ULift.down
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (fibUAt.{0, max (v + 1) 4}.sec_var (cubicalS2TyAt.{v} Γ) (cubicalS2SouthTmAt.{v} Γ) (cubicalS2SouthTmAt_tp.{v} Γ)) I) γ)
    exact (Sigma.ext_iff.mp hvar).2
  have hty : (B.app I (secS.app I γ).1).down = (s.app I γ).down.1 :=
    (congrArg (fun x => (B.app I x).down) hfst).trans
      (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hs I) γ)).symm
  refine Sigma.ext hty ?_
  have hpt : secS.app I γ = ⟨γ, cubicalS2South⟩ := Sigma.ext hfst hsnd
  have hcongr : ∀ (p₁ p₂ : (fibUAt.{0, max (v + 1) 4}.ext (cubicalS2TyAt.{v} Γ)).obj I)
      (_ : p₁ = p₂),
      HEq ((cubicalS2RecTerm B n s hn hs mBody hmBody).app I p₁).down.2
          ((cubicalS2RecTerm B n s hn hs mBody hmBody).app I p₂).down.2 := by
    rintro _ _ rfl; rfl
  refine (hcongr _ _ hpt).trans ?_
  have heval : ((cubicalS2RecTerm B n s hn hs mBody hmBody).app I ⟨γ, cubicalS2South⟩).down.2 =
      cubicalSuspRec (A := cubicalS1.fam) (B.app I γ).down
        (cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hn I) γ)))
          (n.app I γ).down.2)
        (cast (congrArg (fun Y : FibFam.{v} I.unop => Y.fam.fiber (𝟙 I.unop))
          (congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hs I) γ)))
          (s.app I γ).down.2)
        (fun g a => s2RecMeridPath B n s hn hs mBody hmBody γ g a)
        (fun σ g a => s2RecMeridPath_nat B n s hn hs mBody hmBody γ σ g a)
        (𝟙 I.unop) cubicalS2South := rfl
  exact (heq_of_eq (heval.trans (cubicalSuspRec_south (A := cubicalS1.fam) _ _ _ _ _))).trans (cast_heq _ _)

/-! ## 3. Closed Semantic Witnesses for `S².rec₀` & `S².rec₁` (with `north`/`south` β-Rules) -/

namespace CubicalS2RecCtx

abbrev Γ₀ : cubicalUHomSeq.CObj := cubicalUHomSeq.nilCObj

/-! ### Level `v = 0` (`B : Type 0`) -/

abbrev U₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.homSucc 0 s2cub0s).wkU _
abbrev Γ₁₀ : cubicalUHomSeq.CObj := Γ₀.snoc s2cub1 U₀
abbrev vB₁₀ : Γ₁₀.1 ⟶ cubicalUHomSeq[1].Tm := cubicalUHomSeq[1].var U₀
theorem vB₁₀_tp : vB₁₀ ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0 s2cub0s).wkU _ :=
  (cubicalUHomSeq[1].var_tp U₀).trans ((cubicalUHomSeq.homSucc 0 s2cub0s).comp_wkU _)
abbrev B₁₀ : Γ₁₀.1 ⟶ cubicalUHomSeq[0].Ty := cubicalUHomSeq.el (i := 0) s2cub0s vB₁₀ vB₁₀_tp

abbrev Γ₂₀ : cubicalUHomSeq.CObj := Γ₁₀.snoc s2cub0 B₁₀
abbrev d₂₀ : Γ₂₀.1 ⟶ Γ₁₀.1 := cubicalUHomSeq[0].disp B₁₀
abbrev B₂₀ : Γ₂₀.1 ⟶ cubicalUHomSeq[0].Ty := d₂₀ ≫ B₁₀
abbrev n₂₀ : Γ₂₀.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var B₁₀
theorem n₂₀_tp : n₂₀ ≫ cubicalUHomSeq[0].tp = B₂₀ := cubicalUHomSeq[0].var_tp B₁₀

abbrev Γ₃₀ : cubicalUHomSeq.CObj := Γ₂₀.snoc s2cub0 B₂₀
abbrev d₃₀ : Γ₃₀.1 ⟶ Γ₂₀.1 := cubicalUHomSeq[0].disp B₂₀
abbrev B₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Ty := d₃₀ ≫ B₂₀
abbrev n₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Tm := d₃₀ ≫ n₂₀
theorem n₃₀_tp : n₃₀ ≫ cubicalUHomSeq[0].tp = B₃₀ :=
  (Category.assoc _ _ _).trans (congrArg (d₃₀ ≫ ·) n₂₀_tp)
abbrev s₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var B₂₀
theorem s₃₀_tp : s₃₀ ≫ cubicalUHomSeq[0].tp = B₃₀ := cubicalUHomSeq[0].var_tp B₂₀
abbrev Id₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.idIntro 0 s2cub0).Id n₃₀ s₃₀ n₃₀_tp s₃₀_tp

abbrev S1_₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Ty := cubicalS1Ty.{4} Γ₃₀.1
abbrev Γ₃₀S1 : cubicalUHomSeq.CObj := Γ₃₀.snoc s2cub0 S1_₃₀
abbrev Id₃₀S1 : Γ₃₀S1.1 ⟶ cubicalUHomSeq[0].Ty := cubicalUHomSeq[0].disp S1_₃₀ ≫ Id₃₀
abbrev MeridTy₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi Id₃₀S1

abbrev Γ₄₀ : cubicalUHomSeq.CObj := Γ₃₀.snoc s2cub0 MeridTy₃₀
abbrev d₄₀ : Γ₄₀.1 ⟶ Γ₃₀.1 := cubicalUHomSeq[0].disp MeridTy₃₀
abbrev B₄₀ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Ty := d₄₀ ≫ B₃₀
abbrev n₄₀ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Tm := d₄₀ ≫ n₃₀
theorem n₄₀_tp : n₄₀ ≫ cubicalUHomSeq[0].tp = B₄₀ :=
  (Category.assoc _ _ _).trans (congrArg (d₄₀ ≫ ·) n₃₀_tp)
abbrev s₄₀ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Tm := d₄₀ ≫ s₃₀
theorem s₄₀_tp : s₄₀ ≫ cubicalUHomSeq[0].tp = B₄₀ :=
  (Category.assoc _ _ _).trans (congrArg (d₄₀ ≫ ·) s₃₀_tp)
abbrev m₄₀ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Tm := cubicalUHomSeq[0].var MeridTy₃₀

abbrev S1_₄₀ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Ty := cubicalS1Ty.{4} Γ₄₀.1
abbrev Γ₄₀S1 : cubicalUHomSeq.CObj := Γ₄₀.snoc s2cub0 S1_₄₀
abbrev Id₄₀ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.idIntro 0 s2cub0).Id n₄₀ s₄₀ n₄₀_tp s₄₀_tp
abbrev Id₄₀S1 : Γ₄₀S1.1 ⟶ cubicalUHomSeq[0].Ty := cubicalUHomSeq[0].disp S1_₄₀ ≫ Id₄₀

theorem m₄₀_tp : m₄₀ ≫ cubicalUHomSeq[0].tp =
    (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi Id₄₀S1 := by
  refine (cubicalUHomSeq[0].var_tp MeridTy₃₀).trans ?_
  refine ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi_comp d₄₀ S1_₃₀ (cubicalS1Ty_comp.{4} d₄₀) Id₃₀S1).symm.trans ?_
  apply congrArg ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi)
  have hd : cubicalUHomSeq[0].substWk d₄₀ S1_₃₀ S1_₄₀ (cubicalS1Ty_comp.{4} d₄₀) ≫ cubicalUHomSeq[0].disp S1_₃₀ =
      cubicalUHomSeq[0].disp S1_₄₀ ≫ d₄₀ := cubicalUHomSeq[0].substWk_disp ..
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Id₃₀) hd).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (cubicalUHomSeq[0].disp S1_₄₀ ≫ ·)
    ((cubicalUHomSeq.idIntro 0 s2cub0).Id_comp d₄₀ n₃₀ s₃₀ n₃₀_tp s₃₀_tp))

abbrev mBody₄₀ : Γ₄₀S1.1 ⟶ cubicalUHomSeq[0].Tm :=
  (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).unLam Id₄₀S1 m₄₀ m₄₀_tp
theorem mBody₄₀_tp : mBody₄₀ ≫ cubicalUHomSeq[0].tp = Id₄₀S1 :=
  (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).unLam_tp _ _ _

abbrev S2_₄₀ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Ty := cubicalS2Ty Γ₄₀.1
abbrev Γ₄₀S2 : cubicalUHomSeq.CObj := Γ₄₀.snoc s2cub0 S2_₄₀
abbrev B₄₀S2 : Γ₄₀S2.1 ⟶ cubicalUHomSeq[0].Ty := cubicalUHomSeq[0].disp S2_₄₀ ≫ B₄₀
abbrev PiS2_₄₀ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi B₄₀S2

abbrev T₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi PiS2_₄₀
abbrev T₂₀ : Γ₂₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi T₃₀
abbrev T₁₀ : Γ₁₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi T₂₀
abbrev T₀₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 0 s2cub1 s2cub0).Pi T₁₀

def rec₀Fn₄ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Tm :=
  (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam B₄₀S2
    (cubicalS2RecTerm.{0} B₄₀ n₄₀ s₄₀ n₄₀_tp s₄₀_tp mBody₄₀ mBody₄₀_tp)
    (cubicalS2RecTerm_tp.{0} B₄₀ n₄₀ s₄₀ n₄₀_tp s₄₀_tp mBody₄₀ mBody₄₀_tp)

theorem rec₀Fn₄_tp : rec₀Fn₄ ≫ cubicalUHomSeq[0].tp = PiS2_₄₀ :=
  (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _

/-- Closed semantic witness for `S2.rec₀ : (B : Type 0) → (n s : B) → (S1 → Identity B n s) → S2 → B`. -/
def rec₀Witness : Γ₀.1 ⟶ cubicalUHomSeq[1].Tm :=
  let f₃ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam PiS2_₄₀ rec₀Fn₄ rec₀Fn₄_tp
  let f₂ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam T₃₀ f₃ ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _)
  let f₁ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam T₂₀ f₂ ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _)
  (cubicalUHomSeq.polyPi 1 0 s2cub1 s2cub0).lam T₁₀ f₁ ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _)

theorem rec₀Witness_tp : rec₀Witness ≫ cubicalUHomSeq[1].tp = T₀₀ :=
  (cubicalUHomSeq.polyPi 1 0 s2cub1 s2cub0).lam_tp _ _ _

def rec₀AtNorth : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Tm :=
  (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).app B₄₀S2 rec₀Fn₄ rec₀Fn₄_tp
    (cubicalS2NorthTm Γ₄₀.1) (cubicalS2NorthTm_tp Γ₄₀.1)

theorem rec₀AtNorth_eq : rec₀AtNorth = n₄₀ :=
  ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).app_lam B₄₀S2 _ _ _ _).trans
    (cubicalS2RecTerm_north.{0} B₄₀ n₄₀ s₄₀ n₄₀_tp s₄₀_tp mBody₄₀ mBody₄₀_tp)

theorem rec₀AtNorth_tp : rec₀AtNorth ≫ cubicalUHomSeq[0].tp = B₄₀ :=
  (congrArg (· ≫ cubicalUHomSeq[0].tp) rec₀AtNorth_eq).trans n₄₀_tp

def rec₀AtSouth : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Tm :=
  (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).app B₄₀S2 rec₀Fn₄ rec₀Fn₄_tp
    (cubicalS2SouthTm Γ₄₀.1) (cubicalS2SouthTm_tp Γ₄₀.1)

theorem rec₀AtSouth_eq : rec₀AtSouth = s₄₀ :=
  ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).app_lam B₄₀S2 _ _ _ _).trans
    (cubicalS2RecTerm_south.{0} B₄₀ n₄₀ s₄₀ n₄₀_tp s₄₀_tp mBody₄₀ mBody₄₀_tp)

theorem rec₀AtSouth_tp : rec₀AtSouth ≫ cubicalUHomSeq[0].tp = B₄₀ :=
  (congrArg (· ≫ cubicalUHomSeq[0].tp) rec₀AtSouth_eq).trans s₄₀_tp

abbrev NorthId₄₀ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.idIntro 0 s2cub0).Id rec₀AtNorth n₄₀ rec₀AtNorth_tp n₄₀_tp
abbrev NorthT₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi NorthId₄₀
abbrev NorthT₂₀ : Γ₂₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi NorthT₃₀
abbrev NorthT₁₀ : Γ₁₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi NorthT₂₀
abbrev NorthT₀₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 0 s2cub1 s2cub0).Pi NorthT₁₀

def rec₀NorthWitness : Γ₀.1 ⟶ cubicalUHomSeq[1].Tm :=
  let r₄ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Tm := (cubicalUHomSeq.idIntro 0 s2cub0).refl n₄₀ n₄₀_tp
  have hr₄ : r₄ ≫ cubicalUHomSeq[0].tp = NorthId₄₀ := by
    refine ((cubicalUHomSeq.idIntro 0 s2cub0).refl_tp n₄₀ n₄₀_tp).trans ?_
    have hc : ∀ (u₁ u₂ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Tm) (_ : u₁ = u₂)
        (hu₁ : u₁ ≫ cubicalUHomSeq[0].tp = B₄₀) (hu₂ : u₂ ≫ cubicalUHomSeq[0].tp = B₄₀),
        (cubicalUHomSeq.idIntro 0 s2cub0).Id u₁ n₄₀ hu₁ n₄₀_tp =
        (cubicalUHomSeq.idIntro 0 s2cub0).Id u₂ n₄₀ hu₂ n₄₀_tp := by rintro _ _ rfl _ _; rfl
    exact hc n₄₀ rec₀AtNorth rec₀AtNorth_eq.symm n₄₀_tp rec₀AtNorth_tp
  let r₃ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam NorthId₄₀ r₄ hr₄
  let r₂ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam NorthT₃₀ r₃ ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _)
  let r₁ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam NorthT₂₀ r₂ ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _)
  (cubicalUHomSeq.polyPi 1 0 s2cub1 s2cub0).lam NorthT₁₀ r₁ ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _)

theorem rec₀NorthWitness_tp : rec₀NorthWitness ≫ cubicalUHomSeq[1].tp = NorthT₀₀ :=
  (cubicalUHomSeq.polyPi 1 0 s2cub1 s2cub0).lam_tp _ _ _

abbrev SouthId₄₀ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Ty :=
  (cubicalUHomSeq.idIntro 0 s2cub0).Id rec₀AtSouth s₄₀ rec₀AtSouth_tp s₄₀_tp
abbrev SouthT₃₀ : Γ₃₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi SouthId₄₀
abbrev SouthT₂₀ : Γ₂₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi SouthT₃₀
abbrev SouthT₁₀ : Γ₁₀.1 ⟶ cubicalUHomSeq[0].Ty := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi SouthT₂₀
abbrev SouthT₀₀ : Γ₀.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 0 s2cub1 s2cub0).Pi SouthT₁₀

def rec₀SouthWitness : Γ₀.1 ⟶ cubicalUHomSeq[1].Tm :=
  let r₄ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Tm := (cubicalUHomSeq.idIntro 0 s2cub0).refl s₄₀ s₄₀_tp
  have hr₄ : r₄ ≫ cubicalUHomSeq[0].tp = SouthId₄₀ := by
    refine ((cubicalUHomSeq.idIntro 0 s2cub0).refl_tp s₄₀ s₄₀_tp).trans ?_
    have hc : ∀ (u₁ u₂ : Γ₄₀.1 ⟶ cubicalUHomSeq[0].Tm) (_ : u₁ = u₂)
        (hu₁ : u₁ ≫ cubicalUHomSeq[0].tp = B₄₀) (hu₂ : u₂ ≫ cubicalUHomSeq[0].tp = B₄₀),
        (cubicalUHomSeq.idIntro 0 s2cub0).Id u₁ s₄₀ hu₁ s₄₀_tp =
        (cubicalUHomSeq.idIntro 0 s2cub0).Id u₂ s₄₀ hu₂ s₄₀_tp := by rintro _ _ rfl _ _; rfl
    exact hc s₄₀ rec₀AtSouth rec₀AtSouth_eq.symm s₄₀_tp rec₀AtSouth_tp
  let r₃ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam SouthId₄₀ r₄ hr₄
  let r₂ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam SouthT₃₀ r₃ ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _)
  let r₁ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam SouthT₂₀ r₂ ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _)
  (cubicalUHomSeq.polyPi 1 0 s2cub1 s2cub0).lam SouthT₁₀ r₁ ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _)

theorem rec₀SouthWitness_tp : rec₀SouthWitness ≫ cubicalUHomSeq[1].tp = SouthT₀₀ :=
  (cubicalUHomSeq.polyPi 1 0 s2cub1 s2cub0).lam_tp _ _ _

/-! ### Level `v = 1` (`B : Type 1`) — enables `Hopf : S2 → Type 0`! -/

abbrev U₁ : Γ₀.1 ⟶ cubicalUHomSeq[2].Ty := (cubicalUHomSeq.homSucc 1 s2cub1s).wkU _
abbrev Γ₁₁ : cubicalUHomSeq.CObj := Γ₀.snoc s2cub2 U₁
abbrev vB₁₁ : Γ₁₁.1 ⟶ cubicalUHomSeq[2].Tm := cubicalUHomSeq[2].var U₁
theorem vB₁₁_tp : vB₁₁ ≫ cubicalUHomSeq[2].tp = (cubicalUHomSeq.homSucc 1 s2cub1s).wkU _ :=
  (cubicalUHomSeq[2].var_tp U₁).trans ((cubicalUHomSeq.homSucc 1 s2cub1s).comp_wkU _)
abbrev B₁₁ : Γ₁₁.1 ⟶ cubicalUHomSeq[1].Ty := cubicalUHomSeq.el (i := 1) s2cub1s vB₁₁ vB₁₁_tp

abbrev Γ₂₁ : cubicalUHomSeq.CObj := Γ₁₁.snoc s2cub1 B₁₁
abbrev d₂₁ : Γ₂₁.1 ⟶ Γ₁₁.1 := cubicalUHomSeq[1].disp B₁₁
abbrev B₂₁ : Γ₂₁.1 ⟶ cubicalUHomSeq[1].Ty := d₂₁ ≫ B₁₁
abbrev n₂₁ : Γ₂₁.1 ⟶ cubicalUHomSeq[1].Tm := cubicalUHomSeq[1].var B₁₁
theorem n₂₁_tp : n₂₁ ≫ cubicalUHomSeq[1].tp = B₂₁ := cubicalUHomSeq[1].var_tp B₁₁

abbrev Γ₃₁ : cubicalUHomSeq.CObj := Γ₂₁.snoc s2cub1 B₂₁
abbrev d₃₁ : Γ₃₁.1 ⟶ Γ₂₁.1 := cubicalUHomSeq[1].disp B₂₁
abbrev B₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty := d₃₁ ≫ B₂₁
abbrev n₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm := d₃₁ ≫ n₂₁
theorem n₃₁_tp : n₃₁ ≫ cubicalUHomSeq[1].tp = B₃₁ :=
  (Category.assoc _ _ _).trans (congrArg (d₃₁ ≫ ·) n₂₁_tp)
abbrev s₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Tm := cubicalUHomSeq[1].var B₂₁
theorem s₃₁_tp : s₃₁ ≫ cubicalUHomSeq[1].tp = B₃₁ := cubicalUHomSeq[1].var_tp B₂₁
abbrev Id₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.idIntro 1 s2cub1).Id n₃₁ s₃₁ n₃₁_tp s₃₁_tp

abbrev S1_₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[0].Ty := cubicalS1Ty.{4} Γ₃₁.1
abbrev Γ₃₁S1 : cubicalUHomSeq.CObj := Γ₃₁.snoc s2cub0 S1_₃₁
abbrev Id₃₁S1 : Γ₃₁S1.1 ⟶ cubicalUHomSeq[1].Ty := cubicalUHomSeq[0].disp S1_₃₁ ≫ Id₃₁
abbrev MeridTy₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.polyPi 0 1 s2cub0 s2cub1).Pi Id₃₁S1

abbrev Γ₄₁ : cubicalUHomSeq.CObj := Γ₃₁.snoc s2cub1 MeridTy₃₁
abbrev d₄₁ : Γ₄₁.1 ⟶ Γ₃₁.1 := cubicalUHomSeq[1].disp MeridTy₃₁
abbrev B₄₁ : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Ty := d₄₁ ≫ B₃₁
abbrev n₄₁ : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Tm := d₄₁ ≫ n₃₁
theorem n₄₁_tp : n₄₁ ≫ cubicalUHomSeq[1].tp = B₄₁ :=
  (Category.assoc _ _ _).trans (congrArg (d₄₁ ≫ ·) n₃₁_tp)
abbrev s₄₁ : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Tm := d₄₁ ≫ s₃₁
theorem s₄₁_tp : s₄₁ ≫ cubicalUHomSeq[1].tp = B₄₁ :=
  (Category.assoc _ _ _).trans (congrArg (d₄₁ ≫ ·) s₃₁_tp)
abbrev m₄₁ : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Tm := cubicalUHomSeq[1].var MeridTy₃₁

abbrev S1_₄₁ : Γ₄₁.1 ⟶ cubicalUHomSeq[0].Ty := cubicalS1Ty.{4} Γ₄₁.1
abbrev Γ₄₁S1 : cubicalUHomSeq.CObj := Γ₄₁.snoc s2cub0 S1_₄₁
abbrev Id₄₁ : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.idIntro 1 s2cub1).Id n₄₁ s₄₁ n₄₁_tp s₄₁_tp
abbrev Id₄₁S1 : Γ₄₁S1.1 ⟶ cubicalUHomSeq[1].Ty := cubicalUHomSeq[0].disp S1_₄₁ ≫ Id₄₁

theorem m₄₁_tp : m₄₁ ≫ cubicalUHomSeq[1].tp =
    (cubicalUHomSeq.polyPi 0 1 s2cub0 s2cub1).Pi Id₄₁S1 := by
  refine (cubicalUHomSeq[1].var_tp MeridTy₃₁).trans ?_
  refine ((cubicalUHomSeq.polyPi 0 1 s2cub0 s2cub1).Pi_comp d₄₁ S1_₃₁ (cubicalS1Ty_comp.{4} d₄₁) Id₃₁S1).symm.trans ?_
  apply congrArg ((cubicalUHomSeq.polyPi 0 1 s2cub0 s2cub1).Pi)
  have hd : cubicalUHomSeq[0].substWk d₄₁ S1_₃₁ S1_₄₁ (cubicalS1Ty_comp.{4} d₄₁) ≫ cubicalUHomSeq[0].disp S1_₃₁ =
      cubicalUHomSeq[0].disp S1_₄₁ ≫ d₄₁ := cubicalUHomSeq[0].substWk_disp ..
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Id₃₁) hd).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (cubicalUHomSeq[0].disp S1_₄₁ ≫ ·)
    ((cubicalUHomSeq.idIntro 1 s2cub1).Id_comp d₄₁ n₃₁ s₃₁ n₃₁_tp s₃₁_tp))

abbrev mBody₄₁ : Γ₄₁S1.1 ⟶ cubicalUHomSeq[1].Tm :=
  (cubicalUHomSeq.polyPi 0 1 s2cub0 s2cub1).unLam Id₄₁S1 m₄₁ m₄₁_tp
theorem mBody₄₁_tp : mBody₄₁ ≫ cubicalUHomSeq[1].tp = Id₄₁S1 :=
  (cubicalUHomSeq.polyPi 0 1 s2cub0 s2cub1).unLam_tp _ _ _

abbrev S2_₄₁ : Γ₄₁.1 ⟶ cubicalUHomSeq[0].Ty := cubicalS2Ty Γ₄₁.1
abbrev Γ₄₁S2 : cubicalUHomSeq.CObj := Γ₄₁.snoc s2cub0 S2_₄₁
abbrev B₄₁S2 : Γ₄₁S2.1 ⟶ cubicalUHomSeq[1].Ty := cubicalUHomSeq[0].disp S2_₄₁ ≫ B₄₁
abbrev PiS2_₄₁ : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.polyPi 0 1 s2cub0 s2cub1).Pi B₄₁S2

abbrev T₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).Pi PiS2_₄₁
abbrev T₂₁ : Γ₂₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).Pi T₃₁
abbrev T₁₁ : Γ₁₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).Pi T₂₁
abbrev T₀₁ : Γ₀.1 ⟶ cubicalUHomSeq[2].Ty := (cubicalUHomSeq.polyPi 2 1 s2cub2 s2cub1).Pi T₁₁

def rec₁Fn₄ : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Tm :=
  (cubicalUHomSeq.polyPi 0 1 s2cub0 s2cub1).lam B₄₁S2
    (cubicalS2RecTerm.{1} B₄₁ n₄₁ s₄₁ n₄₁_tp s₄₁_tp mBody₄₁ mBody₄₁_tp)
    (cubicalS2RecTerm_tp.{1} B₄₁ n₄₁ s₄₁ n₄₁_tp s₄₁_tp mBody₄₁ mBody₄₁_tp)

theorem rec₁Fn₄_tp : rec₁Fn₄ ≫ cubicalUHomSeq[1].tp = PiS2_₄₁ :=
  (cubicalUHomSeq.polyPi 0 1 s2cub0 s2cub1).lam_tp _ _ _

/-- Closed semantic witness for `S2.rec₁ : (B : Type 1) → (n s : B) → (S1 → Identity B n s) → S2 → B`. -/
def rec₁Witness : Γ₀.1 ⟶ cubicalUHomSeq[2].Tm :=
  let f₃ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam PiS2_₄₁ rec₁Fn₄ rec₁Fn₄_tp
  let f₂ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam T₃₁ f₃ ((cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam_tp _ _ _)
  let f₁ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam T₂₁ f₂ ((cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam_tp _ _ _)
  (cubicalUHomSeq.polyPi 2 1 s2cub2 s2cub1).lam T₁₁ f₁ ((cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam_tp _ _ _)

theorem rec₁Witness_tp : rec₁Witness ≫ cubicalUHomSeq[2].tp = T₀₁ :=
  (cubicalUHomSeq.polyPi 2 1 s2cub2 s2cub1).lam_tp _ _ _

def rec₁AtNorth : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Tm :=
  (cubicalUHomSeq.polyPi 0 1 s2cub0 s2cub1).app B₄₁S2 rec₁Fn₄ rec₁Fn₄_tp
    (cubicalS2NorthTm Γ₄₁.1) (cubicalS2NorthTm_tp Γ₄₁.1)

theorem rec₁AtNorth_eq : rec₁AtNorth = n₄₁ :=
  ((cubicalUHomSeq.polyPi 0 1 s2cub0 s2cub1).app_lam B₄₁S2 _ _ _ _).trans
    (cubicalS2RecTerm_north.{1} B₄₁ n₄₁ s₄₁ n₄₁_tp s₄₁_tp mBody₄₁ mBody₄₁_tp)

theorem rec₁AtNorth_tp : rec₁AtNorth ≫ cubicalUHomSeq[1].tp = B₄₁ :=
  (congrArg (· ≫ cubicalUHomSeq[1].tp) rec₁AtNorth_eq).trans n₄₁_tp

def rec₁AtSouth : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Tm :=
  (cubicalUHomSeq.polyPi 0 1 s2cub0 s2cub1).app B₄₁S2 rec₁Fn₄ rec₁Fn₄_tp
    (cubicalS2SouthTm Γ₄₁.1) (cubicalS2SouthTm_tp Γ₄₁.1)

theorem rec₁AtSouth_eq : rec₁AtSouth = s₄₁ :=
  ((cubicalUHomSeq.polyPi 0 1 s2cub0 s2cub1).app_lam B₄₁S2 _ _ _ _).trans
    (cubicalS2RecTerm_south.{1} B₄₁ n₄₁ s₄₁ n₄₁_tp s₄₁_tp mBody₄₁ mBody₄₁_tp)

theorem rec₁AtSouth_tp : rec₁AtSouth ≫ cubicalUHomSeq[1].tp = B₄₁ :=
  (congrArg (· ≫ cubicalUHomSeq[1].tp) rec₁AtSouth_eq).trans s₄₁_tp

abbrev NorthId₄₁ : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.idIntro 1 s2cub1).Id rec₁AtNorth n₄₁ rec₁AtNorth_tp n₄₁_tp
abbrev NorthT₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).Pi NorthId₄₁
abbrev NorthT₂₁ : Γ₂₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).Pi NorthT₃₁
abbrev NorthT₁₁ : Γ₁₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).Pi NorthT₂₁
abbrev NorthT₀₁ : Γ₀.1 ⟶ cubicalUHomSeq[2].Ty := (cubicalUHomSeq.polyPi 2 1 s2cub2 s2cub1).Pi NorthT₁₁

def rec₁NorthWitness : Γ₀.1 ⟶ cubicalUHomSeq[2].Tm :=
  let r₄ : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Tm := (cubicalUHomSeq.idIntro 1 s2cub1).refl n₄₁ n₄₁_tp
  have hr₄ : r₄ ≫ cubicalUHomSeq[1].tp = NorthId₄₁ := by
    refine ((cubicalUHomSeq.idIntro 1 s2cub1).refl_tp n₄₁ n₄₁_tp).trans ?_
    have hc : ∀ (u₁ u₂ : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Tm) (_ : u₁ = u₂)
        (hu₁ : u₁ ≫ cubicalUHomSeq[1].tp = B₄₁) (hu₂ : u₂ ≫ cubicalUHomSeq[1].tp = B₄₁),
        (cubicalUHomSeq.idIntro 1 s2cub1).Id u₁ n₄₁ hu₁ n₄₁_tp =
        (cubicalUHomSeq.idIntro 1 s2cub1).Id u₂ n₄₁ hu₂ n₄₁_tp := by rintro _ _ rfl _ _; rfl
    exact hc n₄₁ rec₁AtNorth rec₁AtNorth_eq.symm n₄₁_tp rec₁AtNorth_tp
  let r₃ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam NorthId₄₁ r₄ hr₄
  let r₂ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam NorthT₃₁ r₃ ((cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam_tp _ _ _)
  let r₁ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam NorthT₂₁ r₂ ((cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam_tp _ _ _)
  (cubicalUHomSeq.polyPi 2 1 s2cub2 s2cub1).lam NorthT₁₁ r₁ ((cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam_tp _ _ _)

theorem rec₁NorthWitness_tp : rec₁NorthWitness ≫ cubicalUHomSeq[2].tp = NorthT₀₁ :=
  (cubicalUHomSeq.polyPi 2 1 s2cub2 s2cub1).lam_tp _ _ _

abbrev SouthId₄₁ : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Ty :=
  (cubicalUHomSeq.idIntro 1 s2cub1).Id rec₁AtSouth s₄₁ rec₁AtSouth_tp s₄₁_tp
abbrev SouthT₃₁ : Γ₃₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).Pi SouthId₄₁
abbrev SouthT₂₁ : Γ₂₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).Pi SouthT₃₁
abbrev SouthT₁₁ : Γ₁₁.1 ⟶ cubicalUHomSeq[1].Ty := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).Pi SouthT₂₁
abbrev SouthT₀₁ : Γ₀.1 ⟶ cubicalUHomSeq[2].Ty := (cubicalUHomSeq.polyPi 2 1 s2cub2 s2cub1).Pi SouthT₁₁

def rec₁SouthWitness : Γ₀.1 ⟶ cubicalUHomSeq[2].Tm :=
  let r₄ : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Tm := (cubicalUHomSeq.idIntro 1 s2cub1).refl s₄₁ s₄₁_tp
  have hr₄ : r₄ ≫ cubicalUHomSeq[1].tp = SouthId₄₁ := by
    refine ((cubicalUHomSeq.idIntro 1 s2cub1).refl_tp s₄₁ s₄₁_tp).trans ?_
    have hc : ∀ (u₁ u₂ : Γ₄₁.1 ⟶ cubicalUHomSeq[1].Tm) (_ : u₁ = u₂)
        (hu₁ : u₁ ≫ cubicalUHomSeq[1].tp = B₄₁) (hu₂ : u₂ ≫ cubicalUHomSeq[1].tp = B₄₁),
        (cubicalUHomSeq.idIntro 1 s2cub1).Id u₁ s₄₁ hu₁ s₄₁_tp =
        (cubicalUHomSeq.idIntro 1 s2cub1).Id u₂ s₄₁ hu₂ s₄₁_tp := by rintro _ _ rfl _ _; rfl
    exact hc s₄₁ rec₁AtSouth rec₁AtSouth_eq.symm s₄₁_tp rec₁AtSouth_tp
  let r₃ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam SouthId₄₁ r₄ hr₄
  let r₂ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam SouthT₃₁ r₃ ((cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam_tp _ _ _)
  let r₁ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam SouthT₂₁ r₂ ((cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam_tp _ _ _)
  (cubicalUHomSeq.polyPi 2 1 s2cub2 s2cub1).lam SouthT₁₁ r₁ ((cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam_tp _ _ _)

theorem rec₁SouthWitness_tp : rec₁SouthWitness ≫ cubicalUHomSeq[2].tp = SouthT₀₁ :=
  (cubicalUHomSeq.polyPi 2 1 s2cub2 s2cub1).lam_tp _ _ _

end CubicalS2RecCtx

/-! ## 4. The Kan-Fibrant Cubical 3-Sphere `cubicalS3 := cubicalSusp cubicalS2.fam` -/

/-- The Kan-fibrant cubical 3-sphere $S^3 := \Sigma S^2$ at universe level `0`! -/
def cubicalS3 : FibFam.{0} CubeCat.zero := cubicalSusp cubicalS2.fam

def cubicalS3North {J : CubeCat} {f : J ⟶ CubeCat.zero} : cubicalS3.fam.fiber f :=
  cubicalSuspNorth (A := cubicalS2.fam)

def cubicalS3South {J : CubeCat} {f : J ⟶ CubeCat.zero} : cubicalS3.fam.fiber f :=
  cubicalSuspSouth (A := cubicalS2.fam)

def cubicalS3Ty (Γ : cSet.{4}) : Γ ⟶ cubicalUHomSeq[0].Ty where
  app I := TypeCat.ofHom fun _ => ULift.up (cubicalS3.pull (CubeCat.toZero I.unop))
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro _
    apply congrArg ULift.up
    change cubicalS3.pull (CubeCat.toZero J.unop) = (cubicalS3.pull (CubeCat.toZero I.unop)).pull f.unop
    rw [← FibFam.pull_comp]; exact congrArg cubicalS3.pull (cubeCat_toZero_eq _ _)

theorem cubicalS3Ty_comp {Δ Γ : cSet.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ cubicalS3Ty Γ = cubicalS3Ty Δ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro _; rfl

def cubicalS3Code : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[1].Tm :=
  cubicalUHomSeq.code (i := 0) s2cub0s (cubicalS3Ty cubicalUHomSeq.nilCObj.1)

theorem cubicalS3Code_tp :
    cubicalS3Code ≫ cubicalUHomSeq[1].tp =
      (cubicalUHomSeq.homSucc 0 s2cub0s).wkU cubicalUHomSeq.nilCObj.1 :=
  cubicalUHomSeq.code_tp (i := 0) s2cub0s _

def cubicalS3NorthTm (Γ : cSet.{4}) : Γ ⟶ cubicalUHomSeq[0].Tm where
  app I := TypeCat.ofHom fun _ => ULift.up ⟨cubicalS3.pull (CubeCat.toZero I.unop), cubicalS3North⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro _
    apply congrArg ULift.up
    have hty : cubicalS3.pull (CubeCat.toZero J.unop) =
        (cubicalS3.pull (CubeCat.toZero I.unop)).pull f.unop := by
      rw [← FibFam.pull_comp]; exact congrArg cubicalS3.pull (cubeCat_toZero_eq _ _)
    refine Sigma.ext hty ?_
    change HEq (cubicalSuspNorth (A := cubicalS2.fam) (f := 𝟙 J.unop ≫ CubeCat.toZero J.unop))
      (cubicalS3.fam.restr f.unop (𝟙 I.unop ≫ CubeCat.toZero I.unop) cubicalS3North)
    dsimp only [cubicalS3North, cubicalS3]; rw [cubicalSuspNorth_restr]
    have hc : ∀ (u₁ u₂ : J.unop ⟶ CubeCat.zero), u₁ = u₂ →
        HEq (cubicalSuspNorth (A := cubicalS2.fam) (f := u₁))
            (cubicalSuspNorth (A := cubicalS2.fam) (f := u₂)) := by rintro _ _ rfl; rfl
    exact hc _ _ (cubeCat_toZero_eq _ _)

theorem cubicalS3NorthTm_tp (Γ : cSet.{4}) :
    cubicalS3NorthTm Γ ≫ cubicalUHomSeq[0].tp = cubicalS3Ty Γ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro _; rfl

theorem cubicalS3NorthTm_comp {Δ Γ : cSet.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ cubicalS3NorthTm Γ = cubicalS3NorthTm Δ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro _; rfl

def cubicalS3SouthTm (Γ : cSet.{4}) : Γ ⟶ cubicalUHomSeq[0].Tm where
  app I := TypeCat.ofHom fun _ => ULift.up ⟨cubicalS3.pull (CubeCat.toZero I.unop), cubicalS3South⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro _
    apply congrArg ULift.up
    have hty : cubicalS3.pull (CubeCat.toZero J.unop) =
        (cubicalS3.pull (CubeCat.toZero I.unop)).pull f.unop := by
      rw [← FibFam.pull_comp]; exact congrArg cubicalS3.pull (cubeCat_toZero_eq _ _)
    refine Sigma.ext hty ?_
    change HEq (cubicalSuspSouth (A := cubicalS2.fam) (f := 𝟙 J.unop ≫ CubeCat.toZero J.unop))
      (cubicalS3.fam.restr f.unop (𝟙 I.unop ≫ CubeCat.toZero I.unop) cubicalS3South)
    dsimp only [cubicalS3South, cubicalS3]; rw [cubicalSuspSouth_restr]
    have hc : ∀ (u₁ u₂ : J.unop ⟶ CubeCat.zero), u₁ = u₂ →
        HEq (cubicalSuspSouth (A := cubicalS2.fam) (f := u₁))
            (cubicalSuspSouth (A := cubicalS2.fam) (f := u₂)) := by rintro _ _ rfl; rfl
    exact hc _ _ (cubeCat_toZero_eq _ _)

theorem cubicalS3SouthTm_tp (Γ : cSet.{4}) :
    cubicalS3SouthTm Γ ≫ cubicalUHomSeq[0].tp = cubicalS3Ty Γ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro _; rfl

theorem cubicalS3SouthTm_comp {Δ Γ : cSet.{4}} (σ : Δ ⟶ Γ) :
    σ ≫ cubicalS3SouthTm Γ = cubicalS3SouthTm Δ := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro _; rfl

def cubicalS3NorthWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[0].Tm :=
  cubicalS3NorthTm cubicalUHomSeq.nilCObj.1

theorem cubicalS3NorthWitness_tp :
    cubicalS3NorthWitness ≫ cubicalUHomSeq[0].tp = cubicalS3Ty cubicalUHomSeq.nilCObj.1 :=
  cubicalS3NorthTm_tp _

def cubicalS3SouthWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[0].Tm :=
  cubicalS3SouthTm cubicalUHomSeq.nilCObj.1

theorem cubicalS3SouthWitness_tp :
    cubicalS3SouthWitness ≫ cubicalUHomSeq[0].tp = cubicalS3Ty cubicalUHomSeq.nilCObj.1 :=
  cubicalS3SouthTm_tp _

def cubicalS3MeridSwanAt (I : CubeCat) (x : cubicalS2.fam.fiber (CubeCat.toZero I)) :
    SwanIdElem (cubicalS3.pull (CubeCat.toZero I)).fam cubicalS3North cubicalS3South (𝟙 I) :=
  ⟨(⟨cubicalSuspMerid (A := cubicalS2.fam) (f := (CubeCat.wk I ≫ 𝟙 I) ≫ CubeCat.toZero I)
      (cast (congrArg cubicalS2.fam.fiber (cubeCat_toZero_eq _ _))
        (cubicalS2.fam.restr (CubeCat.wk I) (CubeCat.toZero I) x))
      (CubeCat.snd I CubeCat.one 0),
    ⟨by
      dsimp only [FibFam.pull, HSFam.pull, cubicalS3, cubicalS3North]
      rw [cubicalSuspMerid_restr]
      have h0 : FreeDM.subst (CubeCat.face0 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.bot :=
        congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i0)) 0
      rw [h0, cubicalSuspMerid_bot, cubicalSuspNorth_restr]
      have hc : ∀ (u₁ u₂ : I ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalSuspNorth (A := cubicalS2.fam) (f := u₁))
              (cubicalSuspNorth (A := cubicalS2.fam) (f := u₂)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _),
    by
      dsimp only [FibFam.pull, HSFam.pull, cubicalS3, cubicalS3South]
      rw [cubicalSuspMerid_restr]
      have h1 : FreeDM.subst (CubeCat.face1 I) (CubeCat.snd I CubeCat.one 0) = FreeDM.top :=
        congrFun (CubeCat.pair_snd (𝟙 I) (CubeCat.toZero I ≫ CubeCat.i1)) 0
      rw [h1, cubicalSuspMerid_top, cubicalSuspSouth_restr]
      have hc : ∀ (u₁ u₂ : I ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalSuspSouth (A := cubicalS2.fam) (f := u₁))
              (cubicalSuspSouth (A := cubicalS2.fam) (f := u₂)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _)⟩⟩,
    Face.bot), fun _ h => False.elim (Face.not_holds_bot h)⟩

def cubicalS3MeridBody (Γ : cSet.{4}) :
    cubicalUHomSeq[0].ext (cubicalS2Ty Γ) ⟶ cubicalUHomSeq[0].Tm where
  app I := TypeCat.ofHom fun p =>
    let x : cubicalS2.fam.fiber (CubeCat.toZero I.unop) :=
      cast (congrArg cubicalS2.fam.fiber (cubeCat_toZero_eq _ _)) p.2
    ULift.up ⟨fibSwanIdFam (cubicalS3.pull (CubeCat.toZero I.unop)) cubicalS3North cubicalS3South,
      cubicalS3MeridSwanAt I.unop x⟩
  naturality I J f := by
    apply ConcreteCategory.hom_ext; intro p
    apply congrArg ULift.up
    let ΓS2 := cubicalUHomSeq[0].ext (cubicalS2Ty Γ)
    have hty : ((fibUAtId (cubicalS3NorthTm ΓS2) (cubicalS3SouthTm ΓS2)
          (cubicalS3NorthTm_tp ΓS2) (cubicalS3SouthTm_tp ΓS2)).app J (ΓS2.map f p)).down =
        ((fibUAtId (cubicalS3NorthTm ΓS2) (cubicalS3SouthTm ΓS2)
          (cubicalS3NorthTm_tp ΓS2) (cubicalS3SouthTm_tp ΓS2)).app I p).down.pull f.unop :=
      congrArg ULift.down (ConcreteCategory.congr_hom
        ((fibUAtId (cubicalS3NorthTm ΓS2) (cubicalS3SouthTm ΓS2)
          (cubicalS3NorthTm_tp ΓS2) (cubicalS3SouthTm_tp ΓS2)).naturality f) p)
    refine Sigma.ext hty ?_
    have hpull_eq : cubicalS3.pull (CubeCat.toZero J.unop) =
        (cubicalS3.pull (CubeCat.toZero I.unop)).pull f.unop := by
      rw [← FibFam.pull_comp]; exact congrArg cubicalS3.pull (cubeCat_toZero_eq _ _)
    have hs : ∀ (X₁ X₂ : FibFam.{0} J.unop) (_ : X₁ = X₂)
        (a₁ b₁ : X₁.fam.fiber (𝟙 J.unop)) (a₂ b₂ : X₂.fam.fiber (𝟙 J.unop))
        (_ : HEq a₁ a₂) (_ : HEq b₁ b₂)
        (s₁ : SwanIdElem X₁.fam a₁ b₁ (𝟙 J.unop)) (s₂ : SwanIdElem X₂.fam a₂ b₂ (𝟙 J.unop)),
        HEq s₁.1.1.1 s₂.1.1.1 → s₁.1.2 = s₂.1.2 → HEq s₁ s₂ := by
      rintro _ _ rfl _ _ _ _ ha hb s₁ s₂ hp hc
      cases eq_of_heq ha; cases eq_of_heq hb
      exact heq_of_eq (Subtype.ext (Prod.ext (Subtype.ext (eq_of_heq hp)) hc))
    have hn : HEq (cubicalS3North (f := 𝟙 J.unop ≫ CubeCat.toZero J.unop))
        ((cubicalS3.pull (CubeCat.toZero I.unop)).fam.restr f.unop (𝟙 I.unop) cubicalS3North) := by
      dsimp only [FibFam.pull, HSFam.pull, cubicalS3North, cubicalS3]; rw [cubicalSuspNorth_restr]
      have hc : ∀ (u₁ u₂ : J.unop ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalSuspNorth (A := cubicalS2.fam) (f := u₁))
              (cubicalSuspNorth (A := cubicalS2.fam) (f := u₂)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _)
    have hso : HEq (cubicalS3South (f := 𝟙 J.unop ≫ CubeCat.toZero J.unop))
        ((cubicalS3.pull (CubeCat.toZero I.unop)).fam.restr f.unop (𝟙 I.unop) cubicalS3South) := by
      dsimp only [FibFam.pull, HSFam.pull, cubicalS3South, cubicalS3]; rw [cubicalSuspSouth_restr]
      have hc : ∀ (u₁ u₂ : J.unop ⟶ CubeCat.zero), u₁ = u₂ →
          HEq (cubicalSuspSouth (A := cubicalS2.fam) (f := u₁))
              (cubicalSuspSouth (A := cubicalS2.fam) (f := u₂)) := by rintro _ _ rfl; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _)
    refine hs _ _ hpull_eq _ _ _ _ hn hso _ _ ?_ rfl
    change HEq (cubicalSuspMerid (A := cubicalS2.fam) (f := (CubeCat.wk J.unop ≫ 𝟙 J.unop) ≫ CubeCat.toZero J.unop) _ (CubeCat.snd J.unop CubeCat.one 0))
      ((fibSwanIdFam (cubicalS3.pull (CubeCat.toZero I.unop)) cubicalS3North cubicalS3South).fam.restr f.unop (𝟙 I.unop)
        (cubicalS3MeridSwanAt I.unop (cast (congrArg cubicalS2.fam.fiber (cubeCat_toZero_eq _ _)) p.2))).1.1.1
    dsimp only [cubicalS3MeridSwanAt, fibSwanIdFam, pshSwanIdFam, pshPathFam,
      FibFam.pull, HSFam.pull, cubicalS3]
    rw [cubicalSuspMerid_restr]
    have hsnd : FreeDM.subst (cubeLift f.unop) (CubeCat.snd I.unop CubeCat.one 0) =
        CubeCat.snd J.unop CubeCat.one 0 :=
      congrFun (CubeCat.pair_snd (CubeCat.wk J.unop ≫ f.unop) (CubeCat.snd J.unop CubeCat.one)) 0
    rw [hsnd]
    have hx_eq : HEq (cubicalS2.fam.restr (CubeCat.wk J.unop) (CubeCat.toZero J.unop)
          (cast (congrArg cubicalS2.fam.fiber (cubeCat_toZero_eq _ _)) (ΓS2.map f p).2))
        (cubicalS2.fam.restr (cubeLift f.unop) (CubeCat.wk I.unop ≫ CubeCat.toZero I.unop)
          (cubicalS2.fam.restr (CubeCat.wk I.unop) (CubeCat.toZero I.unop)
            (cast (congrArg cubicalS2.fam.fiber (cubeCat_toZero_eq _ _)) p.2))) := by
      have hp2 : HEq (ΓS2.map f p).2 (cubicalS2.fam.restr f.unop (𝟙 I.unop ≫ CubeCat.toZero I.unop) p.2) := by
        dsimp only [ΓS2, cubicalUHomSeq, fibUAt]
        exact cast_heq _ _
      have hr : ∀ (u₁ u₂ : J.unop ⟶ CubeCat.zero) (_ : u₁ = u₂)
          (x₁ : cubicalS2.fam.fiber u₁) (x₂ : cubicalS2.fam.fiber u₂) (_ : HEq x₁ x₂),
          HEq (cubicalS2.fam.restr (CubeCat.wk J.unop) u₁ x₁)
              (cubicalS2.fam.restr (CubeCat.wk J.unop) u₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      refine (hr _ _ (cubeCat_toZero_eq _ _) _ _ ((cast_heq _ _).trans hp2)).trans ?_
      refine (heq_of_eq (cubicalS2.fam.restr_comp (CubeCat.wk J.unop) f.unop (𝟙 I.unop ≫ CubeCat.toZero I.unop) p.2).symm).trans ?_
      refine (?_ : HEq _ _).trans (heq_of_eq (cubicalS2.fam.restr_comp (cubeLift f.unop) (CubeCat.wk I.unop) (CubeCat.toZero I.unop) _))
      have hcomm : CubeCat.wk J.unop ≫ f.unop = cubeLift f.unop ≫ CubeCat.wk I.unop := (cubeLift_wk f.unop).symm
      have hc : ∀ (h₁ h₂ : CubeCat.prod J.unop CubeCat.one ⟶ I.unop) (_ : h₁ = h₂)
          (u₁ u₂ : I.unop ⟶ CubeCat.zero) (_ : u₁ = u₂)
          (x₁ : cubicalS2.fam.fiber u₁) (x₂ : cubicalS2.fam.fiber u₂) (_ : HEq x₁ x₂),
          HEq (cubicalS2.fam.restr h₁ u₁ x₁) (cubicalS2.fam.restr h₂ u₂ x₂) := by
        rintro _ _ rfl _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact hc _ _ hcomm _ _ (cubeCat_toZero_eq _ _) _ _ (cast_heq _ _).symm
    have hm_congr : ∀ (u₁ u₂ : CubeCat.prod J.unop CubeCat.one ⟶ CubeCat.zero) (_ : u₁ = u₂)
        (a₁ a₂ : cubicalS2.fam.fiber (CubeCat.toZero (CubeCat.prod J.unop CubeCat.one))) (_ : HEq a₁ a₂),
        HEq (cubicalSuspMerid (A := cubicalS2.fam) (f := u₁) a₁ (CubeCat.snd J.unop CubeCat.one 0))
            (cubicalSuspMerid (A := cubicalS2.fam) (f := u₂) a₂ (CubeCat.snd J.unop CubeCat.one 0)) := by
      rintro _ _ rfl _ _ ha; cases eq_of_heq ha; rfl
    have hrestr_eq : HEq
        (cubicalS2.fam.restr (cubeLift f.unop) (CubeCat.wk I.unop ≫ CubeCat.toZero I.unop)
          (cubicalS2.fam.restr (CubeCat.wk I.unop) (CubeCat.toZero I.unop)
            (cast (congrArg cubicalS2.fam.fiber (cubeCat_toZero_eq _ _)) p.2)))
        (cubicalS2.fam.restr (cubeLift f.unop) (CubeCat.toZero (CubeCat.prod I.unop CubeCat.one))
          (cast (congrArg cubicalS2.fam.fiber (cubeCat_toZero_eq _ _))
            (cubicalS2.fam.restr (CubeCat.wk I.unop) (CubeCat.toZero I.unop)
              (cast (congrArg cubicalS2.fam.fiber (cubeCat_toZero_eq _ _)) p.2)))) := by
      have hc : ∀ (u₁ u₂ : CubeCat.prod I.unop CubeCat.one ⟶ CubeCat.zero) (_ : u₁ = u₂)
          (x₁ : cubicalS2.fam.fiber u₁) (x₂ : cubicalS2.fam.fiber u₂) (_ : HEq x₁ x₂),
          HEq (cubicalS2.fam.restr (cubeLift f.unop) u₁ x₁)
              (cubicalS2.fam.restr (cubeLift f.unop) u₂ x₂) := by
        rintro _ _ rfl _ _ hx; cases eq_of_heq hx; rfl
      exact hc _ _ (cubeCat_toZero_eq _ _) _ _ (cast_heq _ _).symm
    exact (hm_congr _ _ (cubeCat_toZero_eq _ _) _ _
      ((cast_heq _ _).trans (hx_eq.trans (hrestr_eq.trans (cast_heq _ _).symm)))).trans
      (cast_heq _ _).symm

theorem cubicalS3MeridBody_tp (Γ : cSet.{4}) :
    cubicalS3MeridBody Γ ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.idIntro 0 s2cub0).Id
        (cubicalS3NorthTm (cubicalUHomSeq[0].ext (cubicalS2Ty Γ)))
        (cubicalS3SouthTm (cubicalUHomSeq[0].ext (cubicalS2Ty Γ)))
        (cubicalS3NorthTm_tp _) (cubicalS3SouthTm_tp _) := by
  apply NatTrans.ext; funext I; apply ConcreteCategory.hom_ext; intro p; rfl

/-- Closed semantic witness for `S3.merid : S2 → Identity S3 S3.north S3.south`. -/
def cubicalS3MeridWitness : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[0].Tm :=
  (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam _
    (cubicalS3MeridBody cubicalUHomSeq.nilCObj.1)
    (cubicalS3MeridBody_tp cubicalUHomSeq.nilCObj.1)

theorem cubicalS3MeridWitness_tp :
    cubicalS3MeridWitness ≫ cubicalUHomSeq[0].tp =
      (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi
        ((cubicalUHomSeq.idIntro 0 s2cub0).Id
          (cubicalS3NorthTm (cubicalUHomSeq[0].ext (cubicalS2Ty cubicalUHomSeq.nilCObj.1)))
          (cubicalS3SouthTm (cubicalUHomSeq[0].ext (cubicalS2Ty cubicalUHomSeq.nilCObj.1)))
          (cubicalS3NorthTm_tp _) (cubicalS3SouthTm_tp _)) :=
  (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _

end

end Cubical
