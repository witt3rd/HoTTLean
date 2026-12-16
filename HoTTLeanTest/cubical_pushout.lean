import HoTTLean.Cubical.CubicalPushout
import HoTTLean.Cubical.CubicalSuspension
import HoTTLean.Cubical.CubicalSuspPushoutEquiv

/-!
# Verification Suite for M4.8 & M4.9: Kan-Fibrant Cubical Homotopy Pushout & $\Sigma S^1 \simeq S^2$

Exercises:
1. `cubicalPushout f g` constructors (`inl`, `inr`, `glue`) and endpoint laws
   (`cubicalPushoutGlue_bot`, `cubicalPushoutGlue_top`).
2. `pushoutSusp A` (`1 ← A → 1`) and the canonical map `pushoutSuspToSusp : pushoutSusp A → cubicalSusp A`
   (instantiated on `cubicalS1.fam` as `pushoutSusp cubicalS1.fam → cubicalS2`) via `cubicalPushoutRec`,
   with strict β-computation on `inl`, `inr`, and `glue` (`pushoutSuspToSusp_inl`,
   `pushoutSuspToSusp_inr`, `pushoutSuspToSusp_glue`, `pushoutS2_poles`).
3. M4.9 full CCHM cubical equivalence `suspPushoutEquiv A : CubicalEquiv (pushoutSusp A) (cubicalSusp A)`
   and `pushoutS2EquivS2 : CubicalEquiv (pushoutSusp cubicalS1.fam) cubicalS2` ($\Sigma S^1 \simeq S^2$),
   exercising both round-trip identities and strict β-rules in both directions.
-/

noncomputable section

open CategoryTheory Opposite
open Cubical

namespace CubicalPushoutTest

/-- Map `pushoutSusp A → cubicalSusp A` via `cubicalPushoutRec` sending
    `inl ⋆ ↦ north`, `inr ⋆ ↦ south`, `glue a t ↦ merid a t`. -/
def pushoutSuspToSusp (A : HSFam.{0} CubeCat.zero) {J : CubeCat} (h : J ⟶ CubeCat.zero)
    (x : (pushoutSusp A).fam.fiber (h ≫ CubeCat.toZero CubeCat.zero)) :
    (cubicalSusp A).fam.fiber h :=
  cubicalPushoutRec (f := toUnitFamMap A) (g := toUnitFamMap A) (cubicalSusp A)
    (fun h' _ => cubicalSuspNorth (A := A) (f := h'))
    (fun σ h' _ => cubicalSuspNorth_restr (A := A) σ h')
    (fun h' _ => cubicalSuspSouth (A := A) (f := h'))
    (fun σ h' _ => cubicalSuspSouth_restr (A := A) σ h')
    (fun {L} h' a =>
      ⟨cubicalSuspMerid (A := A) (f := CubeCat.wk L ≫ h')
          (cast (congrArg A.fiber (cubeCat_toZero_eq _ _)) (A.restr (CubeCat.wk L) (CubeCat.toZero L) a))
          (CubeCat.snd L CubeCat.one 0),
        ⟨by
          rw [cubicalSuspMerid_restr]
          have h0 : FreeDM.subst (CubeCat.face0 L) (CubeCat.snd L CubeCat.one 0) = FreeDM.bot :=
            congrFun (CubeCat.pair_snd (𝟙 L) (CubeCat.toZero L ≫ CubeCat.i0)) 0
          rw [h0, cubicalSuspMerid_bot]
          have hc : ∀ (u₁ u₂ : L ⟶ CubeCat.zero), u₁ = u₂ →
              HEq (cubicalSuspNorth (A := A) (f := u₁)) (cubicalSuspNorth (A := A) (f := u₂)) := by
            rintro _ _ rfl; rfl
          exact hc _ _ (cubeCat_toZero_eq _ _),
        by
          rw [cubicalSuspMerid_restr]
          have h1 : FreeDM.subst (CubeCat.face1 L) (CubeCat.snd L CubeCat.one 0) = FreeDM.top :=
            congrFun (CubeCat.pair_snd (𝟙 L) (CubeCat.toZero L ≫ CubeCat.i1)) 0
          rw [h1, cubicalSuspMerid_top]
          have hc : ∀ (u₁ u₂ : L ⟶ CubeCat.zero), u₁ = u₂ →
              HEq (cubicalSuspSouth (A := A) (f := u₁)) (cubicalSuspSouth (A := A) (f := u₂)) := by
            rintro _ _ rfl; rfl
          exact hc _ _ (cubeCat_toZero_eq _ _)⟩⟩)
    (fun {M L} σ h' a => by
      rw [cubicalSuspMerid_restr]
      have hsnd : FreeDM.subst (cubeLift σ) (CubeCat.snd L CubeCat.one 0) = CubeCat.snd M CubeCat.one 0 :=
        congrFun (CubeCat.pair_snd (CubeCat.wk M ≫ σ) (CubeCat.snd M CubeCat.one)) 0
      rw [hsnd]
      apply eq_of_heq
      refine (?_ : HEq _ _).trans (cast_heq _ _).symm
      have ha_eq : cast (congrArg A.fiber (cubeCat_toZero_eq _ (CubeCat.toZero (CubeCat.prod M CubeCat.one))))
          (A.restr (cubeLift σ) (CubeCat.toZero (CubeCat.prod L CubeCat.one))
            (cast (congrArg A.fiber (cubeCat_toZero_eq _ (CubeCat.toZero (CubeCat.prod L CubeCat.one))))
              (A.restr (CubeCat.wk L) (CubeCat.toZero L) a))) =
          cast (congrArg A.fiber (cubeCat_toZero_eq _ (CubeCat.toZero (CubeCat.prod M CubeCat.one))))
            (A.restr (CubeCat.wk M) (CubeCat.toZero M)
              (cast (congrArg A.fiber (cubeCat_toZero_eq _ (CubeCat.toZero M)))
                (A.restr σ (CubeCat.toZero L) a))) := by
        apply eq_of_heq
        have hcast1 : ∀ (u₁ u₂ : CubeCat.prod L CubeCat.one ⟶ CubeCat.zero) (_ : u₁ = u₂) (y : A.fiber u₁),
            HEq (A.restr (cubeLift σ) u₂ (cast (congrArg A.fiber ‹u₁ = u₂›) y))
                (A.restr (cubeLift σ) u₁ y) := by rintro _ _ rfl _; rfl
        have hcast2 : ∀ (u₁ u₂ : M ⟶ CubeCat.zero) (_ : u₁ = u₂) (y : A.fiber u₁),
            HEq (A.restr (CubeCat.wk M) u₂ (cast (congrArg A.fiber ‹u₁ = u₂›) y))
                (A.restr (CubeCat.wk M) u₁ y) := by rintro _ _ rfl _; rfl
        refine (cast_heq _ _).trans ?_
        refine (hcast1 _ _ (cubeCat_toZero_eq _ _) _).trans ?_
        rw [← A.restr_comp]
        refine (A.restr_heq_of_eq (cubeLift_wk σ) (CubeCat.toZero L) a).trans ?_
        rw [A.restr_comp]
        exact (hcast2 _ _ (cubeCat_toZero_eq _ _) _).symm.trans (cast_heq _ _).symm
      have hm : ∀ (u₁ u₂ : CubeCat.prod M CubeCat.one ⟶ CubeCat.zero) (_ : u₁ = u₂)
          (a₁ a₂ : A.fiber (CubeCat.toZero (CubeCat.prod M CubeCat.one))) (_ : a₁ = a₂),
          HEq (cubicalSuspMerid (A := A) (f := u₁) a₁ (CubeCat.snd M CubeCat.one 0))
              (cubicalSuspMerid (A := A) (f := u₂) a₂ (CubeCat.snd M CubeCat.one 0)) := by
        rintro _ _ rfl _ _ rfl; rfl
      exact hm _ _ (by rw [← Category.assoc, cubeLift_wk, Category.assoc]) _ _ ha_eq)
    h x

theorem pushoutSuspToSusp_inl (A : HSFam.{0} CubeCat.zero) {J : CubeCat} (h : J ⟶ CubeCat.zero) :
    pushoutSuspToSusp A h (cubicalPushoutInl PUnit.unit) = cubicalSuspNorth (A := A) (f := h) :=
  cubicalPushoutRec_inl (f := toUnitFamMap A) (g := toUnitFamMap A) (cubicalSusp A) _ _ _ _ _ _ h PUnit.unit

theorem pushoutSuspToSusp_inr (A : HSFam.{0} CubeCat.zero) {J : CubeCat} (h : J ⟶ CubeCat.zero) :
    pushoutSuspToSusp A h (cubicalPushoutInr PUnit.unit) = cubicalSuspSouth (A := A) (f := h) :=
  cubicalPushoutRec_inr (f := toUnitFamMap A) (g := toUnitFamMap A) (cubicalSusp A) _ _ _ _ _ _ h PUnit.unit

theorem pushoutSuspToSusp_glue (A : HSFam.{0} CubeCat.zero) {J : CubeCat} (h : J ⟶ CubeCat.zero)
    (a : A.fiber (CubeCat.toZero J)) (t : FreeDM J.dim) :
    HEq (pushoutSuspToSusp A h (cubicalPushoutGlue (f := toUnitFamMap A) (g := toUnitFamMap A) a t))
      ((cubicalSusp A).fam.restr (CubeCat.pair (𝟙 J) (dmToOne t)) (CubeCat.wk J ≫ h)
        (cubicalSuspMerid (A := A) (f := CubeCat.wk J ≫ h)
          (cast (congrArg A.fiber (cubeCat_toZero_eq _ _)) (A.restr (CubeCat.wk J) (CubeCat.toZero J) a))
          (CubeCat.snd J CubeCat.one 0))) :=
  cubicalPushoutRec_glue (f := toUnitFamMap A) (g := toUnitFamMap A) (cubicalSusp A) _ _ _ _ _ _ h a t

/-- Concrete instantiation: `pushoutSusp cubicalS1.fam → cubicalS2` maps poles strictly! -/
theorem pushoutS2_poles :
    pushoutSuspToSusp cubicalS1.fam (𝟙 CubeCat.zero) (cubicalPushoutInl PUnit.unit) = cubicalS2North ∧
    pushoutSuspToSusp cubicalS1.fam (𝟙 CubeCat.zero) (cubicalPushoutInr PUnit.unit) = cubicalS2South :=
  ⟨pushoutSuspToSusp_inl cubicalS1.fam (𝟙 CubeCat.zero),
   pushoutSuspToSusp_inr cubicalS1.fam (𝟙 CubeCat.zero)⟩

/-- Full M4.9 cubical equivalence witness `pushoutSusp cubicalS1.fam ≃ cubicalS2` ($\Sigma S^1 \simeq S^2$). -/
def pushoutS2Equiv : CubicalEquiv (pushoutSusp cubicalS1.fam) cubicalS2 :=
  pushoutS2EquivS2

/-- Round-trip witnesses for `pushoutSusp cubicalS1.fam ≃ cubicalS2` at any cube `J`. -/
theorem pushoutS2_roundtrip {J : CubeCat} (f : J ⟶ CubeCat.zero)
    (x : (pushoutSusp cubicalS1.fam).fam.fiber f) (y : cubicalS2.fam.fiber f) :
    (suspToPushoutSuspFam cubicalS1.fam).map f ((pushoutS2Equiv.toMap).map f x) = x ∧
    (pushoutS2Equiv.toMap).map f ((suspToPushoutSuspFam cubicalS1.fam).map f y) = y :=
  ⟨suspToPushoutSusp_pushoutSuspToSusp cubicalS1.fam f x,
   pushoutSuspToSusp_suspToPushoutSusp cubicalS1.fam f y⟩

/-- Strict β-rules in both directions for `pushoutSusp cubicalS1.fam ≃ cubicalS2` at any cube `J`. -/
theorem pushoutS2_beta_both_dirs {J : CubeCat} (f : J ⟶ CubeCat.zero)
    (a : cubicalS1.fam.fiber (CubeCat.toZero J)) (t : FreeDM J.dim) :
    ((pushoutS2Equiv.toMap).map f (cubicalPushoutInl PUnit.unit) = cubicalS2North ∧
     (pushoutS2Equiv.toMap).map f (cubicalPushoutInr PUnit.unit) = cubicalS2South ∧
     (pushoutS2Equiv.toMap).map f (cubicalPushoutGlue (f := toUnitFamMap cubicalS1.fam) (g := toUnitFamMap cubicalS1.fam) a t) =
       cubicalSuspMerid (A := cubicalS1.fam) (f := f) a t) ∧
    ((suspToPushoutSuspFam cubicalS1.fam).map f cubicalS2North = cubicalPushoutInl PUnit.unit ∧
     (suspToPushoutSuspFam cubicalS1.fam).map f cubicalS2South = cubicalPushoutInr PUnit.unit ∧
     (suspToPushoutSuspFam cubicalS1.fam).map f (cubicalSuspMerid (A := cubicalS1.fam) (f := f) a t) =
       cubicalPushoutGlue (f := toUnitFamMap cubicalS1.fam) (g := toUnitFamMap cubicalS1.fam) a t) :=
  ⟨⟨pushoutSuspToSuspFam_inl cubicalS1.fam f,
    pushoutSuspToSuspFam_inr cubicalS1.fam f,
    pushoutSuspToSuspFam_glue cubicalS1.fam f a t⟩,
   ⟨suspToPushoutSuspFam_north cubicalS1.fam f,
    suspToPushoutSuspFam_south cubicalS1.fam f,
    suspToPushoutSuspFam_merid cubicalS1.fam f a t⟩⟩

end CubicalPushoutTest

end
