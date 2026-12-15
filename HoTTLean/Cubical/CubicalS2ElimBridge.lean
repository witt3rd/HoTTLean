module

public import HoTTLean.Cubical.CubicalS2ElimWitness
public import HoTTLean.Cubical.CubicalS1ElimBridge

/-!
# Syntactic Bridges for Cubical `S²` Eliminators & 3-Sphere `S³` in `cubicalUHomSeq`

Provides closed `SynthLean.Expr` definitions and `Interpretation.ofType` bridges in
`Cubical.cubicalUHomSeq` for:
1. **`S2.rec₀`**, **`S2.rec₀_north`**, **`S2.rec₀_south`** (level 0),
2. **`S2.rec₁`**, **`S2.rec₁_north`**, **`S2.rec₁_south`** (level 1 — enabling `Hopf : S2 → Type 0`),
3. **3-Sphere `S³` HIT**: `S3`, `S3.north`, `S3.south`, `S3.merid : S2 → Identity S3 S3.north S3.south`.

Zero `sorry`, zero custom axioms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Model Model.UnstructuredUniverse

namespace Cubical

@[expose] public section

set_option backward.isDefEq.respectTransparency true

/-! ## 1. Syntactic Expressions for `S²` Eliminators & `S³` -/

/-- Closed `SynthLean.Expr` for `S2.rec_v`:
    `(B : Type v) → (n s : B) → (S1 → Identity B n s) → S2 → B`. -/
def cubicalS2RecExpr {χ : Type*} (v : Nat) (cS1 cS2 : χ) : SynthLean.Expr χ :=
  let eS1 : SynthLean.Expr χ := .el (.ax cS1 (.univ 0))
  let eS2 : SynthLean.Expr χ := .el (.ax cS2 (.univ 0))
  .pi (v + 1) v (.univ v)
    (.pi v v (.el (.bvar 0))
      (.pi v v (.el (.bvar 1))
        (.pi v v (.pi 0 v eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
          (.pi 0 v eS2 (.el (.bvar 4))))))

/-- Closed `SynthLean.Expr` for `S2.rec_v_north`:
    `(B : Type v) → (n s : B) → (m : S1 → Identity B n s) → Identity B (S2.rec_v B n s m S2.north) n`. -/
def cubicalS2RecNorthExpr {χ : Type*} (v : Nat) (cS1 cS2 cNorth cRec : χ) : SynthLean.Expr χ :=
  let eS1 : SynthLean.Expr χ := .el (.ax cS1 (.univ 0))
  let eS2 : SynthLean.Expr χ := .el (.ax cS2 (.univ 0))
  let eRec : SynthLean.Expr χ := .ax cRec (cubicalS2RecExpr v cS1 cS2)
  let eT1 : SynthLean.Expr χ :=
    .pi v v (.el (.bvar 0))
      (.pi v v (.el (.bvar 1))
        (.pi v v (.pi 0 v eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
          (.pi 0 v eS2 (.el (.bvar 4)))))
  let eT2 : SynthLean.Expr χ :=
    .pi v v (.el (.bvar 1))
      (.pi v v (.pi 0 v eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
        (.pi 0 v eS2 (.el (.bvar 4))))
  let eT3 : SynthLean.Expr χ :=
    .pi v v (.pi 0 v eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
      (.pi 0 v eS2 (.el (.bvar 4)))
  let ePi4 : SynthLean.Expr χ := .pi 0 v eS2 (.el (.bvar 4))
  let rApp1 : SynthLean.Expr χ :=
    .app (v + 1) (eT1.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (eRec.subst SynthLean.Expr.wk) (.bvar 0)
  let rApp2 : SynthLean.Expr χ :=
    .app v (eT2.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (rApp1.subst SynthLean.Expr.wk) (.bvar 0)
  let rApp3 : SynthLean.Expr χ :=
    .app v (eT3.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (rApp2.subst SynthLean.Expr.wk) (.bvar 0)
  let rApp4 : SynthLean.Expr χ :=
    .app v (ePi4.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (rApp3.subst SynthLean.Expr.wk) (.bvar 0)
  let rAtNorth : SynthLean.Expr χ :=
    .app 0 (.el (.bvar 4)) rApp4 (.ax cNorth eS2)
  .pi (v + 1) v (.univ v)
    (.pi v v (.el (.bvar 0))
      (.pi v v (.el (.bvar 1))
        (.pi v v (.pi 0 v eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
          (.Id (.el (.bvar 3)) rAtNorth (.bvar 2)))))

/-- Closed `SynthLean.Expr` for `S2.rec_v_south`:
    `(B : Type v) → (n s : B) → (m : S1 → Identity B n s) → Identity B (S2.rec_v B n s m S2.south) s`. -/
def cubicalS2RecSouthExpr {χ : Type*} (v : Nat) (cS1 cS2 cSouth cRec : χ) : SynthLean.Expr χ :=
  let eS1 : SynthLean.Expr χ := .el (.ax cS1 (.univ 0))
  let eS2 : SynthLean.Expr χ := .el (.ax cS2 (.univ 0))
  let eRec : SynthLean.Expr χ := .ax cRec (cubicalS2RecExpr v cS1 cS2)
  let eT1 : SynthLean.Expr χ :=
    .pi v v (.el (.bvar 0))
      (.pi v v (.el (.bvar 1))
        (.pi v v (.pi 0 v eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
          (.pi 0 v eS2 (.el (.bvar 4)))))
  let eT2 : SynthLean.Expr χ :=
    .pi v v (.el (.bvar 1))
      (.pi v v (.pi 0 v eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
        (.pi 0 v eS2 (.el (.bvar 4))))
  let eT3 : SynthLean.Expr χ :=
    .pi v v (.pi 0 v eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
      (.pi 0 v eS2 (.el (.bvar 4)))
  let ePi4 : SynthLean.Expr χ := .pi 0 v eS2 (.el (.bvar 4))
  let rApp1 : SynthLean.Expr χ :=
    .app (v + 1) (eT1.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (eRec.subst SynthLean.Expr.wk) (.bvar 0)
  let rApp2 : SynthLean.Expr χ :=
    .app v (eT2.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (rApp1.subst SynthLean.Expr.wk) (.bvar 0)
  let rApp3 : SynthLean.Expr χ :=
    .app v (eT3.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (rApp2.subst SynthLean.Expr.wk) (.bvar 0)
  let rApp4 : SynthLean.Expr χ :=
    .app v (ePi4.subst (SynthLean.Expr.up SynthLean.Expr.wk))
      (rApp3.subst SynthLean.Expr.wk) (.bvar 0)
  let rAtSouth : SynthLean.Expr χ :=
    .app 0 (.el (.bvar 4)) rApp4 (.ax cSouth eS2)
  .pi (v + 1) v (.univ v)
    (.pi v v (.el (.bvar 0))
      (.pi v v (.el (.bvar 1))
        (.pi v v (.pi 0 v eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
          (.Id (.el (.bvar 3)) rAtSouth (.bvar 1)))))

def cubicalS3Expr (χ : Type*) : SynthLean.Expr χ := .univ 0

def cubicalS3PoleExpr {χ : Type*} (cS3 : χ) : SynthLean.Expr χ :=
  .el (.ax cS3 (.univ 0))

def cubicalS3MeridExpr {χ : Type*} (cS2 cS3 cNorth cSouth : χ) : SynthLean.Expr χ :=
  let s3Ty : SynthLean.Expr χ := .el (.ax cS3 (.univ 0))
  .pi 0 0 (.el (.ax cS2 (.univ 0)))
    (.Id s3Ty (.ax cNorth s3Ty) (.ax cSouth s3Ty))

/-! ## 2. `Interpretation.ofType` Bridges for `S2.rec₀`, `S2.rec₀_north`, `S2.rec₀_south` -/

section S2Bridges

private lemma s2b_ax {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {l : Nat} (hl : l < cubicalUHomSeq.length + 1)
    {c : χ} {A : SynthLean.Expr χ} {sc : cubicalUHomSeq.nilCObj.1 ⟶ cubicalUHomSeq[l].Tm}
    (hc : I.ax c l hl = some sc) :
    ChosenTerminal.isTerminal.from Γ.1 ≫ sc ∈ I.ofTerm Γ l (.ax c A) hl := by
  simp [Interpretation.ofTerm, hc]

private lemma s2b_el_wk {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {l : Nat} (hl : l < cubicalUHomSeq.length)
    {Γ : cubicalUHomSeq.CObj} {A : Γ.1 ⟶ cubicalUHomSeq[l].Ty}
    {v : Γ.1 ⟶ cubicalUHomSeq[l + 1].Tm} {hv : v ≫ cubicalUHomSeq[l + 1].tp = (cubicalUHomSeq.homSucc l hl).wkU _}
    {i : Nat} (hvm : v ∈ I.ofTerm Γ (l + 1) (.bvar i) (Nat.succ_lt_succ hl))
    (hA : A = cubicalUHomSeq.el (i := l) hl v hv) :
    A ∈ I.ofType Γ l (.el (.bvar i)) (Nat.lt_succ_of_lt hl) :=
  I.mem_ofType_el.2 ⟨hl, v, hvm, hv, hA⟩

theorem cubicalS2Rec₀_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cS2 : χ}
    (hS1 : I.ax cS1 1 s2cub1 = some cubicalS1Code)
    (hS2 : I.ax cS2 1 s2cub1 = some cubicalS2Code) :
    CubicalS2RecCtx.T₀₀ ∈ I.ofType cubicalUHomSeq.nilCObj 1 (cubicalS2RecExpr 0 cS1 cS2) s2cub1 := by
  open CubicalS2RecCtx in
  have hU₀ : U₀ ∈ I.ofType Γ₀ 1 (.univ 0) s2cub1 := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvB₁ : vB₁₀ ∈ I.ofTerm Γ₁₀ 1 (.bvar 0) s2cub1 := s1e_bvar_zero I s2cub1 U₀
  have hB₁ : B₁₀ ∈ I.ofType Γ₁₀ 0 (.el (.bvar 0)) s2cub0 := s2b_el_wk I s2cub0s hvB₁ rfl
  have hvB₂ : d₂₀ ≫ vB₁₀ ∈ I.ofTerm Γ₂₀ 1 (.bvar 1) s2cub1 := s1e_bvar_succ I s2cub0 s2cub1 B₁₀ hvB₁
  have htp₂ : (d₂₀ ≫ vB₁₀) ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0 s2cub0s).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₂₀ ≫ ·) vB₁₀_tp).trans ((cubicalUHomSeq.homSucc 0 s2cub0s).comp_wkU _))
  have hB₂ : B₂₀ ∈ I.ofType Γ₂₀ 0 (.el (.bvar 1)) s2cub0 :=
    s2b_el_wk I s2cub0s (hv := htp₂) hvB₂ (cubicalUHomSeq.comp_el (i := 0) s2cub0s d₂₀ vB₁₀ vB₁₀_tp)
  have hn₂ : n₂₀ ∈ I.ofTerm Γ₂₀ 0 (.bvar 0) s2cub0 := s1e_bvar_zero I s2cub0 B₁₀
  have hvB₃ : d₃₀ ≫ d₂₀ ≫ vB₁₀ ∈ I.ofTerm Γ₃₀ 1 (.bvar 2) s2cub1 := s1e_bvar_succ I s2cub0 s2cub1 B₂₀ hvB₂
  have htp₃ : (d₃₀ ≫ d₂₀ ≫ vB₁₀) ≫ cubicalUHomSeq[1].tp = (cubicalUHomSeq.homSucc 0 s2cub0s).wkU _ :=
    (Category.assoc _ _ _).trans ((congrArg (d₃₀ ≫ ·) htp₂).trans ((cubicalUHomSeq.homSucc 0 s2cub0s).comp_wkU _))
  have hB₃ : B₃₀ ∈ I.ofType Γ₃₀ 0 (.el (.bvar 2)) s2cub0 :=
    s2b_el_wk I s2cub0s (hv := htp₃) hvB₃ (by
      dsimp only [B₃₀, B₂₀, B₁₀]
      rw [← cubicalUHomSeq.comp_el (i := 0) s2cub0s d₃₀ _ htp₂,
          ← cubicalUHomSeq.comp_el (i := 0) s2cub0s d₂₀ vB₁₀ vB₁₀_tp])
  have hn₃ : n₃₀ ∈ I.ofTerm Γ₃₀ 0 (.bvar 1) s2cub0 := s1e_bvar_succ I s2cub0 s2cub0 B₂₀ hn₂
  have hs₃ : s₃₀ ∈ I.ofTerm Γ₃₀ 0 (.bvar 0) s2cub0 := s1e_bvar_zero I s2cub0 B₂₀
  have hId₃ : Id₃₀ ∈ I.ofType Γ₃₀ 0 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0)) s2cub0 :=
    I.mem_ofType_Id.2 ⟨B₃₀, hB₃, n₃₀, hn₃, s₃₀, hs₃, n₃₀_tp, s₃₀_tp, rfl⟩
  have hId₃S1 : Id₃₀S1 ∈ I.ofType Γ₃₀S1 0 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)) s2cub0 :=
    I.mem_ofType_wk s2cub0 hId₃
  have hM₃ : MeridTy₃₀ ∈ I.ofType Γ₃₀ 0 (.pi 0 0 (.el (.ax cS1 (.univ 0))) (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1))) s2cub0 :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₃₀, cubicalS1_mem_ofType I hS1, Id₃₀S1, hId₃S1, rfl⟩
  have hB₄ : B₄₀ ∈ I.ofType Γ₄₀ 0 (.el (.bvar 3)) s2cub0 := I.mem_ofType_wk s2cub0 hB₃
  have hB₄S2 : B₄₀S2 ∈ I.ofType Γ₄₀S2 0 (.el (.bvar 4)) s2cub0 := I.mem_ofType_wk s2cub0 hB₄
  have hPi₄ : PiS2_₄₀ ∈ I.ofType Γ₄₀ 0 (.pi 0 0 (.el (.ax cS2 (.univ 0))) (.el (.bvar 4))) s2cub0 :=
    I.mem_ofType_pi.2 ⟨rfl, S2_₄₀, cubicalS2_mem_ofType I hS2, B₄₀S2, hB₄S2, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, U₀, hU₀, T₁₀, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₁₀, hB₁, T₂₀, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₂₀, hB₂, T₃₀, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, MeridTy₃₀, hM₃, PiS2_₄₀, hPi₄, rfl⟩

private lemma cubicalS2Rec₀_applied_mem_ofTerm {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cS2 cRec0 : χ}
    (hS1 : I.ax cS1 1 s2cub1 = some cubicalS1Code)
    (hS2 : I.ax cS2 1 s2cub1 = some cubicalS2Code)
    (hRec0 : I.ax cRec0 1 s2cub1 = some CubicalS2RecCtx.rec₀Witness) :
    let eS1 : SynthLean.Expr χ := .el (.ax cS1 (.univ 0))
    let eS2 : SynthLean.Expr χ := .el (.ax cS2 (.univ 0))
    let eRec : SynthLean.Expr χ := .ax cRec0 (cubicalS2RecExpr 0 cS1 cS2)
    let eT1 : SynthLean.Expr χ :=
      .pi 0 0 (.el (.bvar 0))
        (.pi 0 0 (.el (.bvar 1))
          (.pi 0 0 (.pi 0 0 eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
            (.pi 0 0 eS2 (.el (.bvar 4)))))
    let eT2 : SynthLean.Expr χ :=
      .pi 0 0 (.el (.bvar 1))
        (.pi 0 0 (.pi 0 0 eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
          (.pi 0 0 eS2 (.el (.bvar 4))))
    let eT3 : SynthLean.Expr χ :=
      .pi 0 0 (.pi 0 0 eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
        (.pi 0 0 eS2 (.el (.bvar 4)))
    let ePi4 : SynthLean.Expr χ := .pi 0 0 eS2 (.el (.bvar 4))
    let rApp1 : SynthLean.Expr χ :=
      .app 1 (eT1.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (eRec.subst SynthLean.Expr.wk) (.bvar 0)
    let rApp2 : SynthLean.Expr χ :=
      .app 0 (eT2.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (rApp1.subst SynthLean.Expr.wk) (.bvar 0)
    let rApp3 : SynthLean.Expr χ :=
      .app 0 (eT3.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (rApp2.subst SynthLean.Expr.wk) (.bvar 0)
    let rApp4 : SynthLean.Expr χ :=
      .app 0 (ePi4.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (rApp3.subst SynthLean.Expr.wk) (.bvar 0)
    CubicalS2RecCtx.rec₀Fn₄ ∈ I.ofTerm CubicalS2RecCtx.Γ₄₀ 0 rApp4 s2cub0 := by
  open CubicalS2RecCtx in
  have hU₀ : U₀ ∈ I.ofType Γ₀ 1 (.univ 0) s2cub1 := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvB₁ : vB₁₀ ∈ I.ofTerm Γ₁₀ 1 (.bvar 0) s2cub1 := s1e_bvar_zero I s2cub1 U₀
  have hB₁ : B₁₀ ∈ I.ofType Γ₁₀ 0 (.el (.bvar 0)) s2cub0 := s2b_el_wk I s2cub0s hvB₁ rfl
  have hB₂ : B₂₀ ∈ I.ofType Γ₂₀ 0 (.el (.bvar 1)) s2cub0 := I.mem_ofType_wk s2cub0 hB₁
  have hn₂ : n₂₀ ∈ I.ofTerm Γ₂₀ 0 (.bvar 0) s2cub0 := s1e_bvar_zero I s2cub0 B₁₀
  have hB₃ : B₃₀ ∈ I.ofType Γ₃₀ 0 (.el (.bvar 2)) s2cub0 := I.mem_ofType_wk s2cub0 hB₂
  have hn₃ : n₃₀ ∈ I.ofTerm Γ₃₀ 0 (.bvar 1) s2cub0 := s1e_bvar_succ I s2cub0 s2cub0 B₂₀ hn₂
  have hs₃ : s₃₀ ∈ I.ofTerm Γ₃₀ 0 (.bvar 0) s2cub0 := s1e_bvar_zero I s2cub0 B₂₀
  have hId₃ : Id₃₀ ∈ I.ofType Γ₃₀ 0 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0)) s2cub0 :=
    I.mem_ofType_Id.2 ⟨B₃₀, hB₃, n₃₀, hn₃, s₃₀, hs₃, n₃₀_tp, s₃₀_tp, rfl⟩
  have hId₃S1 : Id₃₀S1 ∈ I.ofType Γ₃₀S1 0 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)) s2cub0 :=
    I.mem_ofType_wk s2cub0 hId₃
  have hM₃ : MeridTy₃₀ ∈ I.ofType Γ₃₀ 0 (.pi 0 0 (.el (.ax cS1 (.univ 0))) (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1))) s2cub0 :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₃₀, cubicalS1_mem_ofType I hS1, Id₃₀S1, hId₃S1, rfl⟩
  have hB₄ : B₄₀ ∈ I.ofType Γ₄₀ 0 (.el (.bvar 3)) s2cub0 := I.mem_ofType_wk s2cub0 hB₃
  have hB₄S2 : B₄₀S2 ∈ I.ofType Γ₄₀S2 0 (.el (.bvar 4)) s2cub0 := I.mem_ofType_wk s2cub0 hB₄
  have hPi₄ : PiS2_₄₀ ∈ I.ofType Γ₄₀ 0 (.pi 0 0 (.el (.ax cS2 (.univ 0))) (.el (.bvar 4))) s2cub0 :=
    I.mem_ofType_pi.2 ⟨rfl, S2_₄₀, cubicalS2_mem_ofType I hS2, B₄₀S2, hB₄S2, rfl⟩
  have hT₃ : T₃₀ ∈ I.ofType Γ₃₀ 0 _ s2cub0 := I.mem_ofType_pi.2 ⟨rfl, MeridTy₃₀, hM₃, PiS2_₄₀, hPi₄, rfl⟩
  have hT₂ : T₂₀ ∈ I.ofType Γ₂₀ 0 _ s2cub0 := I.mem_ofType_pi.2 ⟨rfl, B₂₀, hB₂, T₃₀, hT₃, rfl⟩
  have hT₁ : T₁₀ ∈ I.ofType Γ₁₀ 0 _ s2cub0 := I.mem_ofType_pi.2 ⟨rfl, B₁₀, hB₁, T₂₀, hT₂, rfl⟩
  have hrec0 : rec₀Witness ∈ I.ofTerm Γ₀ 1 (.ax cRec0 (cubicalS2RecExpr 0 cS1 cS2)) s2cub1 := by
    have h := s2b_ax I (Γ := Γ₀) (A := cubicalS2RecExpr 0 cS1 cS2) s2cub1 hRec0
    have hid : ChosenTerminal.isTerminal.from Γ₀.1 = 𝟙 _ := ChosenTerminal.isTerminal.hom_ext _ _
    exact ((congrArg (· ≫ rec₀Witness) hid).trans (Category.id_comp _)) ▸ h
  let f₃ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam PiS2_₄₀ rec₀Fn₄ rec₀Fn₄_tp
  have hf₃_tp : f₃ ≫ cubicalUHomSeq[0].tp = T₃₀ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _
  let f₂ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam T₃₀ f₃ hf₃_tp
  have hf₂_tp : f₂ ≫ cubicalUHomSeq[0].tp = T₂₀ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _
  let f₁ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam T₂₀ f₂ hf₂_tp
  have hf₁_tp : f₁ ≫ cubicalUHomSeq[0].tp = T₁₀ := (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).lam_tp _ _ _
  have h1 : f₁ ∈ I.ofTerm Γ₁₀ 0 _ s2cub0 :=
    ((cubicalUHomSeq.polyPi 1 0 s2cub1 s2cub0).unLam_lam T₁₀ f₁ hf₁_tp) ▸
      s1e_unLam_mem_ofTerm_app I s2cub1 s2cub0 rec₀Witness_tp hrec0 hT₁
  have h2 : f₂ ∈ I.ofTerm Γ₂₀ 0 _ s2cub0 :=
    ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).unLam_lam T₂₀ f₂ hf₂_tp) ▸
      s1e_unLam_mem_ofTerm_app I s2cub0 s2cub0 hf₁_tp h1 hT₂
  have h3 : f₃ ∈ I.ofTerm Γ₃₀ 0 _ s2cub0 :=
    ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).unLam_lam T₃₀ f₃ hf₃_tp) ▸
      s1e_unLam_mem_ofTerm_app I s2cub0 s2cub0 hf₂_tp h2 hT₃
  exact ((cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).unLam_lam PiS2_₄₀ rec₀Fn₄ rec₀Fn₄_tp) ▸
    s1e_unLam_mem_ofTerm_app I s2cub0 s2cub0 hf₃_tp h3 hPi₄

theorem cubicalS2Rec₀North_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cS2 cNorth cRec0 : χ}
    (hS1 : I.ax cS1 1 s2cub1 = some cubicalS1Code)
    (hS2 : I.ax cS2 1 s2cub1 = some cubicalS2Code)
    (hNorth : I.ax cNorth 0 s2cub0 = some cubicalS2NorthWitness)
    (hRec0 : I.ax cRec0 1 s2cub1 = some CubicalS2RecCtx.rec₀Witness) :
    CubicalS2RecCtx.NorthT₀₀ ∈
      I.ofType cubicalUHomSeq.nilCObj 1 (cubicalS2RecNorthExpr 0 cS1 cS2 cNorth cRec0) s2cub1 := by
  open CubicalS2RecCtx in
  have hU₀ : U₀ ∈ I.ofType Γ₀ 1 (.univ 0) s2cub1 := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvB₁ : vB₁₀ ∈ I.ofTerm Γ₁₀ 1 (.bvar 0) s2cub1 := s1e_bvar_zero I s2cub1 U₀
  have hB₁ : B₁₀ ∈ I.ofType Γ₁₀ 0 (.el (.bvar 0)) s2cub0 := s2b_el_wk I s2cub0s hvB₁ rfl
  have hB₂ : B₂₀ ∈ I.ofType Γ₂₀ 0 (.el (.bvar 1)) s2cub0 := I.mem_ofType_wk s2cub0 hB₁
  have hn₂ : n₂₀ ∈ I.ofTerm Γ₂₀ 0 (.bvar 0) s2cub0 := s1e_bvar_zero I s2cub0 B₁₀
  have hB₃ : B₃₀ ∈ I.ofType Γ₃₀ 0 (.el (.bvar 2)) s2cub0 := I.mem_ofType_wk s2cub0 hB₂
  have hn₃ : n₃₀ ∈ I.ofTerm Γ₃₀ 0 (.bvar 1) s2cub0 := s1e_bvar_succ I s2cub0 s2cub0 B₂₀ hn₂
  have hs₃ : s₃₀ ∈ I.ofTerm Γ₃₀ 0 (.bvar 0) s2cub0 := s1e_bvar_zero I s2cub0 B₂₀
  have hId₃ : Id₃₀ ∈ I.ofType Γ₃₀ 0 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0)) s2cub0 :=
    I.mem_ofType_Id.2 ⟨B₃₀, hB₃, n₃₀, hn₃, s₃₀, hs₃, n₃₀_tp, s₃₀_tp, rfl⟩
  have hId₃S1 : Id₃₀S1 ∈ I.ofType Γ₃₀S1 0 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)) s2cub0 :=
    I.mem_ofType_wk s2cub0 hId₃
  have hM₃ : MeridTy₃₀ ∈ I.ofType Γ₃₀ 0 (.pi 0 0 (.el (.ax cS1 (.univ 0))) (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1))) s2cub0 :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₃₀, cubicalS1_mem_ofType I hS1, Id₃₀S1, hId₃S1, rfl⟩
  have hB₄ : B₄₀ ∈ I.ofType Γ₄₀ 0 (.el (.bvar 3)) s2cub0 := I.mem_ofType_wk s2cub0 hB₃
  have hn₄ : n₄₀ ∈ I.ofTerm Γ₄₀ 0 (.bvar 2) s2cub0 := s1e_bvar_succ I s2cub0 s2cub0 MeridTy₃₀ hn₃
  have hB₄S2 : B₄₀S2 ∈ I.ofType Γ₄₀S2 0 (.el (.bvar 4)) s2cub0 := I.mem_ofType_wk s2cub0 hB₄
  have hfn₄ := cubicalS2Rec₀_applied_mem_ofTerm I hS1 hS2 hRec0
  have hNorth₄ : cubicalS2NorthTm Γ₄₀.1 ∈ I.ofTerm Γ₄₀ 0 (.ax cNorth (.el (.ax cS2 (.univ 0)))) s2cub0 := by
    have h := s2b_ax I (Γ := Γ₄₀) (A := .el (.ax cS2 (.univ 0))) s2cub0 hNorth
    exact cubicalS2NorthTm_comp (ChosenTerminal.isTerminal.from Γ₄₀.1) ▸ h
  have hAtNorth : rec₀AtNorth ∈ I.ofTerm Γ₄₀ 0 _ s2cub0 :=
    I.mem_ofTerm_app.2 ⟨s2cub0, rec₀Fn₄, hfn₄, cubicalS2NorthTm Γ₄₀.1, hNorth₄, S2_₄₀,
      cubicalS2NorthTm_tp Γ₄₀.1, B₄₀S2, hB₄S2, rec₀Fn₄_tp, rfl⟩
  have hIdNorth : NorthId₄₀ ∈ I.ofType Γ₄₀ 0 _ s2cub0 :=
    I.mem_ofType_Id.2 ⟨B₄₀, hB₄, rec₀AtNorth, hAtNorth, n₄₀, hn₄, rec₀AtNorth_tp, n₄₀_tp, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, U₀, hU₀, NorthT₁₀, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₁₀, hB₁, NorthT₂₀, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₂₀, hB₂, NorthT₃₀, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, MeridTy₃₀, hM₃, NorthId₄₀, hIdNorth, rfl⟩

theorem cubicalS2Rec₀South_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cS2 cSouth cRec0 : χ}
    (hS1 : I.ax cS1 1 s2cub1 = some cubicalS1Code)
    (hS2 : I.ax cS2 1 s2cub1 = some cubicalS2Code)
    (hSouth : I.ax cSouth 0 s2cub0 = some cubicalS2SouthWitness)
    (hRec0 : I.ax cRec0 1 s2cub1 = some CubicalS2RecCtx.rec₀Witness) :
    CubicalS2RecCtx.SouthT₀₀ ∈
      I.ofType cubicalUHomSeq.nilCObj 1 (cubicalS2RecSouthExpr 0 cS1 cS2 cSouth cRec0) s2cub1 := by
  open CubicalS2RecCtx in
  have hU₀ : U₀ ∈ I.ofType Γ₀ 1 (.univ 0) s2cub1 := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvB₁ : vB₁₀ ∈ I.ofTerm Γ₁₀ 1 (.bvar 0) s2cub1 := s1e_bvar_zero I s2cub1 U₀
  have hB₁ : B₁₀ ∈ I.ofType Γ₁₀ 0 (.el (.bvar 0)) s2cub0 := s2b_el_wk I s2cub0s hvB₁ rfl
  have hB₂ : B₂₀ ∈ I.ofType Γ₂₀ 0 (.el (.bvar 1)) s2cub0 := I.mem_ofType_wk s2cub0 hB₁
  have hn₂ : n₂₀ ∈ I.ofTerm Γ₂₀ 0 (.bvar 0) s2cub0 := s1e_bvar_zero I s2cub0 B₁₀
  have hB₃ : B₃₀ ∈ I.ofType Γ₃₀ 0 (.el (.bvar 2)) s2cub0 := I.mem_ofType_wk s2cub0 hB₂
  have hn₃ : n₃₀ ∈ I.ofTerm Γ₃₀ 0 (.bvar 1) s2cub0 := s1e_bvar_succ I s2cub0 s2cub0 B₂₀ hn₂
  have hs₃ : s₃₀ ∈ I.ofTerm Γ₃₀ 0 (.bvar 0) s2cub0 := s1e_bvar_zero I s2cub0 B₂₀
  have hId₃ : Id₃₀ ∈ I.ofType Γ₃₀ 0 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0)) s2cub0 :=
    I.mem_ofType_Id.2 ⟨B₃₀, hB₃, n₃₀, hn₃, s₃₀, hs₃, n₃₀_tp, s₃₀_tp, rfl⟩
  have hId₃S1 : Id₃₀S1 ∈ I.ofType Γ₃₀S1 0 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)) s2cub0 :=
    I.mem_ofType_wk s2cub0 hId₃
  have hM₃ : MeridTy₃₀ ∈ I.ofType Γ₃₀ 0 (.pi 0 0 (.el (.ax cS1 (.univ 0))) (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1))) s2cub0 :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₃₀, cubicalS1_mem_ofType I hS1, Id₃₀S1, hId₃S1, rfl⟩
  have hB₄ : B₄₀ ∈ I.ofType Γ₄₀ 0 (.el (.bvar 3)) s2cub0 := I.mem_ofType_wk s2cub0 hB₃
  have hs₄ : s₄₀ ∈ I.ofTerm Γ₄₀ 0 (.bvar 1) s2cub0 := s1e_bvar_succ I s2cub0 s2cub0 MeridTy₃₀ hs₃
  have hB₄S2 : B₄₀S2 ∈ I.ofType Γ₄₀S2 0 (.el (.bvar 4)) s2cub0 := I.mem_ofType_wk s2cub0 hB₄
  have hfn₄ := cubicalS2Rec₀_applied_mem_ofTerm I hS1 hS2 hRec0
  have hSouth₄ : cubicalS2SouthTm Γ₄₀.1 ∈ I.ofTerm Γ₄₀ 0 (.ax cSouth (.el (.ax cS2 (.univ 0)))) s2cub0 := by
    have h := s2b_ax I (Γ := Γ₄₀) (A := .el (.ax cS2 (.univ 0))) s2cub0 hSouth
    exact cubicalS2SouthTm_comp (ChosenTerminal.isTerminal.from Γ₄₀.1) ▸ h
  have hAtSouth : rec₀AtSouth ∈ I.ofTerm Γ₄₀ 0 _ s2cub0 :=
    I.mem_ofTerm_app.2 ⟨s2cub0, rec₀Fn₄, hfn₄, cubicalS2SouthTm Γ₄₀.1, hSouth₄, S2_₄₀,
      cubicalS2SouthTm_tp Γ₄₀.1, B₄₀S2, hB₄S2, rec₀Fn₄_tp, rfl⟩
  have hIdSouth : SouthId₄₀ ∈ I.ofType Γ₄₀ 0 _ s2cub0 :=
    I.mem_ofType_Id.2 ⟨B₄₀, hB₄, rec₀AtSouth, hAtSouth, s₄₀, hs₄, rec₀AtSouth_tp, s₄₀_tp, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, U₀, hU₀, SouthT₁₀, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₁₀, hB₁, SouthT₂₀, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₂₀, hB₂, SouthT₃₀, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, MeridTy₃₀, hM₃, SouthId₄₀, hIdSouth, rfl⟩

/-! ## 3. `Interpretation.ofType` Bridges for `S2.rec₁`, `S2.rec₁_north`, `S2.rec₁_south` -/

theorem cubicalS2Rec₁_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cS2 : χ}
    (hS1 : I.ax cS1 1 s2cub1 = some cubicalS1Code)
    (hS2 : I.ax cS2 1 s2cub1 = some cubicalS2Code) :
    CubicalS2RecCtx.T₀₁ ∈ I.ofType cubicalUHomSeq.nilCObj 2 (cubicalS2RecExpr 1 cS1 cS2) s2cub2 := by
  open CubicalS2RecCtx in
  have hU₁ : U₁ ∈ I.ofType Γ₀ 2 (.univ 1) s2cub2 := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvB₁ : vB₁₁ ∈ I.ofTerm Γ₁₁ 2 (.bvar 0) s2cub2 := s1e_bvar_zero I s2cub2 U₁
  have hB₁ : B₁₁ ∈ I.ofType Γ₁₁ 1 (.el (.bvar 0)) s2cub1 := s2b_el_wk I s2cub1s hvB₁ rfl
  have hB₂ : B₂₁ ∈ I.ofType Γ₂₁ 1 (.el (.bvar 1)) s2cub1 := I.mem_ofType_wk s2cub1 hB₁
  have hn₂ : n₂₁ ∈ I.ofTerm Γ₂₁ 1 (.bvar 0) s2cub1 := s1e_bvar_zero I s2cub1 B₁₁
  have hB₃ : B₃₁ ∈ I.ofType Γ₃₁ 1 (.el (.bvar 2)) s2cub1 := I.mem_ofType_wk s2cub1 hB₂
  have hn₃ : n₃₁ ∈ I.ofTerm Γ₃₁ 1 (.bvar 1) s2cub1 := s1e_bvar_succ I s2cub1 s2cub1 B₂₁ hn₂
  have hs₃ : s₃₁ ∈ I.ofTerm Γ₃₁ 1 (.bvar 0) s2cub1 := s1e_bvar_zero I s2cub1 B₂₁
  have hId₃ : Id₃₁ ∈ I.ofType Γ₃₁ 1 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0)) s2cub1 :=
    I.mem_ofType_Id.2 ⟨B₃₁, hB₃, n₃₁, hn₃, s₃₁, hs₃, n₃₁_tp, s₃₁_tp, rfl⟩
  have hId₃S1 : Id₃₁S1 ∈ I.ofType Γ₃₁S1 1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)) s2cub1 :=
    I.mem_ofType_wk s2cub0 hId₃
  have hM₃ : MeridTy₃₁ ∈ I.ofType Γ₃₁ 1 (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1))) s2cub1 :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₃₁, cubicalS1_mem_ofType I hS1, Id₃₁S1, hId₃S1, rfl⟩
  have hB₄ : B₄₁ ∈ I.ofType Γ₄₁ 1 (.el (.bvar 3)) s2cub1 := I.mem_ofType_wk s2cub1 hB₃
  have hB₄S2 : B₄₁S2 ∈ I.ofType Γ₄₁S2 1 (.el (.bvar 4)) s2cub1 := I.mem_ofType_wk s2cub0 hB₄
  have hPi₄ : PiS2_₄₁ ∈ I.ofType Γ₄₁ 1 (.pi 0 1 (.el (.ax cS2 (.univ 0))) (.el (.bvar 4))) s2cub1 :=
    I.mem_ofType_pi.2 ⟨rfl, S2_₄₁, cubicalS2_mem_ofType I hS2, B₄₁S2, hB₄S2, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, U₁, hU₁, T₁₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₁₁, hB₁, T₂₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₂₁, hB₂, T₃₁, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, MeridTy₃₁, hM₃, PiS2_₄₁, hPi₄, rfl⟩

private lemma cubicalS2Rec₁_applied_mem_ofTerm {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cS2 cRec1 : χ}
    (hS1 : I.ax cS1 1 s2cub1 = some cubicalS1Code)
    (hS2 : I.ax cS2 1 s2cub1 = some cubicalS2Code)
    (hRec1 : I.ax cRec1 2 s2cub2 = some CubicalS2RecCtx.rec₁Witness) :
    let eS1 : SynthLean.Expr χ := .el (.ax cS1 (.univ 0))
    let eS2 : SynthLean.Expr χ := .el (.ax cS2 (.univ 0))
    let eRec : SynthLean.Expr χ := .ax cRec1 (cubicalS2RecExpr 1 cS1 cS2)
    let eT1 : SynthLean.Expr χ :=
      .pi 1 1 (.el (.bvar 0))
        (.pi 1 1 (.el (.bvar 1))
          (.pi 1 1 (.pi 0 1 eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
            (.pi 0 1 eS2 (.el (.bvar 4)))))
    let eT2 : SynthLean.Expr χ :=
      .pi 1 1 (.el (.bvar 1))
        (.pi 1 1 (.pi 0 1 eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
          (.pi 0 1 eS2 (.el (.bvar 4))))
    let eT3 : SynthLean.Expr χ :=
      .pi 1 1 (.pi 0 1 eS1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)))
        (.pi 0 1 eS2 (.el (.bvar 4)))
    let ePi4 : SynthLean.Expr χ := .pi 0 1 eS2 (.el (.bvar 4))
    let rApp1 : SynthLean.Expr χ :=
      .app 2 (eT1.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (eRec.subst SynthLean.Expr.wk) (.bvar 0)
    let rApp2 : SynthLean.Expr χ :=
      .app 1 (eT2.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (rApp1.subst SynthLean.Expr.wk) (.bvar 0)
    let rApp3 : SynthLean.Expr χ :=
      .app 1 (eT3.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (rApp2.subst SynthLean.Expr.wk) (.bvar 0)
    let rApp4 : SynthLean.Expr χ :=
      .app 1 (ePi4.subst (SynthLean.Expr.up SynthLean.Expr.wk)) (rApp3.subst SynthLean.Expr.wk) (.bvar 0)
    CubicalS2RecCtx.rec₁Fn₄ ∈ I.ofTerm CubicalS2RecCtx.Γ₄₁ 1 rApp4 s2cub1 := by
  open CubicalS2RecCtx in
  have hU₁ : U₁ ∈ I.ofType Γ₀ 2 (.univ 1) s2cub2 := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvB₁ : vB₁₁ ∈ I.ofTerm Γ₁₁ 2 (.bvar 0) s2cub2 := s1e_bvar_zero I s2cub2 U₁
  have hB₁ : B₁₁ ∈ I.ofType Γ₁₁ 1 (.el (.bvar 0)) s2cub1 := s2b_el_wk I s2cub1s hvB₁ rfl
  have hB₂ : B₂₁ ∈ I.ofType Γ₂₁ 1 (.el (.bvar 1)) s2cub1 := I.mem_ofType_wk s2cub1 hB₁
  have hn₂ : n₂₁ ∈ I.ofTerm Γ₂₁ 1 (.bvar 0) s2cub1 := s1e_bvar_zero I s2cub1 B₁₁
  have hB₃ : B₃₁ ∈ I.ofType Γ₃₁ 1 (.el (.bvar 2)) s2cub1 := I.mem_ofType_wk s2cub1 hB₂
  have hn₃ : n₃₁ ∈ I.ofTerm Γ₃₁ 1 (.bvar 1) s2cub1 := s1e_bvar_succ I s2cub1 s2cub1 B₂₁ hn₂
  have hs₃ : s₃₁ ∈ I.ofTerm Γ₃₁ 1 (.bvar 0) s2cub1 := s1e_bvar_zero I s2cub1 B₂₁
  have hId₃ : Id₃₁ ∈ I.ofType Γ₃₁ 1 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0)) s2cub1 :=
    I.mem_ofType_Id.2 ⟨B₃₁, hB₃, n₃₁, hn₃, s₃₁, hs₃, n₃₁_tp, s₃₁_tp, rfl⟩
  have hId₃S1 : Id₃₁S1 ∈ I.ofType Γ₃₁S1 1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)) s2cub1 :=
    I.mem_ofType_wk s2cub0 hId₃
  have hM₃ : MeridTy₃₁ ∈ I.ofType Γ₃₁ 1 (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1))) s2cub1 :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₃₁, cubicalS1_mem_ofType I hS1, Id₃₁S1, hId₃S1, rfl⟩
  have hB₄ : B₄₁ ∈ I.ofType Γ₄₁ 1 (.el (.bvar 3)) s2cub1 := I.mem_ofType_wk s2cub1 hB₃
  have hB₄S2 : B₄₁S2 ∈ I.ofType Γ₄₁S2 1 (.el (.bvar 4)) s2cub1 := I.mem_ofType_wk s2cub0 hB₄
  have hPi₄ : PiS2_₄₁ ∈ I.ofType Γ₄₁ 1 (.pi 0 1 (.el (.ax cS2 (.univ 0))) (.el (.bvar 4))) s2cub1 :=
    I.mem_ofType_pi.2 ⟨rfl, S2_₄₁, cubicalS2_mem_ofType I hS2, B₄₁S2, hB₄S2, rfl⟩
  have hT₃ : T₃₁ ∈ I.ofType Γ₃₁ 1 _ s2cub1 := I.mem_ofType_pi.2 ⟨rfl, MeridTy₃₁, hM₃, PiS2_₄₁, hPi₄, rfl⟩
  have hT₂ : T₂₁ ∈ I.ofType Γ₂₁ 1 _ s2cub1 := I.mem_ofType_pi.2 ⟨rfl, B₂₁, hB₂, T₃₁, hT₃, rfl⟩
  have hT₁ : T₁₁ ∈ I.ofType Γ₁₁ 1 _ s2cub1 := I.mem_ofType_pi.2 ⟨rfl, B₁₁, hB₁, T₂₁, hT₂, rfl⟩
  have hrec1 : rec₁Witness ∈ I.ofTerm Γ₀ 2 (.ax cRec1 (cubicalS2RecExpr 1 cS1 cS2)) s2cub2 := by
    have h := s2b_ax I (Γ := Γ₀) (A := cubicalS2RecExpr 1 cS1 cS2) s2cub2 hRec1
    have hid : ChosenTerminal.isTerminal.from Γ₀.1 = 𝟙 _ := ChosenTerminal.isTerminal.hom_ext _ _
    exact ((congrArg (· ≫ rec₁Witness) hid).trans (Category.id_comp _)) ▸ h
  let f₃ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam PiS2_₄₁ rec₁Fn₄ rec₁Fn₄_tp
  have hf₃_tp : f₃ ≫ cubicalUHomSeq[1].tp = T₃₁ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam_tp _ _ _
  let f₂ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam T₃₁ f₃ hf₃_tp
  have hf₂_tp : f₂ ≫ cubicalUHomSeq[1].tp = T₂₁ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam_tp _ _ _
  let f₁ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam T₂₁ f₂ hf₂_tp
  have hf₁_tp : f₁ ≫ cubicalUHomSeq[1].tp = T₁₁ := (cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).lam_tp _ _ _
  have h1 : f₁ ∈ I.ofTerm Γ₁₁ 1 _ s2cub1 :=
    ((cubicalUHomSeq.polyPi 2 1 s2cub2 s2cub1).unLam_lam T₁₁ f₁ hf₁_tp) ▸
      s1e_unLam_mem_ofTerm_app I s2cub2 s2cub1 rec₁Witness_tp hrec1 hT₁
  have h2 : f₂ ∈ I.ofTerm Γ₂₁ 1 _ s2cub1 :=
    ((cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).unLam_lam T₂₁ f₂ hf₂_tp) ▸
      s1e_unLam_mem_ofTerm_app I s2cub1 s2cub1 hf₁_tp h1 hT₂
  have h3 : f₃ ∈ I.ofTerm Γ₃₁ 1 _ s2cub1 :=
    ((cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).unLam_lam T₃₁ f₃ hf₃_tp) ▸
      s1e_unLam_mem_ofTerm_app I s2cub1 s2cub1 hf₂_tp h2 hT₃
  exact ((cubicalUHomSeq.polyPi 1 1 s2cub1 s2cub1).unLam_lam PiS2_₄₁ rec₁Fn₄ rec₁Fn₄_tp) ▸
    s1e_unLam_mem_ofTerm_app I s2cub1 s2cub1 hf₃_tp h3 hPi₄

theorem cubicalS2Rec₁North_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cS2 cNorth cRec1 : χ}
    (hS1 : I.ax cS1 1 s2cub1 = some cubicalS1Code)
    (hS2 : I.ax cS2 1 s2cub1 = some cubicalS2Code)
    (hNorth : I.ax cNorth 0 s2cub0 = some cubicalS2NorthWitness)
    (hRec1 : I.ax cRec1 2 s2cub2 = some CubicalS2RecCtx.rec₁Witness) :
    CubicalS2RecCtx.NorthT₀₁ ∈
      I.ofType cubicalUHomSeq.nilCObj 2 (cubicalS2RecNorthExpr 1 cS1 cS2 cNorth cRec1) s2cub2 := by
  open CubicalS2RecCtx in
  have hU₁ : U₁ ∈ I.ofType Γ₀ 2 (.univ 1) s2cub2 := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvB₁ : vB₁₁ ∈ I.ofTerm Γ₁₁ 2 (.bvar 0) s2cub2 := s1e_bvar_zero I s2cub2 U₁
  have hB₁ : B₁₁ ∈ I.ofType Γ₁₁ 1 (.el (.bvar 0)) s2cub1 := s2b_el_wk I s2cub1s hvB₁ rfl
  have hB₂ : B₂₁ ∈ I.ofType Γ₂₁ 1 (.el (.bvar 1)) s2cub1 := I.mem_ofType_wk s2cub1 hB₁
  have hn₂ : n₂₁ ∈ I.ofTerm Γ₂₁ 1 (.bvar 0) s2cub1 := s1e_bvar_zero I s2cub1 B₁₁
  have hB₃ : B₃₁ ∈ I.ofType Γ₃₁ 1 (.el (.bvar 2)) s2cub1 := I.mem_ofType_wk s2cub1 hB₂
  have hn₃ : n₃₁ ∈ I.ofTerm Γ₃₁ 1 (.bvar 1) s2cub1 := s1e_bvar_succ I s2cub1 s2cub1 B₂₁ hn₂
  have hs₃ : s₃₁ ∈ I.ofTerm Γ₃₁ 1 (.bvar 0) s2cub1 := s1e_bvar_zero I s2cub1 B₂₁
  have hId₃ : Id₃₁ ∈ I.ofType Γ₃₁ 1 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0)) s2cub1 :=
    I.mem_ofType_Id.2 ⟨B₃₁, hB₃, n₃₁, hn₃, s₃₁, hs₃, n₃₁_tp, s₃₁_tp, rfl⟩
  have hId₃S1 : Id₃₁S1 ∈ I.ofType Γ₃₁S1 1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)) s2cub1 :=
    I.mem_ofType_wk s2cub0 hId₃
  have hM₃ : MeridTy₃₁ ∈ I.ofType Γ₃₁ 1 (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1))) s2cub1 :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₃₁, cubicalS1_mem_ofType I hS1, Id₃₁S1, hId₃S1, rfl⟩
  have hB₄ : B₄₁ ∈ I.ofType Γ₄₁ 1 (.el (.bvar 3)) s2cub1 := I.mem_ofType_wk s2cub1 hB₃
  have hn₄ : n₄₁ ∈ I.ofTerm Γ₄₁ 1 (.bvar 2) s2cub1 := s1e_bvar_succ I s2cub1 s2cub1 MeridTy₃₁ hn₃
  have hB₄S2 : B₄₁S2 ∈ I.ofType Γ₄₁S2 1 (.el (.bvar 4)) s2cub1 := I.mem_ofType_wk s2cub0 hB₄
  have hfn₄ := cubicalS2Rec₁_applied_mem_ofTerm I hS1 hS2 hRec1
  have hNorth₄ : cubicalS2NorthTm Γ₄₁.1 ∈ I.ofTerm Γ₄₁ 0 (.ax cNorth (.el (.ax cS2 (.univ 0)))) s2cub0 := by
    have h := s2b_ax I (Γ := Γ₄₁) (A := .el (.ax cS2 (.univ 0))) s2cub0 hNorth
    exact cubicalS2NorthTm_comp (ChosenTerminal.isTerminal.from Γ₄₁.1) ▸ h
  have hAtNorth : rec₁AtNorth ∈ I.ofTerm Γ₄₁ 1 _ s2cub1 :=
    I.mem_ofTerm_app.2 ⟨s2cub0, rec₁Fn₄, hfn₄, cubicalS2NorthTm Γ₄₁.1, hNorth₄, S2_₄₁,
      cubicalS2NorthTm_tp Γ₄₁.1, B₄₁S2, hB₄S2, rec₁Fn₄_tp, rfl⟩
  have hIdNorth : NorthId₄₁ ∈ I.ofType Γ₄₁ 1 _ s2cub1 :=
    I.mem_ofType_Id.2 ⟨B₄₁, hB₄, rec₁AtNorth, hAtNorth, n₄₁, hn₄, rec₁AtNorth_tp, n₄₁_tp, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, U₁, hU₁, NorthT₁₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₁₁, hB₁, NorthT₂₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₂₁, hB₂, NorthT₃₁, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, MeridTy₃₁, hM₃, NorthId₄₁, hIdNorth, rfl⟩

theorem cubicalS2Rec₁South_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS1 cS2 cSouth cRec1 : χ}
    (hS1 : I.ax cS1 1 s2cub1 = some cubicalS1Code)
    (hS2 : I.ax cS2 1 s2cub1 = some cubicalS2Code)
    (hSouth : I.ax cSouth 0 s2cub0 = some cubicalS2SouthWitness)
    (hRec1 : I.ax cRec1 2 s2cub2 = some CubicalS2RecCtx.rec₁Witness) :
    CubicalS2RecCtx.SouthT₀₁ ∈
      I.ofType cubicalUHomSeq.nilCObj 2 (cubicalS2RecSouthExpr 1 cS1 cS2 cSouth cRec1) s2cub2 := by
  open CubicalS2RecCtx in
  have hU₁ : U₁ ∈ I.ofType Γ₀ 2 (.univ 1) s2cub2 := I.mem_ofType_univ.2 ⟨rfl, rfl⟩
  have hvB₁ : vB₁₁ ∈ I.ofTerm Γ₁₁ 2 (.bvar 0) s2cub2 := s1e_bvar_zero I s2cub2 U₁
  have hB₁ : B₁₁ ∈ I.ofType Γ₁₁ 1 (.el (.bvar 0)) s2cub1 := s2b_el_wk I s2cub1s hvB₁ rfl
  have hB₂ : B₂₁ ∈ I.ofType Γ₂₁ 1 (.el (.bvar 1)) s2cub1 := I.mem_ofType_wk s2cub1 hB₁
  have hn₂ : n₂₁ ∈ I.ofTerm Γ₂₁ 1 (.bvar 0) s2cub1 := s1e_bvar_zero I s2cub1 B₁₁
  have hB₃ : B₃₁ ∈ I.ofType Γ₃₁ 1 (.el (.bvar 2)) s2cub1 := I.mem_ofType_wk s2cub1 hB₂
  have hn₃ : n₃₁ ∈ I.ofTerm Γ₃₁ 1 (.bvar 1) s2cub1 := s1e_bvar_succ I s2cub1 s2cub1 B₂₁ hn₂
  have hs₃ : s₃₁ ∈ I.ofTerm Γ₃₁ 1 (.bvar 0) s2cub1 := s1e_bvar_zero I s2cub1 B₂₁
  have hId₃ : Id₃₁ ∈ I.ofType Γ₃₁ 1 (.Id (.el (.bvar 2)) (.bvar 1) (.bvar 0)) s2cub1 :=
    I.mem_ofType_Id.2 ⟨B₃₁, hB₃, n₃₁, hn₃, s₃₁, hs₃, n₃₁_tp, s₃₁_tp, rfl⟩
  have hId₃S1 : Id₃₁S1 ∈ I.ofType Γ₃₁S1 1 (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1)) s2cub1 :=
    I.mem_ofType_wk s2cub0 hId₃
  have hM₃ : MeridTy₃₁ ∈ I.ofType Γ₃₁ 1 (.pi 0 1 (.el (.ax cS1 (.univ 0))) (.Id (.el (.bvar 3)) (.bvar 2) (.bvar 1))) s2cub1 :=
    I.mem_ofType_pi.2 ⟨rfl, S1_₃₁, cubicalS1_mem_ofType I hS1, Id₃₁S1, hId₃S1, rfl⟩
  have hB₄ : B₄₁ ∈ I.ofType Γ₄₁ 1 (.el (.bvar 3)) s2cub1 := I.mem_ofType_wk s2cub1 hB₃
  have hs₄ : s₄₁ ∈ I.ofTerm Γ₄₁ 1 (.bvar 1) s2cub1 := s1e_bvar_succ I s2cub1 s2cub1 MeridTy₃₁ hs₃
  have hB₄S2 : B₄₁S2 ∈ I.ofType Γ₄₁S2 1 (.el (.bvar 4)) s2cub1 := I.mem_ofType_wk s2cub0 hB₄
  have hfn₄ := cubicalS2Rec₁_applied_mem_ofTerm I hS1 hS2 hRec1
  have hSouth₄ : cubicalS2SouthTm Γ₄₁.1 ∈ I.ofTerm Γ₄₁ 0 (.ax cSouth (.el (.ax cS2 (.univ 0)))) s2cub0 := by
    have h := s2b_ax I (Γ := Γ₄₁) (A := .el (.ax cS2 (.univ 0))) s2cub0 hSouth
    exact cubicalS2SouthTm_comp (ChosenTerminal.isTerminal.from Γ₄₁.1) ▸ h
  have hAtSouth : rec₁AtSouth ∈ I.ofTerm Γ₄₁ 1 _ s2cub1 :=
    I.mem_ofTerm_app.2 ⟨s2cub0, rec₁Fn₄, hfn₄, cubicalS2SouthTm Γ₄₁.1, hSouth₄, S2_₄₁,
      cubicalS2SouthTm_tp Γ₄₁.1, B₄₁S2, hB₄S2, rec₁Fn₄_tp, rfl⟩
  have hIdSouth : SouthId₄₁ ∈ I.ofType Γ₄₁ 1 _ s2cub1 :=
    I.mem_ofType_Id.2 ⟨B₄₁, hB₄, rec₁AtSouth, hAtSouth, s₄₁, hs₄, rec₁AtSouth_tp, s₄₁_tp, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, U₁, hU₁, SouthT₁₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₁₁, hB₁, SouthT₂₁, ?_, rfl⟩
  refine I.mem_ofType_pi.2 ⟨rfl, B₂₁, hB₂, SouthT₃₁, ?_, rfl⟩
  exact I.mem_ofType_pi.2 ⟨rfl, MeridTy₃₁, hM₃, SouthId₄₁, hIdSouth, rfl⟩

/-! ## 4. `Interpretation.ofType` Bridges for 3-Sphere `S³` -/

theorem cubicalS3Code_el {Γ : cSet.{4}} :
    cubicalUHomSeq.el (i := 0) s2cub0s
      (ChosenTerminal.isTerminal.from Γ ≫ cubicalS3Code)
      ((Category.assoc _ _ _).trans
        ((congrArg (ChosenTerminal.isTerminal.from Γ ≫ ·) cubicalS3Code_tp).trans
          ((cubicalUHomSeq.homSucc 0 s2cub0s).comp_wkU _))) =
    cubicalS3Ty Γ :=
  (cubicalUHomSeq.comp_el (i := 0) s2cub0s (ChosenTerminal.isTerminal.from Γ)
    cubicalS3Code cubicalS3Code_tp).symm.trans
    ((congrArg (ChosenTerminal.isTerminal.from Γ ≫ ·)
      (cubicalUHomSeq.el_code (i := 0) s2cub0s (cubicalS3Ty cubicalUHomSeq.nilCObj.1))).trans
      (cubicalS3Ty_comp _))

theorem cubicalS3_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {Γ : cubicalUHomSeq.CObj} {cS3 : χ} (hS3 : I.ax cS3 1 s2cub1 = some cubicalS3Code) :
    cubicalS3Ty Γ.1 ∈ I.ofType Γ 0 (.el (.ax cS3 (.univ 0))) s2cub0 := by
  refine I.mem_ofType_el.2 ⟨s2cub0s,
    ChosenTerminal.isTerminal.from Γ.1 ≫ cubicalS3Code,
    s2b_ax I s2cub1 hS3,
    (Category.assoc _ _ _).trans
      ((congrArg (ChosenTerminal.isTerminal.from Γ.1 ≫ ·) cubicalS3Code_tp).trans
        ((cubicalUHomSeq.homSucc 0 s2cub0s).comp_wkU _)),
    cubicalS3Code_el.symm⟩

theorem cubicalS3Pole_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS3 : χ} (hS3 : I.ax cS3 1 s2cub1 = some cubicalS3Code) :
    cubicalS3Ty cubicalUHomSeq.nilCObj.1 ∈
      I.ofType cubicalUHomSeq.nilCObj 0 (cubicalS3PoleExpr cS3) s2cub0 :=
  cubicalS3_mem_ofType I hS3

theorem cubicalS3Merid_mem_ofType {χ : Type*} (I : Interpretation χ cubicalUHomSeq)
    {cS2 cS3 cNorth cSouth : χ}
    (hS2 : I.ax cS2 1 s2cub1 = some cubicalS2Code)
    (hS3 : I.ax cS3 1 s2cub1 = some cubicalS3Code)
    (hNorth : I.ax cNorth 0 s2cub0 = some cubicalS3NorthWitness)
    (hSouth : I.ax cSouth 0 s2cub0 = some cubicalS3SouthWitness) :
    (cubicalUHomSeq.polyPi 0 0 s2cub0 s2cub0).Pi
        ((cubicalUHomSeq.idIntro 0 s2cub0).Id
          (cubicalS3NorthTm (cubicalUHomSeq[0].ext (cubicalS2Ty cubicalUHomSeq.nilCObj.1)))
          (cubicalS3SouthTm (cubicalUHomSeq[0].ext (cubicalS2Ty cubicalUHomSeq.nilCObj.1)))
          (cubicalS3NorthTm_tp _) (cubicalS3SouthTm_tp _)) ∈
      I.ofType cubicalUHomSeq.nilCObj 0 (cubicalS3MeridExpr cS2 cS3 cNorth cSouth) s2cub0 := by
  let ΓS2 := cubicalUHomSeq.nilCObj.snoc (l := 0) s2cub0 (cubicalS2Ty cubicalUHomSeq.nilCObj.1)
  have hN : cubicalS3NorthTm ΓS2.1 ∈ I.ofTerm ΓS2 0 (.ax cNorth (.el (.ax cS3 (.univ 0)))) s2cub0 := by
    have h := s2b_ax I (Γ := ΓS2) (A := .el (.ax cS3 (.univ 0))) s2cub0 hNorth
    exact cubicalS3NorthTm_comp (ChosenTerminal.isTerminal.from ΓS2.1) ▸ h
  have hS : cubicalS3SouthTm ΓS2.1 ∈ I.ofTerm ΓS2 0 (.ax cSouth (.el (.ax cS3 (.univ 0)))) s2cub0 := by
    have h := s2b_ax I (Γ := ΓS2) (A := .el (.ax cS3 (.univ 0))) s2cub0 hSouth
    exact cubicalS3SouthTm_comp (ChosenTerminal.isTerminal.from ΓS2.1) ▸ h
  refine I.mem_ofType_pi.2 ⟨rfl, cubicalS2Ty cubicalUHomSeq.nilCObj.1,
    cubicalS2_mem_ofType I hS2, _, ?_, rfl⟩
  exact I.mem_ofType_Id.2 ⟨cubicalS3Ty ΓS2.1, cubicalS3_mem_ofType I hS3,
    cubicalS3NorthTm ΓS2.1, hN, cubicalS3SouthTm ΓS2.1, hS,
    cubicalS3NorthTm_tp _, cubicalS3SouthTm_tp _, rfl⟩

end S2Bridges

end

end Cubical
