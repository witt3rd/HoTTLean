import HoTTLeanTest.cubical_hopf_base

/-!
# Synthetic Hopf Fibration $S^1 \to E_{\mathrm{Hopf}} \to S^2$ & 3-Sphere 3-Cell (`cubical_hopf`)

Constructs inside the untruncated 18-axiom cubical HoTT theory `cubical_hopf`:
1. **H-space multiplication on $S^1$**: `rotPt`, `rotLoop`, `mulS1 : S1 → S1 → S1`,
   `mulS1_base : Identity (mulS1 S1.base) id`, and `rotEquiv_of_mul` (proving every
   rotation `m x : S1 → S1` with `m S1.base = id` is a Voevodsky equivalence via
   `S1.ind₀` + `isEquiv_isProp`).
2. **The Hopf Fibration**:
   - `HopfOf u := S2.rec₁ Type S1 S1 u` and `Hopf : S2 → Type` (glued along `ua₀ (rotEquiv_of_mul mulS1 mulS1_base x)`)
   - `HopfTotalOf u := (x : S2) × HopfOf u x`
   - `hopfProjOf u : HopfTotalOf u → S2`
   - `hopfFiberNorthOf u : Identity Type (HopfOf u S2.north) S1`
   - `hopfFiberSouthOf u : Identity Type (HopfOf u S2.south) S1`
   - `hopfInclNorthOf u : S1 → HopfTotalOf u` (fiber inclusion $S^1 \hookrightarrow E_{\mathrm{Hopf}}$)
   - `hopfBundleOf u` (total-space point, north/south fiber identifications, and projection section)
3. **3-Sphere 3-Cell**:
   - `s3Cell2 : Identity (Identity S3 S3.north S3.south) (S3.merid S2.north) (S3.merid S2.south)`
   - `s3Cell3` — genuine 3-dimensional cell in $S^3$ built from `S1.loop`, `S2.merid`, and `S3.merid`.
4. **Joint witness `joint_cubical_hopf`** bundling the concrete Hopf fibration, its total-space
   point and north/south fiber identifications, and the 3-sphere 3-cell `s3Cell3` (exercising
   all 18 axioms of `cubical_hopf`).

Compiled end-to-end into `Cubical.cubicalUHomSeq` in `HoTTLeanTest.cubical_hopf_semantics`.
-/

noncomputable section

namespace CubicalHopf

set_option maxHeartbeats 800000

/-! ## 1. H-Space Multiplication on `S¹` & Rotation Equivalence `rotEquiv : S¹ → (S¹ ≃ S¹)` -/

-- Pointwise self-loop `rotPt : (y : S1) → Identity y y` with `rotPt S1.base = S1.loop`.
cubical_hopf def rotPt : (y : S1) → @Identity S1 y y :=
  S1.ind₀ (fun y => @Identity S1 y y) S1.loop (transport_loop_self S1.loop)

-- Self-path `rotLoop : id = id` on `S1 → S1` via `funext₀₀`.
cubical_hopf def rotLoop : @Identity (S1 → S1) (fun y => y) (fun y => y) :=
  funext₀₀ S1 (fun _ => S1) (fun y => y) (fun y => y) rotPt

-- H-space multiplication `mulS1 : S1 → S1 → S1` via `S1.ind₀` on the constant family `S1 → S1`.
cubical_hopf def mulS1 : S1 → S1 → S1 :=
  S1.ind₀ (fun _ => S1 → S1) (fun y => y)
    (trans₀ (transport_const S1.loop (fun y => y)) rotLoop)

-- Base computation rule `mulS1 S1.base = id` via `S1.ind₀_base`.
cubical_hopf def mulS1_base : @Identity (S1 → S1) (mulS1 S1.base) (fun y => y) :=
  S1.ind₀_base (fun _ => S1 → S1) (fun y => y)
    (trans₀ (transport_const S1.loop (fun y => y)) rotLoop)

-- The identity on any type `A` is a Voevodsky equivalence.
cubical_hopf def id_isEquiv (A : Type) : isEquiv₀ A A (fun y => y) :=
  fun b =>
    ⟨⟨b, @Identity.refl A b⟩,
      fun p =>
        @Identity.rec A p.1
          (fun b' q => @Identity (fiber₀ A A (fun y => y) b') ⟨b', @Identity.refl A b'⟩ ⟨p.1, q⟩)
          (@Identity.refl (fiber₀ A A (fun y => y) p.1) ⟨p.1, @Identity.refl A p.1⟩)
          b p.2⟩

-- Circle induction into any family of propositions.
cubical_hopf def s1_ind_isProp (P : S1 → Type) (hP : (x : S1) → isProp₀ (P x))
    (b : P S1.base) : (x : S1) → P x :=
  S1.ind₀ P b
    (hP S1.base (@Identity.rec S1 S1.base (fun x _ => P x) b S1.base S1.loop) b)

-- Abstract rotation-equivalence theorem: any `m : S1 → S1 → S1` with `m S1.base = id`
-- yields a family of Voevodsky equivalences `S1 → Equiv₀ S1 S1`!
cubical_hopf def rotEquiv_of_mul
    (m : S1 → S1 → S1)
    (hm : @Identity (S1 → S1) (m S1.base) (fun y => y))
    (x : S1) : Equiv₀ S1 S1 :=
  ⟨m x,
    s1_ind_isProp (fun z => isEquiv₀ S1 S1 (m z))
      (fun z => isEquiv_isProp S1 S1 (m z))
      (transportF (fun f => isEquiv₀ S1 S1 f) (symm₀ hm) (id_isEquiv S1))
      x⟩

/-! ## 2. The Synthetic Hopf Fibration $S^1 \hookrightarrow E_{\mathrm{Hopf}} \twoheadrightarrow S^2$ -/

-- Abstract Hopf fibration over any clutching function `u : S1 → Identity Type S1 S1`.
cubical_hopf def HopfOf (u : S1 → @Identity Type S1 S1) : S2 → Type :=
  S2.rec₁ Type S1 S1 u

cubical_hopf def HopfTotalOf (u : S1 → @Identity Type S1 S1) : Type :=
  (x : S2) × HopfOf u x

cubical_hopf def hopfProjOf (u : S1 → @Identity Type S1 S1) (p : HopfTotalOf u) : S2 :=
  p.1

cubical_hopf def hopfFiberNorthOf (u : S1 → @Identity Type S1 S1) :
    @Identity Type (HopfOf u S2.north) S1 :=
  S2.rec₁_north Type S1 S1 u

cubical_hopf def hopfFiberSouthOf (u : S1 → @Identity Type S1 S1) :
    @Identity Type (HopfOf u S2.south) S1 :=
  S2.rec₁_south Type S1 S1 u

cubical_hopf def hopfInclNorthOf (u : S1 → @Identity Type S1 S1) (y : S1) : HopfTotalOf u :=
  ⟨S2.north, transport₀ (symm₁ (hopfFiberNorthOf u)) y⟩

-- Concrete Hopf fibration `Hopf : S2 → Type` glued along `ua₀ (rotEquiv x)`!
cubical_hopf def Hopf : S2 → Type :=
  (fun (r : S1 → Equiv₀ S1 S1) => HopfOf (fun x => ua₀ S1 S1 (r x)))
    (rotEquiv_of_mul mulS1 mulS1_base)

-- Concrete Hopf fiber & total-space bundle witness!
cubical_hopf def hopfBundleOf (u : S1 → @Identity Type S1 S1) :
    (_ : HopfTotalOf u) ×
    (_ : @Identity Type (HopfOf u S2.north) S1) ×
    (_ : @Identity Type (HopfOf u S2.south) S1) ×
    @Identity S2 (hopfProjOf u (hopfInclNorthOf u S1.base)) S2.north :=
  ⟨hopfInclNorthOf u S1.base,
    ⟨hopfFiberNorthOf u, ⟨hopfFiberSouthOf u, @Identity.refl S2 S2.north⟩⟩⟩

/-! ## 3. 3-Sphere `S³` Higher Cells & Joint Witness -/

-- 2-cell in `S3` between `S3.merid S2.north` and `S3.merid S2.south` along `S2.merid S1.base`.
cubical_hopf def s3Cell2 :
    @Identity (@Identity S3 S3.north S3.south) (S3.merid S2.north) (S3.merid S2.south) :=
  ap₀ S3.merid (S2.merid S1.base)

-- 3-cell in `S3`: looping `s3Cell2` around `S1.loop` via `S3.merid ∘ S2.merid`.
cubical_hopf def s3Cell3 :
    @Identity
      (@Identity (@Identity S3 S3.north S3.south) (S3.merid S2.north) (S3.merid S2.south))
      s3Cell2 s3Cell2 :=
  ap₀ (fun x => ap₀ S3.merid (S2.merid x)) S1.loop

-- Joint witness bundling the concrete Hopf fibration (total-space point + north/south fiber
-- identifications) together with the 3-sphere 3-cell `s3Cell3`, exercising all 18 axioms!
cubical_hopf def joint_cubical_hopf :
    (H : S2 → Type) ×
    (_ : (x : S2) × H x) ×
    (_ : @Identity Type (H S2.north) S1) ×
    (_ : @Identity Type (H S2.south) S1) ×
    @Identity
      (@Identity (@Identity S3 S3.north S3.south) (S3.merid S2.north) (S3.merid S2.south))
      s3Cell2 s3Cell2 :=
  (fun (u : S1 → @Identity Type S1 S1) =>
    ⟨HopfOf u, ⟨hopfInclNorthOf u S1.base, ⟨hopfFiberNorthOf u, ⟨hopfFiberSouthOf u, s3Cell3⟩⟩⟩⟩)
    ((fun (r : S1 → Equiv₀ S1 S1) => fun x => ua₀ S1 S1 (r x))
      (rotEquiv_of_mul mulS1 mulS1_base))

end CubicalHopf

end
