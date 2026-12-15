import HoTTLeanTest.cubical_pi1_base

/-!
# Synthetic Encode–Decode Proof of `π₁(S¹) ≃ ℤ` in `cubical_pi1`

Proves `pi1_S1_equiv_ZInt : isBiInv₀ winding` using `S1 : Type 0`, untruncated `ua₀` + `ua₀_beta`,
`funext₀₀`, `S1.rec₁` / `S1.rec₁_base` / `S1.rec₁_loop`, and `S1.ind₀` / `S1.ind₀_base`.
Compiled end-to-end into `Cubical.cubicalUHomSeq` in `HoTTLeanTest.cubical_pi1_semantics`.
-/

noncomputable section

namespace CubicalPi1S1

/-! ## 4. Encode–Decode Proof of `π₁(S¹) ≃ ℤ` -/

section EncodeDecode
set_option maxHeartbeats 2000000

cubical_pi1 def codeGen (u : @Identity Type ZInt ZInt) : S1 → Type :=
  S1.rec₁ Type ZInt u

cubical_pi1 def codeGen_base (u : @Identity Type ZInt ZInt) : @Identity Type (codeGen u S1.base) ZInt :=
  S1.rec₁_base Type ZInt u

cubical_pi1 def codeGen_loop (u : @Identity Type ZInt ZInt) :
    @Identity (@Identity Type ZInt ZInt)
      (@Identity.rec Type (codeGen u S1.base) (fun X _ => @Identity Type X X)
        (ap₀₁ (codeGen u) S1.loop) ZInt (codeGen_base u))
      u :=
  S1.rec₁_loop Type ZInt u

cubical_pi1 def transport_code_loop_gen (B : Type) (f : B → B)
    (C : S1 → Type) (e : @Identity Type (C S1.base) B)
    (u : @Identity Type B B)
    (hl : @Identity (@Identity Type B B)
      (@Identity.rec Type (C S1.base) (fun X _ => @Identity Type X X) (ap₀₁ C S1.loop) B e) u)
    (hu : ∀ (z : B), @Identity B (transport₀ u z) (f z)) (z : B) :
    @Identity B (transport₀ e (transportF C S1.loop (transport₀ (symm₁ e) z))) (f z) :=
  trans₀
    (ap₀ (transport₀ e) (transportF_ap₀₁ C S1.loop (transport₀ (symm₁ e) z)))
    (trans₀ (transport_conj e (ap₀₁ C S1.loop) u hl z) (hu z))

cubical_pi1 def transport_code_symm_loop_gen (B : Type) (f g : B → B)
    (hfg : ∀ (z : B), @Identity B (f (g z)) z)
    (C : S1 → Type) (e : @Identity Type (C S1.base) B)
    (hloop : ∀ (z : B), @Identity B (transport₀ e (transportF C S1.loop (transport₀ (symm₁ e) z))) (f z))
    (z : B) :
    @Identity B (transport₀ e (transportF C (symm₀ S1.loop) (transport₀ (symm₁ e) z))) (g z) :=
  trans₀
    (ap₀ (fun w => transport₀ e (transportF C (symm₀ S1.loop) (transport₀ (symm₁ e) w))) (symm₀ (hfg z)))
    (trans₀
      (ap₀ (fun w => transport₀ e (transportF C (symm₀ S1.loop) (transport₀ (symm₁ e) w))) (symm₀ (hloop (g z))))
      (transport_inv_cancel C S1.loop e e (g z)))

cubical_pi1 def loopPowPos (n : Nat) : @Identity S1 S1.base S1.base :=
  Nat.rec (motive := fun _ => @Identity S1 S1.base S1.base)
    (@Identity.refl S1 S1.base) (fun _ ih => trans₀ ih S1.loop) n

cubical_pi1 def loopPowNeg (n : Nat) : @Identity S1 S1.base S1.base :=
  Nat.rec (motive := fun _ => @Identity S1 S1.base S1.base)
    (symm₀ S1.loop) (fun _ ih => trans₀ ih (symm₀ S1.loop)) n

cubical_pi1 def loopPow (z : ZInt) : @Identity S1 S1.base S1.base :=
  Bool.rec (motive := fun _ => Nat → @Identity S1 S1.base S1.base)
    loopPowNeg loopPowPos z.1 z.2

cubical_pi1 def loopPow_pred_comp_loop (z : ZInt) :
    @Identity (@Identity S1 S1.base S1.base) (trans₀ (loopPow (predZ z)) S1.loop) (loopPow z) :=
  Bool.rec (motive := fun b => ∀ (n : Nat),
    @Identity (@Identity S1 S1.base S1.base) (trans₀ (loopPow (predZ ⟨b, n⟩)) S1.loop) (loopPow ⟨b, n⟩))
    (fun n => trans₀_cancel_symm_right (loopPowNeg n) S1.loop)
    (fun n => Nat.casesOn (motive := fun k =>
      @Identity (@Identity S1 S1.base S1.base) (trans₀ (loopPow (predZ ⟨true, k⟩)) S1.loop) (loopPow ⟨true, k⟩))
      n
      (trans₀_symm_left S1.loop)
      (fun k => @Identity.refl (@Identity S1 S1.base S1.base) (loopPowPos (Nat.succ k))))
    z.1 z.2

cubical_pi1 def encodeOf (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (x : S1) (p : @Identity S1 S1.base x) : C x :=
  transportF C p (transport₀ (symm₁ e) zZero)

cubical_pi1 def windingOf (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (p : @Identity S1 S1.base S1.base) : ZInt :=
  transport₀ e (encodeOf C e S1.base p)

cubical_pi1 def decodeOf_base (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (lp : ZInt → @Identity S1 S1.base S1.base)
    (c : C S1.base) : @Identity S1 S1.base S1.base :=
  lp (transport₀ e c)

cubical_pi1 def decodeOf_loop_pt (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (lp : ZInt → @Identity S1 S1.base S1.base) (pr : ZInt → ZInt)
    (hlp : ∀ (z : ZInt), @Identity (@Identity S1 S1.base S1.base) (trans₀ (lp (pr z)) S1.loop) (lp z))
    (hinv : ∀ (z : ZInt), @Identity ZInt (transport₀ e (transportF C (symm₀ S1.loop) (transport₀ (symm₁ e) z))) (pr z))
    (c : C S1.base) :
    @Identity (@Identity S1 S1.base S1.base)
      (transportF (fun x => C x → @Identity S1 S1.base x) S1.loop (decodeOf_base C e lp) c)
      (decodeOf_base C e lp c) :=
  trans₀
    (transport_arrow_id_right C S1.loop (decodeOf_base C e lp) c)
    (trans₀
      (ap₀ (fun z => trans₀ (lp z) S1.loop)
        (trans₀
          (ap₀ (fun c' => transport₀ e (transportF C (symm₀ S1.loop) c'))
            (symm₀ (transport₀_symm_left e c)))
          (hinv (transport₀ e c))))
      (hlp (transport₀ e c)))

cubical_pi1 def decodeOf_loop (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (lp : ZInt → @Identity S1 S1.base S1.base) (pr : ZInt → ZInt)
    (hlp : ∀ (z : ZInt), @Identity (@Identity S1 S1.base S1.base) (trans₀ (lp (pr z)) S1.loop) (lp z))
    (hinv : ∀ (z : ZInt), @Identity ZInt (transport₀ e (transportF C (symm₀ S1.loop) (transport₀ (symm₁ e) z))) (pr z)) :
    @Identity (C S1.base → @Identity S1 S1.base S1.base)
      (transportF (fun x => C x → @Identity S1 S1.base x) S1.loop (decodeOf_base C e lp))
      (decodeOf_base C e lp) :=
  funext₀₀ (C S1.base) (fun _ => @Identity S1 S1.base S1.base) _ _ (decodeOf_loop_pt C e lp pr hlp hinv)

cubical_pi1 def decodeOf (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (lp : ZInt → @Identity S1 S1.base S1.base) (pr : ZInt → ZInt)
    (hlp : ∀ (z : ZInt), @Identity (@Identity S1 S1.base S1.base) (trans₀ (lp (pr z)) S1.loop) (lp z))
    (hinv : ∀ (z : ZInt), @Identity ZInt (transport₀ e (transportF C (symm₀ S1.loop) (transport₀ (symm₁ e) z))) (pr z))
    (x : S1) : C x → @Identity S1 S1.base x :=
  S1.ind₀ (fun x => C x → @Identity S1 S1.base x) (decodeOf_base C e lp) (decodeOf_loop C e lp pr hlp hinv) x

cubical_pi1 def decodeOf_at_base (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (lp : ZInt → @Identity S1 S1.base S1.base) (pr : ZInt → ZInt)
    (hlp : ∀ (z : ZInt), @Identity (@Identity S1 S1.base S1.base) (trans₀ (lp (pr z)) S1.loop) (lp z))
    (hinv : ∀ (z : ZInt), @Identity ZInt (transport₀ e (transportF C (symm₀ S1.loop) (transport₀ (symm₁ e) z))) (pr z)) :
    @Identity (C S1.base → @Identity S1 S1.base S1.base)
      (decodeOf C e lp pr hlp hinv S1.base) (decodeOf_base C e lp) :=
  S1.ind₀_base (fun x => C x → @Identity S1 S1.base x) (decodeOf_base C e lp) (decodeOf_loop C e lp pr hlp hinv)

cubical_pi1 def encodeOf_trans_step (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (q : @Identity S1 S1.base S1.base) (f : ZInt → ZInt)
    (hstep : ∀ (z : ZInt), @Identity ZInt (transport₀ e (transportF C q (transport₀ (symm₁ e) z))) (f z))
    (p : @Identity S1 S1.base S1.base) :
    @Identity ZInt (windingOf C e (trans₀ p q)) (f (windingOf C e p)) :=
  trans₀ (transport_trans_conj C p q e e e zZero) (hstep (windingOf C e p))

cubical_pi1 def windingOf_loopPowPos (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (hloop : ∀ (z : ZInt), @Identity ZInt (transport₀ e (transportF C S1.loop (transport₀ (symm₁ e) z))) (succZ z))
    (n : Nat) :
    @Identity ZInt (windingOf C e (loopPowPos n)) ⟨true, n⟩ :=
  Nat.rec (motive := fun k => @Identity ZInt (windingOf C e (loopPowPos k)) ⟨true, k⟩)
    (transport₀_symm_right e zZero)
    (fun k ih => trans₀ (encodeOf_trans_step C e S1.loop succZ hloop (loopPowPos k)) (ap₀ succZ ih))
    n

cubical_pi1 def windingOf_loopPowNeg (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (hinv : ∀ (z : ZInt), @Identity ZInt (transport₀ e (transportF C (symm₀ S1.loop) (transport₀ (symm₁ e) z))) (predZ z))
    (n : Nat) :
    @Identity ZInt (windingOf C e (loopPowNeg n)) ⟨false, n⟩ :=
  Nat.rec (motive := fun k => @Identity ZInt (windingOf C e (loopPowNeg k)) ⟨false, k⟩)
    (hinv zZero)
    (fun k ih => trans₀ (encodeOf_trans_step C e (symm₀ S1.loop) predZ hinv (loopPowNeg k)) (ap₀ predZ ih))
    n

cubical_pi1 def windingOf_loopPow (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (hloop : ∀ (z : ZInt), @Identity ZInt (transport₀ e (transportF C S1.loop (transport₀ (symm₁ e) z))) (succZ z))
    (hinv : ∀ (z : ZInt), @Identity ZInt (transport₀ e (transportF C (symm₀ S1.loop) (transport₀ (symm₁ e) z))) (predZ z))
    (z : ZInt) :
    @Identity ZInt (windingOf C e (loopPow z)) z :=
  Bool.rec (motive := fun b => ∀ (n : Nat), @Identity ZInt (windingOf C e (loopPow ⟨b, n⟩)) ⟨b, n⟩)
    (windingOf_loopPowNeg C e hinv) (windingOf_loopPowPos C e hloop) z.1 z.2

cubical_pi1 def decode_encode_gen (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (lp : ZInt → @Identity S1 S1.base S1.base)
    (dec : ∀ (x : S1), C x → @Identity S1 S1.base x)
    (hdec : @Identity (C S1.base → @Identity S1 S1.base S1.base) (dec S1.base) (decodeOf_base C e lp))
    (hlp0 : @Identity (@Identity S1 S1.base S1.base) (lp zZero) (@Identity.refl S1 S1.base))
    (x : S1) (p : @Identity S1 S1.base x) :
    @Identity (@Identity S1 S1.base x) (dec x (encodeOf C e x p)) p :=
  @Identity.rec S1 S1.base
    (fun x' p' => @Identity (@Identity S1 S1.base x') (dec x' (encodeOf C e x' p')) p')
    (trans₀
      (ap₀ (fun f => f (transport₀ (symm₁ e) zZero)) hdec)
      (trans₀ (ap₀ lp (transport₀_symm_right e zZero)) hlp0))
    x p

cubical_pi1 def loopPow_winding_gen (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (lp : ZInt → @Identity S1 S1.base S1.base)
    (dec : ∀ (x : S1), C x → @Identity S1 S1.base x)
    (hdec : @Identity (C S1.base → @Identity S1 S1.base S1.base) (dec S1.base) (decodeOf_base C e lp))
    (hlp0 : @Identity (@Identity S1 S1.base S1.base) (lp zZero) (@Identity.refl S1 S1.base))
    (p : @Identity S1 S1.base S1.base) :
    @Identity (@Identity S1 S1.base S1.base) (lp (windingOf C e p)) p :=
  trans₀
    (symm₀ (ap₀ (fun f => f (encodeOf C e S1.base p)) hdec))
    (decode_encode_gen C e lp dec hdec hlp0 S1.base p)

cubical_pi1 def pi1_S1_equiv_ZInt_of_cover (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (hloop : ∀ (z : ZInt), @Identity ZInt (transport₀ e (transportF C S1.loop (transport₀ (symm₁ e) z))) (succZ z))
    (hinv : ∀ (z : ZInt), @Identity ZInt (transport₀ e (transportF C (symm₀ S1.loop) (transport₀ (symm₁ e) z))) (predZ z)) :
    isBiInv₀ (windingOf C e) :=
  ⟨loopPow, loopPow,
   loopPow_winding_gen C e loopPow
     (decodeOf C e loopPow predZ loopPow_pred_comp_loop hinv)
     (decodeOf_at_base C e loopPow predZ loopPow_pred_comp_loop hinv)
     (@Identity.refl (@Identity S1 S1.base S1.base) (@Identity.refl S1 S1.base)),
   windingOf_loopPow C e hloop hinv⟩

cubical_pi1 def pi1_S1_equiv_ZInt_of_loop (C : S1 → Type) (e : @Identity Type (C S1.base) ZInt)
    (hloop : ∀ (z : ZInt), @Identity ZInt (transport₀ e (transportF C S1.loop (transport₀ (symm₁ e) z))) (succZ z)) :
    isBiInv₀ (windingOf C e) :=
  pi1_S1_equiv_ZInt_of_cover C e hloop (transport_code_symm_loop_gen ZInt succZ predZ succZ_predZ C e hloop)

cubical_pi1 def pi1_S1_equiv_ZInt_of_ua (u : @Identity Type ZInt ZInt)
    (hu : ∀ (z : ZInt), @Identity ZInt (transport₀ u z) (succZ z)) :
    isBiInv₀ (windingOf (codeGen u) (codeGen_base u)) :=
  pi1_S1_equiv_ZInt_of_loop (codeGen u) (codeGen_base u)
    (transport_code_loop_gen ZInt succZ (codeGen u) (codeGen_base u) u (codeGen_loop u) hu)

cubical_pi1 def pi1_S1_equiv_ZInt_of_equiv (e : Equiv₀ ZInt ZInt)
    (he : ∀ (z : ZInt), @Identity ZInt (e.1 z) (succZ z)) :
    isBiInv₀ (windingOf (codeGen (ua₀ ZInt ZInt e)) (codeGen_base (ua₀ ZInt ZInt e))) :=
  pi1_S1_equiv_ZInt_of_ua (ua₀ ZInt ZInt e)
    (fun z => trans₀ (ua₀_beta ZInt ZInt e z) (he z))

-- Winding number map `Ω(S¹, base) → ℤ`.
cubical_pi1 def winding : @Identity S1 S1.base S1.base → ZInt :=
  windingOf (codeGen ua_succZ) (codeGen_base ua_succZ)

-- Fundamental group of the cubical circle: `π₁(S¹) ≃ ℤ` (`isBiInv₀ winding`).
set_option maxHeartbeats 4000000 in
cubical_pi1 def pi1_S1_equiv_ZInt : isBiInv₀ winding :=
  pi1_S1_equiv_ZInt_of_equiv succZ_equiv (fun z => @Identity.refl ZInt (succZ z))

end EncodeDecode


end CubicalPi1S1
