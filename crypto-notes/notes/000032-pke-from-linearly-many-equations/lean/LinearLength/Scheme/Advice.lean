import LinearLength.Definitions
import LinearLength.Scheme.Amplification

/-!
# A scheme whose algorithms take advice

Algorithms that run in polynomial time, given advice of polynomial length, are circuits of polynomial size. It only
remains to write the keys and ciphertexts as strings. The coins of the key generator serve as the secret key.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography Function Shared

/-! ## Writing a scheme on strings -/

section
variable {X : Type} [AddCommGroup X] [Bits X] [LinearBits X]

/-- The bits of an element, put in a row. -/
def toStr : X ≃ Str (len X) := (bitsEquiv X).toEquiv.trans (.arrowCongr (Finite.equivFin (Idx X)) (.refl F2))

theorem isProj_toStr : IsProj (toStr (X := X)) := .pi fun _ => IsProj.id.bit _

theorem isProj_toStr_symm : IsProj (toStr (X := X)).symm := fun t =>
  .inl ⟨⟨Finite.equivFin (Idx X) t, ()⟩, funext fun x => (bit_bitsEquiv_symm t (x ∘ Finite.equivFin (Idx X))).symm⟩

end

section
variable {PK SK C : Type} [AddCommGroup PK] [Bits PK] [LinearBits PK] [AddCommGroup C] [Bits C] [LinearBits C]
  {E : Encryption PK SK F2 C} {s S : ℕ} {keys : Str s → PK × SK} {ε : ℝ}

/-- The scheme `E` on strings, where `keys` computes its keys from fair coins. -/
def onStrings (E : Encryption PK SK F2 C) (keys : Str s → PK × SK) :
    Encryption (Str (len PK)) (Str s) F2 (Str (len C)) where
  gen := law fun coins => (toStr (keys coins).1, coins)
  enc pk m := (E.enc (toStr.symm pk) m).map toStr
  dec coins c := E.dec (keys coins).2 (toStr.symm c)

theorem correct_onStrings (drawn : E.gen = law keys) (correct : E.Correct ε) : (onStrings E keys).Correct ε := by
  simpa [Encryption.Correct, Encryption.error, onStrings, drawn] using correct

theorem hides_onStrings (drawn : E.gen = law keys) (hides : E.Hides S ε) : (onStrings E keys).Hides S ε := by
  have view (m : F2) : (onStrings E keys).view (fun _ => m) = (E.view fun _ => m).map (Prod.map toStr toStr) := by
    simp only [Encryption.view, onStrings, drawn, law_bind, Equiv.symm_apply_apply]
    rfl
  intro m m'
  rw [view, view]
  exact (hides m m').map_proj ((isProj_toStr.comp IsProj.id.fst).prodMk (isProj_toStr.comp IsProj.id.snd))

theorem hasSize_onStrings (gen : HasCirc (fun coins => ((keys coins).1, coins)) S)
    (enc : HasRandomCirc (uncurry E.enc) S) (dec : HasCirc (fun p : Str s × C => E.dec (keys p.1).2 p.2) S)
    (short : len PK ≤ S ∧ s ≤ S ∧ len C ≤ S) : (onStrings E keys).HasSize S where
  gen := ⟨s, short.2.1, _,
    (((isProj_toStr.comp IsProj.id.fst).prodMk IsProj.id.snd).comp_circ gen).comp_proj IsProj.id.snd, fun _ => rfl⟩
  enc :=
    let ⟨r, few, _, circuit, drawn⟩ := enc
    ⟨r, few, _, (isProj_toStr.comp_circ circuit).comp_proj
      (((isProj_toStr_symm.comp IsProj.id.fst.fst).prodMk IsProj.id.fst.snd).prodMk IsProj.id.snd),
      fun p => congrArg (·.map toStr) (drawn (toStr.symm p.1, p.2))⟩
  dec := dec.comp_proj (IsProj.id.fst.prodMk (isProj_toStr_symm.comp IsProj.id.snd))
  short := by simpa using short

end

/-! ## From advice to circuits -/

variable {PK SK C : ℕ → Type} [∀ k, AddCommGroup (PK k)] [∀ k, Bits (PK k)] [∀ k, LinearBits (PK k)]
  [∀ k, Coded (PK k)] [∀ k, Coded (Idx (PK k))] [∀ k, Coded (SK k)] [∀ k, AddCommGroup (C k)] [∀ k, Bits (C k)]
  [∀ k, LinearBits (C k)] [∀ k, Coded (C k)] [∀ k, Coded (Idx (C k))] {E : ∀ k, Encryption (PK k) (SK k) F2 (C k)}
  {e : ℕ → Tree}

/-- The circuits of a scheme that samples with fair coins have a size polynomial in the length of its input `e k`. -/
theorem exists_hasSize_onStrings (gen : PSample e fun k => (E k).gen)
    (enc : PSample (ext e fun k => PK k × F2) fun p => (E p.1).enc p.2.1 p.2.2)
    (dec : PTime (ext e fun k => SK k × C k) fun p => (E p.1).dec p.2.1 p.2.2) (public_keys : PSpace e PK)
    (ciphertexts : PSpace e C) :
    ∃ (s S : ℕ → ℕ) (keys : ∀ k, Str (s k) → PK k × SK k),
      PBound e S ∧ ∀ k, (E k).gen = law (keys k) ∧ ∀ T ≥ S k, (onStrings (E k) (keys k)).HasSize T := by
  obtain ⟨s, keys, key_coins, key_time, keys_drawn⟩ := gen
  obtain ⟨r, encrypt, enc_coins, enc_time, ciphertexts_drawn⟩ :=
    enc.common (Z := fun k _ => C k) (f := fun k => uncurry (E k).enc) (public_keys.prod (.const F2)).bounded
  obtain ⟨S₁, bound₁, circuit₁⟩ :=
    PTime.hasCirc (e := e) (f := fun k coins => ((keys k coins).1, coins)) (by ptime) (by ptime) (by ptime)
  obtain ⟨S₂, bound₂, circuit₂⟩ :=
    PTime.hasCirc (f := fun k (p : _ × Str (r k)) => encrypt k p.1 p.2) (by ptime) (by ptime) ciphertexts
  obtain ⟨S₃, bound₃, circuit₃⟩ := PTime.hasCirc (e := e)
    (f := fun k (p : Str (s k) × C k) => (E k).dec (keys k p.1).2 p.2) (by ptime) (by ptime) (by ptime)
  have lengths : PTime e fun k => len (PK k) + len (C k) + s k + r k := by ptime [public_keys.idx, ciphertexts.idx]
  exact ⟨s, _, keys, ((bound₁.add bound₂).add bound₃).add lengths.pbound, fun k => ⟨keys_drawn k, fun T large =>
    hasSize_onStrings ((circuit₁ k).mono (by omega))
      ⟨r k, by omega, _, (circuit₂ k).mono (by omega), ciphertexts_drawn k⟩ ((circuit₃ k).mono (by omega)) (by omega)⟩⟩

/-- **A weakly secure scheme that runs in polynomial time with advice gives a non-uniform scheme.** -/
theorem IsWeaklySecure.nonUniformEncryptionExists (weak : IsWeaklySecure E) (feasible : Feasible e E)
    (parameter : PTime e fun k => k) (short : PBound enc fun k => (e k).size) : NonUniformEncryptionExists := by
  replace feasible := feasible.amplify (N := (· * 8)) (by ptime)
  obtain ⟨gen, enc, draws_keys, encrypts, secure⟩ := feasible.exists_fair_coins parameter weak.amplify
  obtain ⟨s, S, keys, bound, circuits⟩ :=
    exists_hasSize_onStrings (E := fun k => { LinearLength.amplify (E k) (k * 8) with gen := gen k, enc := enc k })
      draws_keys encrypts feasible.dec feasible.keys feasible.ciphertexts
  choose drawn size using circuits
  obtain ⟨d, polynomial⟩ := polyBounded_iff_le_pow.1 (polyBounded_of_pbound (bound.pull_of_size id short))
  exact ⟨_, _, _, _, ⟨d, fun k => size k _ (polynomial k)⟩, secure.imp <| .of_forall fun k _ _ secure =>
    ⟨correct_onStrings (drawn k) secure.1, hides_onStrings (drawn k) secure.2⟩⟩

end LinearLength
