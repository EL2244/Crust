import ThreeXors.Background.Garbling.HardwiringHiddenInputs
import ThreeXors.Background.Garbling.ProgramsForChainGarbling
import ThreeXors.Background.RandomizedEncodings.PolynomialTimeLocalEncoding
import ThreeXors.Compression.RunningTime.PolynomialTimeFamilies
import ThreeXors.PublicKeys.CompressingObfuscator.WiresOfLocalEncoding

/-! # Local encodings of polynomial-time maps

A form of Lemma 14.4. Given a pseudorandom generator whose branching programs are written in polynomial time, every
polynomial-time map has a γ-local randomized encoding whose arguments and decoder are computed in polynomial time
(`exists_ptime_local_encoding`). The map is first garbled with chains of keys, so that each bit of the garbling has a
small branching program, and the garbling is then encoded perfectly. -/

open scoped Classical

section
noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α : Type} {e : α → Unif.Tree} {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] {r₀ k₀ M : α → ℕ}

/-- Step 3 of Lemma 14.4. If branching programs for an encoding `E` are written in polynomial time, then so is a γ-local
encoding that decodes to a value of `E` and hides whatever `E` hides. -/
theorem ptime_local_encoding_of_branching_programs {E : ∀ a, X a → V (r₀ a) → V (k₀ a)}
    (hX : Listed e fun a => Idx (X a)) (hr : PTime e r₀) (hk : PTime e k₀) (hM : PTime e M)
    (progs : UProgs e (fun a (p : X a × V (r₀ a)) => E a p.1 p.2) M) :
    ∃ (r k : α → ℕ) (w : ∀ a, Wires (X a) (r a) (k a)) (dec : ∀ a, V (k a) → V (k₀ a)), PTime e r ∧ PTime e k ∧
      PTime e w ∧ (PTime (ext e fun a => V (k a)) fun p => dec p.1 p.2) ∧ ∀ a,
        (∀ x ρ, ∃ ρ₀, dec a ((w a).enc x ρ) = E a x ρ₀) ∧
        ∀ x x' S δ, law (E a x) ≈[S, δ] law (E a x') → law ((w a).enc x) ≈[S, δ] law ((w a).enc x') := by
  obtain ⟨r, k, E', dec, hr', hk', hdec, perfect, cubic⟩ := progs.existsUCubicEnc (by ptime) (.cube hk) hM
  obtain ⟨c, hc, value⟩ := cubic.comp_proj
    (f := fun a (p : X a × V (r₀ a + r a)) => ((p.1, left p.2), right p.2)) (by unfold left right; ptime)
  let w (a) : Wires (X a) (r₀ a + r a) (k a) := .ofWires fun j => c a ⟨j, ()⟩
  have hw (a) : (w a).enc = fun x ρ => E' a (x, left ρ) (right ρ) :=
    funext₂ fun x ρ => funext fun j => (Wires.enc_ofWires ..).trans (value a (x, ρ) ⟨j, ()⟩).symm
  refine ⟨_, k, w, dec, hr.addNat hr', hk', ?_, hdec, fun a => ⟨fun x ρ => ⟨left ρ, ?_⟩, fun x x' S δ close => ?_⟩⟩
  · unfold w Wires.ofWires
    ptime
  · rw [hw, (perfect a).correct]
  · rw [hw]
    exact (perfect a).indist_append close

end Pke.IndependentFactors
end
end

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α : Type} {e : α → Unif.Tree} {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, AddCommGroup (X a)] [∀ a, LinearBits (X a)] {n c o : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2}

open Garble in
/-- Steps 1 and 2 of Lemma 14.4. Garbling a circuit for `g` with chains of keys gives a randomized encoding of `g` whose
branching programs are only a constant factor larger than those of the generator. -/
private theorem exists_ptime_garbling (step : UStep e G c) (hX : PSpace e X) (ho : PTime e o) {g : ∀ a, X a → V (o a)}
    (hg : PTime (ext e X) fun p => g p.1 p.2) :
    ∃ (r k : α → ℕ) (E : ∀ a, X a → V (r a) → V (k a)) (dec : ∀ a, V (k a) → V (o a)), PTime e r ∧ PTime e k ∧
      UProgs e (fun a (p : X a × V (r a)) => E a p.1 p.2) (fun a => 4 * c a + 63) ∧
      (PTime (ext e fun a => V (k a)) fun p => dec p.1 p.2) ∧ ∃ Z, PBound e Z ∧ ∀ a,
        (∀ x ρ, dec a (E a x ρ) = g a x) ∧ ∀ S S' ε, Pseudorandom S ε (G a) → S' + Z a ≤ S →
          ∀ x x', g a x = g a x' → law (E a x) ≈[S', Z a * ε] law (E a x') := by
  obtain ⟨hn, hc, hG⟩ := step
  have idx := hX.idx
  -- A programmable circuit computes `g` from its hidden inputs and ignores its two public inputs.
  obtain ⟨Γ, _, _, N, hΓ, hN, computes⟩ := exists_uNet (f := fun a x (_ : F2 × F2) => g a x) hX (.const _) (.cube ho)
    (by ptime) (i₀ := fun _ => .inl ()) (i₁ := fun _ => .inr ()) (.const _) (.const _) nofun
  choose F computes hF using computes
  replace hF (a x) : F a (bits x) 0 = bits (g a x) := by
    rw [← hF a x 0]
    exact congrArg _ (funext fun _ => (bit_zero _).symm)
  -- Each chain holds one key for each bit of a pad.
  obtain ⟨L, χ, hL, hχ⟩ : ∃ (L : α → ℕ) (χ : ∀ a, V (L a) ≃ Pads (n a) (Γ a)), PTime e L ∧ UProj e fun a => χ a :=
    have pads : Listed e fun a => Idx (Pads (n a) (Γ a)) := by ptime
    let ⟨χ, _, hχ, _⟩ := pads.exists_isRenaming
    ⟨_, fun a => (χ a).symm, .len pads, hχ⟩
  -- Write the coins and the garbling as strings. The generator has a circuit of size `t`.
  have coins : Listed e fun a => Idx (Chains (n a) (L a) (Γ a) × (Idx (F2 × F2) → F2 → Pads (n a) (Γ a))) := by ptime
  have texts : PSpace e fun a => Links (n a) (L a) (Γ a) × Garbled (n a) (Γ a) (Idx (V (o a))) := by ptime
  obtain ⟨φ, -, hφ, -⟩ := coins.exists_isRenaming
  obtain ⟨ψ, hψ, hψ', -⟩ := texts.idx.exists_isRenaming
  have hr := PTime.len coins
  have hk := PTime.len texts.idx
  let t (a) := len (V (n a) × F2) * ((c a + 1) ^ 2 * (len (V (n a)) + 3))
  refine ⟨_, _, fun a x ρ => ψ a (idleGarble (G a) (χ a) (N a) (bits x) ((φ a).symm ρ)),
    fun a y => (bitsEquiv _).symm (chainEvaluate (G a) (χ a) (N a) 0 0 ((ψ a).symm y)), hr, hk, ?_, ?_,
    fun a => L a * (t a + n a) + 2 * Fintype.card (Γ a) * L a, by unfold t; ptime,
    fun a => ⟨fun x ρ => ?_, fun S S' ε secure size x x' same => ?_⟩⟩
  -- With the chains as coins, each bit of the garbling has a small branching program.
  · exact hψ.comp_progs (uProgs_chainGarble (by ptime) hG hχ hN (UProj.uAffine (by ptime) (by ptime)) (by ptime)
      (UProj.uAffine (by ptime) (by ptime))) (fun _ => by omega) (by ptime)
  -- The garbling is evaluated in polynomial time, and gives the value of `g`.
  · have evaluate := ptime_chainEvaluate hN hn hΓ (by ptime)
      ((hG.pull _ ptree_ext).ptime (by ptime) (by ptime) .var) hχ
    have unpack : PTime (ext e fun a => V (len (Links (n a) (L a) (Γ a) × Garbled (n a) (Γ a) (Idx (V (o a))))))
        fun p => (ψ p.1).symm p.2 :=
      (hψ'.pull _ ptree_ext).eval (by ptime) (texts.pull _ ptree_ext) .var
    ptime
  · simp only [Equiv.symm_apply_apply, chainEvaluate_idleGarble _ _ (computes a), hF]
    exact (bitsEquiv _).symm_apply_apply _
  -- Inputs with the same value have indistinguishable garblings.
  · exact (idleGarble_indist (computes a) secure (hG.hasProgs a).hasCirc (le_trans (by simp [t]) size)
      (hχ.isProj a) (φ a).symm (hψ.isProj a) (by rw [hF, hF, same])).mono le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_add_left ..)) secure.nonneg)

/-- **Local encodings** (a form of Lemma 14.4). The encoding `w` always decodes to the value of `g`. If the generator is
pseudorandom, inputs with the same value have indistinguishable encodings, with a polynomial loss `Z`. -/
theorem exists_ptime_local_encoding (step : UStep e G c) (hX : PSpace e X) (ho : PTime e o) {g : ∀ a, X a → V (o a)}
    (hg : PTime (ext e X) fun p => g p.1 p.2) :
    ∃ (r k : α → ℕ) (w : ∀ a, Wires (X a) (r a) (k a)) (dec : ∀ a, V (k a) → V (o a)), PTime e r ∧ PTime e k ∧
      PTime e w ∧ (PTime (ext e fun a => V (k a)) fun p => dec p.1 p.2) ∧ ∃ Z, PBound e Z ∧ ∀ a,
        (∀ x ρ, dec a ((w a).enc x ρ) = g a x) ∧ ∀ S S' ε, Pseudorandom S ε (G a) → S' + Z a ≤ S →
          ∀ x x', g a x = g a x' → law ((w a).enc x) ≈[S', Z a * ε] law ((w a).enc x') := by
  obtain ⟨r₀, k₀, E, dec₀, hr₀, hk₀, progs, hdec₀, Z, hZ, good⟩ := exists_ptime_garbling step hX ho hg
  have hc := step.size
  obtain ⟨r, k, w, dec, hr, hk, hw, hdec, wires⟩ :=
    ptime_local_encoding_of_branching_programs hX.idx hr₀ hk₀ (by ptime) progs
  refine ⟨r, k, w, fun a y => dec₀ a (dec a y), hr, hk, hw, by ptime, Z, hZ, fun a => ⟨fun x ρ => ?_,
    fun S S' ε secure size x x' same => (wires a).2 x x' _ _ ((good a).2 S S' ε secure size x x' same)⟩⟩
  obtain ⟨ρ₀, eq⟩ := (wires a).1 x ρ
  exact (congrArg (dec₀ a) eq).trans ((good a).1 x ρ₀)

end Pke.IndependentFactors
