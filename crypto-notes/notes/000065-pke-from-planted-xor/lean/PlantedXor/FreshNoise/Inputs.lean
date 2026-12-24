import PlantedXor.FreshNoise.Decoder
import PlantedXor.FreshNoise.Gates
import PlantedXor.FreshNoise.InputIdentity
import PlantedXor.Masking.Pad

/-!
# Garbling the decryption of a hidden bit (Lemmas 15.2(a) and 15.3)

The experiment encrypts a bit `τ` under a master key, and garbles the circuit that decrypts it. Seen from outside, the
output is a function of the ciphertext, so it hides `τ`. Seen from inside, it reveals only `τ U*` plus the errors of the
selected triples. So these errors cannot be told from a uniform family.
-/

noncomputable section
namespace PlantedXor.Garbling
open Complexity Cryptography Filter

section
variable {I G K V O : Type} [Fintype I] [Fintype G] [Fintype K] [AddCommGroup V] [Module F2 V] [Finite V] {M : ℕ}
  (C : Decoder (Fin M) I G) (t : ℕ) (triple : Law (Triple K V)) (garble : (Wire I G → V) → Law O)

/-- **The experiment** of Steps 1 to 3, with a master key of weight `t`. The gates are left to `garble`. -/
def experiment (τ : F2) : Law O :=
  (unif V).bind fun U => (triple.iid (I × F2)).bind fun T => (fixedWeight M t).bind fun z =>
    (unif (Fin M → Slot I K → F2)).bind fun H =>
      garble (garbleInputs C.output U T (encrypted H z (plaintext τ (inputsOf (C.run z)) fun p => (T p).2.2)))

/-- The law of what is fixed in Step 5. -/
def fixedLaw (I : Type) [Fintype I] (M t : ℕ) (triple : Law (Triple K V)) : Law (Fixed (Fin M) I K V) :=
  (unif V).prod ((fixedWeight M t).prod ((unif (Fin M → Slot I K → F2)).prod (triple.iid I)))

/-- The triples that are not selected enter only through their lists and their words. -/
theorem experiment_eq (τ : F2) : experiment C t triple garble τ = (fixedLaw I M t triple).bind fun f =>
    ((triple.map fun x => (x.1, x.2.1)).iid I).bind fun other =>
      garble (unpadded C.output (inputsOf (C.run f.2.1)) τ f (fun i => (other i).1) +
        alongInputs G (inputsOf (C.run f.2.1)) fun i => (other i).2) := by
  refine Law.ext' fun φ => ?_
  simp only [experiment, fixedLaw, Law.pi_map, Law.ex_bind, Law.ex_prod, Law.ex_map]
  simp only [Law.ex_comm (triple.iid (I × F2)) (fixedWeight M t),
    Law.ex_comm (triple.iid (I × F2)) (unif (Fin M → Slot I K → F2))]
  refine Law.ex_congr _ fun U => Law.ex_congr _ fun z => Law.ex_congr _ fun H => ?_
  rw [iid_eq_select triple (inputsOf (C.run z))]
  simp only [Law.ex_bind, Law.ex_map, garbleInputs_select]

end

section
variable {β : Type} {e : β → Tree} {Z S I G K V : β → Type} [∀ a, Coded (Z a)] [∀ a, Fintype (Z a)] [∀ a, Coded (S a)]
  [∀ a, Fintype (S a)] [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Coded (G a)] [∀ a, Fintype (G a)]
  [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (V a)]

@[ptime] theorem ptime_onSlots {c : ∀ a, V a} {f : ∀ a, I a × F2 → K a → V a} (hS : Listed e fun a => Slot (I a) (K a))
    (hc : PTime e c) (hf : PTime e f) : PTime e fun a => onSlots (c a) (f a) := by
  unfold onSlots
  ptime

variable [∀ a, AddCommGroup (V a)] [∀ a, Module F2 (V a)]

@[ptime] theorem ptime_alongInputs {c : ∀ a, I a → F2} {U : ∀ a, I a → V a} (hV : PAdd e V) (hG : Listed e G)
    (hc : PTime e c) (hU : PTime e U) : PTime e fun a => alongInputs (G a) (c a) (U a) := by
  unfold alongInputs
  ptime

@[ptime] theorem ptime_alongSlots {output : ∀ a, Z a → Form (I a) (G a)} {ct : ∀ a, Affine (Z a) (S a)}
    {Δ : ∀ a, S a → V a} (hV : PAdd e V) (hI : Listed e I) (hG : Listed e G) (houtput : PTime e output)
    (hct : PTime e ct) (hΔ : PTime e Δ) : PTime e fun a => alongSlots (output a) (ct a) (Δ a) := by
  have hZ := houtput.listed
  have hS := hΔ.listed
  unfold alongSlots
  ptime

end

variable {D : ℕ} {α : Type} [Setting D α] {w : ℕ}

/-- **Lemma 15.2(a).** The planted XOR hides a message that is an affine function of its own secret, because
`H z + G z` is the pad for the uniform table `H + G`. -/
theorem keyDependent_hybrid {S : α → Type} [∀ a, Coded (S a)] [∀ a, Finite (S a)] (hS : Sized S w) (hw : Admissible α w) :
    Hybrid (fun a (ψ : Affine (Fin (strings w a)) (S a)) => (fixedWeight (strings w a) (summands w a)).bind fun z =>
      law fun H : Fin (strings w a) → S a → F2 => encrypted H z (valueAt ψ z)) fun _ _ => unif _ := by
  have listed := hS.listed
  refine Hybrid.use (plantedSum_alike hS hw) (fun _ ψ x => .pure (x + ψ)) (.of_forall fun a ψ => ?_)
    (.of_forall fun _ ψ => (law_add_right ψ).symm)
  refine Eq.trans (Law.bind_congr _ fun z => ?_)
    (Law.bind_comm (fixedWeight _ _) (unif _) fun z H => Law.pure ((H, codeword H z) + ψ))
  refine (law_comp (law_add_right ψ.1) _).symm.trans (law_congr fun H => Prod.ext rfl ?_)
  show codeword (H + ψ.1) z + (codeword ψ.1 z + ψ.2) = codeword H z + ψ.2
  rw [add_codeword, add_assoc, add_add_cancel_left]

variable {I G K V O : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Coded (G a)] [∀ a, Fintype (G a)]
  [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (O a)] [∀ a, Coded (V a)] [∀ a, AddCommGroup (V a)]
  [∀ a, Module F2 (V a)] [∀ a, Finite (V a)] {C : ∀ a, Decoder (Fin (strings w a)) (I a) (G a)}
  {triple : ∀ a, Law (Triple (K a) (V a))} {simulate : ∀ a, Law (K a → V a)}
  {garble : ∀ a, (Wire (I a) (G a) → V a) → Law (O a)} {ideal : ∀ a, V a → Law (O a)}
  (hC : Decoder.IsFast C) (word : HidesWord triple simulate) (hgarble : Sampled garble) (hK : Listed code K)
  (add : PAdd code V) (uniform : PUniform code V)
include hC word hgarble hK add uniform

/-- **Step 4.** The experiment depends on `τ` only through the ciphertext. -/
theorem experiment_hides_bit (slots : Sized (fun a => Slot (I a) (K a)) w) (hw : Admissible α w) :
    (fun a => experiment (C a) (summands w a) (triple a) (garble a) 0) ≈ₕ
      fun a => experiment (C a) (summands w a) (triple a) (garble a) 1 := by
  obtain ⟨hgates, -, hparity, houtput, -⟩ := hC
  have hI : Listed code I := hparity.listed
  have hG : Listed code G := hgates.listed
  have htriple := word.sampled
  have blind (τ : F2) : (fun a => experiment (C a) (summands w a) (triple a) (garble a) τ) ≈ₕ
      fun a => ((unif (V a)).prod ((triple a).iid (I a × F2))).bind fun x =>
        (unif _).bind fun ct => garble a (garbleInputs (C a).output x.1 x.2 ct) := by
    refine (keyDependent_hybrid slots hw).reduce (fun a _ => (unif (V a)).prod ((triple a).iid (I a × F2)))
      (fun a _ x => plaintextMap (C a).parity τ fun p => (x.2 p).2.2)
      (fun a _ x ct => garble a (garbleInputs (C a).output x.1 x.2 ct)) (.of_forall fun a _ => ?_)
      (.of_forall fun _ _ => rfl)
    simp only [valueAt_plaintextMap, ← (C a).run_input]
    rfl
  exact Hybrid.trans (blind 0) (Hybrid.symm (blind 1))

/-- **Steps 5 to 7.** The experiment reveals only `τ U*` plus the errors of the selected triples. -/
theorem experiment_reveals_sum (decodes : ∀ᶠ a in large α, (C a).Decodes (q a))
    (gates : RevealsOnlySum (fun a => (C a).gates) garble ideal) (τ : F2) :
    (fun a => experiment (C a) (summands w a) (triple a) (garble a) τ) ≈ₕ
      fun a => (unif (V a)).bind fun U => ((triple a).iid (I a)).bind fun T => ideal a (τ • U + ∑ i, errorOf (T i)) := by
  obtain ⟨hgates, -, hparity, houtput, hrun⟩ := hC
  obtain ⟨htriple, hsimulate, hides⟩ := word
  have hI : Listed code I := hparity.listed
  have hG : Listed code G := hgates.listed
  have hfixed : PApprox code fun a => fixedLaw (I a) (strings w a) (summands w a) (triple a) := by fast
  have hinputs : Fast fun a (x : Wire (I a) (G a) → F2) => inputsOf x := by fast
  have hunpadded : Fast₃ fun a χ f (Γ : I a → K a → V a) => unpadded (C a).output χ τ f Γ := by fast
  -- The words of the triples that are not selected become uniform pads.
  have pads : (fun a => experiment (C a) (summands w a) (triple a) (garble a) τ) ≈ₕ
      fun a => (fixedLaw (I a) (strings w a) (summands w a) (triple a)).bind fun f =>
        ((simulate a).iid (I a)).bind fun Γ => (unif (I a → V a)).bind fun U =>
          garble a (unpadded (C a).output (inputsOf ((C a).run f.2.1)) τ f Γ +
            alongInputs (G a) (inputsOf ((C a).run f.2.1)) U) := by
    refine (Hybrid.iid hides hI).reduce (fun a _ => fixedLaw (I a) (strings w a) (summands w a) (triple a))
      (fun _ _ _ => ()) (fun a _ f other => garble a
        (unpadded (C a).output (inputsOf ((C a).run f.2.1)) τ f (fun i => (other i).1) +
          alongInputs (G a) (inputsOf ((C a).run f.2.1)) fun i => (other i).2))
      (.of_forall fun a _ => experiment_eq _ _ _ _ τ) (.of_forall fun a _ => ?_)
    simp only [Law.pi_prod, unif_fun (I a) (V a)]
    rfl
  -- Then the gates are hidden.
  have sum := Hybrid.average gates (fun a (_ : Unit) =>
    ((fixedLaw (I a) (strings w a) (summands w a) (triple a)).prod ((simulate a).iid (I a))).map fun x =>
      (⟨(C a).run x.1.2.1, (C a).isRun _⟩, unpadded (C a).output (inputsOf ((C a).run x.1.2.1)) τ x.1 x.2)) (by fast)
  refine Hybrid.trans pads (sum.congr_eventually (.of_forall fun _ _ => rfl) (decodes.mono fun a decodes _ => ?_))
  refine Law.ext' fun φ => ?_
  simp only [fixedLaw, Law.ex_bind, Law.ex_map, Law.ex_prod]
  refine Law.ex_congr _ fun U => ((Law.ex_congr_support _ fun z mem => ?_).trans (Law.ex_const _ _)).symm
  have sparse := ((mem_support_fixedWeight (summands_le_strings w a)).1 mem).trans_le (summands_le w a)
  have value (H T) (Γ : I a → K a → V a) := codeword_unpadded ((C a).isRun z).constant τ (U, z, H, T) (decodes z sparse) Γ
  simp only [value, Law.ex_const]

/-- **Step 8.** Behind the garbling, a sum of errors of triples looks like a uniform family. -/
theorem errors_alike_uniform (slots : Sized (fun a => Slot (I a) (K a)) w) (hw : Admissible α w)
    (decodes : ∀ᶠ a in large α, (C a).Decodes (q a)) (gates : RevealsOnlySum (fun a => (C a).gates) garble ideal) :
    (fun a => (((triple a).map errorOf).iid (I a)).bind fun E => ideal a (∑ i, E i)) ≈ₕ
      fun a => (unif (V a)).bind (ideal a) := by
  have reveals := experiment_reveals_sum hC word hgarble hK add uniform decodes gates
  refine (((Hybrid.symm (reveals 0)).trans (experiment_hides_bit hC word hgarble hK add uniform slots hw)).trans
    (reveals 1)).congr (fun a _ => ?_) fun a _ => ?_
  · simp only [zero_smul, zero_add, Law.bind_const, Law.pi_map, Law.map_bind]
  · simp only [one_smul]
    refine Eq.symm ((Law.bind_comm _ _ _).trans ((Law.bind_congr _ fun T => ?_).trans (Law.bind_const _ _)))
    exact congrArg (Law.bind · (ideal a)) (law_add_right (∑ i, errorOf (T i)))

end PlantedXor.Garbling
