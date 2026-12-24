import ThreeXors.Background.Garbling.CostOfChainGarbling
import ThreeXors.PublicKeys.CompressingObfuscator.WiresOfLocalEncoding
import ThreeXors.PublicKeys.PathHiding.EncodingsOfAllPrograms

/-! # Local encodings of circuits

Lemma 14.4 without its claim on running time. A generator with small branching programs gives every circuit a γ-local
randomized encoding of polynomial size (`exists_local_encoding_of_circuit`). The circuit is garbled with chains of keys,
and the garbling is then encoded perfectly. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Obf

open Pke.Keys

open Garble in
/-- Steps 1 and 2 of Lemma 14.4. Garbling a circuit with chains of keys, with its input as the hidden input, gives a
randomized encoding whose bits have small branching programs. -/
private theorem exists_garbling {X Y : Type} [Bits X] [Bits Y] [AddCommGroup Y] [LinearBits Y] {g : X → Y}
    {n c s S S' M : ℕ} {ε : ℝ} {G : V n → V n × F2} (hg : HasCirc g s) (hG : ShallowStep n c S ε G)
    (hM : len X + len Y + s + n + c + 2 ≤ M) (size : S' + M ^ 8 ≤ S) :
    ∃ (r e : ℕ) (E : X → V r → V e) (dec : V e → Y), r + e ≤ M ^ 20 ∧ HasCirc dec (M ^ 20) ∧
      HasProgs (fun p : X × V r => E p.1 p.2) (M ^ 20) ∧ (∀ x ρ, dec (E x ρ) = g x) ∧
      ∀ x x', g x = g x' → law (E x) ≈[S', (M ^ 20 : ℕ) * ε] law (E x') := by
  classical
  have two : 2 ≤ M := by omega
  have hn : n ≤ M := by omega
  have hc : c ≤ M := by omega
  have hY : len Y ≤ M := by omega
  -- A programmable circuit computes `g` from its hidden inputs and ignores its two public inputs.
  obtain ⟨C, hC⟩ := hasCirc_iff_gates.1 hg
  have computes := (C.rename .inl id).computes_net (0 : F2) 1 zero_ne_one
  simp only [Gates.run_rename, Sum.elim_inl, id] at computes
  generalize (C.rename .inl id).net (0 : F2) 1 = N at computes
  let Γ := Idx X ⊕ Fin s ⊕ Idx Y
  have hΓ : Fintype.card Γ ≤ M := by
    simp only [Γ, Fintype.card_sum, card_idx, Fintype.card_fin]
    omega
  -- Each chain holds one key for each bit of a pad.
  obtain ⟨χ, hχ⟩ := exists_isRenaming (Pads n Γ)
  have hL : len (Pads n Γ) ≤ M ^ 6 := by
    simp only [len_fun, len_prod, len_F2, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    monomial_bound two
  generalize len (Pads n Γ) = L at χ hχ hL
  -- Write the coins and the garbling as strings. The first three goals bound the lengths, the decoder and the branching
  -- programs.
  obtain ⟨φ, hφ⟩ := exists_isRenaming (Chains n L Γ × (F2 → F2 → Pads n Γ))
  obtain ⟨ψ, hψ⟩ := exists_isRenaming (Links n L Γ × Garbled n Γ (Idx Y))
  refine ⟨_, _, fun x ρ => ψ (idleGarble G χ.symm N (bits x) (φ.symm ρ)),
    fun y => ofBits Y id (chainEvaluate G χ.symm N 0 0 (ψ.symm y)), ?_, ?_, ?_, fun x ρ => ?_, fun x x' same => ?_⟩
  · simp only [len_fun, len_prod, len_F2, Fintype.card_prod, Fintype.card_fin, ZMod.card, card_idx]
    monomial_bound two
  · refine ((isProj_ofBits id).comp_circ
      ((hasCirc_chainEvaluate hG.circ hχ.proj_symm N 0 0).comp_proj hψ.proj_symm)).mono ?_
    simp only [card_idx]
    monomial_bound two
  · have := hφ.proj_symm
    refine (hψ.proj.comp_progs (hasProgs_chainGarble hG.prog hχ.proj_symm N (by fun_prop) (by fun_prop) (by fun_prop))
      (by omega)).mono ?_
    monomial_bound two
  -- Evaluating the garbling gives the value of `g`.
  · refine Faithful.inj (funext fun j => (bit_ofBits ..).trans ?_)
    rw [ψ.symm_apply_apply, chainEvaluate_idleGarble G χ.symm computes]
    exact congrFun (hC x) j
  -- Inputs with the same value have indistinguishable garblings.
  · have loss : L * (c + n) ≤ M ^ 8 := by monomial_bound two
    exact (idleGarble_indist computes hG.secure hG.circ (by omega) hχ.proj_symm φ.symm hψ.proj
      (by rw [hC, hC, same])).mono le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by monomial_bound two)) hG.secure.nonneg)

/-- **Lemma 14.4.** The encoding always decodes to the value of `g`, and inputs with the same value have
indistinguishable encodings. One polynomial `Z` bounds its length, its decoder and the loss in security. -/
theorem exists_local_encoding_of_circuit : ∃ k, ∀ {X Y : Type} [Bits X] [Bits Y] [AddCommGroup Y] [LinearBits Y]
    {g : X → Y} {n c s S S' Z : ℕ} {ε : ℝ} {G : V n → V n × F2}, HasCirc g s → ShallowStep n c S ε G →
    Z = (len X + len Y + s + n + c + 2) ^ k → S' + Z ≤ S →
    ∃ (r e : ℕ) (w : Wires X r e) (dec : V e → Y), r + e ≤ Z ∧ HasCirc dec Z ∧ (∀ x ρ, dec (w.enc x ρ) = g x) ∧
      ∀ x x', g x = g x' → law (w.enc x) ≈[S', Z * ε] law (w.enc x') := by
  refine ⟨20 * 81, fun {X Y} _ _ _ _ g n c s S S' Z ε G hg hG hZ size => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = len X + len Y + s + n + c + 2 := ⟨_, rfl⟩
  have two : 2 ≤ M := by omega
  have hX : len X ≤ M := by omega
  have grow {k l : ℕ} (le : k ≤ l) : M ^ k ≤ M ^ l := Nat.pow_le_pow_right (two_pos.trans_le two) le
  rw [← hM] at hZ
  subst hZ
  -- Garble the circuit, and then encode the garbling perfectly.
  obtain ⟨r₀, e₀, E₀, dec₀, lens₀, circ₀, prog, correct₀, hides⟩ :=
    exists_garbling hg hG hM.ge ((Nat.add_le_add_left (grow (by omega)) S').trans size)
  simpa only [← pow_mul] using exists_wires_of_hasProgs (M := M ^ 20) (by monomial_bound two) (by monomial_bound two)
    lens₀ circ₀ prog correct₀ (fun x x' same => (hides x x' same).mono le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (grow (by omega))) hG.secure.nonneg))

end Pke.Obf
