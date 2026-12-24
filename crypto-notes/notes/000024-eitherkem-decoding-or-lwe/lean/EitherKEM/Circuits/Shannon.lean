import EitherKEM.Circuits.Shannon.Encryption
import EitherKEM.Circuits.Shannon.Keys
import EitherKEM.Definitions.Scheme
/-!
# The cost of ShannonKEM (Lemma 10.3)

Nearly all the gates go to the message decoder, which is part of the implementation. The decoding table costs much
less, so we compute it afresh for each decapsulation.
-/
noncomputable section
namespace EitherKEM
open Sum ShannonKEM.KEM Circuits
open Complexity (HasCirc IsProj len)
open ShannonKEM (Bits flat)
variable {α : Type} [Wired α] {L : Level}

namespace Circuits.Shannon

theorem hasCirc_relabel {P : Params} (X : P.Implementation) :
    HasCirc (fun p : P.PublicKey × P.Ciphertext => X.relabel p.1 p.2) (P.digestGates + len P.Ciphertext) :=
  (hasCirc_add_tagPad X.pkh).mono (Nat.add_le_add_right (by have := X.small; omega) _)

theorem hashCircuit_derive {P : Params} (X : P.Implementation) :
    HashCircuit (fun H (p : P.PublicKey × Seed × P.Ciphertext) => X.derive H p.1 p.2.1 p.2.2) P.digestGates 1 := by
  have given := IsProj.id (α := P.PublicKey × Seed × P.Ciphertext)
  have all := IsProj.id (α := (P.PublicKey × Seed × P.Ciphertext) × Bits (Fin 448))
  have digest := isProj_bitAt all.snd
  have input := hasCirc_hashInput (P := P) 20 (hasNumber_toNumber (fun i => digest (P.m + 256 + i)) 56) all.fst.snd.fst
    (isProj_slice digest P.m) ((isProj_comp all.fst.snd.snd inl).sumElim (isProj_slice digest 0))
  have key := ((HashCircuit.call (B := Bits (Fin 1088)) .id).comp (.circuit input)).select
    (isProj_slice (k := P.keyLength) (isProj_bitAt .id) 0)
  exact (((HashCircuit.circuit (hasCirc_digest X.pkh X.digest given.fst given.snd.snd)).share key).mono
    (by have := X.small; omega) le_rfl).congr fun _ _ => rfl

/-- The recipient strips the components and the slot strings, and runs the message decoder. -/
theorem hashCircuit_decrypt (listed : L ∈ levels) (X : L.Implementation) {sk : α → L.code.SecretKey}
    {ct : α → L.code.Ciphertext} (hseed : IsProj fun x => (sk x).seed) (hvectors : IsProj fun x => (sk x).vectors)
    (hct : IsProj ct) :
    HashCircuit (fun H x => X.shannon.decrypt H (sk x) (ct x)) (2 * L.d / 3 + 2 ^ 9 * L.d) (11 * L.d / 2 ^ 22) := by
  obtain ⟨table, masks, read⟩ := exists_masks L.code
  have given := IsProj.id (α := α × Bits (Fin L.code.k ⊕ Fin L.code.ℓA))
  have strip := HasCirc.pi_const fun i => hasCirc_add_dot (isProj_at given.snd (inr i)) (isProj_comp given.snd inl)
    (isProj_comp (isProj_at (hvectors.comp given.fst) i) inr)
  have slots := HashCircuit.pi fun s : Fin L.code.slots => (hashCircuit_row L.code hseed
    (.const ((Nat.add_lt_add_left s.2 L.code.k).trans (by count_at listed)))).andThen strip
  have received := HasCirc.pi_const fun j : Fin L.code.ℓB =>
    strip.comp_proj (IsProj.id.prodMk (isProj_comp hct fun i => inr (inr (inl (j, i)))))
  have all := IsProj.id (α := L.code.code.Masks × (Fin L.code.slots → Bits (Fin L.code.ℓA)) ×
    (Fin L.code.ℓB → Bits (Fin L.code.ℓA)))
  have decoder := hasCirc_eval X.decoder
    (v := fun y : L.code.code.Masks × _ × _ => (L.code.code.read y.1).uncurry ⧺
      (fun s i => flat y.2.1 (s * L.code.ℓA + i)).uncurry ⧺ flat y.2.2)
    (Sum.rec (fun _ => isProj_flat all.fst _) (Sum.rec (fun _ => isProj_flat all.snd.fst _) (isProj_flat all.snd.snd)))
  refine ((((masks.comp_proj (isProj_comp hct (inr ∘ inl))).prodMk (slots.prodMk (.circuit received))).map
    (decoder.mono X.small.1)).mono (by count_at listed) (by count_at listed)).congr fun H x => ?_
  rw [X.decodes, ← read]
  rfl

/-- Decapsulation, with its validity bit, as one comparison. -/
theorem decaps_eq {P : Params} (X : P.Implementation) (H : P.Hash) (sk : P.SecretKey) (ct : P.Ciphertext) :
    let pk := Params.publicKey H sk
    let core := X.relabel pk ct
    let x := Params.saltOf core ⧺ X.decrypt H sk core
    ((if (X.recover H sk core).isSome then 1 else 0 : Bits Unit), X.decaps H sk ct) =
      if Params.encrypt H pk x = core then (1, X.derive H pk (Params.preKey H pk x) core)
      else (0, X.derive H pk sk.ζ core) := by
  intro pk core x
  by_cases valid : Params.encrypt H pk x = core
  · rw [ite_eq_left valid, Params.Implementation.decaps, show X.recover H sk core = _ from ite_eq_left valid]
    rfl
  · rw [ite_eq_right valid, Params.Implementation.decaps, show X.recover H sk core = _ from ite_eq_right valid]
    rfl

end Circuits.Shannon

/-- **Lemma 10.3, for ShannonKEM.** The public key, ζ and the secret vectors are stored. -/
theorem shannon_costs (listed : L ∈ levels) (X : L.Implementation) :
    X.shannonKEM.Costs (513 * L.d + L.d / 2) (L.d / 2 ^ 17 - 1) where
  encaps x := by
    have all := IsProj.id (α := L.code.PublicKey × Seed × L.code.Ciphertext)
    have encrypt := (Shannon.hashCircuit_encrypt listed).comp_proj (IsProj.id.prodMk (.const x))
    have relabel := (Shannon.hasCirc_relabel X.shannon).comp_proj (all.fst.prodMk all.snd.snd)
    refine ((encrypt.share ((HashCircuit.circuit relabel).prodMk (Shannon.hashCircuit_derive X.shannon))).mono
      ?_ ?_).congr fun _ _ => rfl
    all_goals count_at listed
  decaps σ := by
    obtain ⟨found, sk, keyGen, generated⟩ := Shannon.exists_keyGen listed σ
    have ok := keyGen.select IsProj.id.fst
    have ζ := keyGen.select IsProj.id.snd.fst
    have vectors := keyGen.select (Shannon.isProj_uncurry.comp IsProj.id.snd.snd.snd)
    have pk := (Shannon.hashCircuit_publicKey listed (sk := fun y : _ × _ => ⟨y.1, y.2, 0⟩) IsProj.id.fst
      IsProj.id.snd).comp (keyGen.select IsProj.id.snd.snd)
    have orZero (ι : Type) [Finite ι] := (Decides.eq_const (IsProj.id.fst.hasCirc (s := 0)) true).ite
      (IsProj.id.snd.hasCirc (s := 0)) ((IsProj.const (0 : Bits ι)).hasCirc (s := 0))
    have setup := ok.prodMk <| ((ok.prodMk pk).map (orZero _)).prodMk <| ((ok.prodMk ζ).map (orZero _)).prodMk <|
      pk.append (ζ.append vectors)
    -- From here on, the input is what was stored and the core ciphertext.
    let Stored := L.code.KeyPosition ⊕ Fin 320 ⊕ Fin L.code.ℓA × (Fin L.code.k ⊕ Fin L.code.k)
    have given := IsProj.id (α := Bits Stored × L.code.Ciphertext)
    have stored := isProj_comp given.fst inl
    have message := Shannon.hashCircuit_decrypt listed X
      (sk := fun y : Bits Stored × _ => ⟨y.1 ∘ inl ∘ inl, fun i c => y.1 (inr (inr (i, c))), 0⟩)
      (isProj_comp stored inl) (.pi fun _ => isProj_comp given.fst _) given.snd
    have again := (Shannon.hashCircuit_encrypt listed).comp
      ((HashCircuit.wires stored).prodMk ((HashCircuit.wires (isProj_comp given.snd inl)).append message))
    have derive := (Shannon.hashCircuit_derive X.shannon).comp_proj
      ((stored.comp IsProj.id.fst).prodMk (IsProj.id.snd.prodMk IsProj.id.fst.snd))
    have decaps := (hashCircuit_compare given.snd (isProj_comp given.fst (inr ∘ inl)) again derive).comp <| .circuit <|
      (given.fst.hasCirc (s := 0)).prodMk ((Shannon.hasCirc_relabel X.shannon).comp_proj (stored.prodMk given.snd))
    refine ⟨Stored, inferInstance, fun H => Params.publicKey H (sk H) ⧺ (sk H).ζ ⧺ (sk H).vectors.uncurry, _,
      by unfold Stored; count_at listed,
      (setup.mono (by count_at listed) (by count_at listed)).congr fun H _ => ?_,
      decaps.mono (by count_at listed) (by count_at listed), fun H ct succeeds => ?_⟩
    · simp only [Level.Implementation.shannonKEM, generated]
      cases found H <;> rfl
    · simp only [Level.Implementation.shannonKEM, generated] at succeeds ⊢
      cases works : found H
      · simp [works] at succeeds
      exact (Shannon.decaps_eq X.shannon H (sk H) ct).symm

end EitherKEM
