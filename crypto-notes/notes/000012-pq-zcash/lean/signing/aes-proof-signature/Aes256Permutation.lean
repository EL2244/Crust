import Aes256Circuit
import OneWayness
/-! AES-256 as a family of permutations, Lemma 4 for the key map pk, and a vector of the reference code. -/
open Finset
namespace AesProofSig
open AesBytes

lemma sb_inj : Function.Injective sb := fun a b h => by
  have := congrArg linInv (add_right_cancel h); rwa [linInv_ok.2, linInv_ok.2, inv_inj] at this
lemma col4 {a b c d a' b' c' d' : B} (e0 : β 2 * a + β 3 * b + c + d = β 2 * a' + β 3 * b' + c' + d')
    (e1 : β 2 * b + β 3 * c + d + a = β 2 * b' + β 3 * c' + d' + a') (e2 : β 2 * c + β 3 * d + a + b = β 2 * c' + β 3 * d' + a' + b')
    (e3 : β 2 * d + β 3 * a + b + c = β 2 * d' + β 3 * a' + b' + c') : a = a' := by
  obtain ⟨h0, h1, h2, h3⟩ : β 14 * β 2 + β 11 + β 13 + β 9 * β 3 = 1 ∧ β 14 * β 3 + β 11 * β 2 + β 13 + β 9 = 0 ∧
    β 14 + β 11 * β 3 + β 13 * β 2 + β 9 = 0 ∧ β 14 + β 11 + β 13 * β 3 + β 9 * β 2 = 0 := by decide +kernel
  linear_combination β 14 * e0 + β 11 * e1 + β 13 * e2 + β 9 * e3 - (a - a') * h0 - (b - b') * h1 - (c - c') * h2 - (d - d') * h3
lemma mix_inj {s s' : ℕ → B} (h : ∀ i < 16, mix s i = mix s' i) (i) (hi : i < 16) : s i = s' i := by
  have e := fun k => h (i / 4 * 4 + (i + k) % 4) (by omega)
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  interval_cases i <;> exact col4 e0 e1 e2 e3
lemma sr_onto : ∀ i < 16, ∃ j < 16, sr j = i := by decide
def ext {n : ℕ} (c : Fin n → B) (i : ℕ) : B := if h : i < n then c ⟨i, h⟩ else 0
lemma aes_inj (z : ℕ → B) : Function.Injective fun (c : Fin 16 → B) (i : Fin 16) => aes256 z (ext c) i := fun c c' h => by
  have back : ∀ r, (∀ i < 16, sin (ks z) (ext c) r i = sin (ks z) (ext c') r i) → c = c' := fun r => by
    induction r with
    | zero => intro h; funext i; simpa [sin, ext] using h i i.2
    | succ r ih =>
      intro h
      refine ih fun i hi => ?_
      obtain ⟨j, hj, rfl⟩ := sr_onto i hi
      exact sb_inj (mix_inj (fun i hi => add_right_cancel (h i hi)) j hj)
  refine back 13 fun i hi => ?_
  obtain ⟨j, hj, rfl⟩ := sr_onto i hi
  exact sb_inj (add_right_cancel ((aes256_rounds _ _ hj).symm.trans ((congrFun h ⟨j, hj⟩).trans (aes256_rounds _ _ hj))))
/-- AES-256 as a family of permutations. -/
noncomputable def aesP (z : Fin 32 → B) : Equiv.Perm (Fin 16 → B) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (aes_inj (ext z)))
/-- The blocks 00 00 .. 00, 01 00 .. 00 and 02 00 .. 00. -/
def blk : Fin 3 ↪ (Fin 16 → B) := ⟨fun k j => if j = 0 then β k else 0, fun a b h => by
  have := congrFun h 0
  revert a b; decide +kernel⟩
lemma aesP_pk (z : Fin 32 → B) (i : Fin 16) : aesP z (blk 0) i = pk (ext z) i ∧ aesP z (blk 1) i = pk (ext z) (16 + i) := by
  have e : ∀ (k : Fin 3) b, (∀ j : Fin 16, blk k j = cb b j) → ext (blk k) = cb b := fun k b h => funext fun j => by
    unfold ext; split_ifs with c
    · exact h ⟨j, c⟩
    · rw [cb, if_neg (by omega)]
  refine ⟨?_, ?_⟩ <;> show aes256 _ _ _ = _
  · rw [e 0 false (by decide +kernel), pk, if_pos i.2]
  · rw [e 1 true (by decide +kernel), pk, if_neg (by omega), Nat.add_sub_cancel_left]

/-- Lemma 4 for pk and one key: an inverter A, given the two halves of pk z, returns a key with the same image with
at most the advantages of D2 and D3 against AES-256 at the three blocks. -/
theorem ow_pk {Ω : Type} [Fintype Ω] (A : Ω → (Fin 16 → B) × (Fin 16 → B) → Fin 32 → B) :
    pr (fun p : Ω × (Fin 32 → B) => ∀ i < 32,
      pk (ext (A p.1 (fun j => pk (ext p.2) j, fun j => pk (ext p.2) (16 + j)))) i = pk (ext p.2) i) ≤
      (pr (fun p : Ω × (Fin 32 → B) => D2 aesP blk (A p.1) (aesP p.2)) - pr (fun p : Ω × Equiv.Perm _ => D2 aesP blk (A p.1) p.2)) +
      (pr (fun p : Ω × (Fin 32 → B) => D3 aesP blk (A p.1) (aesP p.2)) - pr (fun p : Ω × Equiv.Perm _ => D3 aesP blk (A p.1) p.2))
        / (1 - 4 / 2 ^ 128) := by
  have h : Fintype.card (Fin 16 → B) = 2 ^ 128 := by rw [Fintype.card_fun, card_B]; simp
  have := ow_prp aesP blk A (by rw [h]; norm_num) (by rw [h, Fintype.card_fun, card_B]; simp)
  rw [h, Nat.cast_pow, Nat.cast_ofNat] at this
  refine (pr_mono fun p e => ?_).trans this
  have f : ∀ z, (aesP z (blk 0), aesP z (blk 1)) = (fun j : Fin 16 => pk (ext z) j, fun j : Fin 16 => pk (ext z) (16 + j)) :=
    fun z => Prod.ext (funext fun i => (aesP_pk z i).1) (funext fun i => (aesP_pk z i).2)
  simp only [f]
  exact Prod.ext (funext fun i => e i (by omega)) (funext fun i => e _ (by omega))

/-- The zero statement has no preimage. -/
theorem no_pre (z) : ¬ ∀ i < 32, pk z i = (0 : ℕ → B) i := fun h => by
  have e : ∀ b, ext (fun j : Fin 16 => cb b j) = cb b := fun b => funext fun j => by
    unfold ext; split_ifs with h
    · rfl
    · rw [cb, if_neg (by omega)]
  have := aes_inj z (a₁ := fun j => cb false j) (a₂ := fun j => cb true j) (funext fun i => by
    have a := h i (by omega); have b := h (16 + i) (by omega)
    rw [pk, if_pos i.2] at a; rw [pk, if_neg (by omega), Nat.add_sub_cancel_left] at b
    simp only [e]; exact a.trans b.symm)
  have := congrFun this 0
  simp [cb] at this

/-- Byte i of the n-byte string s. -/
def byteOf (n s i : ℕ) : B := β (s >>> (8 * (n - 1 - i)))
instance (q v) : Decidable (Sat q v) := by unfold Sat; infer_instance
/-- The public key and the wires that the reference code computes for the key 00 01 .. 1f satisfy the circuit,
and the key read off them is that key. -/
theorem reference_wires :
    let q := byteOf 32 0xf29000b62a499fd0a9f39a6add2e7780c7b519846a11411cd6ac07cb03f801a8
    let v := byteOf 496 0x001f141891080ca6536204489db4c815b9424cd264df5c39a1d9c3b9816f1679cb925d46cd675aaf387a84a8d35853a97362414f42f60c301ed80bcf74c4e930e180b17744994ec9fdbfcdac36dc40ec39e4783c9a30e812ef7f038b08a70b7185ce9c27a06f80deb261513bd0c577c25f8a4a458d2230afbb68130a90bf0a621b6ec857381143e7bd682951949ecc586307fe47af9edb472a30ee1541b6fce0fc9e49c0ec6a57b829276192dc52a9c41c66dbc1c358bfd49b5744f015297fcfc73ecc1af089b2b054cc83e021fbc9f1b5253b5af60fca35fd231ad5d38a851921e4a9db4ef1eb1ab0eb383fdd3e6123556fc84f8ce5284a6e535217af7b3384f4aa168bed59a9b9247321b4016ffd7479059b0652dd603b6afb164ae41b933d00e452943e0520ed9f77d1a5fa54c552d6ab1e50f47b9ac3f0efcdcf61a70c3401f78f8f555f8dcbc1fe1ef80554135a6fb258855a56ca6e2339223bb9361f0baa14dcf20f5a434bdd4ae9780a97b4c9aa7a824f142ec004d4c1a0a74d8e49db00dc7b2b7a10853338e3e260b5439eb280f3a696b62abc94827b03fd0dd55b2bc711a3ff6523d9bd6a977e0c18d33ae60fb23eec3360a85ea6e971431b74ff7604700420d68c3ffd1aed6a0edd23ff0422dee4de7820b2961f00000000000000101112131415161718191a1b1c1d1e1f
    Sat q v ∧ ∀ i < 32, key q v i = β i := by decide +kernel
end AesProofSig
#print axioms AesProofSig.ow_pk
#print axioms AesProofSig.no_pre
#print axioms AesProofSig.reference_wires
