import ShallowCiphers.CircularSecurity.ExtraBit
import ShallowCiphers.Definitions.OtherHypotheses

/-! # The generalized hint problem from key-dependent messages (Lemma 9.17)

Let the hidden bits be a key and one more bit. Let the public parameter be an encryption of the labels under that key, which
the map decrypts. An instance is then a uniform table together with an encryption of its selected entries. Once the table
is fixed, each bit of a selected entry depends on one bit of the key, which makes it an affine function. So the ciphertexts
might as well encrypt 0, and then nothing depends on the extra bit. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

/-- The entries of the table Y that the extra bit and the key select. -/
def selected {k : ℕ} {P : Type} (Y : Fin (k + 1) → F2 → P) (b : F2) (key : Str k) (i : Fin (k + 1)) : P :=
  Y i ((Fin.cons b key : Str (k + 1)) i)

/-- The argument for any way of encrypting the labels. -/
theorem encrypted_labels_hide {Ω R : Type} [Bits R] {k L Z : ℕ} {ε η : ℝ} {decrypt : R × Str (k + 1) → Fin (k + 1) → Str L}
    (solved : HintSolved decrypt 0 Z η) (coins : Law Ω) (key : Ω → Str k) (encrypt : Ω → (Fin (k + 1) → Str L) → R)
    (decrypts : ∀ b ω labels, decrypt (encrypt ω labels, Fin.cons b (key ω)) = labels)
    (hides : ∀ b Y, (coins.map fun ω => encrypt ω (selected Y b (key ω))) ≈[Z, ε] coins.map fun ω => encrypt ω 0) :
    η ≤ ε := by
  refine solved.advantage_le (coins.prod (unif _)) (fun (ω, labels) => encrypt ω labels) (fun (ω, _) => key ω)
    ((unif _).bind fun Y => coins.map fun ω => (encrypt ω 0, Y)) fun b => ?_
  -- The labels are uniform, so we may draw the whole table first and encrypt its selected entries.
  simp only [Law.prod_bind, decrypts, planted_uniform_labels]
  rw [show (coins.bind fun ω => law fun Y => _) = _ from Law.bind_comm ..]
  exact Indist.bind _ fun Y => (hides b Y).map_proj (f := fun c => (c, Y)) (by fun_prop)

/-! ## Affine functions, one bit at a time -/

/-- A bit of a selected entry is an affine function of the key. -/
theorem selected_is_affine {k L : ℕ} (Y : Fin (k + 1) → F2 → Str L) (b : F2) (i : Fin (k + 1)) (j : Fin L) :
    ∃ (a : Str k) (a₀ : F2), ∀ key, a ⬝ᵥ key + a₀ = selected Y b key i j := by
  cases i using Fin.cases with
  | zero => exact ⟨0, Y 0 b j, by simp [selected]⟩
  | succ i =>
    refine ⟨Pi.single i (Y i.succ 0 j + Y i.succ 1 j), Y i.succ 0 j, fun key => ?_⟩
    rw [single_dotProduct, add_comm]
    exact (F2.apply_eq (Y i.succ · j) (key i)).symm

namespace SecretKeyScheme
variable {T : ℕ} (S : SecretKeyScheme T) (L : ℕ)

/-- The parameter holds one ciphertext for each bit of each label. -/
def decryptLabels (p : (Fin ((S.keyLength + 1) * L) → Str S.ciphertextLength) × Str (S.keyLength + 1)) :
    Fin (S.keyLength + 1) → Str L :=
  fun i j => S.dec (Fin.tail p.2, p.1 (finProdFinEquiv (i, j)))

theorem hasCirc_decryptLabels : HasCirc (S.decryptLabels L) ((S.keyLength + 1) * (L * T)) := by
  simpa using HasCirc.pi_const (f := S.decryptLabels L) fun i => .pi_const fun j =>
    S.small.2.2.comp_proj (IsProj.id.snd.tail.prodMk ((IsProj.apply _).comp IsProj.id.fst))

theorem AffineKDM.hides {S : SecretKeyScheme T} {L Z : ℕ} {η : ℝ} (secure : S.AffineKDM Z)
    (few : (S.keyLength + 1) * L ≤ Z) (solved : HintSolved (S.decryptLabels L) 0 (Z - (S.keyLength + 1) * L) η) :
    η ≤ 1 / Z := by
  let place := (finProdFinEquiv (m := S.keyLength + 1) (n := L)).symm
  refine encrypted_labels_hide solved (unif (Str S.keyLength × (Fin _ → Str S.coins))) Prod.fst
    (fun ω labels t => S.enc ω.1 (labels (place t).1 (place t).2) (ω.2 t))
    (fun b ω labels => funext₂ fun i j => (S.correct ..).trans (by rw [Equiv.symm_apply_apply])) fun b Y => ?_
  choose a a₀ affine using fun t => selected_is_affine Y b (place t).1 (place t).2
  simp only [← affine]
  exact secure _ few a a₀

end SecretKeyScheme

theorem generalized_of_affineKDM {γ γ' : ℝ} (one_lt : 1 < γ') (gap : γ' < γ)
    (secure : ∀ᶠ m in atTop, ∃ S : SecretKeyScheme m, S.AffineKDM (expSize γ m.log2)) :
    GeneralizedHintProblemIsHard γ' := by
  refine ⟨4, ?_⟩
  -- The adversary can afford one query for each bit of the labels, and the solver.
  have affords : ∀ᶠ m : ℕ in atTop, (m + 1) * m + expSize γ' m.log2 < expSize γ m.log2 := by growth
  filter_upwards [secure, affords, eventually_ge_atTop 8] with m ⟨S, secure⟩ affords large
  obtain ⟨short_key, short_ciphertext, -⟩ := S.small
  have hard : ¬HintSolved (S.decryptLabels m) 0 (expSize γ' m.log2) (1 / expSize γ' m.log2) := fun solved =>
    have queries : (S.keyLength + 1) * m ≤ (m + 1) * m := by gcongr
    (secure.hides (by omega) (solved.mono (by omega) le_rfl)).not_gt <|
      one_div_lt_one_div_of_lt (Nat.cast_pos.2 (expSize_pos ..)) (Nat.cast_lt.2 (by omega))
  refine exists_hard_map_on_strings hard ((S.hasCirc_decryptLabels m).mono (by monomial_bound large)) ?_ ?_ <;>
  · simp only [len_fun, len_F2, Fintype.card_fin]
    monomial_bound large

/-! ## Projections, all in one message -/

namespace BlockScheme
variable {m T : ℕ} (S : BlockScheme m T)

/-- The parameter is one ciphertext, with a block for each label. -/
def decryptLabels (p : Str S.ciphertextLength × Str (m + 1)) : Fin (m + 1) → Str m := S.dec (Fin.tail p.2, p.1)

theorem hasCirc_decryptLabels : HasCirc S.decryptLabels T := S.small.2.comp_proj (by fun_prop)

theorem ProjectionKDM.hides {S : BlockScheme m T} {Z : ℕ} {η : ℝ} (secure : S.ProjectionKDM Z)
    (solved : HintSolved S.decryptLabels 0 Z η) : η ≤ 1 / Z := by
  refine encrypted_labels_hide solved (unif (Str m × Str S.coins)) Prod.fst (fun ω labels => S.enc ω.1 labels ω.2)
    (fun _ _ _ => S.correct ..) fun b Y => ?_
  have one_bit (i : Fin (m + 1)) (j : Fin m) : ∃ (t : Fin m) (f : F2 → F2), ∀ key, f (key t) = selected Y b key i j :=
    i.cases ⟨j, fun _ => Y 0 b j, fun _ => rfl⟩ fun t => ⟨t, (Y t.succ · j), fun _ => rfl⟩
  choose position f same using one_bit
  have hides := secure position f
  simp only [same] at hides
  exact hides

end BlockScheme

theorem ProjectionKDMExists.generalized {γ γ' : ℝ} (secure : ProjectionKDMExists γ) (one_lt : 1 < γ') (gap : γ' < γ) :
    GeneralizedHintProblemIsHard γ' :=
  let ⟨_, secure⟩ := secure
  generalized_of_extra_bit one_lt gap <| secure.mono fun _ ⟨S, secure⟩ =>
    ⟨_, S.small.1, S.decryptLabels, S.hasCirc_decryptLabels, fun _ => secure.hides⟩

end ShallowCiphers
