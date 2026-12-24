import PathHiding.Encryption.IdealGame
import PathHiding.Encryption.Security
import Shared.Cryptography.Spaces

/-!
# Security against chosen ciphertexts (Section 4.4 and Proposition 9.4)

The view of Theorem 9.3(b) is enough to run the whole attack. The punctured key decapsulates every other ciphertext, and the
session key serves for the challenge's own. In the real world this is the chosen-ciphertext game, and in the ideal world it
is the game of the file `IdealGame`.

The paper refuses the queries that begin like the challenge, and uses a second distinguisher to bound the harm. Answering
them leaves that bound to the ideal world, so one distinguisher is enough.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

namespace Scheme
variable {N S σ c : ℕ} (K : Scheme N) (choose : (Ciphertext N → Option F2) → K.PublicKey → (F2 → F2) × Str σ)
  (guess : (Ciphertext N → Option F2) → Str σ × Ciphertext N → F2)

/-- Decapsulation from what the attacker is shown. -/
def decapsulateWith (s : Shown N) (y : Blocks N) : SessionKey N :=
  ((K.tree.punctured _).value (dummy (lastWord s.1.1) s.2 (s.1, 0)) (lastWord y)).1.2

theorem decapsulateWith_eq (sk : Str N) (t : Tag N) :
    K.decapsulateWith (t, K.tree.coPath sk (lastWord t.1)) = patch (K.decapsulate sk) t := by
  funext y
  simp only [decapsulateWith, TreeProgram.value_dummy, lastWord_injective.eq_iff, patch, Function.update_apply, decapsulate]
  split_ifs <;> rfl

/-- The distinguisher that runs the attack. -/
def runAttack (b : F2) (view : K.View) : F2 := play choose guess (K.decapsulateWith view.2) view.1 view.2.1 b

theorem view_map_runAttack (draw : K.PublicKey → Law (Tag N)) (b : F2) :
    (K.view draw).map (K.runAttack choose guess b) =
      K.keyGen.bind fun k => (draw k.1).map fun t => play choose guess (patch (K.decapsulate k.2) t) k.1 t b := by
  simp only [view, Law.bind_map, Law.map_map, runAttack, decapsulateWith_eq]

/-- In the real world it plays the chosen-ciphertext game, unless the keys are among the few that err. -/
theorem game_close (correct : K.PartsAreCorrect) (b : F2) :
    Close (1 / 2 ^ N) (K.encryption.ccaGame choose guess b) (K.real.map (K.runAttack choose guess b)) := by
  have game : K.encryption.ccaGame choose guess b =
      K.keyGen.bind fun k => law fun x => play choose guess (K.decapsulate k.2) k.1 (K.encapsulate k.1 x) b := by
    simp only [Encryption.ccaGame, encryption, law_map]
    rfl
  rw [game, real, view_map_runAttack]
  refine (Close.of_bad _ fun k good => ?_).mono (encapsulation_is_correct N K correct)
  have same (x : Secret N) : patch (K.decapsulate k.2) (K.encapsulate k.1 x) = K.decapsulate k.2 :=
    Function.update_eq_self_iff.2 (not_not.1 (not_exists.1 good x)).symm
  simp only [law_map, same]

variable {choose guess}

/-- In the ideal world its output hardly depends on the challenge bit. -/
theorem ideal_close (first : HasOracleCirc choose S) (second : HasOracleCirc guess S) :
    Close (4 * S * (1 / 2 ^ N)) (K.ideal.map (K.runAttack choose guess 0)) (K.ideal.map (K.runAttack choose guess 1)) := by
  simp only [ideal, view_map_runAttack, unif_map]
  exact .bind _ fun k =>
    ((play_close first second _ k.1 0).trans (play_close first second _ k.1 1).symm).mono (le_of_eq (by ring))

/-- The two oracles and the challenge have circuits of size `c`. -/
structure OraclesHaveSize (c : ℕ) : Prop where
  first : HasCirc (fun p : Shown N × Ciphertext N => openBit (K.decapsulateWith p.1) p.2) c
  second : HasCirc (fun p : (Shown N × Ciphertext N) × Ciphertext N => refusing (openBit (K.decapsulateWith p.1.1)) p.1.2 p.2) c
  challenge : HasCirc (fun p : Tag N × F2 => sealBit p.1 p.2) c

theorem small_oracles : ∃ e, ∀ {N B : ℕ} {K : Scheme N}, K.PartsHaveSize B → K.OraclesHaveSize ((N + B + 2) ^ e) := by
  have short : len (Option F2) ≤ 2 := by simp
  have wrap : IsProj fun m : F2 => some m := by
    rintro (i | i)
    exacts [const_mem_inputs 1, bit_mem_inputs i]
  have out : ∃ e, ∀ {N B : ℕ} {K : Scheme N}, K.PartsHaveSize B → Small (N + B) e (K.tree.punctured (3 * N * N)).out := by
    small
  obtain ⟨_, decapsulate⟩ : ∃ e, ∀ {N B : ℕ} {K : Scheme N}, K.PartsHaveSize B →
      Small (N + B) e fun p : Shown N × Blocks N => K.decapsulateWith p.1 p.2 := by small
  obtain ⟨i, first⟩ : ∃ e, ∀ {N B : ℕ} {K : Scheme N}, K.PartsHaveSize B →
      Small (N + B) e fun p : Shown N × Ciphertext N => openBit (K.decapsulateWith p.1) p.2 := by small
  obtain ⟨j, second⟩ : ∃ e, ∀ {N B : ℕ} {K : Scheme N}, K.PartsHaveSize B → Small (N + B) e
      fun p : (Shown N × Ciphertext N) × Ciphertext N => refusing (openBit (K.decapsulateWith p.1.1)) p.1.2 p.2 := by
    simp only [refusing_eq]
    small
  obtain ⟨l, challenge⟩ : ∃ e, ∀ N B : ℕ, Small (N + B) e fun p : Tag N × F2 => sealBit p.1 p.2 := by small
  exact ⟨i + j + l, fun h => ⟨((first h).mono (by omega)).hasCirc, ((second h).mono (by omega)).hasCirc,
    ((challenge _ _).mono (by omega)).hasCirc⟩⟩

variable {K} in
theorem hasCirc_runAttack (h : K.OraclesHaveSize c) (first : HasOracleCirc choose S) (second : HasOracleCirc guess S)
    (b : F2) : HasCirc (K.runAttack choose guess b) (S * (c + 1) + (c + S * (c + 1))) := by
  have chosen := (first.hasCirc (O := fun s => openBit (K.decapsulateWith s)) h.first).comp_proj
    (f := fun view : K.View => (view.2, view.1)) (IsProj.id.snd.prodMk IsProj.id.fst)
  have challenge := h.challenge.comp_proj (f := fun p : K.View × (F2 → F2) × Str σ => (p.1.2.1, p.2.1 b))
    (IsProj.id.fst.snd.fst.prodMk ((IsProj.apply b).comp IsProj.id.snd.fst))
  have guessed := (second.hasCirc (O := fun p : Shown N × Ciphertext N => refusing (openBit (K.decapsulateWith p.1)) p.2)
    h.second).comp_proj (f := fun p : (K.View × (F2 → F2) × Str σ) × Ciphertext N => ((p.1.1.2, p.2), p.1.2.2, p.2))
      ((IsProj.id.fst.fst.snd.prodMk IsProj.id.snd).prodMk (IsProj.id.fst.snd.snd.prodMk IsProj.id.snd))
  exact (chosen.share (challenge.share guessed)).congr fun _ => rfl

theorem correctForMostKeys (correct : K.PartsAreCorrect) : K.encryption.CorrectForMostKeys (1 / 2 ^ N) := by
  refine (Law.pr_mono _ fun k ⟨m, errs⟩ => by_contra fun good => errs ?_).trans (encapsulation_is_correct N K correct)
  have same (x : Secret N) := not_not.1 (not_exists.1 good x)
  simp only [Encryption.error, encryption, law_map, pr_law, same, ite_true, LinearBits.add_add_cancel_right, ne_eq,
    not_true_eq_false, Law.pr_false]

end Scheme

theorem encryption_is_secure : EncryptionIsSecure := by
  obtain ⟨i, secure⟩ := encapsulation_is_secure
  obtain ⟨j, oracles⟩ := Scheme.small_oracles
  obtain ⟨e, large⟩ : ∃ e, ∀ n, AtMost n e (2 * (n + 2) ^ i + 2 * (n + 2) ^ j + 4) := by small
  refine ⟨e, fun N B K sized correct => ⟨K.correctForMostKeys correct, fun S ε parts σ choose guess first second => ?_⟩⟩
  replace secure := secure N B K sized correct
  replace oracles := oracles sized
  replace large := (large (N + B)).le
  dsimp only at secure parts ⊢
  generalize (N + B + 2) ^ i = C₀, (N + B + 2) ^ j = c, (N + B + 2) ^ e = C at *
  obtain ⟨T, room, total⟩ : ∃ T, S * (c + 1) + (c + S * (c + 1)) ≤ T ∧ (S + 1) * C = T + C₀ := by
    have : S * (c + 1) + (c + S * (c + 1)) + C₀ ≤ (S + 1) * C := by nlinarith [Nat.mul_le_mul_left S large, (S * C₀).zero_le]
    exact ⟨(S + 1) * C - C₀, by omega, by omega⟩
  -- For each challenge bit, the game is close to the attack in the ideal world.
  have near (b : F2) := (abs_sub_le _ _ _).trans (add_le_add (K.game_close choose guess correct b (· = 1))
    (secure T ε (total ▸ parts) _ ((Scheme.hasCirc_runAttack oracles first second b).mono room)))
  refine ((abs_sub_le _ _ _).trans (add_le_add (near 0) ((abs_sub_le _ _ _).trans
    (add_le_add (K.ideal_close first second (· = 1)) ((abs_sub_comm _ _).trans_le (near 1)))))).trans ?_
  have nonneg := Indist.nonneg parts.mask
  have slack : (2 * C₀ + 4 : ℝ) ≤ C := by exact_mod_cast (by omega : 2 * C₀ + 4 ≤ C)
  calc _ ≤ (2 * C₀ + 4) * (ε + (S + 1) / 2 ^ N) := by
        have : (0 : ℝ) ≤ 4 * ε + (2 + 2 * C₀ * S) * (1 / 2 ^ N) := by positivity
        linear_combination this
    _ ≤ _ := mul_le_mul_of_nonneg_right slack (by positivity)

end PathHiding
