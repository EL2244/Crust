import ManyRounds.Cipher.Invertible
import ManyRounds.Cipher.KnownPairs
import ManyRounds.Statements

/-! # The last round

An attacker can append a round of its own. The last round also shows that the cipher is a permutation, and that one
ciphertext is uniform. -/

noncomputable section
namespace ManyRounds
open Function Complexity Cryptography

variable {D u : ℕ}

/-- Applying a random permutation to the ciphertexts keeps a cipher secure. -/
theorem KPA.append {Key Coins X : Type} [Finite Key] [Nonempty Key] [Finite Coins] [Nonempty Coins] [Fintype X] [Nonempty X]
    [Bits X] {E : Key → X → X} {q Z T : ℕ} (h : KPA E q (Z + q * T)) (σ : Coins → Equiv.Perm X)
    (small : ∀ c, HasCirc (σ c) T) : KPA (fun (k : Coins × Key) x => σ k.1 (E k.2 x)) q Z := by
  let appended (c : Coins) (z : Fin q → X × X) (i : Fin q) := ((z i).1, σ c (z i).2)
  have cost (c) : HasCirc (appended c) (q * T) :=
    (HasCirc.pi_const (δ := fun _ : Fin q => X × X) (f := appended c) fun i =>
      (IsProj.hasCirc (s := 0) (by fun_prop)).prodMk ((small c).comp_proj (by fun_prop))).mono (by simp)
  have real : knownPairs (fun (k : Coins × Key) x => σ k.1 (E k.2 x)) q =
      (unif Coins).bind fun c => (knownPairs E q).map (appended c) := by
    rw [knownPairs, law_prod]
    rfl
  have ideal (c) : (knownPairs (fun (π : Equiv.Perm X) x => π x) q).map (appended c) =
      knownPairs (fun (π : Equiv.Perm X) x => π x) q := by
    rw [knownPairs_eq]
    exact law_comp_fst (e := fun (_ : Fin q → X) (π : Equiv.Perm X) => σ c * π) (fun _ => law_mul_left (σ c))
      fun (ω : Equiv.Perm X × (Fin q → X)) i => (ω.2 i, ω.1 (ω.2 i))
  have := Indist.bind (unif Coins) fun c => Indist.map h (cost c) le_rfl
  simp only [ideal, Law.bind_const] at this
  rwa [KPA, real]

namespace Design
variable (C : Design D u)

/-- What one more round, with the S-boxes S, does to the ciphertext of r rounds. -/
def nextRound (r : ℕ) (S : Cell D → Equiv.Perm (Word C.K)) (y : State D C.K) : State D C.K :=
  fun β => S β ((if r = 0 then y else C.mix (r - 1) y) β)

theorem nextRound_bijective (r : ℕ) (S : Cell D → Equiv.Perm (Word C.K)) : Bijective (C.nextRound r S) :=
  Finite.injective_iff_bijective.1 fun y y' h => by
    have := funext fun β => (S β).injective (congrFun h β)
    split at this
    · exact this
    · exact C.mix_injective _ this

theorem cipher_succ (r : ℕ) (key : Fin (r + 1) → Cell D → Equiv.Perm (Word C.K)) (p : State D C.K) :
    C.cipher (r + 1) key p = C.nextRound r (key (Fin.last r)) (C.cipher r (fun j => key j.castSucc) p) := by
  unfold nextRound
  cases r with
  | zero => simp [Design.cipher, network, Fin.foldl_succ_last]
  | succ R =>
    have (j : Fin R) : j.val < R + 1 := by omega
    simp [Design.cipher, network, Fin.foldl_succ_last, this]

end Design

/-- A key consists of the S-boxes of the last round and those of the others. -/
private theorem cipher_snoc (C : Design D u) (r : ℕ) (k) (p : State D C.K) :
    C.cipher (r + 1) (Fin.snocEquiv (fun _ => Cell D → Equiv.Perm (Word C.K)) k) p = C.nextRound r k.1 (C.cipher r k.2 p) := by
  simp [C.cipher_succ]

/-- A uniform round may be appended, however the other S-boxes are drawn. -/
theorem Design.append_round (C : Design D u) {Seed : Type} [Finite Seed] [Nonempty Seed] {r q Z : ℕ}
    {key : Seed → Fin r → Cell D → Equiv.Perm (Word C.K)}
    (secure : KPA (fun s => C.cipher r (key s)) q (Z + q * (4 ^ u) ^ (D ^ 2 * 3))) :
    KPA (fun k : (Cell D → Equiv.Perm (Word C.K)) × Seed => C.cipher (r + 1)
      (Fin.snocEquiv (fun _ => Cell D → Equiv.Perm (Word C.K)) (k.1, key k.2))) q Z := by
  -- Any map of blocks has a table of polynomial size.
  have table (f : State D C.K → State D C.K) : HasCirc f ((4 ^ u) ^ (D ^ 2 * 3)) := by
    have short (n : ℕ) : n + 2 * n ≤ (2 ^ n) ^ 2 :=
      le_trans (by nlinarith [Nat.le_mul_self n]) (Nat.pow_le_pow_left (show n + 1 ≤ 2 ^ n from Nat.lt_two_pow_self) 2)
    rw [pow_mul, ← C.card_state, pow_succ' _ 2]
    exact (HasCirc.table f).mono (Nat.mul_le_mul_left _ (by rw [card_eq_two_pow_len]; exact short _))
  have longer := secure.append (fun S => Equiv.ofBijective _ (C.nextRound_bijective r S)) fun _ => table _
  exact longer.rename (.refl _) (.refl _) .id fun k x => cipher_snoc C r (k.1, key k.2) x

theorem another_round_is_safer : Statements.AnotherRoundIsSafer := fun D => ⟨D ^ 2 * 3, fun _ C _ _ _ secure =>
  (C.append_round (key := id) secure).rename (Fin.snocEquiv fun _ => Cell D → Equiv.Perm (Word C.K)) (.refl _) .id
    fun _ _ => rfl⟩

theorem cipher_is_a_permutation : Statements.CipherIsAPermutation := by
  intro D u C r
  induction r with
  | zero =>
    intro key
    rw [show C.cipher 0 key = id from funext fun _ => by simp [Design.cipher, network]]
    exact bijective_id
  | succ r ih => exact fun key => funext (C.cipher_succ r key) ▸ (C.nextRound_bijective r _).comp (ih _)

theorem one_pair_reveals_nothing : Statements.OnePairRevealsNothing := by
  intro D u C r rounds Z
  obtain ⟨r, rfl⟩ : ∃ R, r = R + 1 := ⟨r - 1, by omega⟩
  have onePair {Key : Type} [Finite Key] [Nonempty Key] {E : Key → State D C.K → State D C.K}
      (uniform : ∀ p, law (E · p) = unif _) :
      knownPairs E 1 = (unif (Fin 1 → State D C.K)).bind fun p => law fun (y : State D C.K) i => (p i, y) := by
    rw [knownPairs_eq, law_prod']
    refine congrArg _ (funext fun p => ?_)
    rw [← law_comp (uniform (p 0))]
    exact law_congr fun k => funext fun i => by rw [Subsingleton.elim i 0]
  refine (Indist.of_eq ((onePair fun p => ?_).trans (onePair law_perm_apply).symm)).mono le_rfl (by norm_num)
  -- The S-boxes of the last round take any state to a uniform one.
  have last (x : State D C.K) : (law fun (S : Cell D → Equiv.Perm (Word C.K)) β => S β (x β)) = unif _ := by
    rw [law_pi_eq_pi fun β (S : Equiv.Perm (Word C.K)) => S (x β), unif_pi]
    simp only [law_perm_apply]
  rw [← law_equiv (Fin.snocEquiv _), law_prod']
  simp only [cipher_snoc]
  exact (congrArg _ (funext fun _ => last _)).trans (Law.bind_const _ _)

end ManyRounds
