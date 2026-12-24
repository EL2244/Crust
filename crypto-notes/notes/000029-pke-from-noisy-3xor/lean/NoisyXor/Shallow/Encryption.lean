import NoisyXor.Notions
import NoisyXor.Shallow.Decryption
import Shared.Cryptography.ExtraGates.Indist

/-! # Encrypting under the rows of a noisy lookup matrix

Each address has a uniform message bit, which is added to the entry of every row. The entries look uniform, so the messages
stay hidden. The rows err rarely and independently, so a group of constantly many rows has an even chance that its majority
is right at all addresses at once. The key marks such a group, and with many groups there almost always is one. -/

-- Ciphertexts are deeply nested tuples, so their instances of `Bits` are large.
set_option synthInstance.maxSize 4096

noncomputable section
namespace NoisyXor.Shallow
open Complexity Cryptography Finset

variable {G : GateSet} {N l K ν H g R r q L : ℕ} {δ : ℝ} (M : NoisyMatrix N l K ν H)

/-- The messages, the public string, and the keys of `g` groups of `R` rows. -/
abbrev Coins (g R : ℕ) : Type := (Str N → F2) × M.Public × (Fin g × Fin R → M.Key)

def coins (g R : ℕ) : Law (Coins M g R) := (unif _).prod (M.pub.prod (M.key.iid _))

def indicators (p : Fin ν → Fin K → Str l) : Indicators l K ν := fun m a π => if p m a = π then 1 else 0

def ciphertext (ω : Coins M g R) (α : Str N) : Ciphertext g R l K ν :=
  (indicators (M.pointer ω.2.1 α), fun row => M.entry ω.2.1 (ω.2.2 row) α + ω.1 α)

/-- At every address, fewer than half of these rows err. -/
def Reliable (w : M.Public) (rows : Fin R → M.Key) : Prop :=
  ∀ α, 2 * #{v | M.entry w (rows v) α ≠ M.ideal w (rows v) α} < R

/-- A reliable group, if there is one. -/
def marked [NeZero g] (ω : Coins M g R) : Fin g := Classical.epsilon fun i => Reliable M ω.2.1 fun v => ω.2.2 (i, v)

def key [NeZero g] (ω : Coins M g R) : Key g R l K ν H :=
  (fun i => if i = marked M ω then 1 else 0, fun row => M.table (ω.2.2 row))

/-! ## Decryption is almost always right -/

theorem lookUp_eq_ideal (w : M.Public) (row : M.Key) (α : Str N) :
    lookUp (M.table row) (indicators (M.pointer w α)) = M.ideal w row α := by
  simp [lookUp, indicators, NoisyMatrix.ideal]

theorem decrypt_of_reliable [NeZero g] {ω : Coins M g R} (h : ∃ i, Reliable M ω.2.1 fun v => ω.2.2 (i, v)) (α : Str N) :
    decrypt (key M ω, ciphertext M ω α) = ω.1 α := by
  have few : 2 * #{v | M.entry ω.2.1 (ω.2.2 (marked M ω, v)) α ≠ M.ideal ω.2.1 (ω.2.2 (marked M ω, v)) α} < R :=
    Classical.epsilon_spec h α
  simp only [decrypt, key, ciphertext, lookUp_eq_ideal, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  by_contra wrong
  have outvoted := card_le_of_majority_ne wrong
  have vote : ∀ entry message ideal : F2, entry + message + ideal = message ↔ entry = ideal := by decide
  have total := card_filter_add_card_filter_not (s := univ) fun v =>
    M.entry ω.2.1 (ω.2.2 (marked M ω, v)) α = M.ideal ω.2.1 (ω.2.2 (marked M ω, v)) α
  simp only [vote, ne_eq, card_univ, Fintype.card_fin] at outvoted few total
  omega

/-- Among `R` independent events of probability at most `2 ^ -q`, it is unlikely that `r` occur. -/
theorem pr_many_errors {Ω : Type} (μ : Law Ω) (E : Ω → Prop) [DecidablePred E] (rare : μ.pr E ≤ 1 / 2 ^ q) :
    ((μ.iid (Fin R)).pr fun ω => r ≤ #{v | E (ω v)}) ≤ 2 ^ R / 2 ^ (q * r) := by
  let weight (ω : Ω) : ℝ := if E ω then 2 ^ q else 1
  have nonneg (ω : Ω) : 0 ≤ weight ω := by simp only [weight]; split_ifs <;> positivity
  have mean : μ.ex weight ≤ 2 := by
    rw [Law.ex_ite]
    linarith [(le_div_iff₀ (by positivity)).1 rare, μ.pr_nonneg E]
  have heavy (ω : Fin R → Ω) (many : r ≤ #{v | E (ω v)}) : 2 ^ (q * r) ≤ ∏ v, weight (ω v) := by
    rw [← prod_filter, prod_const, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left q many)
  refine ((Law.pr_mono _ heavy).trans (Law.pr_ge_le _ (fun ω => prod_nonneg fun v _ => nonneg _) (by positivity))).trans ?_
  rw [Law.ex_pi_prod _ fun _ => weight, prod_const, card_univ, Fintype.card_fin]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (μ.ex_nonneg _ nonneg) mean R) (by positivity)

variable {M}

theorem pr_not_reliable (secure : M.Secure G L δ) (rare : δ ≤ 1 / 2 ^ q) (votes : N + 2 * r + 1 ≤ q * r) (w : M.Public) :
    ((M.key.iid (Fin (2 * r))).pr fun rows => ¬Reliable M w rows) ≤ 1 / 2 := by
  have somewhere := Law.pr_exists_le_card_mul_const _ fun α =>
    pr_many_errors (R := 2 * r) (r := r) M.key _ ((secure.rare_error w α).trans rare)
  refine (Law.pr_mono _ fun rows bad => ?_).trans (somewhere.trans ?_)
  · obtain ⟨α, many⟩ := not_forall.1 bad
    exact ⟨α, by omega⟩
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos, one_mul]
    exact le_trans (le_of_eq (by simp [pow_add])) (pow_le_pow_right₀ one_le_two votes)

theorem decrypts [NeZero g] (secure : M.Secure G L δ) (rare : δ ≤ 1 / 2 ^ q) (votes : N + 2 * r + 1 ≤ q * r) :
    ((coins M g (2 * r)).pr fun ω => (fun α => decrypt (key M ω, ciphertext M ω α)) ≠ ω.1) ≤ 1 / 2 ^ g := by
  refine (Law.pr_mono _ (E' := fun ω => ∀ i, ¬Reliable M ω.2.1 fun v => ω.2.2 (i, v))
    fun ω wrong i hi => wrong (funext (decrypt_of_reliable M ⟨i, hi⟩))).trans ?_
  simp only [coins, Law.pr_prod]
  refine Law.ex_le_const _ fun _ => Law.ex_le_const _ fun w => ?_
  rw [Law.iid, Law.pi_uncurry, Law.pr_map]
  refine (Law.pr_iid_forall (ι := Fin g) (M.key.iid (Fin (2 * r))) fun rows => ¬Reliable M w rows).trans_le ?_
  rw [Fintype.card_fin, ← one_div_pow]
  exact pow_le_pow_left₀ (Law.pr_nonneg _ _) (pr_not_reliable secure rare votes w) g

/-! ## The messages stay hidden -/

theorem messages_hidden {S : ℕ} (secure : M.Secure G L δ) (rows : g * R ≤ 2 ^ L) (size : S + (2 * S + 1) * l ≤ 2 ^ L) :
    ((coins M g R).map fun ω => (ciphertext M ω, ω.1)) ≈[G; S, 1 / 2 ^ L + 1 / 2 ^ L]
      ((coins M g R).map (ciphertext M)).prod (unif (Str N → F2)) := by
  let Entries := Fin g × Fin R → Str N → F2
  let write (p : (Str N → Fin ν → Fin K → Str l) × Entries) (α : Str N) : Ciphertext g R l K ν :=
    (indicators (p.1 α), fun row => p.2 row α)
  have written (message : Str N → F2) : LocalCirc (fun p => (write p, message)) l :=
    .prodMk (.pi fun α => .prodMk
      (.pi fun m => .pi fun a => .pi fun π =>
        ((hasCirc_eq_const π).comp_proj (f := fun p : (Str N → Fin ν → Fin K → Str l) × Entries => p.1 α m a)
          (by fun_prop)).localCirc.mono (by simp))
      (IsProj.localCirc (by fun_prop))) (IsProj.const message).localCirc
  -- For fixed messages, the entries may be replaced by uniform bits, which absorb the messages.
  have each (message : Str N → F2) :
      ((M.pub.prod (M.key.iid (Fin g × Fin R))).map fun ω => (ciphertext M (message, ω), message))
      ≈[G; S, 1 / 2 ^ L] ((M.pub.map M.pointer).prod (unif Entries)).map fun p => (write p, message) := by
    rw [← law_add_right (Ω := Entries) fun _ => message]
    exact ((secure.pseudorandom (Fin g × Fin R) (by simpa using rows)).map_shift
      (IsShift.id.fst.prodMk (IsShift.id.snd.add_const fun _ => message))).map_local (written message) size
  have all := IndistWith.bind (unif (Str N → F2)) each
  exact IndistWith.prod_map_fst (μ := ((M.pub.map M.pointer).prod (unif Entries)).map write) <|
    (congrArg _ (Law.bind_comm _ ((M.pub.map M.pointer).prod (unif Entries))
      fun message p => .pure (write p, message))).mp all

end NoisyXor.Shallow
