import ConstantDepthEncryption.Background.Schemes
import ConstantDepthEncryption.Limits.Satisfiability
import ConstantDepthEncryption.Statements
import Shared.LinearAlgebra.Growth

/-!
# Why Eve gets only one prime (Section 4)

In a perfectly correct scheme, Bob's coins are a witness for the plaintext. So if NP were in AC⁰[m], a circuit of AC⁰[m] could
decrypt, by asking whether some coins encrypt a 1 to the given ciphertext. For `m = 6` nobody knows how to rule this out.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Filter

variable {X Y PK SK CT : Type} [Bits X] [Bits Y] [Bits PK] [Bits SK] [Bits CT] {B : GateSet} {s k S d D : ℕ}

theorem toBits_injective [Faithful X] : (toBits : X → _).Injective := fun _ _ same => Faithful.inj (funext fun i =>
  (by decide : ∀ a b : F2, decide (a = 1) = decide (b = 1) → a = b) _ _ (congrFun same i))

open Classical in
/-- A circuit for satisfiability decides whether a sampler can output `y` on the input `x`. The clauses are Tseitin's, and one
more for each bit of `x` and `y`. -/
theorem can_output_hasCircuit [Faithful Y] {f : X → Law Y} (sampler : RandomInAC0 f s D) (room : len (X × Y) + 2 * s + 2 < k)
    [Nonempty (Idx X)] (easy : InSizeDepth B (atLength tableSAT (k * k * 2)) S d) (gates : ∀ g, GateSet.andOr g → B g) :
    HasCircuit B (fun z : X × Y => decide (z.2 ∈ (f z.1).support)) (18 * k ^ 2 + S) (1 + d) := by
  obtain ⟨r, coins, g, ⟨C, kinds, size, -, computes⟩, samples⟩ := sampler
  obtain ⟨Clause, _, occurs, count, runs⟩ := exists_clauses C kinds
  let known : Idx (X × Y) → Source (Idx (X × Str r)) C.size := Sum.elim (fun i => .input (.inl i)) C.out
  let table (z : X × Y) : Clause ⊕ Idx (X × Y) → Source (Idx (X × Str r)) C.size → Bool → Bool :=
    Sum.elim (fun c v b => occurs c v b) fun i v b => v = known i ∧ b = toBits z i
  have meaning (z : X × Y) : Satisfiable (table z) ↔ z.2 ∈ (f z.1).support := by
    simp only [Satisfiable, table, Sum.forall (α := Clause), Sum.elim_inl, Sum.elim_inr, decide_eq_true_eq, runs, exists_eq_left,
      exists_exists_eq_and, samples, mem_support_law]
    constructor
    · rintro ⟨x, agrees⟩
      have : toBits (z.1, fun t : Fin r => if x (.inr ⟨t, ()⟩) then (1 : F2) else 0) = x := funext fun
        | .inl i => (agrees (.inl i)).symm
        | .inr ⟨t, ()⟩ => toBits_bool _ ()
      exact ⟨_, toBits_injective ((this ▸ computes _).symm.trans (funext fun j => (C.eval_eq x j).trans (agrees (.inr j))))⟩
    · rintro ⟨coins, eq⟩
      exact ⟨toBits (z.1, coins), Sum.rec (fun _ => rfl) fun j =>
        (C.eval_eq _ j).symm.trans (congrFun ((computes _).trans (congrArg toBits eq)) j)⟩
  have shallow : ShallowMap 2 1 table := .pi fun c => .pi fun v => .pi fun b => by
    rcases c with c | i
    · exact .wiring (.const _)
    · refine ((Shallow.const _).and ?_).decide
      cases b
      exacts [(Shallow.input i).not.congr (by simp [toBits]), (Shallow.input i).congr (by simp [toBits])]
  have clauses : Nat.card (Clause ⊕ Idx (X × Y)) ≤ k := by rw [Nat.card_sum, ← len]; omega
  have vars : Nat.card (Source (Idx (X × Str r)) C.size) ≤ k := by
    rw [Nat.card_eq_fintype_card, Source.card, card_idx]
    simp only [len_prod, len_fun, len_F2, Fintype.card_fin] at room ⊢
    omega
  have : Nonempty (Idx (X × Y)) := ⟨.inl (Classical.arbitrary _)⟩
  refine (((satisfiable_hasCircuit easy clauses vars).comp ((shallow.inAC0 le_rfl one_pos).hasCircuit.mono_gates gates)).congr
    fun z => decide_eq_decide.2 (meaning z).symm).mono (Nat.add_le_add_right ?_ S) le_rfl
  have := Fintype.ofFinite (Clause ⊕ Idx (X × Y))
  rw [len_fun, len_fun, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  calc _ ≤ k * (k * 2) * 9 := by gcongr <;> simp
    _ = _ := by ring

/-- Whoever can tell which ciphertexts are encryptions of 1 has the advantage 1. -/
theorem one_le_of_secure {E : Encryption PK SK Bool CT} {ε : ℝ} {eve : PK × CT → Bool} (correct : E.Correct 0)
    (secure : Secure E B S d ε) (small : HasCircuit B eve S d)
    (tells : ∀ pk c, eve (pk, c) = true ↔ c ∈ (E.enc pk true).support) : 1 ≤ ε := by
  refine secure.one_le small fun b keys generated c encrypted => ?_
  have decrypts b := correct_zero_iff.1 correct b keys generated c
  cases b
  · -- No ciphertext encrypts both bits, since Alice never errs.
    exact Bool.eq_false_iff.2 fun one => by simpa [decrypts _ encrypted] using decrypts _ ((tells _ _).1 one)
  · exact (tells _ _).2 encrypted

/-- **A proof of security against AC⁰[m] would show that NP is not in AC⁰[m].** -/
theorem security_needs_lower_bound : Statements.SecurityNeedsLowerBound := by
  rintro m pk sk ct E ⟨a, D, users⟩ correct secure collapse
  obtain ⟨c, d, easy⟩ := collapse tableSAT_mem_NP
  obtain ⟨N, easy⟩ := eventually_atTop.1 easy
  let k (n : ℕ) := 4 * (n ^ a + a) + 4 + N
  obtain ⟨c', small⟩ := (Shared.polyBounded_iff_eventually (f := fun n => 18 * k n ^ 2 + (k n * k n * 2) ^ c)).1 (by fun_prop)
  obtain ⟨n, small, secure⟩ := (small.and (secure c' (1 + d))).exists
  have : Nonempty (Idx (Str (pk n) × Bool)) := ⟨.inr ()⟩
  have search := can_output_hasCircuit (k := k n) (users n).enc
    (by have := (users n).short; simp only [len_prod, len_bool, k]; omega)
    (easy _ (by have := (k n).le_mul_self; have : N ≤ k n := Nat.le_add_left ..; omega)) fun _ => GateSet.andOr.andOrMod
  -- Eve asks whether some coins encrypt a 1 to the ciphertext that she sees.
  have eve := (search.comp_wiring fun view : _ × _ => ((view.1, true), view.2)).mono small le_rfl
  have : (1 : ℝ) ≤ 1 / 2 := one_le_of_secure (correct n) secure eve fun _ _ => @decide_eq_true_iff _ (_)
  norm_num at this

/-- Gates that count modulo 2 and modulo 3 can together count modulo 6. So security against both is security against AC⁰[6]. -/
theorem Secure.mod_six {E : Encryption PK SK Bool CT} {ε : ℝ}
    (secure : Secure E (fun g => GateSet.andOrMod 2 g ∨ GateSet.andOrMod 3 g) (s * 3) (d * 2) ε) :
    Secure E (.andOrMod 6) s d ε := fun eve circuit => by
  obtain ⟨F, hF, computes⟩ := hasCircuit_bool_iff.1 circuit
  refine secure eve (hasCircuit_bool_iff.2 ⟨F, hF.change_gates fun g kind => ?_, computes⟩)
  rcases GateSet.andOrMod_iff.1 kind with plain | ⟨string, negated, counts⟩
  · exact (InSizeDepth.gate (.inl plain.andOrMod)).mono (by omega) (by omega)
  have each (i : Bool) : InSizeDepth (fun g => GateSet.andOrMod 2 g ∨ GateSet.andOrMod 3 g) _ 1 1 :=
    (inSizeDepth_dvd (bif i then 3 else 2) string false).mono_gates fun _ => by cases i; exacts [.inl, .inr]
  have both : InSizeDepth (fun g => GateSet.andOrMod 2 g ∨ GateSet.andOrMod 3 g) _ 1 1 :=
    (inSizeDepth_forall (fun _ : Bool => true) negated).mono_gates fun _ plain => .inl plain.andOrMod
  refine (both.comp (.pi (F := fun _ _ => _) each)).congr fun x => (counts x).trans (congrArg _ (decide_eq_decide.2 ?_))
  simp only [Bool.forall_bool, Bool.cond_false, Bool.cond_true, Bool.false_xor, decide_eq_true_eq]
  omega

/-- **Security against an Eve who counts modulo both 2 and 3 would show that NP is not in AC⁰[6].** -/
theorem two_primes_need_lower_bound {pk sk ct : ℕ → ℕ} {E : Family pk sk ct}
    (users : ∃ c d, ∀ n, SchemeInAC0 (E n) (n ^ c + c) d) (correct : ∀ n, (E n).Correct 0)
    (secure : ∀ c d : ℕ, ∀ᶠ n in atTop, Secure (E n) (fun g => GateSet.andOrMod 2 g ∨ GateSet.andOrMod 3 g) (n ^ c) d (1 / 2)) :
    ¬NP ⊆ AC0Mod 6 := by
  refine security_needs_lower_bound 6 pk sk ct E users correct fun c d => ?_
  filter_upwards [secure (c + 1) (d * 2), eventually_ge_atTop 3] with n secure three
  exact Secure.mod_six (secure.mono (Nat.mul_le_mul_left _ three) le_rfl le_rfl)

end ConstantDepthEncryption
