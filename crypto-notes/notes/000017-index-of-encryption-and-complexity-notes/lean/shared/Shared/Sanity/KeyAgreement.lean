import Shared.Complexity.Math.Roots
import Shared.Sanity.EncryptionChosenPlaintext

/-!
# Key agreement

Tests of `Protocol`, `Protocol.Secure` and `KeyAgreementIn`. Diffie–Hellman fits the definitions, one message is not enough,
and security needs the error beside it. At polynomial and subexponential security, a bound on the number of messages that
is at least a root of `n` adds nothing to the existence of key agreement.
-/

noncomputable section
namespace Cryptography.Sanity.KeyAgreement
open Complexity Filter Shared EncryptionChosenPlaintext

variable {A B M K X : Type} {S T : ℕ} {ε : ℝ}

/-- Each party sends its name (`true` for Alice) and the number of messages that it has seen. -/
def counting (n : ℕ) : Protocol Unit Unit (Bool × ℕ) ℕ :=
  ⟨.pure (), .pure (), n, fun _ t => (true, t.length), fun _ t => (false, t.length), fun _ t => t.length, fun _ t => t.length⟩

/-- The parties take turns, Alice first, and each sees all earlier messages. -/
theorem counting_transcript : (counting 3).transcript () () = [(true, 0), (false, 1), (true, 2)] := by decide

section DiffieHellman

variable {G : Type} [CommGroup G] (g : G) (q : ℕ) [NeZero q]

/-- The key agreement of Diffie and Hellman. -/
def diffieHellman : Protocol (Fin q) (Fin q) G G where
  secretA := unif _
  secretB := unif _
  messages := 2
  sayA a _ := g ^ a.val
  sayB b _ := g ^ b.val
  keyA a t := t.getD 1 1 ^ a.val
  keyB b t := t.getD 0 1 ^ b.val

/-- The two parties of Diffie–Hellman always agree. -/
theorem diffieHellman_error : (diffieHellman g q).error = 0 := by
  refine (Law.ex_congr _ fun a => Law.pr_eq_zero _ fun b ne => ne ?_).trans (Law.ex_const _ 0)
  show (g ^ b.val) ^ a.val = (g ^ a.val) ^ b.val
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- The security of Diffie–Hellman is exactly the decisional assumption. -/
theorem diffieHellman_secure_iff [Finite G] [Bits G] :
    (diffieHellman g q).Secure S ε ↔ PseudorandomGiven (diffieHellmanTuple g q) S ε := by
  let table (v : G × G) : Fin 2 → G := ![v.1, v.2]
  let pair (v : Fin 2 → G) : G × G := (v 0, v 1)
  have session : (diffieHellman g q).session = (diffieHellmanTuple g q).map fun p => (table p.1, p.2) := by
    rw [diffieHellmanTuple, law_map, law_prod]
    refine Law.bind_congr _ fun a => law_congr fun b => Prod.ext (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) ?_
    show (g ^ b.val) ^ a.val = g ^ (a.val * b.val)
    rw [← pow_mul, mul_comm]
  rw [Protocol.Secure, session]
  exact ⟨fun h => Indist.map_proj h (f := fun p => (pair p.1, p.2)) (by fun_prop),
    fun h => Indist.map_proj h (f := fun p => (table p.1, p.2))
      (.prodMk (.vecCons (by fun_prop) (.vecCons (by fun_prop) (.const _))) (by fun_prop))⟩

end DiffieHellman

/-- Security is stated for Alice's key. It holds for Bob's, up to the error. -/
theorem secure_for_bob [Bits M] [Bits K] [Finite K] [Nonempty K] {P : Protocol A B M K} (h : P.Secure S ε) :
    PseudorandomGiven (P.outcome.map fun r => (r.1, r.2.2)) S (P.error + ε) :=
  PseudorandomGiven.of_agree (ρ := P.outcome) (V := (·.1)) (k := (·.2.1)) (k' := (·.2.2)) h IsProj.id
    (P.outcome.pr_mono fun _ => Ne.symm)

/-- **`Secure` alone is not key agreement.** If Alice outputs a coin and nothing is sent, her key is perfectly hidden, and Bob
is wrong half of the time. -/
theorem silent_protocol : ∃ P : Protocol F2 Unit F2 F2, (∀ S, P.Secure S 0) ∧ P.error = 1 / 2 := by
  refine ⟨⟨unif F2, .pure (), 0, fun _ _ => 0, fun _ _ => 0, fun a _ => a, fun _ _ => 0⟩, fun S => .of_eq ?_, ?_⟩
  · have first {μ : Law (Fin 0 → F2)} : μ = .pure 0 := Subsingleton.elim _ _
    rw [first (μ := Law.map _ _)]
    exact law_congr fun a => Prod.ext (Subsingleton.elim _ _) rfl
  · show (unif F2).pr (fun a => a ≠ 0) = 1 / 2
    rw [Law.pr_not, pr_unif_eq]
    norm_num

/-- If Bob sends nothing, then his best secret can be wired into the eavesdropper. -/
theorem broken_of_one_message [Bits M] {P : Protocol A B M F2} (one : P.messages ≤ 1)
    (circ : ∀ b, HasCirc (fun v : Fin P.messages → M => P.keyB b (List.ofFn v)) T) (h : P.Secure (T + 1) ε) :
    1 / 2 - P.error ≤ ε := by
  have view (a : A) (b b' : B) : P.view a b = P.view a b' := funext fun i => by
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by omega
    rfl
  obtain ⟨b, best⟩ := P.secretB.exists_le_ex fun b =>
    P.secretA.pr fun a => P.keyA a (P.transcript a b) ≠ P.keyB b (P.transcript a b)
  have swap : (P.secretB.ex fun b => P.secretA.pr fun a => P.keyA a (P.transcript a b) ≠ P.keyB b (P.transcript a b)) =
      P.error := (Law.ex_comm _ _ _).symm
  have guess := PseudorandomGiven.hard_to_guess h _ (circ b)
  have right : (P.session.pr fun p => P.keyB b (List.ofFn p.1) = p.2) =
      1 - P.secretA.pr fun a => P.keyA a (P.transcript a b) ≠ P.keyB b (P.transcript a b) := by
    classical
    rw [← Law.pr_not, Law.pr_eq]
    simp only [Protocol.session, Law.ex_bind, Law.ex_map, Protocol.transcript_eq_ofFn_view, view _ _ b, Law.ex_const,
      not_not, Law.pr_eq, eq_comm]
  linarith

/-- **There is no key agreement in one message,** not even for infinitely many `n`. -/
theorem not_keyAgreementIn_one : ¬KeyAgreementIn (fun _ => 1) InfinitelyOften := by
  rintro ⟨a, b, m, P, fast, one, secure⟩
  have hm := fast.ptime_messageLength
  have hb := fast.secretB.length
  have count := polyTime_iff_ptime.1 fast.messages
  have key : Efficient fun n (p : Str (b n) × (Fin (P n).messages → Str (m n))) => (P n).keyB p.1 (List.ofFn p.2) := by
    efficient [fast.keyB.call₂]
  obtain ⟨s, hs, circ⟩ := key.polySize
  obtain ⟨c, hc⟩ := polyBounded_iff_eventually.1 hs.succ
  obtain ⟨n, ⟨h, large⟩, five⟩ := (((secure (c + 1)).and_eventually hc).and_eventually (eventually_ge_atTop 5)).exists
  have size : s n + 1 ≤ n ^ (c + 1) := large.trans (Nat.pow_le_pow_right (by omega) c.le_succ)
  have small : (1 / (n ^ (c + 1) : ℕ) : ℝ) ≤ 1 / (5 : ℕ) :=
    one_div_natCast_le (by omega) (five.trans (Nat.le_self_pow c.succ_ne_zero n))
  have := broken_of_one_message (one n) (fun y => (circ n).comp_proj ((IsProj.const y).prodMk IsProj.id))
    (h.2.mono size small)
  have := h.1.trans small
  push_cast at *
  linarith

/-- With a key of one bit the advantage is at most `1/2`, even if the key is sent in the clear. -/
theorem pseudorandomGiven_half [Bits X] (μ : Law (X × F2)) : PseudorandomGiven μ S (1 / 2) := fun D _ => by
  simp only [Law.pr_eq, Law.ex_prod, Law.ex_map, ex_unif_F2]
  refine μ.abs_ex_sub_le_const fun ⟨x, y⟩ => ?_
  rcases F2.eq_zero_or_one y with rfl | rfl <;> rcases F2.eq_zero_or_one (D (x, 0)) with h0 | h0 <;>
    rcases F2.eq_zero_or_one (D (x, 1)) with h1 | h1 <;> simp [h0, h1, abs_le] <;> norm_num

/-- At the advantage `1/2`, Alice can simply send the key. -/
theorem keyAgreementIn_half : KeyAgreementIn (fun _ => 1) (WithAdvantage fun _ => 1 / 2) := by
  let P : Protocol (Str 1) (Str 1) (Str 1) F2 :=
    ⟨unif _, unif _, 1, fun a _ => a, fun b _ => b, fun a _ => a 0, fun b t => t.getD 0 b 0⟩
  refine ⟨_, _, _, fun _ => P, ⟨?_, ?_, ?_, Protocol.short_iff_bounded.2 (by ptime), ?_, ?_, ?_, ?_⟩, fun _ => le_rfl,
    fun c => .of_forall fun n => ⟨?_, pseudorandomGiven_half _⟩⟩
  iterate 7
    dsimp only [P]
    efficient
  exact Law.ex_le_const _ fun a => (Law.pr_eq_zero _ fun b ne => ne rfl).trans_le (by norm_num)

/-- **A bound on the number of messages that is at least a root of `n` adds nothing** at levels such as `Polynomially` and
`Subexponentially`, since the parties can use a higher root of `n` as their security parameter. -/
theorem keyAgreementIn_of_root {L : Level} [L.IsStandard] (h : KeyAgreementExists L) {r : ℕ → ℕ} {d : ℕ}
    (large : ∀ᶠ n in atTop, n ≤ r n ^ d) : KeyAgreementIn r L := by
  obtain ⟨_, a, b, m, P, fast, -, secure⟩ := h
  have count := polyTime_iff_ptime.1 fast.messages
  have hm := fast.ptime_messageLength
  obtain ⟨c, hc⟩ := polyBounded_iff_eventually.1 (polyBounded_of_pbound count.pbound)
  have pos : 0 < (c + 1) * (d + 1) := by positivity
  obtain ⟨k, hk, eq⟩ : ∃ k : ℕ → ℕ, PTime enc k ∧ ∀ n, k n = ((c + 1) * (d + 1)).nthRoot n :=
    ⟨_, PTime.self.nthRoot _, fun _ => rfl⟩
  have above : ∀ᶠ n in atTop, n ≤ k n ^ (2 * ((c + 1) * (d + 1))) := by
    filter_upwards [eventually_ge_atTop ((0 + 2) ^ ((c + 1) * (d + 1)))] with n hn
    exact eq n ▸ (nthRoot_bounds pos hn).2.2
  have few : ∀ᶠ n in atTop, (P (k n)).messages ≤ r n := by
    filter_upwards [(tendsto_of_le_pow above).eventually (hc.and (eventually_gt_atTop 0)), large, eventually_ge_atTop 2]
      with n ⟨hc, one⟩ large two
    have root : (k n ^ (c + 1)) ^ (d + 1) ≤ n := by
      rw [← pow_mul, eq]
      exact Nat.pow_nthRoot_le (.inl pos.ne')
    have some : 0 < r n := Nat.pos_of_ne_zero fun zero => by
      rw [zero] at large
      cases d <;> simp at large <;> omega
    exact hc.trans ((Nat.pow_le_pow_right one c.le_succ).trans ((Nat.pow_le_pow_iff_left d.succ_ne_zero).1
      (root.trans (large.trans (Nat.pow_le_pow_right some d.le_succ)))))
  obtain ⟨n₀, few⟩ := eventually_atTop.1 few
  have hm' : PTime enc fun n => m (k n) := hm.pull k hk
  have count' : PTime enc fun n => (P (k n)).messages := count.pull k hk
  let P' (n : ℕ) : Protocol (Str (a (k n))) (Str (b (k n))) (Str (m (k n))) F2 :=
    { P (k n) with messages := if n < n₀ then 0 else (P (k n)).messages }
  refine ⟨_, _, _, P', ⟨?_, ?_, ?_, Protocol.short_iff_bounded.2 (by ptime), ?_, ?_, ?_, ?_⟩, fun n => ?_,
    Level.imp (Level.comp secure (by monotonic) above) (by monotonic) ?_⟩
  iterate 7
    dsimp only [P']
    efficient [fast.secretA.call, fast.secretB.call, fast.sayA.call₂, fast.sayB.call₂, fast.keyA.call₂, fast.keyB.call₂]
  · dsimp only [P']
    split_ifs with early
    exacts [Nat.zero_le _, few n (not_lt.1 early)]
  · filter_upwards [eventually_ge_atTop n₀] with n late S ε h
    rwa [show P' n = P (k n) by simp only [P', ite_eq_right (not_lt.2 late)]]

end Cryptography.Sanity.KeyAgreement
