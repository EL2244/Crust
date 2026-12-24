import Vrf.Hash.OneInput.Main
import Vrf.Hash.OneInput.Witness.Main
/-! # Pins: the theorems of Main at the page's numbers -/
noncomputable section
namespace Vrf.Hash.OneInput.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core Vrf.Qrom.Normal
/-- The page's level: (c + 1)/2^128 for c classical calls, and (2 Q + 1)/2^64 for Q calls in all. -/
def level (q c : ℕ) : ℝ := if q = 0 then (c + 1) / 2 ^ 128 else (2 * (q + c) + 1) / 2 ^ 64
/-- Budgets in which the level is claimed. -/
def Within (q d c : ℕ) : Prop := d ≤ q ∧ if q = 0 then c ≤ 2 ^ 120 else q + c ≤ 2 ^ 64
/-- At 2^20 slots, up to 2^40 owners and 2^64 requests, the real game is within the level of the ideal one, beside equal salts.
The gap between real and random challenges is at most twice that. k guesses obey the bound of Unpredictable. -/
def AtPage : Prop := ∀ (Msg X : Type) [Fintype Msg] [Nonempty Msg] [Fintype X] (e : (page Msg 20).Pt ↪ X) (n N : ℕ)
  (χ : PMF (Fin n → Half)) b, n ≤ 2 ^ 40 → N ≤ 2 ^ 64 → let s := page Msg 20; let S := system s e χ b
  let equal := pr χ (¬ Function.Injective ·); let δ : ℝ := 1 / 2 ^ 128 + 1 / 2 ^ 256; let μ (_ : S.Entry) := unif Node
  (sim s e χ b).Still μ 1 ∧
  Counted Sum.isLeft (fun A q d c => Sends Sum.isLeft A N → Within q d c → (sim s e χ b).delta (rom X) μ A ≤ level q c + equal) ∧
  Counted Sum.isLeft (fun A q d c => Sends Sum.isLeft A N → Within q d c → |S.pseudorandom (rom X) μ A| ≤ 2 * (level q c + equal)) ∧
  (∀ k : ℕ, Counted Sum.isLeft fun A q d c => Sends Sum.isLeft A N →
    S.chance (rom X) (S.predicts k) A ≤ (√(c * δ + k / 2 ^ 256) + 2 * √(d * q * δ)) ^ 2 + rest s χ q d c N) ∧
  Counted Sum.isLeft fun (A : S.Player S.Entry) q d c => Sends Sum.isLeft A N →
    S.chance (rom X) (fun a t => (· = none) <$> S.output t.1 a t.2.1) A ≤ work q d (c + N + 1) * (1.03 / 2 ^ 253)
/-- Forks and bias at 2^20 slots, under any key. -/
def AnyKey : Prop := ∀ (Msg X : Type) (e : (page Msg 20).Pt ↪ X), let s := page Msg 20; let V := (scheme s e).toVerifier
  (∀ (g : s.Pt → Node) pk c m π π', π ≠ π' → verify s (M := Id) g pk c m π ≠ none → verify s (M := Id) g pk c m π' ≠ none →
    ∃ u ∈ clash s (trace s (M := Id) g pk c m π) (trace s (M := Id) g pk c m π'), u.1 ≠ u.2 ∧ g u.1 = g u.2) ∧
  (∀ E A, Tabled E All → V.forks E A ≤ twice V E A ∧ twice V E A ≤ Common.collision E (oracle e) ((finder s e).run A ())) ∧
  Adds (finder s e) All All 270348 ∧ Rare (twice V (rom X)) All 270350 ∧ ∀ [Fintype Msg], Bias.Bounds V 135174 (17 / 2 ^ 256)
/-- Ten-bit inputs at 2^10 windows under the hash of messages, for up to 2^40 owners. -/
def OnSlots : Prop := ∀ (X D : Type) (e : (ten 10).Pt ↪ X),
  (∀ [Fintype X] (n N : ℕ) (χ : PMF (Fin n → Half)) b, n ≤ 2 ^ 40 →
    let M := simulator (Y := Node) Prod.fst (label _ D) (sim _ e χ b) fun _ => unif Node
    M.Still (fun _ => unif Node) 3 ∧ Counted Sum.isLeft fun (A : (onMessages _ e χ b D).Player Prop) q d c =>
      Sends Sum.isLeft A N → d ≤ q → M.delta (world (rom X) _ (unif Node)) (fun _ => unif Node) A ≤
        (if q = 0 then (c + 1 : ℝ) / 2 ^ 128 else (q + c + 1 : ℝ) / 2 ^ 100) + 2 * pr χ (¬ Function.Injective ·)) ∧
  ∀ T (ρ : ℝ), 0 ≤ ρ → (∀ k x, Core.mass (unif Node) (T k x) ≤ ρ) → Counted All fun A q d c =>
    ((unread _ e D).hashed Node).hits (world (rom X) _ (unif Node)) T A ≤ work q d (c + 1) * ρ
/-- What any history opens, how the owners start, and the bound of Secret for any shape and number of owners, term by term. -/
def General : Prop := ∀ (Msg X : Type) (s : Shape Msg) (e : s.Pt ↪ X) (n : ℕ) (χ : PMF (Fin n → Half)) b, let S := system s e χ b
  (∀ l u c m, S.opens l (u, c, m) ↔ (.prove u (c, m) (), true) ∈ l ∨ (.corrupt u, true) ∈ l ∨
    ∃ x y, x ≠ y ∧ (.prove u (c, x) (), true) ∈ l ∧ (.prove u (c, y) (), true) ∈ l) ∧
  (∀ (D : Type) l a (x : D), (onMessages s e χ b D).opens l (a, x) ↔ S.opens l a) ∧
  (S.start = sample χ >>= fun salt => (fun k => (fun u => (k u).1, fun u => ((k u).2, (k u).2))) <$> each n fun u => do
    let seed ← sample (unif Node); let pk ← key s (oracle e) seed (salt u); pure (pk, seed)) ∧
  ∀ [Fintype Msg] [Fintype X], s.Ok → s.counter → let M : ℝ := n * 2 ^ s.h
    let δ := max ((if s.tries = 0 then 0 else 1 / 2 ^ 128) + 1 / 2 ^ 256) (M / 2 ^ 256)
    ∀ N, Counted Sum.isLeft fun A q d c => Sends Sum.isLeft A N → (sim s e χ b).delta (rom X) (fun _ => unif Node) A ≤
      c * δ + 2 * √(d * q * δ) + M ^ 2 / 2 ^ 256 + work q d (c + N) * miss s + pr χ (¬ Function.Injective ·)
/-- Honest proofs under each hash, the chance of no proof at 2^20 slots, and forks under the hash of messages. -/
def Proves : Prop := (∀ (Msg : Type) (s : Shape Msg) (g : s.Pt → Node) seed salt (c : s.Slot) m, let pk := key s (M := Id) g seed salt
    (prove s (M := Id) g seed pk c m).bind (verify s (M := Id) g pk c m) = eval s (M := Id) g seed pk c m) ∧
  (∀ (Msg X : Type) [Fintype Msg] [Fintype X] (e : (page Msg 20).Pt ↪ X) x, let gap := (scheme _ e).gapAt (rom X) x ()
    1.02 / 2 ^ 253 < gap ∧ gap < 1.03 / 2 ^ 253) ∧
  ∀ (Msg X D : Type) (s : Shape Msg) (e : s.Pt ↪ X) E A, Tabled E All → ((unread s e D).hashed Node).forks (world E _ (unif Node)) A ≤
    Common.collision E (oracle e) ((finder s e).run ((holding (S := unread s e D) (unif Node) fun x =>
      ((x.1.1, x.1.2.1.1, x.1.2.2), x.2)).run A) ())
/-- The size of a proof is the length of its bytes. -/
def Weighed : Prop := ∀ (Msg : Type) (s : Shape Msg) (π : s.Proof),
  s.size π = (List.ofFn π.1 ++ (List.ofFn fun i => List.ofFn (π.2.1 i)).flatten ++ π.2.2.flatMap List.ofFn).length

theorem counted_imp {I Q α : Type} {R : Q → Type} {o : Q → Bool} {P P' : (I → Prog Q R α) → (q d c : ℕ) → Prop} (h : Counted o P)
    (f : ∀ A q d c, P A q d c → P' A q d c) : Counted o P' :=
  ⟨fun A c x => f _ _ _ _ (h.1 A c x), fun A q d c x => f _ _ _ _ (h.2 A q d c x)⟩
theorem atPage : AtPage := fun Msg X _ _ _ e n N χ b hn hN => by
  intro s S equal δ μ
  have ok : s.Ok := ((correct.2.2.2.1 Msg 20).1 (by decide)).1
  obtain ⟨l0, -, -, l1, l2⟩ := secrecy.2.2.2.1 Msg n N χ hn hN
  have lv q d c (w : Within q d c) : 2 * √(d * q * OneInput.δ s n) + c * OneInput.δ s n + rest s χ q d c N ≤ level q c + equal := by
    unfold level; obtain ⟨x, y⟩ := w
    split_ifs at y ⊢ with h
    · subst h; obtain rfl := Nat.le_zero.1 x; simpa using l1 c y
    · exact l2 q d c x y
  have a := secrecy.1 Msg X s e ok rfl n χ b
  refine ⟨a.1, counted_imp (a.2 N) fun _ q d c h x w => (h x).trans (lv q d c w),
    counted_imp (secrecy.2.1 Msg X s e ok rfl n χ b N) fun _ q d c h x w => (h x).trans (by linarith [lv q d c w]),
    fun k => counted_imp (secrecy.2.2.1 Msg X s e ok rfl n χ b N k) fun _ _ _ _ h x => (h x).trans_eq (by rw [l0]),
    counted_imp (correct.2.2.1 Msg X s e ok n χ b N) fun _ _ _ _ h x => (h x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (correct.2.2.2.1 Msg 20).2.2.2.2.1.le (sq_nonneg _)
theorem proves : Proves := by
  refine ⟨fun Msg s g seed salt c m => ?_, fun Msg X _ _ e x => ?_, fun Msg X D s e => (onSlots.2.2 Msg X D s e).2.1⟩
  · have := correct.1 Msg s g seed salt c m
    intro pk; simp only at this
    cases h : prove s (M := Id) g seed pk c m with
    | none => exact (this.1.1 h).symm
    | some p => exact (this.2 p h).2
  · have : Nonempty Msg := ⟨x.2⟩
    have n := correct.2.2.2.1 Msg 20
    intro gap; rw [show gap = _ from correct.2.1 Msg X _ e (n.1 (by decide)).1 x]; exact ⟨n.2.2.2.1, n.2.2.2.2.1⟩
theorem figures : General ∧ Proves ∧ AtPage ∧ AnyKey ∧ OnSlots ∧ Weighed := by
  refine ⟨fun Msg X s e n χ b => ⟨fun _ _ _ _ => .rfl, fun _ _ _ _ => .rfl, rfl, fun ok o N => counted_imp
      ((secrecy.1 Msg X s e ok o n χ b).2 N) fun _ _ _ _ h x => (h x).trans_eq (by simp only [rest, δ]; ring)⟩, proves, atPage,
    fun Msg X e => ?_, fun X D e => ⟨fun n N χ b hn => ?_, (onSlots.2.2 _ X D _ e).2.2⟩, fun _ s π => ?_⟩
  · have v := (sizes Msg).1; have u := anyKey.2.1 Msg X _ e
    simp only at v u; rw [v] at u
    refine ⟨anyKey.1 Msg _, u.1, u.2.1, u.2.2, ?_⟩
    intro _; have := anyKey.2.2 Msg X _ e (show 20 ≤ 32 by decide); rw [v] at this; convert this using 2; norm_num
  · have a := onSlots.1 _ X _ e ((correct.2.2.2.1 Unit 10).1 (by decide)).2 rfl n χ b D
    exact ⟨a.1, counted_imp (a.2 N) fun _ q d c h x w => (h x).trans (by linarith [onSlots.2.1 n N q d c χ hn w])⟩
  · simp [Shape.size, List.length_flatten, List.length_flatMap, Function.comp_def, -List.ofFn_succ]; ring
end Vrf.Hash.OneInput.Witness
