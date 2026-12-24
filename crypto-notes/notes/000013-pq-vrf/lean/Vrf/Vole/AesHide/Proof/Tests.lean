import Vrf.Vole.AesHide.Proof.Quantum.Answer
import Vrf.Vole.AesHide.Proof.Traces
import Vrf.Vole.AesHide.Proof.Counts
import Vrf.Vole.Proof.Quantum.Lifts
/-! # The simulator's tests for one query, and its lift -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Qrom Quantum
attribute [local irreducible] List.finRange
variable {P : Params} {G β γ : Type} {RG : G → Type}

theorem reads_mono {Q : Type} {R : Q → Type} {a o : Q → Bool} {p : Prog Q R β} {j k : ℕ} (h : Reads a o p j) (l : j ≤ k) :
    Reads a o p k := by
  induction p generalizing j k with
  | ret => trivial
  | draw => exact h
  | ask x f ih => exact ⟨h.1, h.2.1.trans l, fun r => ih r (h.2.2 r) (by omega)⟩
theorem reads_bind {Q : Type} {R : Q → Type} {a o : Q → Bool} {p : Prog Q R β} {f : β → Prog Q R γ} {j k : ℕ} (h : Reads a o p j)
    (h' : ∀ v, Reads a o (f v) k) : Reads a o (p >>= f) (j + k) := by
  induction p generalizing j with
  | ret v => exact reads_mono (h' v) (by omega)
  | draw => exact h
  | ask x g ih => exact ⟨h.1, h.2.1.trans (by omega), fun r => reads_mono (ih r (h.2.2 r)) (by have := h.2.1; omega)⟩
theorem reads_calls {Q : Type} {R : Q → Type} {a o : Q → Bool} {p : Prog Q R β} {j : ℕ} (h : Reads a o p j) : Law.Calls o p j := by
  induction p generalizing j with
  | ret => trivial
  | draw => exact h.elim
  | ask x f ih => exact ⟨h.2.1, fun r => ih r (h.2.2 r)⟩
variable {o : Probes P G → Bool} {c e : ℕ}
/-- The cost of a query that may follow ν proofs, where a trial costs c and a plain call e. -/
def price (c e : ℕ) : ℕ → ℕ | 0 => e | ν + 1 => 2 * c + 2 * price c e ν
theorem price_eq (c e ν : ℕ) : price c e ν + 2 * c = c * 2 ^ (ν + 1) + e * 2 ^ ν := by
  induction ν with
  | zero => simp [price]; ring
  | succ ν ih => rw [price, pow_succ 2 (ν + 1), pow_succ 2 ν] at *; nlinarith
theorem le_price (c e ν : ℕ) : e ≤ price c e ν := by
  induction ν with
  | zero => exact le_rfl
  | succ ν ih => rw [price]; omega
theorem reads_trying (ho : (∀ s δ, (o (.inl (.test s δ))).toNat ≤ c) ∧ ∀ g, (o (.inr g)).toNat ≤ c) (t : Trial P)
    {yes : Bits P.S.Wit → Sim P RG β} {no : Sim P RG β} {j : ℕ} (hy : ∀ w, Reads onOracle o (yes w) j) (hn : Reads onOracle o no j) :
    Reads onOracle o (trying t yes no) (c + j) := by
  have one (r : Option (Bits P.S.Wit)) : Reads onOracle o (r.elim no yes) j := by cases r; exacts [hn, hy _]
  rcases t with g | g
  · exact reads_bind (p := call _) ⟨rfl, ho.1 .., fun _ => trivial⟩ one
  · exact reads_bind (p := call _) ⟨rfl, ho.2 _, fun _ => trivial⟩ one
theorem reads_answer (ho : (∀ s δ, (o (.inl (.test s δ))).toNat ≤ c) ∧ ∀ g, (o (.inr g)).toNat ≤ c)
    (he : ∀ z, (o (.inl (.hash z))).toNat ≤ e) (l : Shelf P) :
    ∀ ν z, 0 < ν ∨ z.isRight → Reads onOracle o (answer (RG := RG) ν l z) (price c e ν) := by
  have pl (z ν) : Reads onOracle o (plainly (RG := RG) z) (price c e ν) := ⟨rfl, (he z).trans (le_price ..), fun _ => trivial⟩
  induction l with
  | nil => exact fun ν z _ => by rw [answer_nil]; exact pl z ν
  | cons y l ih =>
    obtain ⟨s, σ, _ | y⟩ := y
    · intro ν z hν
      by_cases h : ∃ s', z = .inl (.salt s')
      · obtain ⟨s', rfl⟩ := h
        rw [answer_salt]; split; exacts [trivial, ih _ _ hν]
      · rw [answer_none _ _ _ _ _ fun s' e => h ⟨s', e⟩]; exact ih _ _ hν
    have rest (ν z) (hν : 0 < ν ∨ z.isRight) : Reads onOracle o (below (RG := RG) ν l y z) (price c e ν) := by
      unfold below; cases y.shown z; exacts [ih _ _ hν, trivial]
    rintro ν (z | ⟨k, f, x⟩ | ⟨K, x⟩) hν
    · by_cases h : ∃ σ' δ, z = .coins σ' δ
      · obtain ⟨σ', δ, rfl⟩ := h
        rw [answer_coins]
        split
        · next eq =>
          obtain ⟨ν, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by simp at hν; omega⟩
          refine reads_mono (reads_trying (j := 0) ho _ (fun _ => trivial) ?_) (by rw [price]; omega)
          have : y.shown (.inl (.coins σ' δ)) = some (tab y.B _) := by simp [Kept.shown, Links.at, Links.Starts, eq]
          rw [below, this]; trivial
        · exact rest _ _ hν
      · rw [answer_hash _ _ _ _ _ _ fun a b e => h ⟨a, b, e⟩]; exact rest _ _ hν
    · by_cases h : ∃ j, y.m.key j = k
      · rcases ν with _ | ν
        · rw [answer_lo_zero _ _ _ _ _ _ _ h]; exact pl ..
        · cases f <;> [rw [answer_inv _ _ _ _ _ _ _ h]; rw [answer_fwd _ _ _ _ _ _ _ h]] <;>
            exact reads_mono (reads_trying (j := price c e ν + (c + price c e ν)) ho _ (fun _ => trivial)
              (reads_bind (ih ν _ (.inr rfl)) fun v => reads_trying ho _ (fun _ => ih ν _ (.inr rfl)) trivial)) (by rw [price]; omega)
      · rw [answer_lo _ _ _ _ _ _ _ _ h]; exact ih _ _ hν
    · by_cases h : ∃ δ, K = y.κ δ
      · rcases ν with _ | ν
        · rw [answer_hi_zero _ _ _ _ _ _ h]; exact pl ..
        · rw [answer_hi_succ _ _ _ _ _ _ _ h]
          exact reads_mono (reads_trying ho _ (fun _ => trivial) (rest _ _ (.inr rfl))) (by rw [price]; omega)
      · rw [answer_hi _ _ _ _ _ _ _ h]; exact rest _ _ hν
variable {ν : ℕ}
theorem reads_trials (hν : 0 < ν) (l z) : Reads onOracle onTrial (answer (P := P) (RG := RG) ν l z) (2 ^ (ν + 1) - 2) :=
  reads_mono (reads_answer (c := 1) (e := 0) ⟨fun _ _ => le_rfl, fun _ => le_rfl⟩ (fun _ => le_rfl) l ν z (.inl hν))
    (by have := price_eq 1 0 ν; omega)
theorem reads_plain (hν : 0 < ν) (l z) : Reads onOracle onPlain (answer (P := P) (RG := RG) ν l z) (2 ^ ν) :=
  reads_mono (reads_answer (c := 0) (e := 1) ⟨fun _ _ => le_rfl, fun _ => le_rfl⟩ (fun _ => le_rfl) l ν z (.inl hν))
    (by have := price_eq 0 1 ν; omega)
theorem calls_record {Z Q : Type} {V : Z → Type} {R : Q → Type} {m : Q → Bool} {k : ℕ} {f : (z : Z) → Prog Q R (V z)}
    (hf : ∀ z, Law.Calls m (f z) k) {p : Prog Z V β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) (L) :
    Law.Calls m ((record p L).via f) (k * n) := by
  induction p generalizing n L with
  | ret => trivial
  | draw ω g ih => exact fun b hb => ih b (h b hb) L
  | ask z g ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := h.1; simp at this; omega⟩
    rw [record_ask, Nat.mul_succ, add_comm]
    exact lawCalls_bind (hf z) fun v => ih v (h.2 v) _
variable [Fintype (Pt P)]
theorem calls_keep {m : Probes P G → Bool} {k : ℕ} (h : ∀ l z, Reads onOracle m (answer (P := P) (RG := RG) ν l z) k) (l s σ) :
    Law.Calls m (keep (RG := RG) ν l s σ) (k * (2 * nvHide P)) := by
  have draw {β : Type} (ω : PMF β) : Law.Calls m (sample ω : Sim P RG β) 0 := fun _ _ => trivial
  refine lawCalls_mono (lawCalls_bind (draw _) fun t => lawCalls_bind (b := k * (2 * nvHide P)) (draw _) fun x => ?_) (by omega)
  generalize (faker P).found t.plan = f
  rcases f with _ | y
  · trivial
  · refine lawCalls_map _ (calls_record (fun z => ?_) (cost_rest_any ..).2.law _)
    rcases Option.or _ _ with _ | v; exacts [reads_calls (h l z), trivial]
theorem calls_request {m : Probes P G → Bool} {a k : ℕ} (hs : ∀ s, (m (.inl (.said s))).toNat ≤ a)
    (h : ∀ l z, Reads onOracle m (answer (P := P) (RG := RG) ν l z) k) (s l) :
    Law.Calls m (simHost (RG := RG) ν (.prove s ()) l) (a + k * (2 * nvHide P)) := by
  unfold simHost
  dsimp only
  split
  · trivial
  · refine lawCalls_mono (lawCalls_bind (a := 0) (fun _ _ => trivial) fun σ => lawCalls_bind (Hop.calls_call _ (hs s)) fun r =>
      lawCalls_bind (a := k * (2 * nvHide P)) (b := 0) ?_ fun _ => trivial) (by omega)
    cases r; exacts [trivial, calls_keep h l s σ]
theorem counted_simulate {α : Type} [∀ g, Nonempty (RG g)] {p : Asker RG (V P) P.St Unit (Proof (ops P)) α} {j q d h n k : ℕ}
    (hp : Vole.Plays j q d h n p) {m : Probes P G → Bool} (ho : ∀ g, m (.inl (.other g)) = false) (hs : ∀ s, m (.inl (.said s)) = false)
    (hq : ∀ l z, Reads onOracle m (answer (P := P) (RG := RG) ν l z) k) :
    Counted onOracle m (j * k) q d (k * (h + n * (2 * nvHide P))) (simulate ν p) := by
  have ne : ∀ c : Ask G (Z P) P.St Unit, Nonempty (c.Reply RG (V P) (Proof (ops P))) := fun c => by cases c <;> infer_instance
  have : Nonempty α := ⟨val (fun _ => Classical.arbitrary _) p⟩
  have played := (playing.1 Unit _ _ _ _ _ j q d h).2.2.2.1 p hp.1
  have := playing.2.1 Unit Unit _ _ α α _ _ _ ⟨_, fun _ => pure ((), []), simHost (RG := RG) ν, fun a _ => pure a⟩ _ _ onOracle m
    j q d h k 0 (k * (2 * nvHide P) * n) 0 played (fun
      | .other g, s, _ => ⟨call (R := Replies P RG) (.inl (.other g)), ⟨rfl, by rw [ho]; rfl, fun _ => trivial⟩, rfl⟩
      | .hash z, s, _ => ⟨_, hq s z, rfl⟩)
    (fun _ => Lifting.own_of_calls (by intro x hx; cases x <;> first | rfl | exact (hx rfl).elim) (fun
      | .prove s _, l, _ => (Nat.zero_add (k * _)) ▸ calls_request (a := 0) (fun s => by rw [hs]; rfl) hq s l
      | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) hp.2 _) fun _ _ => trivial
  have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  rw [show 0 + k * (2 * nvHide P) * n + 0 + k * h = k * (h + n * (2 * nvHide P)) by ring] at this
  exact this
theorem counted_side {α : Type} [∀ g, Nonempty (RG g)] {p : Asker RG (V P) P.St Unit (Proof (ops P)) α} {j q d g h n : ℕ} (hν : 0 < ν)
    (hn : Vole.Plays j q d h n p) {a o : _ → Bool} (ha : ∀ c, a c = !(c matches .prove ..)) (ho : ∀ c, o c = (c matches .other _))
    (hp : Counted a o j q d g p) :
    Counted onOracle onSide j q d g (simulate ν p) := by
  obtain rfl := funext ha; obtain rfl := funext ho
  have hq (l z) : Reads onOracle onSide (answer (P := P) (RG := RG) ν l z) 0 :=
    reads_mono (reads_answer (c := 0) (e := 0) ⟨fun _ _ => le_rfl, fun _ => le_rfl⟩ (fun _ => le_rfl) l ν z (.inl hν)) (by have := price_eq 0 0 ν; omega)
  have ne : ∀ c : Ask G (Z P) P.St Unit, Nonempty (c.Reply RG (V P) (Proof (ops P))) := fun c => by cases c <;> infer_instance
  have : Nonempty α := ⟨val (fun _ => Classical.arbitrary _) p⟩
  have played := (playing.1 Unit _ _ _ _ _ j q d g).2.2.2.1 p hp
  have := playing.2.1 Unit Unit _ _ α α _ _ _ ⟨_, fun _ => pure ((), []), simHost (RG := RG) ν, fun a _ => pure a⟩ _ _ onOracle onSide
    j q d g 1 0 (0 * (2 * nvHide P) * n) 0 played (fun
      | .other g, s, _ => ⟨call (R := Replies P RG) (.inl (.other g)), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩
      | .hash z, s, _ => ⟨_, hq s z, rfl⟩)
    (fun _ => Lifting.own_of_calls (by intro x hx; cases x <;> first | rfl | exact (hx rfl).elim) (fun
      | .prove s _, l, _ => (Nat.zero_add (0 * _)) ▸ calls_request (a := 0) (fun s => le_rfl) hq s l
      | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) hn.2 _) fun _ _ => trivial
  have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  rw [show 0 + 0 * (2 * nvHide P) * n + 0 + 1 * g = g by ring, mul_one] at this
  exact this
theorem tests : Tests := fun P _ G α RG _ ν hν => by
  refine ⟨fun l z => ⟨reads_trials hν l z, reads_plain hν l z⟩, fun p j q d h n hp => ⟨counted_simulate hp (fun _ => rfl) (fun _ => rfl)
    (reads_trials hν), counted_simulate hp (fun _ => rfl) (fun _ => rfl) (reads_plain hν), ?_, fun _ => counted_side hν hp (fun c => by cases c <;> rfl) fun c => by cases c <;> rfl⟩⟩
  have none (l z) : Reads onOracle (· matches .inl (.said _)) (answer (P := P) (RG := RG) ν l z) 0 :=
    reads_mono (reads_answer (c := 0) (e := 0) ⟨fun _ _ => le_rfl, fun _ => le_rfl⟩ (fun _ => le_rfl) l ν z (.inl hν))
      (by have := price_eq 0 0 ν; omega)
  refine lawCalls_map _ (calls_serve_le (fun c l => ?_) hp.2 _)
  cases c with
  | other g => exact ⟨le_rfl, fun _ => trivial⟩
  | hash z => exact lawCalls_map _ (reads_calls (none l z))
  | prove s _ => exact lawCalls_mono (calls_request (a := 1) (fun _ => Bool.toNat_le _) none s l) (by simp)
end Vrf.Vole.Cipher
