import Vrf.Vole.Statement.QuantumHide
import Vrf.Vole.Proof.Val
import Vrf.Qrom.Played
import Vrf.Qrom.Counted
import Vrf.Nizk.Proof.Counts
import Quantum.Lift.Proof.Ladder
/-! # The simulator against quantum queries lifts, and the numbers -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Nizk Qrom Quantum
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z G α : Type} {V : Z → Type} {RG : G → Type} {O : Ops R Z V} {F : Faker O}
  (T : O.Tells F) (once : Prop)
namespace Ops.Tells
abbrev oracle (c : Probe G Z R.St (Bits S.Label)) : Bool := !(c matches .said _)

theorem query_plain (l z) : Law.Plain oracle (T.query (RG := RG) l z) 2 := by
  unfold query
  split
  · trivial
  split
  · exact ⟨rfl, by omega, fun _ => trivial⟩
  · refine ⟨rfl, by omega, fun r => ?_⟩
    show Law.Plain _ (Option.elim (r.bind _) _ _) _
    cases r.bind _
    · exact ⟨rfl, by omega, fun _ => trivial⟩
    · trivial
/-- A query makes one test and one hash call at most. -/
theorem query_reads {m : Probe G Z R.St (Bits S.Label) → Bool} (h : (∀ z, m (.hash z) = false) ∨ ∀ s δ, m (.test s δ) = false) (l z) :
    Reads oracle m (T.query (RG := RG) l z) 1 := by
  unfold query
  split
  · trivial
  split
  · exact ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩
  · refine ⟨rfl, Bool.toNat_le _, fun r => ?_⟩
    show Reads _ _ (Option.elim (r.bind _) _ _) _
    cases r.bind _
    · refine ⟨rfl, ?_, fun _ => trivial⟩
      rcases h with h | h <;> rw [h]
      · exact Nat.zero_le _
      · exact Bool.toNat_le _
    · trivial
/-- A request asks said once, and then makes the hash calls of keep. -/
theorem prove_calls {m : Probe G Z R.St (Bits S.Label) → Bool} {a k : ℕ} (hs : ∀ s, (m (.said s)).toNat ≤ a)
    (hk : ∀ x, Law.Calls m ((O.keep F x).via fun z => call (R := Probe.Reply R RG V) (.hash z)) k) (s l) :
    Law.Calls m (T.host (RG := RG) once (.prove s ()) l) (a + k) := by
  unfold host
  dsimp only
  split
  · trivial
  · refine lawCalls_bind (Hop.calls_call _ (hs s)) fun r => ?_
    split
    · exact lawCalls_bind (b := 0) (hk _) fun _ => trivial
    · trivial
theorem counted [∀ z, Nonempty (V z)] [∀ g, Nonempty (RG g)] {p : Asker RG V R.St Unit (Proof O) α} {j q d h n k : ℕ}
    (hp : Vole.Plays j q d h n p) {m : Probe G Z R.St (Bits S.Label) → Bool} (ho : ∀ g, m (.other g) = false)
    (hq : (∀ z, m (.hash z) = false) ∨ ∀ s δ, m (.test s δ) = false) (hs : ∀ s, m (.said s) = false)
    (hk : ∀ x, Law.Calls m ((O.keep F x).via fun z => call (R := Probe.Reply R RG V) (.hash z)) k) :
    Counted oracle m j q d (h + n * k) (T.simulate once p) := by
  have ne : ∀ c : Ask G Z R.St Unit, Nonempty (c.Reply RG V (Proof O)) := fun c => by cases c <;> infer_instance
  have : Nonempty α := ⟨val (fun _ => Classical.arbitrary _) p⟩
  have played := (playing.1 Unit _ _ _ _ _ j q d h).2.2.2.1 p hp.1
  have := playing.2.1 Unit Unit _ _ α α _ _ _ ⟨_, fun _ => pure ((), []), T.host (RG := RG) once, fun a _ => pure a⟩ _ _ oracle m
    j q d h 1 0 (k * n) 0 played (fun
      | .other g, s, _ => ⟨call (R := Probe.Reply R RG V) (.other g), ⟨rfl, by rw [ho]; rfl, fun _ => trivial⟩, rfl⟩
      | .hash z, s, _ => ⟨_, T.query_reads hq s z, rfl⟩)
    (fun _ => Lifting.own_of_calls (by intro x hx; cases x <;> first | rfl | exact (hx rfl).elim) (fun
      | .prove s _, l, _ => (Nat.zero_add k) ▸ T.prove_calls once (a := 0) (fun s => by rw [hs]; rfl) hk s l
      | .other _, _, hx | .hash _, _, hx => (hx rfl).elim) hp.2 _) fun _ _ => trivial
  have := ((playing.1 Unit _ _ _ _ _ _ _ _ _).2.2.2.2 _ this).1 ()
  rw [mul_one, show 0 + k * n + 0 + 1 * h = h + n * k by ring] at this
  exact this
end Ops.Tells

theorem lifts_holds : Lifts := by
  intro S R Z G α V RG _ _ O F T once p j q d h n k hp a
  refine ⟨fun l => ⟨fun
      | .other g, s, _ => ⟨call (R := Probe.Reply R RG V) (.other g), ⟨rfl, by omega, fun _ => trivial⟩, rfl⟩
      | .hash z, s, _ => ⟨_, T.query_plain s z, rfl⟩, T.query_reads (.inl fun _ => rfl) l⟩, ?_, ?_, fun hk => ?_⟩
  · exact T.counted once (k := 0) hp (fun _ => rfl) (.inl fun _ => rfl) (fun _ => rfl) fun _ =>
      calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _
  · refine lawCalls_map _ (calls_serve_le (fun c l => ?_) hp.2 _)
    cases c with
    | other g => exact ⟨le_rfl, fun _ => trivial⟩
    | hash z =>
      refine lawCalls_map _ ?_
      have : ∀ {β} (m : _ → Bool) (f : Prober R RG V β) k, (∀ x, a x → m x = false) → Law.Plain a f k → Law.Calls m f 0 :=
        fun m f k e u => by
          induction f generalizing k with
          | ret _ => trivial
          | draw => exact u.elim
          | ask x f ih => exact ⟨by rw [e x u.1]; rfl, fun r => lawCalls_mono (ih r _ (u.2.2 r)) (Nat.zero_le _)⟩
      exact this _ _ _ (fun x hx => by cases x <;> first | rfl | cases hx) (T.query_plain l z)
    | prove s _ =>
      exact T.prove_calls once (a := 1) (k := 0) (fun _ => Bool.toNat_le _)
        (fun _ => calls_via_zero (fun _ => Hop.calls_call _ le_rfl) _) s l
  · exact T.counted once hp (fun _ => rfl) (.inr fun _ _ => rfl) (fun _ => rfl) fun x =>
      calls_via_one (fun _ => Hop.calls_call _ le_rfl) (hk x)

theorem leanSizes_holds : LeanSizes := fun F hH hτ hn hs => by
  have two : (1 : ℝ) ≤ 2 := one_le_two
  constructor
  · rw [LeanForm.spread, hH, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul]
    calc ((128 : ℕ) : ℝ) ^ _ * 2 ^ 252 ≤ 128 ^ 128 * 2 ^ 252 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
      _ ≤ 2 ^ (128 * 9) := by rw [show (128 : ℝ) = 2 ^ 7 by norm_num, ← pow_mul, ← pow_add]; gcongr; norm_num
      _ ≤ _ := by gcongr
  · rw [LeanForm.fibre, hH, hs, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : 2 ^ 256 * 128 * 2 ^ 128 * 2 ^ 290 ≤ (128 + 1).factorial := by decide +kernel
    calc _ ≤ ((2 ^ 256 : ℕ) : ℝ) * (128 : ℕ) * 2 ^ 128 * 2 ^ 290 := by gcongr
      _ ≤ _ := by exact_mod_cast this
end Vrf.Vole
