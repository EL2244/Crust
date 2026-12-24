import ShallowCiphers.Main
import ShallowCiphers.Oracle.Schemes
import Shared.Cryptography.PublicKey.Notions

/-! # A test of the relativized definitions

For the oracle that always answers 0, the hypothesis in the theorem on oracles is that of the main theorem, and encryption
in the usual sense gives `Oracle.SchemeExists` and `Oracle.EncryptionExists`. So what fails relative to an oracle is a
statement that the main theorem proves without one. -/

noncomputable section
namespace ShallowCiphers.Oracle
open Complexity Cryptography Filter

/-- The oracle that knows nothing. -/
def zero : Oracle := ⟨fun _ _ => 0⟩

/-! ## The hypothesis -/

theorem zero_hasCirc_iff {α β : Type} [Bits α] [Bits β] {f : α → β} {Z : ℕ} : zero.HasCirc f Z ↔ HasCirc f Z := by
  refine ⟨fun ⟨n, size, S, wires, out⟩ => ?_, HasCirc.with⟩
  suffices ∃ m ≤ n, AddGates (inputs α) m S from
    let ⟨m, le, circuit⟩ := this
    ⟨m, le.trans size, S, circuit, out⟩
  clear out size
  induction wires with
  | start => exact ⟨0, le_rfl, .start⟩
  | gate op _ left right ih =>
    obtain ⟨m, _, circuit⟩ := ih
    exact ⟨m + 1, by omega, circuit.gate op left right⟩
  | extra _ _ _ _ _ wires query _ ih =>
    obtain ⟨rfl, rfl⟩ := query
    obtain ⟨m, _, circuit⟩ := ih
    have const := wires.subset (const_mem_inputs 0)
    exact ⟨m + 1, by omega, circuit.gate (fun _ _ => 0) const const⟩

theorem zero_hasDepth_iff {α : Type} [Bits α] {f : α → F2} {d : ℕ} : zero.HasDepth f d ↔ ShallowCiphers.HasDepth f d := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | leaf wire => exact .leaf wire
    | gate op _ _ left right => exact .gate op left right
    | query _ _ => exact .leaf (const_mem_inputs 0)
  · induction h with
    | leaf wire => exact .leaf wire
    | gate op _ _ left right => exact .gate op left right

theorem zero_shallow_iff (E : CipherFamily) : zero.Shallow E ↔ E.Shallow := by
  simp only [Shallow, CipherFamily.Shallow, zero_hasDepth_iff]

theorem zero_hardToPredict_iff (E : CipherFamily) (s : ℝ) : zero.HardToPredict E s ↔ E.HardToPredict s := by
  simp only [HardToPredict, CipherFamily.HardToPredict, ShallowCiphers.PredictedInSize, zero_hasCirc_iff]

/-! ## The conclusion -/

/-- A machine can ignore the oracle. -/
private theorem efficient_with {O : Oracle} {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
    {f : ∀ a, X a → Y a} (h : Efficient f) : O.Efficient f :=
  have : Nonempty Tree := ⟨.nil⟩
  OTime.polyTimeWith (PTime.oTime (f := fun p : Σ a, X a => enc (f p.1 p.2)) (PolyTime.ptime h))

/-- A machine can also query it. -/
theorem efficient_ask (O : Oracle) : O.Efficient fun n (x : Str n) => O.ask n x :=
  have : Nonempty Tree := ⟨.nil⟩
  have asks := OTime.ask (e := enc) (O := fun _ => O.answer) (q := fun p : Σ n, Str n => List.ofFn p.2) (by ptime)
  OTime.polyTimeWith (f := fun p : Σ n, Str n => enc (O.ask p.1 p.2)) (asks.congr fun p => by
    rw [answer]
    congr 1 <;> simp [Fin.heq_fun_iff])

/-- A scheme in the usual sense is a scheme relative to `zero`, at the same level. -/
theorem zero_schemeExists {L : Level} (h : Cryptography.EncryptionExists L) : zero.SchemeExists L := by
  obtain ⟨p, s, c, E, ⟨⟨r, keys, hr, hkeys, generates⟩, ⟨r', g, hr', hg, encrypts⟩, decrypt⟩, secure⟩ := h
  refine ⟨p, s, c, E, ⟨r, keys, hr, efficient_with hkeys, generates⟩, ⟨r', g, hr', efficient_with hg, encrypts⟩,
    efficient_with decrypt, ?_⟩
  simpa only [IndistWith, Encryption.Hides, Indist, zero_hasCirc_iff] using secure

/-- Public-key encryption in the usual sense, even if it is secure only against eavesdroppers, gives the weak form. -/
theorem zero_encryptionExists (h : Cryptography.EncryptionExists Polynomially) : zero.EncryptionExists :=
  let ⟨p, s, c, E, gen, encrypt, decrypt, secure⟩ := zero_schemeExists h
  SchemeExists.encryptionExists ⟨p, s, c, E, gen, encrypt, decrypt, secure.infinitelyOften⟩

/-- So the main theorem holds relative to `zero`, in the form in which it fails relative to another oracle. -/
theorem zero_any_shallow_cipher (E : CipherFamily) (s : ℝ) (shallow : zero.Shallow E) (keys : E.KeyExponent 1)
    (half_lt : 1 / 2 < s) (hard : zero.HardToPredict E s) (β : ℝ) (β_lt : β < 2 * s) : zero.PKE β := by
  obtain ⟨β', above, below⟩ := exists_between (max_lt (show 1 < 2 * s by linarith) β_lt)
  obtain ⟨one_lt, lt⟩ := max_lt_iff.1 above
  obtain ⟨p, k, c, S, efficient, secure⟩ :=
    any_shallow_cipher E s ((zero_shallow_iff E).1 shallow) keys half_lt ((zero_hardToPredict_iff E s).1 hard) β' below
  refine zero_schemeExists ⟨p, k, c, S, efficient, ?_⟩
  -- Passing from chosen ciphertexts to eavesdropping costs a factor of 2 in size.
  have log := Real.tendsto_logb_atTop one_lt_two |>.comp tendsto_natCast_atTop_atTop
  have gap := (tendsto_rpow_atTop (sub_pos.2 (max_lt (zero_lt_one.trans one_lt) lt))).comp log
  filter_upwards [secure, log.eventually_ge_atTop 1, gap.eventually_ge_atTop 3] with t ⟨correct, hides⟩ large gap
  simp only [Function.comp_apply] at large gap
  generalize Real.logb 2 t = x at *
  have room : 2 * ⌈(2 : ℝ) ^ x ^ β⌉₊ ≤ ⌈(2 : ℝ) ^ x ^ β'⌉₊ := by
    have one : 1 ≤ x ^ max 0 β := Real.one_le_rpow large (le_max_left ..)
    have le : x ^ β ≤ x ^ max 0 β := Real.rpow_le_rpow_of_exponent_le large (le_max_right ..)
    have split : x ^ β' = x ^ (β' - max 0 β) * x ^ max 0 β := by rw [← Real.rpow_add (by linarith), sub_add_cancel]
    have power : 1 ≤ (2 : ℝ) ^ x ^ β := Real.one_le_rpow one_le_two (by positivity)
    have four : (2 : ℝ) ^ (x ^ β + 2) ≤ 2 ^ x ^ β' := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    rw [Real.rpow_add two_pos, Real.rpow_two] at four
    refine Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))
    push_cast
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans power)]
  have less : 1 / (⌈(2 : ℝ) ^ x ^ β'⌉₊ : ℝ) ≤ 1 / ⌈(2 : ℝ) ^ x ^ β⌉₊ :=
    one_div_le_one_div_of_le (by positivity) (Nat.cast_le.2 (by omega))
  exact ⟨fun b => (correct.correct b).trans less, fun b b' => ((hides.mono room less).cpa.hides b b')⟩

end ShallowCiphers.Oracle
