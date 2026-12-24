import OneWayActions.OneOracle.Strings
import OneWayActions.Towers.Voters
import OneWayActions.Machines.BitLists
import Shared.Probability.Sampling

/-!
# The encodings of a family of towers

In a world, the positions of the parameter `n` are encoded injectively as strings of one length. These are the encoding maps
of Theorem 6.3. With the oracle, a machine can encode any position, and so it can sample encoded positions.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography Classical Filter Hashing

/-- With `b + k` fair coins, one comes within `2 ^ (-k)` of any law on at most `2 ^ b` outcomes. -/
theorem exists_draw_with_coins {X : Type} [Finite X] {b : ℕ} (few : Nat.card X ≤ 2 ^ b) (μ : Law X) (k : ℕ) :
    ∃ draw : Str (b + k) → X, (∀ coins, draw coins ∈ μ.support) ∧ Close (1 / 2 ^ k) (law draw) μ := by
  have := Fintype.ofFinite X
  obtain ⟨draw, possible, close⟩ := μ.exists_law_close (Str (b + k))
  have small : μ.support.card ≤ 2 ^ b := μ.support.card_le_univ.trans (Fintype.card_eq_nat_card.trans_le few)
  refine ⟨draw, possible, close.mono ?_⟩
  rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity), one_mul]
  exact_mod_cast (Nat.mul_le_mul_right (2 ^ k) small).trans_eq (by simp [pow_add])

namespace Towers
variable {Ω : ℕ → Type} [∀ n, Finite (Ω n)] (T : Towers Ω) (w : T.hashing.World) (n : ℕ)

/-- The encoding of a position, in the world `w`. -/
protected def encode (z : Ω n) : Str (T.length n) := strOfList _ (w.table (.encode ⟨n, z⟩))

/-- The position that a string encodes, if any. -/
protected def decode : Str (T.length n) → Option (Ω n) := Function.partialInv (T.encode w n)

theorem listOfStr_encode (z : Ω n) : listOfStr (T.encode w n z) = w.table (.encode ⟨n, z⟩) :=
  listOfStr_strOfList (w.proper.valid _)

theorem encode_injective : (T.encode w n).Injective := fun z z' eq => by
  simpa using w.proper.injective (.encode ⟨n, z⟩) (.encode ⟨n, z'⟩) ⟨_, rfl⟩ ⟨_, rfl⟩
    (by rw [← listOfStr_encode, eq, listOfStr_encode])

variable {w n}

theorem decode_eq_some {y : Str (T.length n)} {z : Ω n} : T.decode w n y = some z ↔ T.encode w n z = y :=
  (T.encode_injective w n).isPartialInv z y

@[simp] theorem decode_encode (z : Ω n) : T.decode w n (T.encode w n z) = some z := T.decode_eq_some.2 rfl

@[ptime] theorem ptime_length {α : Type} {e : α → Tree} {n : α → ℕ} (h : PTime e n) : PTime e fun a => T.length (n a) := by
  unfold length
  ptime

theorem strictMono_length : StrictMono T.length := fun m n lt => by
  have := Nat.pow_le_pow_left lt.le T.degree
  simp only [length, poly]
  omega

/-- Each parameter has its own length, so the voting oracle decodes such a string in the same way. -/
theorem decode_listOfStr (y : Str (T.length n)) : decode w.table (listOfStr y) = (T.decode w n y).map (Sigma.mk n) := by
  refine Option.ext fun ⟨m, z⟩ => ?_
  simp only [Hashing.decode_eq_some w.proper, Option.map_eq_some_iff, decode_eq_some, ← listOfStr_encode]
  constructor
  · intro eq
    obtain rfl : m = n := T.strictMono_length.injective (by simpa using congrArg List.length eq)
    exact ⟨z, by simpa using congrArg (strOfList (T.length m)) eq, rfl⟩
  · rintro ⟨z, rfl, ⟨⟩⟩
    rfl

/-! ## Encoding and sampling by machine -/

/-- In almost all worlds, a machine can encode a position, and process the encoding in any fixed way. -/
theorem eventually_encodes {α : Type} [Coded α] {Y : α → Type} [∀ a, Coded (Y a)] {n : α → ℕ} (computed : PTime enc n)
    (short : Bounded enc Y) (z : ∀ a, Ω (n a)) (finish : ∀ a, Str (T.length (n a)) → Y a) :
    ∀ᶠ w in T.hashing.worlds, w.oracle.Computes fun a => finish a (T.encode w _ (z a)) :=
  eventually_computes (H := T.hashing)
    (fun a => .ask (.encode ⟨n a, z a⟩) fun answer => .ret (finish a (strOfList _ answer.string)))
    (budget := fun a => T.length (n a)) (by ptime) (fun _ => ⟨le_rfl, fun _ => trivial⟩) short

/-- In almost all worlds, a machine can sample a position from any law, together with other data, and encode it. -/
theorem eventually_samples {X Y : ℕ → Type} [∀ n, Finite (X n)] [∀ n, Coded (Y n)] {bits : ℕ → ℕ} (computed : PTime enc bits)
    (few : ∀ n, Nat.card (X n) ≤ 2 ^ bits n) (short : Bounded enc Y) (μ : ∀ n, Law (X n)) (z : ∀ n, X n → Ω n)
    (finish : ∀ n, X n → Str (T.length n) → Y n) :
    ∀ᶠ w in T.hashing.worlds, w.oracle.Samples fun n => (μ n).map fun x => finish n x (T.encode w n (z n x)) := by
  choose draw possible close using fun p : ℕ × ℕ => exists_draw_with_coins (few p.1) (μ p.1) p.2
  have parameter : PTime enc fun a : Σ p : ℕ × ℕ, Str (bits p.1 + p.2) => a.1.1 := PTime.self.sigmaFst.fst
  have coins : PTime enc fun p : ℕ × ℕ => bits p.1 + p.2 :=
    .addNat (computed.pull _ (show PTime enc fun p : ℕ × ℕ => p.1 by ptime)) (by ptime)
  filter_upwards [T.eventually_encodes parameter (short.pull _ parameter) (fun a => z _ (draw a.1 a.2))
    fun a => finish _ (draw a.1 a.2)] with w efficient
  let output (n : ℕ) (x : X n) := finish n x (T.encode w n (z n x))
  have draws : w.oracle.Draws fun p : ℕ × ℕ => law fun ρ => output p.1 (draw p ρ) :=
    ⟨_, fun p ρ => output p.1 (draw p ρ), coins.polyTime, efficient, fun _ => rfl⟩
  refine ⟨_, draws, fun n k => ⟨(close (n, k)).map (output n), fun y mem => ?_⟩⟩
  obtain ⟨ρ, -, rfl⟩ := Law.mem_support_map.1 mem
  exact Law.mem_support_map.2 ⟨_, possible (n, k) ρ, rfl⟩

end Towers
end OneWayActions
