import CliqueCounting.Background.ShortLoops

/-!
# Functions that a word RAM can look up

After some preparation, each value of such a function is found in polylogarithmic time. It may be read from a table, or
worked out from a few other look-ups, so these functions compose with no regard to the size of their domains.
-/

namespace CliqueCounting

open Complexity.WordRAM Finset

variable {X : Type} [Stored X] {I J V W : X → Type} [∀ a, Stored (I a)] [∀ a, Stored (J a)] [∀ a, Stored (V a)]
  [∀ a, Stored (W a)] {T N N' : X → ℕ} {f : ∀ a, I a → V a} {g : ∀ a, I a → W a} {p q : ∀ a, I a → Prop}

/-- Some data `d a` can be prepared in time `T a`, such that any program that holds `a`, `d a` and `i` finds `f a i` at once. -/
def Lookup (T : X → ℕ) (f : ∀ a, I a → V a) : Prop :=
  ∃ (D : X → Type) (_ : ∀ a, Stored (D a)) (d : ∀ a, D a), Fast T d ∧
    ∀ {Y : Type} [Stored Y] (a : Y → X) (i : ∀ y, I (a y)), Instant a → (Instant fun y => d (a y)) → Instant i →
      Instant fun y => f (a y) (i y)

open Classical in
/-- The truth of `p a i` can be looked up. -/
def Testable (T : X → ℕ) (p : ∀ a, I a → Prop) : Prop := Lookup T fun a i => decide (p a i)

namespace Lookup

theorem congr {f' : ∀ a, I a → V a} (h : Lookup T f) (eq : ∀ a i, f' a i = f a i) : Lookup T f' :=
  (funext fun a => funext (eq a) : f' = f) ▸ h

theorem const {v : ∀ a, V a} (h : Fast T v) : Lookup T fun a (_ : I a) => v a := ⟨_, _, v, h, fun _ _ _ hv _ => hv⟩

theorem self : Lookup T fun a (i : I a) => i := ⟨_, _, _, Fast.const 0, fun _ _ _ _ hi => hi⟩

theorem comp {φ : ∀ a, J a → I a} (h : Lookup T f) (hφ : Lookup T φ) : Lookup T fun a j => f a (φ a j) :=
  let ⟨_, _, _, hd, h⟩ := h
  let ⟨_, _, _, hd', hφ⟩ := hφ
  ⟨_, _, _, hd.pair hd', fun a j ha data hj => h a _ ha data.fst (hφ a j ha data.snd hj)⟩

theorem pair (hf : Lookup T f) (hg : Lookup T g) : Lookup T fun a i => (f a i, g a i) :=
  let ⟨_, _, _, hd, hf⟩ := hf
  let ⟨_, _, _, hd', hg⟩ := hg
  ⟨_, _, _, hd.pair hd', fun a i ha data hi => (hf a i ha data.fst hi).pair (hg a i ha data.snd hi)⟩

/-- Whatever follows at once from a look-up can be looked up. -/
theorem map (h : Lookup T f) (rule : ∀ {Y : Type} [Stored Y] {a : Y → X} {i : ∀ y, I (a y)},
    (Instant fun y => f (a y) (i y)) → Instant fun y => g (a y) (i y)) : Lookup T g :=
  let ⟨_, _, _, hd, h⟩ := h
  ⟨_, _, _, hd, fun a i ha data hi => rule (h a i ha data hi)⟩

/-- The same, with the use of loops of logarithmic length. -/
theorem map_short {k : X → ℕ} (h : Lookup T f) (hk : Short T k) (rule : ∀ {Y : Type} [Stored Y] {a : Y → X} {i : ∀ y, I (a y)},
    (Short (fun _ => 0) fun y => k (a y)) → (Instant fun y => f (a y) (i y)) → Instant fun y => g (a y) (i y)) : Lookup T g :=
  let ⟨_, hN, le⟩ := hk.logarithmic
  (((const hk.fast).pair (const hN)).pair h).map fun h => rule ⟨h.fst.fst, _, h.fst.snd, fun _ => le _⟩ h.snd

/-- A program that has more input can do the same. -/
theorem weaken (h : Lookup T f) : Lookup (fun b : Σ a, W a => T b.1) fun b => f b.1 :=
  let ⟨_, _, _, hd, h⟩ := h
  ⟨_, _, _, hd.weaken, fun b i hb data hi => h (fun y => (b y).1) i hb.sigmaFst data hi⟩

theorem fst {f : ∀ a, I a → V a × W a} (h : Lookup T f) : Lookup T fun a i => (f a i).1 := h.map .fst
theorem snd {f : ∀ a, I a → V a × W a} (h : Lookup T f) : Lookup T fun a i => (f a i).2 := h.map .snd
theorem val {P : ∀ a, V a → Prop} {f : ∀ a, I a → Subtype (P a)} (h : Lookup T f) : Lookup T fun a i => (f a i).1 :=
  h.map .subtypeVal
theorem finVal {f : ∀ a, I a → Fin (N a)} (h : Lookup T f) : Lookup T fun a i => (f a i).1 := h.map .finVal
theorem of_finVal {f : ∀ a, I a → Fin (N a)} (h : Lookup T fun a i => (f a i).1) : Lookup T f :=
  h.map fun h => h.ofToNat fun _ => rfl

theorem option (h : Lookup T f) : Lookup T fun a (o : Option (I a)) => o.map (f a) :=
  let ⟨_, _, _, hd, h⟩ := h
  ⟨_, _, _, hd, fun a _ ha data ho => ho.optionMap (φ := fun y => f (a y)) (h _ _ ha.weaken data.weaken .var)⟩

theorem ite [∀ a i, Decidable (p a i)] {f' : ∀ a, I a → V a} (h : Testable T p) (yes : Lookup T f) (no : Lookup T f') :
    Lookup T fun a i => if p a i then f a i else f' a i :=
  (pair h (yes.pair no)).map fun h => .ite h.fst h.snd.fst h.snd.snd

/-- An array that is filled in time can be looked up. -/
theorem of_array {K : X → Type} [∀ a, Scalar (K a)] {f : ∀ a, K a → V a} (h : Fast T f) : Lookup T f :=
  ((const h).pair self).map fun h => .app _ _ h.fst h.snd

/-- A matrix that can be looked up can be written down, if there is time for its entries. -/
theorem matrix {f : ∀ a, Fin (N a) × Fin (N' a) → V a} (h : Lookup T f) (hN : Fast T N) (hN' : Fast T N') (rows : Within T N)
    (entries : Within T fun a => N a * N' a) : Fast T fun a i j => f a (i, j) := by
  obtain ⟨D, _, d, hd, h⟩ := h
  have known := Fast.known (T := fun _ => 0) fun a => (d a, N a, N' a)
  have fill : Fast (fun p : With (fun a => (d a, N a, N' a)) => N p.1.1 + N p.1.1 * N' p.1.1) fun p i j => f p.1.1 (i, j) := by
    refine .lam (known.snd.fst.mono fun _ => Nat.zero_le _) ?_ fun _ => Nat.le_add_right ..
    refine .lam (known.snd.snd.weaken.mono fun _ => Nat.zero_le _) ?_ fun p => le_share p.2 (Nat.le_add_left ..)
    exact .mono (h _ _ (by fast) known.fst.weaken.weaken (by fast)) fun _ => Nat.zero_le _
  exact fast_with (W := fun a => Fin (N a) → Fin (N' a) → V a) (hd.pair (hN.pair hN')) fill (rows.add entries)

theorem fast {v : ∀ a, V a} (h : Lookup T fun a (_ : Unit) => v a) : Fast T v :=
  let ⟨_, _, d, hd, h⟩ := h
  hd.given ((h (fun p : With d => p.1.1) (fun _ => ()) (by fast) (.known d) .unit).mono fun _ => Nat.zero_le _)

end Lookup

theorem Short.fast_pow {k : X → ℕ} (hk : Short T k) (b : ℕ) : Fast T fun a => b ^ k a :=
  Lookup.fast (Lookup.self.map_short hk fun hk _ => hk.pow b)

namespace Testable

theorem congr (h : Testable T p) (iff : ∀ a i, q a i ↔ p a i) : Testable T q :=
  (funext fun a => funext fun i => propext (iff a i) : q = p) ▸ h

theorem comp {φ : ∀ a, J a → I a} (h : Testable T p) (hφ : Lookup T φ) : Testable T fun a j => p a (φ a j) := Lookup.comp h hφ

theorem not (h : Testable T p) : Testable T fun a i => ¬p a i := Lookup.map h FastDec.not

theorem and (hp : Testable T p) (hq : Testable T q) : Testable T fun a i => p a i ∧ q a i :=
  (Lookup.pair hp hq).map fun h => FastDec.and h.fst h.snd

variable {m n : ∀ a, I a → ℕ} (hm : Lookup T m) (hn : Lookup T n)
include hm hn

theorem eq : Testable T fun a i => m a i = n a i := (hm.pair hn).map fun h => FastDec.eq h.fst h.snd
theorem lt : Testable T fun a i => m a i < n a i := (hm.pair hn).map fun h => FastDec.ltNat h.fst h.snd

theorem rat_le (c d : ℚ) : Testable T fun a i => c * m a i ≤ d * n a i := by
  refine congr (p := fun a i => c.num * d.den * m a i ≤ d.num * c.den * n a i) ((hm.pair hn).map fun h =>
    FastDec.leInt ((Fast.const _).mulInt h.fst.intCast) ((Fast.const _).mulInt h.snd.intCast)) fun a i => ?_
  have pos : (0 : ℚ) < c.den * d.den := by exact_mod_cast Nat.mul_pos c.den_pos d.den_pos
  rw [← Int.cast_le (R := ℚ), ← mul_le_mul_iff_right₀ pos]
  push_cast
  rw [← Rat.mul_den_eq_num c, ← Rat.mul_den_eq_num d]
  constructor <;> intro h <;> linarith

end Testable

/-- Proves that a map which only rearranges the components of a tuple can be looked up. -/
macro "rearrange" : tactic => `(tactic| repeat with_reducible first
  | exact Lookup.self | apply Lookup.fst | apply Lookup.snd | apply Lookup.val | apply Lookup.pair)

end CliqueCounting
