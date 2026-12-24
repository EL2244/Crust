import LpnObfuscation.ExactStatements
import Shared.Complexity.Machines.Time
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Efficient

/-! # Time polynomial in a bound `T`

To run in time polynomial in `T a` is to run in polynomial time when the input is padded to the length `T a`. For `T = 1` this
is polynomial time. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography

variable {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {T T' : α → ℕ}

/-! ## A larger bound -/

theorem EfficientIn.mono {f : ∀ a, X a → Y a} (h : EfficientIn T f) (le : ∀ a, T a ≤ T' a) : EfficientIn T' f :=
  PolyTimeIn.of_le h fun p => le p.1

theorem RandomizedIn.mono {f : ∀ a, X a → Law (Y a)} (h : RandomizedIn T f) (le : ∀ a, T a ≤ T' a) :
    RandomizedIn T' f :=
  let ⟨coins, g, few, fast, eq⟩ := h
  ⟨coins, g, few.of_le le, fast.mono le, eq⟩

theorem ObfuscatorRunsIn.mono {l s m p : α → ℕ} {O : ∀ a, Obfuscator (l a) (s a) (m a) (Str (p a))}
    (h : ObfuscatorRunsIn T O) (le : ∀ a, T a ≤ T' a) : ObfuscatorRunsIn T' O :=
  ⟨h.obf.mono le, h.eval.mono le⟩

theorem EncryptionRunsIn.mono {p s c : α → ℕ} {E : ∀ a, Encryption (Str (p a)) (Str (s a)) F2 (Str (c a))}
    (h : EncryptionRunsIn T E) (le : ∀ a, T a ≤ T' a) : EncryptionRunsIn T' E :=
  ⟨h.gen.mono le, h.enc.mono le, h.dec.mono le⟩

theorem SetupRunsIn.mono {l t : α → ℕ} {O : ∀ a, SetupObfuscator (l a) (t a)} (h : SetupRunsIn T O)
    (le : ∀ a, T a ≤ T' a) : SetupRunsIn T' O :=
  ⟨h.string.of_le le, h.given.mono fun a => le a.1⟩

/-! ## Polynomial time -/

theorem efficientIn_one_iff {f : ∀ a, X a → Y a} : EfficientIn (fun _ => 1) f ↔ Efficient f :=
  ⟨fun h => PolyTimeIn.polyTime h (.const 1), fun h => PolyTime.polyTimeIn h _⟩

theorem RandomizedIn.ppt {f : ∀ a, X a → Law (Y a)} (h : RandomizedIn (fun _ => 1) f) : PPT f := by
  obtain ⟨coins, g, few, fast, eq⟩ := h
  exact ppt_iff.2 ⟨fun p => coins p.1, fun p ρ => g p.1 (p.2, ρ), (few.polyTime (.const 1)).ptime.weaken,
    (efficientIn_one_iff.1 fast).call PTime.self.weaken.weaken (PTime.var.weaken.pair .var), fun p => eq p.1 p.2⟩

theorem randomizedIn_of_ppt {f : ∀ a, X a → Law (Y a)} (h : PPT f) (short : Bounded enc X) :
    RandomizedIn (fun _ => 1) f := by
  obtain ⟨coins, g, few, fast, eq⟩ := PSample.common (Z := fun a _ => Y a) (f := f) (ppt_iff.1 h) short
  have input : PTime (ext enc fun a => X a × Str (coins a)) fun p => p.2 := .var
  exact ⟨coins, fun a p => g a p.1 p.2, few.polyTime.polyTimeIn _, efficientIn_one_iff.2 <| efficient_iff.2 <|
    fast.pull (fun p : Σ a, X a × Str (coins a) => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) ((ptree_ext.node input.fst).node input.snd), eq⟩

theorem obfuscatorRunsIn_one_iff {p : ℕ → ℕ} {O : ∀ n, Obfuscator n n n (Str (p n))} :
    ObfuscatorRunsIn (fun _ => 1) O ↔ Obfuscator.IsEfficient O :=
  ⟨fun h => ⟨h.obf.ppt, efficientIn_one_iff.1 h.eval⟩,
    fun h => ⟨randomizedIn_of_ppt h.obf (by ptime), efficientIn_one_iff.2 h.eval⟩⟩

theorem EncryptionRunsIn.isEfficient {p s c : ℕ → ℕ} {E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))}
    (h : EncryptionRunsIn (fun _ => 1) E) : Encryption.IsEfficient E :=
  ⟨samplable_iff.2 (h.gen.ppt.call .self (.const ())), h.enc.ppt, efficientIn_one_iff.1 h.dec⟩

/-! ## Bounds that can be computed within their own time -/

theorem constructible_one : PolyTimeIn (fun _ : α => 1) fun _ => (1 : ℕ) := (PTime.const 1).polyTime.polyTimeIn _

theorem constructible_two_pow {g : α → ℕ} (h : PolyTime g) : PolyTimeIn (2 ^ g ·) fun a => (2 ^ g a : ℕ) :=
  (polyTimeIn_pow_iff (.const 2) h.ptime).2 (.paddedBy_bound _)

end LpnObfuscation
