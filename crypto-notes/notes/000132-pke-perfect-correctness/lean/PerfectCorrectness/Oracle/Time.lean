import PerfectCorrectness.Background.Strings
import PerfectCorrectness.Relativized
import Shared.Complexity.Bits.Strings
import Shared.Complexity.Classes.Oracle
import Shared.Complexity.PolyTime.Calculus.Matrix
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Cryptography.Basic

/-! # Putting oracle machines together -/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared

namespace Oracle

/-- Given the code `e a`, one machine with the oracle `O` computes `f a` in polynomial time. -/
def Computes (O : Oracle) {α : Type} (e : α → Tree) {β : α → Type} [∀ a, Coded (β a)] (f : ∀ a, β a) : Prop :=
  OTime e f fun _ => O

variable {O : Oracle} {γ : Type} {e : γ → Tree}

namespace Computes
variable {β β' : γ → Type} [∀ c, Coded (β c)] [∀ c, Coded (β' c)] {f : ∀ c, β c} {g : ∀ c, β' c} {n : γ → ℕ}

theorem of_ptime (h : PTime e f) : O.Computes e f := h.oTime

theorem ask {w : γ → List Bool} (h : PTime e w) : O.Computes e fun c => O (w c) := OTime.ask h

theorem pair (hf : O.Computes e f) (hg : O.Computes e g) : O.Computes e fun c => (f c, g c) := OTime.pair hf hg

/-- The result is processed without the oracle. -/
theorem post (hf : O.Computes e f) (h : ∀ e', PTime e' f → PTime e' g) : O.Computes e g :=
  OTime.andThen hf (h (fun c => ext e β ⟨c, f c⟩) PTree.self.snd).oTime

theorem pbound (h : O.Computes e n) : PBound e n :=
  (OTime.size h).of_le fun c => by rw [size_enc_nat]; omega

theorem table {v : ∀ c, Str (n c)} (hn : PTime e n) (h : O.Computes (ext e fun c => Fin (n c)) fun p => v p.1 p.2) :
    O.Computes e v :=
  ((of_ptime hn).pair (OTime.map (f := v) hn.finRange h)).post fun _ h =>
    (PTime.lam (f := fun c (i : Fin (n c)) => ((List.finRange (n c)).map (v c)).getD i 0) (.fin h.fst)
      (h.snd.weaken.getD (by ptime) (.const 0))).congr fun c => funext fun i => by simp

end Computes

theorem ptime_length {n : γ → ℕ} {v : ∀ c, Str (n c)} (h : PTime e v) : PTime e n := (PSample.pure h).length

theorem ptime_of_ofFn {n : γ → ℕ} {β : γ → Type} [∀ c, Coded (β c)] {v : ∀ c, Fin (n c) → β c}
    (h : PTime e fun c => List.ofFn (v c)) : PTime e v :=
  (PTime.lam (f := fun c (i : Fin (n c)) => (List.ofFn (v c))[i.val]'(by simp)) (.fin (h.length.congr fun _ => by simp))
    (h.weaken.getElem (by ptime))).congr fun c => funext fun i => by simp

theorem Computes.length {n : γ → ℕ} {v : ∀ c, Str (n c)} (h : O.Computes e v) : O.Computes e n :=
  h.post fun _ => ptime_length

theorem Computes.resize {k N : γ → ℕ} {r : ∀ c, Str (N c)} (hk : O.Computes e k) (hr : PTime e r) :
    O.Computes e fun c => resize (N c) (k c) (r c) :=
  (hk.pair (.of_ptime hr)).post fun _ h => by
    have hk : PTime _ k := h.fst
    have hr : PTime _ r := h.snd
    exact ptime_resize (ptime_length hr) hk hr

variable {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {a : γ → α}

theorem Computes.call {β : Type} [Coded β] {f : α → β} (h : PolyTimeWith O f) (ha : O.Computes e a) :
    O.Computes e fun c => f (a c) :=
  OTree.comp (O := fun _ => O) (f := fun c => enc (a c)) ha (OTree.reindex h.oTime a)

theorem Computes.sigma {x : ∀ c, X (a c)} (ha : O.Computes e a) (hx : O.Computes e x) :
    O.Computes e fun c => (⟨a c, x c⟩ : Σ a, X a) := ha.pair hx

theorem Efficient.call {f : ∀ a, X a → Y a} (h : O.Efficient f) {x : ∀ c, X (a c)}
    (ha : O.Computes e a) (hx : O.Computes e x) : O.Computes e fun c => f (a c) (x c) :=
  (Computes.call h (ha.sigma hx)).post fun _ h => PTime.of_encode h

theorem Computes.efficient {f : ∀ a, X a → Y a} (h : O.Computes (ext enc X) fun p => f p.1 p.2) : O.Efficient f :=
  OTime.polyTimeWith (h.post fun _ => PTime.encode)

/-- A sampler can be run on any long enough string of coins, and then reaches exactly the possible outcomes. -/
theorem Samplable.exists_sampler {μ : ∀ a, Law (Y a)} (h : O.Samplable μ) :
    ∃ (coins : α → ℕ) (sample : ∀ a {N}, Str N → Y a), PBound enc coins ∧
      (∀ {γ : Type} {e : γ → Tree} {a : γ → α} {N : γ → ℕ} {r : ∀ c, Str (N c)},
        O.Computes e a → PTime e r → O.Computes e fun c => sample (a c) (r c)) ∧
      (∀ a {N} (r : Str N), sample a r ∈ (μ a).support) ∧
      ∀ a N, coins a ≤ N → ∀ y ∈ (μ a).support, ∃ r : Str N, sample a r = y := by
  obtain ⟨coins, g, few, efficient, exact⟩ := h
  simp only [exact, mem_support_law]
  exact ⟨coins, fun a _ r => g a (resize _ _ r), Computes.pbound few.oTime,
    fun ha hr => efficient.call ha ((Computes.call few ha).resize hr), fun _ _ _ => ⟨_, rfl⟩,
    fun a N le _ ⟨r, hr⟩ => ⟨resize _ N r, by simpa only [resize_resize le] using hr⟩⟩

end Oracle

namespace Separation

theorem eventually_le_pow {k : ℕ → ℕ} (h : PBound enc k) : ∀ᶠ a in atTop, ∀ᶠ n in atTop, k n ≤ n ^ a := by
  obtain ⟨c, le⟩ := (polyBounded_of_pbound h).exists_le_pow
  filter_upwards [eventually_gt_atTop c] with a large
  filter_upwards [eventually_ge_atTop 2] with n two
  exact (le n two).trans (Nat.pow_le_pow_right (by omega) large.le)

/-- A polynomial in the length of a short input is a polynomial in `n`. -/
theorem eventually_forall_le_pow {X : ℕ → Type} [∀ n, Coded (X n)] {k : (Σ n, X n) → ℕ} (h : PBound (ext enc X) k)
    (short : Bounded enc X) : ∀ᶠ a in atTop, ∀ᶠ n in atTop, ∀ x, k ⟨n, x⟩ ≤ n ^ a := by
  obtain ⟨size, poly, short⟩ := short
  obtain ⟨b, hb, le⟩ := PBound.uniform (m := fun n x => k ⟨n, x⟩) h poly
  exact (eventually_le_pow hb).mono fun _ h => h.mono fun n h x => (le n x (short n x)).trans h

end Separation
end PerfectCorrectness
