import EKEX.Sessions.Strategies
import EKEX.DirectProduct.Amplifies
import EKEX.Quantum.Rules
import EKEX.Cost.Samplers
import Shared.Complexity.Circuit.Bool

/-! # Eve inside a test on one batch

The test encodes the messages of the batch, asks the hash function for all tags and keys, and runs Eve on the result. The
other sessions are wired in, so their messages cost nothing. -/

noncomputable section
namespace EKEX
open Complexity
variable {G : EKEX.GateSet} {α β γ : Type} [Bits α] [Bits β] [Bits γ] {s s' w w' : ℕ}

/-- A test with at most `size` gates and unrestored qubits, of which at most `width` are qubits. -/
def SizedTest (G : EKEX.GateSet) (K : Hash → α → Law β) (size width : ℕ) : Prop :=
  ∃ g q : ℝ, Tests G K g q ∧ g + q ≤ size ∧ q ≤ width

theorem Samples.sizedTest {K : α → Law β} (h : Samples K s) (short : len β ≤ 2 ^ 62) :
    SizedTest G (fun _ => K) (10 * s + 2 ^ 71) s :=
  ⟨_, _, h.tests', by exact_mod_cast (by omega : 9 * s + 2 ^ 9 * len β + s ≤ 10 * s + 2 ^ 71), le_rfl⟩

namespace SizedTest
variable {K : Hash → α → Law β}

theorem mono {K' : Hash → α → Law β} (h : SizedTest G K s w) (hs : s ≤ s') (hw : w ≤ w') (same : ∀ H x, K H x = K' H x) :
    SizedTest G K' s' w' :=
  let ⟨g, q, test, size, width⟩ := h
  ⟨g, q, funext₂ same ▸ test, size.trans (Nat.cast_le.2 hs), width.trans (Nat.cast_le.2 hw)⟩

theorem bind {K' : Hash → α × β → Law γ} : SizedTest G K s w → SizedTest G K' s' w' →
    SizedTest G (fun H x => (K H x).bind fun y => K' H (x, y)) (s + s') (w + w')
  | ⟨_, _, h, size, width⟩, ⟨_, _, h', size', width'⟩ => ⟨_, _, h.bind h', by push_cast; linarith, by push_cast; linarith⟩

theorem skip (γ : Type) [Bits γ] : SizedTest G K s w → SizedTest G (fun H (x : γ × α) => K H x.2) s w
  | ⟨g, q, h, bounds⟩ => ⟨g, q, h.skip γ, bounds⟩

theorem comp {f : γ → α} (h : SizedTest G K s w) (hf : HasCirc f s') (short : len α ≤ 2 ^ 62) :
    SizedTest G (fun H x => K H (f x)) (10 * s' + 2 ^ 71 + s) (s' + w) :=
  (((Samples.pure hf).sizedTest short).bind (h.skip γ)).mono le_rfl le_rfl fun _ _ => Law.pure_bind _ _

theorem amplifies {K : Hash → α → Law (Option Bool)} {U V : ℝ} (h : SizedTest G K s w) (short : len α ≤ 2 ^ 60)
    (hU : s + 2 ^ 41 ≤ U) (hV : 2 ^ 11 * w ≤ V) : (observers G).Amplifies (fun x => (unif Hash).bind (K · x)) U V := by
  obtain ⟨g, q, test, size, width⟩ := h
  intro ϑ ξ answers leans m odd few
  have flag : IsProj (Option.isSome : Option Bool → Bool) := fun _ => .inl ⟨.inl (), funext fun o => by cases o <;> rfl⟩
  have whether := test.bind (Samples.pure ((flag.comp (IsProj.id (α := α × Option Bool)).snd).hasCirc (s := 0))).tests'
  rw [len_bool, Nat.cast_zero, Nat.cast_one] at whether
  refine ⟨(observers G).mono (test.signed (by omega) (by linarith) few odd answers leans) (by linarith),
    (observers G).mono (whether.unsigned (θ := ϑ) (by omega) (by linarith) few odd.pos fun x => ?_) (by linarith)⟩
  refine Eq.trans (Law.ex_congr _ fun H => ?_) (answers x)
  exact Law.pr_congr (K H x) (E := fun o => o.isSome = true) fun _ => Option.isSome_iff_ne_none

end SizedTest

namespace Setting
variable {P : Protocol} {In : Type} [Bits In] {n : ℕ} (C : Setting P In n)

/-- The bits from which Eve's input is wired, and Bob's string. -/
abbrev Wire : Type := (C.Point × Fin 1088) ⊕ Fin C.length ⊕ Fin 1088 ⊕ Fin P.runs

def read (d : C.Wire → Bool) : In × Keys n :=
  C.shown (fun a i => d (.inl (a, i)), fun i => d (.inr (.inl i)), fun i => d (.inr (.inr (.inl i))))

def string (d : C.Wire → Bool) : Fin P.runs → Bool := fun i => d (.inr (.inr (.inr i)))

theorem isProj_read : IsProj C.read :=
  C.wired.comp (.prodMk (.pi fun _ => .pi fun _ => .apply _) (.prodMk (.pi fun _ => .apply _) (.pi fun _ => .apply _)))

theorem isProj_string : IsProj C.string := .pi fun _ => .apply _

theorem card_wire (hW : P.runs ≤ 696) : Fintype.card C.Wire ≤ 2 ^ 61 := by
  have := C.few
  have := C.short
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

theorem sizedTest (hW : P.runs ≤ 696) (K : Hash → In × Keys n → (Fin P.runs → Bool) → Law β)
    (h : SizedTest G (fun H d => K H (C.read d) (C.string d)) s w) {f : Block → Block} (hf : IsProj f) :
    SizedTest G (fun H (y : P.Messages × (Fin P.runs → Bool)) => K H (C.view H y.1 (f (H (C.target y.2)))) y.2)
      (s + 11 * 2 ^ 86) (w + 2 ^ 86) := by
  have few := C.few
  have queries : SizedTest G (fun H (x : Option C.Point → Block) => .pure fun j => H (x j)) (2 ^ 22 * Fintype.card (Option C.Point)) 0 :=
    ⟨_, _, tests_queries, by push_cast; linarith, by simp⟩
  have inputs := IsProj.pi (f := fun (y : P.Messages × (Fin P.runs → Bool)) (j : Option C.Point) => j.elim (C.target y.2) C.points)
    fun j => IsProj.elim j ((isProj_keyInput C.batch C.salt).comp IsProj.id.snd) (.const C.points)
  have all := IsProj.id (α := ((P.Messages × (Fin P.runs → Bool)) × (Option C.Point → Block)) × (Fin C.length → Bool))
  have wires := (C.efficient.comp_proj (IsProj.id (α := (P.Messages × (Fin P.runs → Bool)) × (Option C.Point → Block))).fst.fst).share
    (((IsProj.pi fun a : C.Point × Fin 1088 => (IsProj.apply a.2).comp ((IsProj.apply (some a.1)).comp all.fst.snd)).sumElim
      (all.snd.sumElim ((hf.comp ((IsProj.apply none).comp all.fst.snd)).sumElim all.fst.fst.snd))).hasCirc (s := 0))
  refine ((queries.comp (inputs.hasCirc (s := 0)) ?_).bind (h.comp wires ?_)).mono ?_ (by omega) fun _ _ => Law.pure_bind _ _
  · simp only [len_fun, len_bool, Fintype.card_option, Fintype.card_fin]
    omega
  · have := C.card_wire hW
    rw [len_fun, len_bool]
    omega
  · rw [Fintype.card_option]
    omega

end Setting
end EKEX
