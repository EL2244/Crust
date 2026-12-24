import QuantumSponge.Circuit.Runs
import QuantumSponge.Circuit.Cheap
import QuantumSponge.Circuit.Family
import Shared.Quantum.Circuits.Attackers

/-! # Quantum circuits of quasi-linear size

How a basis state is written on the qubits does not matter, as long as each way of writing it is cheap to compute from the other.
So to act on a part of the state, it is enough to be able to take that part out and to put it back. -/

noncomputable section
namespace QuantumSponge.Circuit
open Matrix Shared.Quantum Complexity Function

/-- The positions of a string of Booleans. -/
def positions (ι : Type) [Finite ι] : Idx (ι → Bool) ≃ ι := Equiv.sigmaPUnit ι

theorem toBools_string {ι : Type} [Finite ι] (x : ι → Bool) (i : Idx (ι → Bool)) : toBools x i = x (positions ι i) := F2.toBool_ofBool _

variable {P : Type} [Scale P] {X Y Z X' Y' α β γ α' β' : P → Type} [∀ p, Bits (α p)] [∀ p, Bits (β p)] [∀ p, Bits (γ p)]
  [∀ p, Bits (α' p)] [∀ p, Bits (β' p)]

/-- Data of affordable length. -/
class Short (α : P → Type) [∀ p, Bits (α p)] : Prop where
  out : Affordable fun p => len (α p)

instance [ha : Short α] [hb : Short β] : Short fun p => α p × β p := ⟨(ha.out.add hb.out).mono fun _ => len_prod.le⟩

instance : Short fun _ : P => Bool := ⟨(narrow_const 1).affordable.mono fun _ => len_bool.le⟩

theorem Short.word {w : P → ℕ} (h : Affordable w) : Short fun p => Word (w p) := ⟨h.mono fun _ => by simp⟩

instance : Short fun p : P => Word (width p) := .word Soft.refl.affordable

variable [Family] [Lengths P]

/-- Circuits of affordable size with `q` hash queries apply `V`, from the code `a` to the code `b`. -/
def Fast (q : ℕ) (a : ∀ p, X p → α p) (b : ∀ p, Y p → β p) (V : ∀ p, Hash Message → Ket (Y p) → Ket (X p)) : Prop :=
  ∃ s, Affordable s ∧ ∀ p, Runs (Family.gate (hashLength p)) (fun x => toBools (a p x)) (fun y => toBools (b p y)) (V p) (s p) q

namespace Fast
variable {q q' : ℕ} {a : ∀ p, X p → α p} {b : ∀ p, Y p → β p} {c : ∀ p, Z p → γ p}
  {V V' : ∀ p, Hash Message → Ket (Y p) → Ket (X p)}

theorem iff_runs {ι κ : P → Type} [∀ p, Finite (ι p)] [∀ p, Finite (κ p)] {a : ∀ p, X p → ι p → Bool} {b : ∀ p, Y p → κ p → Bool} :
    Fast q a b V ↔ ∃ s, Affordable s ∧ ∀ p, Runs (Family.gate (hashLength p)) (a p) (b p) (V p) (s p) q := by
  have there {ι : Type} [Finite ι] (x : ι → Bool) : onQubits (positions ι).symm.toEmbedding x = toBools x :=
    (onQubits_equiv _ _).trans (funext fun i => (toBools_string x i).symm)
  have back {ι : Type} [Finite ι] (x : ι → Bool) : onQubits (positions ι).toEmbedding (toBools x) = x :=
    (onQubits_equiv _ _).trans (funext fun _ => toBools_string x _)
  refine exists_congr fun s => and_congr_right fun _ => forall_congr' fun p => ⟨fun h => ?_, fun h => ?_⟩
  · exact h.restrict id (positions _).symm.toEmbedding (positions _).symm.toEmbedding (fun _ => there _)
      fun _ _ _ => by simp only [there, id]
  · exact h.restrict id (positions _).toEmbedding (positions _).toEmbedding (fun _ => back _) fun _ _ _ => by simp only [back, id]

theorem congr (h : Fast q a b V) (eq : ∀ p H T x, V p H T x = V' p H T x) : Fast q a b V' :=
  (by funext p H T x; exact eq p H T x : V = V') ▸ h

theorem andThen {W : ∀ p, Hash Message → Ket (Z p) → Ket (Y p)} :
    Fast q a b V → Fast q' b c W → Fast (q + q') a c fun p H T => V p H (W p H T)
  | ⟨_, hs, h⟩, ⟨_, hs', h'⟩ => ⟨_, hs.add hs', fun p => (h p).andThen (h' p)⟩

/-- A classical map that is cheap in both directions. -/
theorem classical [ha : Short α] [hb : Short β] (f : ∀ p, X p → Y p) (there : Cheap a fun p x => b p (f p x))
    (back : Cheap (fun p x => b p (f p x)) a) : Fast 0 a b fun p _ T x => T (f p x) := by
  obtain ⟨s, hs, there⟩ := there
  obtain ⟨s', hs', back⟩ := back
  refine ⟨_, (((hs.const_mul 8).add hb.out).const_mul 19).add (((hs'.const_mul 8).add ha.out).const_mul 19), fun p => ?_⟩
  obtain ⟨u, hu, eu⟩ := there p
  obtain ⟨v, hv, ev⟩ := back p
  obtain ⟨u', hu', eu'⟩ := exists_circuit_on_bools hu
  obtain ⟨v', hv', ev'⟩ := exists_circuit_on_bools hv
  classical
  exact ((Runs.recode (a := fun x => toBools (a p x)) (b := fun x => toBools (b p (f p x))) hu' hv'
    (fun x => (eu' _).trans (congrArg _ (eu x))) fun x => (ev' _).trans (congrArg _ (ev x))).along id (fun _ => rfl)
    fun _ _ _ => rfl).mono (by simp only [card_idx, le_refl])

/-- Takes a part out of the state, applies `V` to it, and puts the result back. -/
theorem within [Short α] [Short β] [Short γ] [Short α'] [Short β'] (h : Fast q a b V) {a' : ∀ p, X' p → α' p} {b' : ∀ p, Y' p → β' p}
    {W : ∀ p, Hash Message → Ket (Y' p) → Ket (X' p)} (rest : ∀ p, X' p → γ p) (part : ∀ p, X' p → X p) (rest' : ∀ p, Y' p → γ p)
    (part' : ∀ p, Y' p → Y p) (split : Cheap a' fun p x => (rest p x, a p (part p x)))
    (join : Cheap (fun p x => (rest p x, a p (part p x))) a') (split' : Cheap b' fun p y => (rest' p y, b p (part' p y)))
    (join' : Cheap (fun p y => (rest' p y, b p (part' p y))) b')
    (same : ∀ p H (T : γ p → Ket (Y p)) x, V p H (T (rest p x)) (part p x) = W p H (fun y => T (rest' p y) (part' p y)) x) :
    Fast q a' b' W := by
  have middle : Fast q (fun p x => (rest p x, a p (part p x))) (fun p y => (rest' p y, b p (part' p y))) W := by
    classical
    obtain ⟨s, hs, h⟩ := h
    have pair {δ : Type} [Bits δ] {p} (x : γ p) (y : δ) : toBools (x, y) = Sum.elim (toBools x) (toBools y) :=
      funext fun | .inl _ => rfl | .inr _ => rfl
    refine ⟨s, hs, fun p => ((h p).beside (toBools (X := γ p))).along (fun x => (rest p x, part p x)) (fun _ => pair _ _)
      fun H T x => ?_⟩
    exact (same p H (fun r y => T (Sum.elim (toBools r) (toBools (b p y)))) x).trans
      (congrArg (W p H · x) (funext fun _ => congrArg T (pair _ _).symm))
  have whole := ((classical (b := fun p x => (rest p x, a p (part p x))) (fun _ x => x) split join).andThen middle).andThen
    (classical (b := b') (fun _ y => y) join' split')
  rwa [Nat.zero_add] at whole

/-- The same operator, with its input and its output written in other ways. -/
theorem recoded [Short α] [Short β] [Short α'] [Short β'] (h : Fast q a b V) {a' : ∀ p, X' p → α' p} {b' : ∀ p, Y' p → β' p}
    {W : ∀ p, Hash Message → Ket (Y' p) → Ket (X' p)} (f : ∀ p, X' p → X p) (g : ∀ p, Y' p → Y p)
    (input : Interchangeable a' fun p x => a p (f p x)) (output : Interchangeable b' fun p y => b p (g p y))
    (same : ∀ p H T x, V p H T (f p x) = W p H (fun y => T (g p y)) x) : Fast q a' b' W :=
  h.within (fun _ _ => false) f (fun _ _ => false) g ((Cheap.const _).pair input.there) ((Cheap.snd Cheap.refl).trans input.back)
    ((Cheap.const _).pair output.there) ((Cheap.snd Cheap.refl).trans output.back) fun p H T => same p H (T false)

end Fast

end QuantumSponge.Circuit
