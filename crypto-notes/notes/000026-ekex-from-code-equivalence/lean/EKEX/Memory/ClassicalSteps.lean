import EKEX.Definitions.Attackers
import Shared.Quantum.Circuits.Wires
import Shared.Complexity.Circuit.Bool

/-! # Writing a classical Eve from the back to the front

Her wires are never counted, so we take new ones whenever it is convenient. -/

noncomputable section
namespace EKEX
open Complexity Function Shared.Quantum
variable {n g q s s' : ℕ} {V V' V'' μ : Type}

/-- One for a query and zero for any other step. -/
def ClassicalStep.hashes : ClassicalStep n V → ℕ
  | .hash .. => 1
  | _ => 0

namespace RAM

theorem overwrite_trans (w : μ ↪ V) (e : V ↪ V') (v : μ → Bool) (z : V' → Bool) :
    extend (w.trans e) v z ∘ e = extend w v (z ∘ e) :=
  (eq_overwrite_iff w v _ _).2 ⟨fun _ hi => overwrite_of_notMem (w.trans e) v z fun ⟨m, hm⟩ => hi ⟨m, e.injective hm⟩,
    overwrite_comp (w.trans e) v z⟩

/-- Steps of cost `g`, with `q` queries, compute the answer `r` from the wires `V`, if there are enough other wires. -/
def Answers (g q : ℕ) (r : Hash → Keys n → (V → Bool) → Bool) : Prop :=
  ∃ N, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : V ↪ ι), N ≤ Fintype.card ι →
    ∃ (steps : List (ClassicalStep n ι)) (out : ι), (steps.map ClassicalStep.cost).sum ≤ g ∧
      (steps.map ClassicalStep.hashes).sum = q ∧ ∀ H keys z, ClassicalStep.run H steps keys z out = r H keys (z ∘ e)

namespace Answers
variable {r r' : Hash → Keys n → (V → Bool) → Bool}

theorem mono {g' : ℕ} (h : Answers g q r) (le : g ≤ g') : Answers g' q r :=
  have ⟨N, h⟩ := h
  ⟨N, fun ι _ _ e room => have ⟨steps, out, cost, rest⟩ := h ι e room; ⟨steps, out, cost.trans le, rest⟩⟩

theorem congr (h : Answers g q r) (e : ∀ H keys z, r H keys z = r' H keys z) : Answers g q r' :=
  (funext fun H => funext fun keys => funext (e H keys) : r = r') ▸ h

theorem wire (v : V) : Answers (n := n) 0 0 fun _ _ z => z v := ⟨0, fun _ _ _ e _ => ⟨[], e v, le_rfl, rfl, fun _ _ _ => rfl⟩⟩

theorem cons {c d : ℕ} (h : Answers g q r) (step : ∀ {ι : Type}, (V ↪ ι) → ClassicalStep n ι)
    (cost : ∀ {ι} (e : V ↪ ι), (step e).cost = c ∧ (step e).hashes = d)
    (effect : ∀ {ι} [DecidableEq ι] (e : V ↪ ι) steps out, (∀ H keys z, ClassicalStep.run H steps keys z out = r H keys (z ∘ e)) →
      ∀ H keys z, ClassicalStep.run H (step e :: steps) keys z out = r' H keys (z ∘ e)) : Answers (c + g) (d + q) r' :=
  have ⟨N, h⟩ := h
  ⟨N, fun ι _ _ e room => have ⟨steps, out, gates, queries, same⟩ := h ι e room
    ⟨step e :: steps, out, add_le_add (cost e).1.le gates, congrArg₂ (· + ·) (cost e).2 queries, effect e steps out same⟩⟩

theorem hash (h : Answers g q r) (source : Fin 1088 → V) (target : Fin 1088 ↪ V) :
    Answers (2 ^ 10 + g) (1 + q) fun H keys z => r H keys (extend target (H (z ∘ source)) z) :=
  h.cons (fun e => .hash (e ∘ source) (target.trans e)) (fun _ => ⟨rfl, rfl⟩) fun e _ _ same H keys z => by
    rw [ClassicalStep.run, same, overwrite_trans]; rfl

theorem key (h : Answers g q r) (j : Fin n) (source : Fin 2 → V) (target : Option (Fin 512) ↪ V) :
    Answers (2 ^ 11 + g) (0 + q) fun H keys z => r H (keys.after j (z ∘ source)) (extend target (keys.answer j (z ∘ source)) z) :=
  h.cons (fun e => .key j (e ∘ source) (target.trans e)) (fun _ => ⟨rfl, rfl⟩) fun e _ _ same H keys z => by
    rw [ClassicalStep.run, same, overwrite_trans]; rfl

end Answers

/-- `s` gates lead from the wires `z` to the wires `y z`. -/
def Leads (n s : ℕ) (y : (V → Bool) → V' → Bool) : Prop :=
  ∀ g q (r : Hash → Keys n → (V' → Bool) → Bool), Answers g q r → Answers (s + g) q fun H keys z => r H keys (y z)

namespace Leads
variable {y : (V → Bool) → V' → Bool}

theorem mono (h : Leads n s y) (le : s ≤ s') : Leads n s' y := fun g q r hr => (h g q r hr).mono (by omega)

theorem congr {y' : (V → Bool) → V' → Bool} (h : Leads n s y) (e : ∀ z v, y z v = y' z v) : Leads n s y' := funext₂ e ▸ h

theorem trans {y' : (V' → Bool) → V'' → Bool} (h : Leads n s y) (h' : Leads n s' y') : Leads n (s + s') fun z => y' (y z) :=
  fun g q r hr => (h _ _ _ (h' g q r hr)).mono (by omega)

theorem drop (w : V' ↪ V) : Leads n 0 fun z : V → Bool => z ∘ w :=
  fun g _ _ ⟨N, h⟩ => Answers.mono ⟨N, fun ι _ _ e room => h ι (w.trans e) room⟩ (zero_add g).ge

theorem gate [DecidableEq V] (f : Bool → Bool → Bool) (a b t : V) : Leads n 1 fun z => update z t (f (z a) (z b)) := fun g q r h =>
  zero_add q ▸ h.cons (fun e => .gate f (e a) (e b) (e t)) (fun _ => ⟨rfl, rfl⟩) fun e _ _ same H keys z => by
    rw [ClassicalStep.run, same, update_comp_eq_of_injective _ e.injective]; rfl

/-- New wires, each with one gate. -/
theorem layer [Fintype V] [Fintype μ] (f : (V → Bool) → μ → Bool)
    (hf : ∀ j, ∃ (a b : V) (op : Bool → Bool → Bool), ∀ z, f z j = op (z a) (z b)) :
    Leads n (Fintype.card μ) fun z => Sum.elim z (f z) := by
  classical
  have some (S : Finset μ) : Leads n S.card fun z : V ⊕ μ → Bool =>
      Sum.elim (z ∘ .inl) fun j => if j ∈ S then f (z ∘ .inl) j else z (.inr j) := by
    induction S using Finset.induction_on with
    | empty => exact (drop (.refl _)).congr (by rintro z (v | v) <;> simp <;> rfl)
    | insert j S hj ih =>
      obtain ⟨a, b, op, e⟩ := hf j
      refine ((ih.trans (gate op (.inl a) (.inl b) (.inr j))).mono (by simp [hj])).congr ?_
      rintro z (v | v)
      · simp
      · by_cases h : v = j <;> simp [h, e]
  intro g q r hr
  obtain ⟨N, h⟩ := some Finset.univ g q r hr
  refine ⟨N + Fintype.card (V ⊕ μ), fun ι _ _ e room => ?_⟩
  obtain ⟨e₀⟩ : Nonempty (V ⊕ μ ↪ ι) := Embedding.nonempty_of_card_le (by omega)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ (Embedding.inl.trans e₀).injective e.injective
  obtain ⟨e', rfl⟩ : ∃ e' : V ⊕ μ ↪ ι, Embedding.inl.trans e' = e := ⟨e₀.trans σ.toEmbedding, Embedding.ext hσ⟩
  have := h ι e' (by omega)
  simp only [Finset.mem_univ, ite_true] at this
  exact this

/-- The result of a circuit, on new wires. -/
theorem circuit [Fintype V] [Nonempty V] [Fintype μ] {f : (V → Bool) → μ → Bool} (hf : HasCirc f s) :
    Leads n (s + Fintype.card μ) fun z => Sum.elim z (f z) := by
  obtain ⟨m, hm, S, hS, out⟩ := hf
  obtain ⟨V', _, e, y, h, kept, wires⟩ : ∃ (V' : Type) (_ : Fintype V') (e : V ↪ V') (y : (V → Bool) → V' → Bool), Leads n m y ∧
      (∀ z v, y z (e v) = z v) ∧ ∀ w ∈ S, ∃ (a : V') (u : Bool → F2), ∀ z, w z = u (y z a) := by
    clear hm out
    induction hS with
    | start =>
      refine ⟨V, inferInstance, .refl V, _, drop (.refl V), fun _ _ => rfl, ?_⟩
      rintro w (⟨j, rfl⟩ | ⟨b, rfl⟩)
      exacts [⟨j.1, F2.ofBool, fun _ => rfl⟩, ⟨Classical.arbitrary V, fun _ => b, fun _ => rfl⟩]
    | @gate m S w w' op _ hw hw' ih =>
      obtain ⟨V', _, e, y, h, kept, wires⟩ := ih
      obtain ⟨a, u, hu⟩ := wires w hw
      obtain ⟨b, v, hv⟩ := wires w' hw'
      refine ⟨V' ⊕ Unit, inferInstance, e.trans .inl, _, h.trans (layer (μ := Unit) (fun z _ => F2.toBool (op (u (z a)) (v (z b))))
        fun _ => ⟨a, b, fun x y => F2.toBool (op (u x) (v y)), fun _ => rfl⟩), kept, ?_⟩
      rintro w (rfl | hw)
      · exact ⟨.inr (), F2.ofBool, by simp [hu, hv]⟩
      · exact have ⟨a, u, hu⟩ := wires w hw; ⟨.inl a, u, hu⟩
  choose a u hu using fun j : μ => wires _ (out ⟨j, ()⟩)
  refine (((h.trans (layer (fun z j => F2.toBool (u j (z (a j)))) fun j => ⟨a j, a j, fun x _ => F2.toBool (u j x), fun _ => rfl⟩)).trans
    (drop (e.sumMap (.refl μ)))).mono (by omega)).congr ?_
  rintro z (v | j)
  exacts [kept z v, (congrArg F2.toBool (hu j z)).symm.trans (F2.toBool_ofBool _)]

/-- The result of a circuit, in place of some of the wires. -/
theorem overwrite [Fintype V] [Nonempty V] [Fintype μ] {f : (V → Bool) → μ → Bool} (hf : HasCirc f s) (target : μ ↪ V) :
    Leads n (s + Fintype.card μ) fun z => extend target (f z) z := by
  have hit := target.injective.extend_apply Sum.inr Sum.inl
  have miss := extend_apply' (f := target) Sum.inr Sum.inl
  have back (v : V) : Sum.elim id target (extend target Sum.inr Sum.inl v) = v := by
    rcases em (∃ j, target j = v) with ⟨j, rfl⟩ | h
    exacts [congrArg (Sum.elim id target) (hit j), congrArg (Sum.elim id target) (miss v h)]
  refine ((circuit hf).trans (drop ⟨_, LeftInverse.injective back⟩)).congr fun z v => ?_
  rcases em (∃ j, target j = v) with ⟨j, rfl⟩ | h
  · exact (congrArg (Sum.elim z (f z)) (hit j)).trans (target.injective.extend_apply ..).symm
  · exact (congrArg (Sum.elim z (f z)) (miss v h)).trans (extend_apply' _ z v h).symm

end Leads
end RAM
end EKEX
