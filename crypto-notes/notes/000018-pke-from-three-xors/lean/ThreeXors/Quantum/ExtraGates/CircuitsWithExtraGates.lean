import Mathlib
import ThreeXors.Statements.Quantum
import Foundations.Bridge.Queries
import Foundations.Circuit.Gates
import Foundations.Circuit.OnBits
import Foundations.Notions.EveryLengthFree
import ThreeXors.Background.Translation.CircuitsSchemesAndMachines

/-! # Circuits with extra gates

These are the circuits of Definition 30.1 and the rules of Lemma 30.5. As in the classical proof, a circuit is described
either by the set of functions on its wires (`HasCirc`) or as a list of gates (`ExtraGates.HasCircuit`). The two
descriptions agree (`hasCircuit_iff`), and without extra gates they give ordinary circuits (`hasCirc_plain`).

The command `lift_to_extra_gates` (see `Lift`) copies the classical proofs with the gates as a parameter. It cannot copy the few
lemmas that look inside a circuit, so these are proved here by hand. Wherever the classical proof uses X and
`WithGates.X` exists, the copy uses that. This is why the names repeat those of the classical proof. The lemmas on
oracle circuits and on chosen ciphertexts serve only other papers. -/

open scoped Classical

universe u

open Pke ExtraGates
noncomputable section
namespace WithGates

/-- Lets the copying program weaken a statement under "for all large". -/
theorem ev_mono {α : Type u} {p q : α → Prop} {f : Filter α} (hq : ∀ x, p x → q x) (hp : Filter.Eventually p f) :
    Filter.Eventually q f := hp.mono hq

/-- Lets it weaken a statement under "for infinitely many". -/
theorem fr_mono {α : Type u} {p q : α → Prop} {f : Filter α} (hq : ∀ x, p x → q x) (hp : Filter.Frequently p f) :
    Filter.Frequently q f := hp.mono hq

namespace Pke

/-- From the wires A, a circuit of cost n computes the wires S, where each wire is a function of the input. -/
inductive Circuit (G : Gates) {X : Type} (A : Set (X → F2)) : ℕ → Set (X → F2) → Prop
  /-- No gates. -/
  | start : Circuit G A 0 A
  /-- One more ordinary gate, with any operation on two wires. -/
  | gate {n : ℕ} {S : Set (X → F2)} {a b : X → F2} (op : F2 → F2 → F2) :
      Circuit G A n S → a ∈ S → b ∈ S → Circuit G A (n + 1) (insert (fun x => op (a x) (b x)) S)
  /-- One more extra gate `g` with the weight `w`. It reads `k` wires, negates those that `neg` marks, and costs
  `w + k`. -/
  | extra {n : ℕ} {S : Set (X → F2)} (w k : ℕ) (g : (Fin k → F2) → F2) (a : Fin k → X → F2) (neg : Fin k → F2) :
      Circuit G A n S → G w k g → (∀ i, a i ∈ S) →
      Circuit G A (n + (w + k)) (insert (fun x => g fun i => a i x + neg i) S)

/-- A circuit of cost at most s with extra gates from G computes all bits of f. -/
def HasCirc (G : Gates) {α β : Type} [Bits α] [Bits β] (f : α → β) (s : ℕ) : Prop :=
  ∃ n ≤ s, ∃ S, Circuit G (inputs α) n S ∧ ∀ j, (fun x => bit j (f x)) ∈ S

/-- A behaves like an oracle circuit of cost s: if the oracle has cost c, then A with this oracle has cost s (c + 1). -/
def OracleCirc (G : Gates) {Q R α β : Type} [Bits Q] [Bits R] [Bits α] [Bits β] (A : (Q → R) → α → β) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Bits γ] (O : γ → Q → R) (c : ℕ), HasCirc G (fun p : γ × Q => O p.1 p.2) c →
    HasCirc G (fun p : γ × α => A (O p.1) p.2) (s * (c + 1))

/-- An oracle circuit of cost s whose queries can be listed. There are s of them, each is computed at cost s, and the
answers to them determine the output. -/
structure QueryCirc (G : Gates) {Q R α β : Type} [Bits Q] [Bits R] [Bits α] [Bits β] (A : (Q → R) → α → β) (s : ℕ) :
    Prop where
  circ : OracleCirc G A s
  queries : ∃ q : Fin s → (Q → R) → α → Q, (∀ j, OracleCirc G (q j) s) ∧
    ∀ O O' x, (∀ j, O (q j O' x) = O' (q j O' x)) → A O x = A O' x

section Wires
variable (G : Gates) {X Y : Type} {A S : Set (X → F2)} {B T : Set (Y → F2)} {n m t : ℕ}

/-- The initial wires remain available. -/
theorem Circuit.subset (h : Circuit G A n S) : A ⊆ S := by
  induction h with
  | start => exact subset_rfl
  | gate _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)
  | extra _ _ _ _ _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

/-- Costs add under composition (Lemma 30.5(a)). The inputs of the second circuit, as functions of f x, are wires of the
first. -/
theorem Circuit.append (hA : Circuit G A n S) (hB : Circuit G B m T) (f : X → Y)
    (hf : ∀ w ∈ B, (fun x => w (f x)) ∈ S) :
    ∃ S', Circuit G A (n + m) S' ∧ S ⊆ S' ∧ ∀ w ∈ T, (fun x => w (f x)) ∈ S' := by
  induction hB with
  | start => exact ⟨S, hA, subset_rfl, hf⟩
  | gate op _ ha hb ih =>
    obtain ⟨S', hS', hsub, hT⟩ := ih
    refine ⟨_, hS'.gate op (hT _ ha) (hT _ hb), hsub.trans (Set.subset_insert _ _), ?_⟩
    rintro w (rfl | hw)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hT w hw)
  | extra w k g a neg _ hg ha ih =>
    obtain ⟨S', hS', hsub, hT⟩ := ih
    refine ⟨_, Nat.add_assoc .. ▸ hS'.extra w k g (fun i x => a i (f x)) neg hg (fun i => hT _ (ha i)),
      hsub.trans (Set.subset_insert _ _), ?_⟩
    rintro w (rfl | hw)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hT w hw)

/-- Costs add when two circuits run on the same inputs. -/
theorem Circuit.union' {T : Set (X → F2)} (hS : Circuit G A n S) (hT : Circuit G A m T) :
    ∃ S', Circuit G A (n + m) S' ∧ S ⊆ S' ∧ T ⊆ S' :=
  hS.append G hT (fun x => x) fun _ hw => hS.subset G hw

/-- Lemma 30.5(b): if each input of a circuit of cost m is computed at cost t, then each wire is computed at cost
m + (2m + 1) t, since few inputs are read. -/
theorem Circuit.pull_local (hB : Circuit G B m T) (f : X → Y)
    (hf : ∀ w ∈ B, ∃ k ≤ t, ∃ U, Circuit G A k U ∧ (fun x => w (f x)) ∈ U) :
    ∀ w ∈ T, ∃ k ≤ m + (2 * m + 1) * t, ∃ U, Circuit G A k U ∧ (fun x => w (f x)) ∈ U := by
  -- An input is computed, at cost t, only when a gate reads it.
  have read : ∀ {k : ℕ} {U : Set (X → F2)} {w : Y → F2}, Circuit G A k U → w ∈ B ∨ (fun x => w (f x)) ∈ U →
      ∃ k' ≤ k + t, ∃ U', Circuit G A k' U' ∧ U ⊆ U' ∧ (fun x => w (f x)) ∈ U' := by
    rintro k U w hU (hw | hw)
    · obtain ⟨l, hl, V, hV, hwV⟩ := hf w hw
      obtain ⟨U', hU', h1, h2⟩ := hU.union' G hV
      exact ⟨_, by omega, U', hU', h1, h2 hwV⟩
    · exact ⟨k, by omega, U, hU, subset_rfl, hw⟩
  -- The same for the first j wires that an extra gate reads.
  have reads : ∀ {k r : ℕ} {U : Set (X → F2)} (a : Fin r → Y → F2), Circuit G A k U →
      (∀ i, a i ∈ B ∨ (fun x => a i (f x)) ∈ U) → ∀ j,
      ∃ k' ≤ k + j * t, ∃ U', Circuit G A k' U' ∧ U ⊆ U' ∧ ∀ i : Fin r, i.val < j → (fun x => a i (f x)) ∈ U' := by
    intro k r U a hU ha j
    induction j with
    | zero => exact ⟨k, by omega, U, hU, subset_rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ j ih =>
      obtain ⟨k', hk', U', hU', sub, hi⟩ := ih
      by_cases hj : j < r
      · obtain ⟨k₂, hk₂, U₂, hU₂, h₂, hb₂⟩ := read hU' ((ha ⟨j, hj⟩).imp_right fun h => sub h)
        refine ⟨k₂, by rw [Nat.succ_mul]; omega, U₂, hU₂, sub.trans h₂, fun i lt => ?_⟩
        by_cases e : i.val = j
        · obtain rfl : i = ⟨j, hj⟩ := Fin.ext e
          exact hb₂
        · exact h₂ (hi i (by omega))
      · exact ⟨k', by rw [Nat.succ_mul]; omega, U', hU', sub, fun i _ => hi i (by have := i.2; omega)⟩
  -- A gate reads at most twice as many wires as it costs, so all gates together read at most 2m inputs.
  have main : ∃ k ≤ m + 2 * m * t, ∃ U, Circuit G A k U ∧ ∀ w ∈ T, w ∈ B ∨ (fun x => w (f x)) ∈ U := by
    induction hB with
    | start => exact ⟨0, by omega, A, .start, fun _ hw => .inl hw⟩
    | gate op _ ha hb ih =>
      obtain ⟨k, hk, U, hU, hT⟩ := ih
      obtain ⟨k₁, hk₁, U₁, hU₁, h₁, ha₁⟩ := read hU (hT _ ha)
      obtain ⟨k₂, hk₂, U₂, hU₂, h₂, hb₂⟩ := read hU₁ ((hT _ hb).imp_right fun h => h₁ h)
      refine ⟨k₂ + 1, ?_, _, hU₂.gate op (h₂ ha₁) hb₂, ?_⟩
      · rw [Nat.mul_add 2, Nat.add_mul]; omega
      · rintro w (rfl | hw)
        · exact .inr (Set.mem_insert _ _)
        · exact (hT w hw).imp_right fun h => Set.mem_insert_of_mem _ (h₂ (h₁ h))
    | @extra n S w r g a neg _ hg ha ih =>
      obtain ⟨k, hk, U, hU, hT⟩ := ih
      obtain ⟨k₁, hk₁, U₁, hU₁, h₁, ha₁⟩ := reads a hU (fun i => hT _ (ha i)) r
      refine ⟨k₁ + (w + r), ?_, _, hU₁.extra w r g (fun i x => a i (f x)) neg hg (fun i => ha₁ i i.2), ?_⟩
      · have : r * t ≤ 2 * (w + r) * t := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.mul_add 2, Nat.add_mul]; omega
      · rintro u (rfl | hw)
        · exact .inr (Set.mem_insert _ _)
        · exact (hT u hw).imp_right fun h => Set.mem_insert_of_mem _ (h₁ h)
  -- The wire that is asked for may be one more input.
  intro w hw
  obtain ⟨k, hk, U, hU, hT⟩ := main
  obtain ⟨k', hk', U', hU', -, h⟩ := read hU (hT w hw)
  exact ⟨k', by rw [Nat.add_mul]; omega, U', hU', h⟩

/-- Lemma 30.5(c): negating inputs costs nothing, except that a wire may come out negated. -/
theorem Circuit.pull_shift (hB : Circuit G B m T) (f : X → Y)
    (hf : ∀ w ∈ B, ∃ u ∈ A, ∃ c, ∀ x, w (f x) = u x + c) :
    ∃ U, Circuit G A m U ∧ ∀ w ∈ T, ∃ u ∈ U, ∃ c, ∀ x, w (f x) = u x + c := by
  induction hB with
  | start => exact ⟨A, .start, hf⟩
  | gate op _ ha hb ih =>
    obtain ⟨U, hU, hT⟩ := ih
    obtain ⟨u, hu, c, hc⟩ := hT _ ha
    obtain ⟨v, hv, d, hd⟩ := hT _ hb
    refine ⟨_, hU.gate (fun y z => op (y + c) (z + d)) hu hv, ?_⟩
    rintro w (rfl | hw)
    · exact ⟨_, Set.mem_insert _ _, 0, fun x => by simp only [hc, hd, add_zero]⟩
    · obtain ⟨u', hu', h⟩ := hT w hw
      exact ⟨u', Set.mem_insert_of_mem _ hu', h⟩
  | extra w k g a neg _ hg ha ih =>
    obtain ⟨U, hU, hT⟩ := ih
    choose u hu c hc using fun i => hT _ (ha i)
    refine ⟨_, hU.extra w k g u (fun i => c i + neg i) hg hu, ?_⟩
    rintro w (rfl | hw)
    · exact ⟨_, Set.mem_insert _ _, 0, fun x => by simp only [hc, add_zero, add_assoc]⟩
    · obtain ⟨u', hu', h⟩ := hT w hw
      exact ⟨u', Set.mem_insert_of_mem _ hu', h⟩

/-- Without extra gates, these are the ordinary circuits. -/
theorem circuit_plain : Circuit noGates A n S ↔ _root_.Pke.Circuit A n S := by
  constructor <;> intro h
  · induction h with
    | start => exact .start
    | gate op _ ha hb ih => exact ih.gate op ha hb
    | extra _ _ _ _ _ _ hg => exact hg.elim
  · induction h with
    | start => exact .start
    | gate op _ ha hb ih => exact ih.gate op ha hb
end Wires

/-- Without extra gates, cost is ordinary size. -/
theorem hasCirc_plain {α β : Type} [Bits α] [Bits β] {f : α → β} {s : ℕ} :
    HasCirc noGates f s ↔ _root_.Pke.HasCirc f s :=
  ⟨fun ⟨n, hn, S, h, e⟩ => ⟨n, hn, S, circuit_plain.1 h, e⟩, fun ⟨n, hn, S, h, e⟩ => ⟨n, hn, S, circuit_plain.2 h, e⟩⟩

/-- A circuit can be treated as data only if it has no extra gates. The constructions garble only honest circuits, so
this suffices. -/
theorem hasCirc_iff_gates {α β : Type} [Bits α] [Bits β] {f : α → β} {s : ℕ} :
    HasCirc noGates f s ↔ ∃ C : _root_.Pke.Gates (Idx α) (Idx β) s, ∀ x, C.run (bits x) = bits (f x) :=
  hasCirc_plain.trans _root_.Pke.hasCirc_iff_gates

/-- A circuit can be run on all strings of bits, whether or not they encode an input. -/
theorem HasCirc.exists_on_bits (G : Gates) {α β : Type} [Bits α] [Bits β] {f : α → β} {s : ℕ} (h : HasCirc G f s) :
    ∃ F : (Idx α → F2) → Idx β → F2, HasCirc G F s ∧ ∀ x, F (bits x) = bits (f x) := by
  obtain ⟨n, hn, S, hS, hf⟩ := h
  -- Rebuild the circuit gate by gate, with the bits of a string as its inputs.
  have key : ∃ T, Circuit G (inputs (Idx α → F2)) n T ∧ ∀ u ∈ S, ∃ v ∈ T, ∀ x, u x = v (bits x) := by
    clear hf hn
    induction hS with
    | start =>
      refine ⟨_, .start, ?_⟩
      rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
      exacts [⟨_, bit_mem_inputs (α := Idx α → F2) (Sigma.mk i ()), fun _ => rfl⟩,
        ⟨_, const_mem_inputs c, fun _ => rfl⟩]
    | gate op _ ha hb ih =>
      obtain ⟨T, hT, h⟩ := ih
      obtain ⟨a, ha, ea⟩ := h _ ha
      obtain ⟨b, hb, eb⟩ := h _ hb
      refine ⟨_, hT.gate op ha hb, ?_⟩
      rintro u (rfl | hu)
      · exact ⟨_, Set.mem_insert _ _, fun x => congrArg₂ op (ea x) (eb x)⟩
      · exact (h u hu).imp fun _ => .imp_left (Set.mem_insert_of_mem _)
    | extra w k g a neg _ hg ha ih =>
      obtain ⟨T, hT, h⟩ := ih
      choose v hv e using fun i => h _ (ha i)
      refine ⟨_, hT.extra w k g v neg hg hv, ?_⟩
      rintro u (rfl | hu)
      · exact ⟨_, Set.mem_insert _ _, fun x => by simp only [e]⟩
      · exact (h u hu).imp fun _ => .imp_left (Set.mem_insert_of_mem _)
  obtain ⟨T, hT, h⟩ := key
  choose v hv e using fun j => h _ (hf j)
  exact ⟨fun y j => v j y, ⟨n, hn, T, hT, fun j => hv j.1⟩, fun x => funext fun j => (e j x).symm⟩

/-! ## Lists of gates and sets of wires -/

/-- The same wire, after one more gate has been added to the list. -/
def up {ι : Type} {s : ℕ} (w : ThreeXors.Wire ι s) : ThreeXors.Wire ι (s + 1) := w.map id (Sum.map id Fin.castSucc)

/-- A new gate does not change the values of the old wires. -/
theorem val_up {ι : Type} {s : ℕ} (w : ThreeXors.Wire ι s) (x : ι → Fin 2) (g : Fin s → Fin 2) (b : Fin 2) :
    (up w).val x (ThreeXors.snoc g b) = w.val x g := by
  rcases w with i | c | j
  · rfl
  · rfl
  · exact dite_eq_left j.2

/-- The last wire carries the value of the new gate. -/
theorem val_last {ι : Type} {s : ℕ} (x : ι → Fin 2) (g : Fin s → Fin 2) (b : Fin 2) :
    ThreeXors.Wire.val x (ThreeXors.snoc g b) (.inr (.inr (Fin.last s))) = b := dite_eq_right (Nat.lt_irrefl s)

/-- A wire is either the last gate or an older wire. -/
theorem wire_cases {ι : Type} {s : ℕ} (w : ThreeXors.Wire ι (s + 1)) :
    w = .inr (.inr (Fin.last s)) ∨ ∃ v, w = up v := by
  rcases w with i | c | j
  · exact .inr ⟨.inl i, rfl⟩
  · exact .inr ⟨.inr (.inl c), rfl⟩
  · by_cases h : j.val < s
    · exact .inr ⟨.inr (.inr ⟨j, h⟩), rfl⟩
    · exact .inl (congrArg (fun j => Sum.inr (Sum.inr j)) (Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)))

variable (G : Gates)

/-- A form of Lemma 30.5(d): in a list of gates of cost k, replace each oracle gate by a circuit of cost c. Then all its
wires are computed at cost k (c + 1). -/
theorem wires_of_data {ι Q R γ : Type} [Finite ι] [Finite Q] [Finite R] [Bits γ] {s k : ℕ}
    (C : ExtraGates.Circuit G ι Q R s k) (O : γ → (Q → F2) → R → F2) (c : ℕ)
    (hO : R → HasCirc G (fun p : γ × (Q → F2) => O p.1 p.2) c) :
    ∃ m ≤ k * (c + 1), ∃ U, Circuit G (inputs (γ × (ι → F2))) m U ∧
      ∀ w : ThreeXors.Wire ι s, (fun p : γ × (ι → F2) => (w.val p.2 (C.gates (O p.1) p.2) : F2)) ∈ U := by
  -- If the old wires and the new gate are available, then so are all wires of the longer list.
  have fin {s : ℕ} {U : Set (γ × (ι → F2) → F2)} {g : γ × (ι → F2) → Fin s → Fin 2} {b : γ × (ι → F2) → F2}
      (h : ∀ w : ThreeXors.Wire ι s, (fun p : γ × (ι → F2) => (w.val p.2 (g p) : F2)) ∈ U) (hb : b ∈ U)
      (w : ThreeXors.Wire ι (s + 1)) :
      (fun p : γ × (ι → F2) => (w.val p.2 (ThreeXors.snoc (g p) (b p)) : F2)) ∈ U := by
    rcases wire_cases w with rfl | ⟨v, rfl⟩
    · exact Set.mem_of_eq_of_mem (funext fun p => val_last p.2 (g p) (b p)) hb
    · exact Set.mem_of_eq_of_mem (funext fun p => val_up v p.2 (g p) (b p)) (h v)
  induction C with
  | nil =>
    refine ⟨0, Nat.zero_le _, _, .start, ?_⟩
    rintro (i | c | g)
    exacts [.inl ⟨.inr ⟨i, ()⟩, rfl⟩, .inr ⟨c, rfl⟩, g.elim0]
  | gate C op a b ih =>
    obtain ⟨m, hm, U, hU, h⟩ := ih
    exact ⟨m + 1, by rw [Nat.succ_mul]; omega, _, hU.gate op (h a) (h b),
      fin (fun w => Set.mem_insert_of_mem _ (h w)) (Set.mem_insert _ _)⟩
  | query C q j ih =>
    obtain ⟨m, hm, U, hU, h⟩ := ih
    -- Append the circuit of the oracle, with the wires of the query as its inputs.
    obtain ⟨n, hn, T, hT, e⟩ := hO j
    obtain ⟨U', hU', sub, hw⟩ := hU.append G hT
      (fun p : γ × (ι → F2) => ((p.1, fun i => (q i).val p.2 (C.gates (O p.1) p.2)) : γ × (Q → F2))) (by
        rintro _ (⟨i | i, rfl⟩ | ⟨c, rfl⟩)
        exacts [hU.subset G (.inl ⟨.inl i, rfl⟩), h (q i.1), hU.subset G (.inr ⟨c, rfl⟩)])
    exact ⟨m + n, by rw [Nat.succ_mul]; omega, U', hU', fin (fun w => sub (h w)) (hw _ (e ⟨j, ()⟩))⟩
  | extra C w r g hg a neg ih =>
    obtain ⟨m, hm, U, hU, h⟩ := ih
    refine ⟨m + (w + r), ?_, _, hU.extra w r g _ neg hg (fun i => h (a i)),
      fin (fun w => Set.mem_insert_of_mem _ (h w)) (Set.mem_insert _ _)⟩
    have : w + r ≤ (w + r) * (c + 1) := Nat.le_mul_of_pos_right (w + r) c.succ_pos
    rw [Nat.add_mul]; omega

/-- So any tuple of wires of a list of gates is an oracle circuit of that cost. -/
theorem oc_wires {ι κ Q R : Type} [Finite ι] [Finite κ] [Finite Q] [Finite R] {s k S : ℕ}
    (C : ExtraGates.Circuit G ι Q R s k) (hk : k ≤ S) (out : κ → ThreeXors.Wire ι s) :
    OracleCirc G (β := κ → F2) (fun (O : (Q → F2) → R → F2) (x : ι → F2) (j : κ) => (out j).val x (C.gates O x)) S := by
  intro γ _ O c hO
  obtain ⟨m, hm, U, hU, h⟩ := wires_of_data G C O c fun _ => hO
  exact ⟨m, hm.trans (Nat.mul_le_mul_right _ hk), U, hU, fun j => h (out j.1)⟩

/-- A list of gates can be extended by a circuit of cost n whose inputs are among its wires. The result is a list whose
cost is larger by n. -/
theorem data_of_wires {ι Q R Y : Type} {s k n : ℕ} (C : ExtraGates.Circuit G ι Q R s k) {B T : Set (Y → F2)}
    (f : ((Q → F2) → R → F2) → (ι → F2) → Y) (hT : Circuit G B n T)
    (hB : ∀ u ∈ B, ∃ w : ThreeXors.Wire ι s, ∀ O x, u (f O x) = w.val x (C.gates O x)) :
    ∃ (s' : ℕ) (D : ExtraGates.Circuit G ι Q R s' (k + n)),
      ∀ u ∈ T, ∃ w : ThreeXors.Wire ι s', ∀ O x, u (f O x) = w.val x (D.gates O x) := by
  induction hT with
  | start => exact ⟨s, C, hB⟩
  | gate op _ ha hb ih =>
    obtain ⟨s', D, h⟩ := ih
    obtain ⟨wa, ea⟩ := h _ ha
    obtain ⟨wb, eb⟩ := h _ hb
    refine ⟨s' + 1, D.gate op wa wb, ?_⟩
    rintro u (rfl | hu)
    · exact ⟨.inr (.inr (Fin.last _)), fun O x => (congrArg₂ op (ea O x) (eb O x)).trans (val_last ..).symm⟩
    · obtain ⟨w, e⟩ := h u hu
      exact ⟨up w, fun O x => (e O x).trans (val_up w ..).symm⟩
  | @extra n S w r g a neg _ hg ha ih =>
    obtain ⟨s', D, h⟩ := ih
    choose v e using fun i => h _ (ha i)
    rw [← Nat.add_assoc]
    refine ⟨s' + 1, D.extra w r g hg v neg, ?_⟩
    rintro u (rfl | hu)
    · exact ⟨.inr (.inr (Fin.last _)), fun O x =>
        (congrArg g (funext fun i => congrArg (· + neg i) (e i O x))).trans (val_last ..).symm⟩
    · obtain ⟨w, e⟩ := h u hu
      exact ⟨up w, fun O x => (e O x).trans (val_up w ..).symm⟩

/-- Lists of gates and sets of wires give the same cost. -/
theorem hasCircuit_iff {ι κ : Type} [Finite ι] [Finite κ] {f : (ι → F2) → κ → F2} {S : ℕ} :
    ExtraGates.HasCircuit G f S ↔ HasCirc G f S := by
  constructor
  · rintro ⟨s, k, hk, C, out, e⟩
    obtain ⟨m, hm, U, hU, h⟩ := wires_of_data G (γ := F2) C (fun _ _ => nofun) 0 nofun
    obtain ⟨U', hU', -, hw⟩ := (Circuit.start (G := G) (A := inputs (ι → F2))).append G hU (fun x => ((0 : F2), x)) (by
      rintro _ (⟨i | i, rfl⟩ | ⟨c, rfl⟩)
      exacts [.inr ⟨0, rfl⟩, .inl ⟨i, rfl⟩, .inr ⟨c, rfl⟩])
    refine ⟨_, by omega, U', hU', fun j => ?_⟩
    have := hw _ (h (out j.1))
    exact (funext fun x => e (fun _ => nofun) x j.1 : (fun x => f x j.1) = _) ▸ this
  · rintro ⟨n, hn, T, hT, h⟩
    obtain ⟨s', D, hD⟩ := data_of_wires G (.nil : ExtraGates.Circuit G ι Empty Empty 0 0) (fun _ x => x) hT (by
      rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
      exacts [⟨.inl i.1, fun _ _ => rfl⟩, ⟨.inr (.inl c), fun _ _ => rfl⟩])
    choose out e using fun k => hD _ (h ⟨k, ()⟩)
    exact ⟨s', _, by omega, D, out, fun O x k => e k O x⟩

theorem hasCircuit_mono {ι κ : Type} {f : (ι → F2) → κ → F2} {S S' : ℕ} (h : ExtraGates.HasCircuit G f S)
    (le : S ≤ S') : ExtraGates.HasCircuit G f S' :=
  let ⟨s, k, hk, r⟩ := h; ⟨s, k, hk.trans le, r⟩

/-- A list of gates with oracle gates is an oracle circuit of the same cost. -/
theorem oracleCirc_of_hasOracleCircuit {ι κ Q R : Type} [Finite ι] [Finite κ] [Finite Q] [Finite R]
    {A : ((Q → F2) → R → F2) → (ι → F2) → κ → F2} {S : ℕ} (h : ExtraGates.HasOracleCircuit G A S) :
    OracleCirc G A S := by
  obtain ⟨s, k, hk, C, out, e⟩ := h
  obtain rfl : A = fun O x j => ((out j).val x (C.gates O x) : F2) := by
    funext O x j
    exact e O x j
  exact oc_wires G C hk out

/-- A list of gates of cost k makes at most k queries. Each is a tuple of its wires, and their answers determine all
wires. -/
theorem queries_of_data {ι Q R : Type} [Finite ι] [Finite Q] [Finite R] {s k S : ℕ} (C : ExtraGates.Circuit G ι Q R s k)
    (hk : k ≤ S) :
    ∃ q : ℕ → ((Q → F2) → R → F2) → (ι → F2) → Q → F2, (∀ j, OracleCirc G (q j) S) ∧
      ∀ O O' x, (∀ j < k, O (q j O' x) = O' (q j O' x)) → C.gates O x = C.gates O' x := by
  induction C with
  | nil =>
    exact ⟨fun _ _ _ _ => 0, fun _ => oc_wires G (ι := ι) (κ := Q) (Q := Q) (R := R) .nil hk fun _ => .inr (.inl 0),
      fun _ _ _ _ => rfl⟩
  | gate C op a b ih =>
    obtain ⟨q, hq, determined⟩ := ih (by omega)
    refine ⟨q, hq, fun O O' x same => ?_⟩
    simp only [ExtraGates.Circuit.gates, determined O O' x fun j hj => same j (Nat.lt_succ_of_lt hj)]
  | extra C w r g hg a neg ih =>
    obtain ⟨q, hq, determined⟩ := ih (by omega)
    refine ⟨q, hq, fun O O' x same => ?_⟩
    simp only [ExtraGates.Circuit.gates, determined O O' x fun j hj => same j (by omega)]
  | @query s k C w r ih =>
    obtain ⟨q, hq, determined⟩ := ih (by omega)
    -- An oracle gate adds one query, which is determined by the earlier answers.
    let last : ((Q → F2) → R → F2) → (ι → F2) → Q → F2 := fun O x i => (w i).val x (C.gates O x)
    let q' (j : ℕ) := if j < k then q j else last
    have lo (j) (hj : j < k) : q' j = q j := ite_eq_left hj
    have hi (j) (hj : ¬j < k) : q' j = last := ite_eq_right hj
    refine ⟨q', fun j => ?_, fun O O' x same => ?_⟩
    · by_cases hj : j < k
      · exact lo j hj ▸ hq j
      · exact hi j hj ▸ oc_wires G C (by omega) w
    · have earlier := determined O O' x fun j hj => lo j hj ▸ same j (Nat.lt_succ_of_lt hj)
      have l : O (last O' x) = O' (last O' x) := hi k k.lt_irrefl ▸ same k k.lt_succ_self
      simp only [ExtraGates.Circuit.gates, earlier]
      exact congrArg _ (congrFun l r)

/-- So the queries of a list of gates can be listed. -/
theorem queryCirc_of_hasOracleCircuit {ι κ Q R : Type} [Finite ι] [Finite κ] [Finite Q] [Finite R]
    {A : ((Q → F2) → R → F2) → (ι → F2) → κ → F2} {S : ℕ} (h : ExtraGates.HasOracleCircuit G A S) :
    QueryCirc G A S := by
  refine ⟨oracleCirc_of_hasOracleCircuit G h, ?_⟩
  obtain ⟨s, k, hk, C, out, e⟩ := h
  obtain ⟨q, hq, determined⟩ := queries_of_data G C hk
  refine ⟨fun j => q j, fun j => hq j, fun O O' x same => funext fun j => ?_⟩
  refine (e O x j).trans (Eq.trans ?_ (e O' x j).symm)
  rw [determined O O' x fun j hj => same ⟨j, hj.trans_le hk⟩]

end Pke

/-- For the security parameter n, the scheme is CCA-secure at S (Definition 12.48) against oracle circuits with the
gates G. -/
def Notions.StringEncryption.CCAAt (G : Gates) {μ : ℕ → ℕ} (E : _root_.Notions.StringEncryption μ) (n S : ℕ) : Prop :=
  _root_.Notions.prob (fun ρ =>
    ∃ m r, E.dec n (Fin.append ρ (E.ct n m ρ r)) ≠ Fin.append (1 : _root_.Notions.Bits (Fin 1)) m) ≤ 1 / S ∧
  ∀ σ M A, HasOracleCircuit G M S → HasOracleCircuit G A S → |E.accept n σ M A 0 - E.accept n σ M A 1| ≤ 1 / S

/-- A bound on the cost of an oracle circuit may be increased. -/
theorem hoc_mono {G : Gates} {ι κ Q R : Type}
    {A : (ThreeXors.Bits Q → ThreeXors.Bits R) → ThreeXors.Bits ι → ThreeXors.Bits κ} {S S' : ℕ}
    (h : HasOracleCircuit G A S) (le : S ≤ S') : HasOracleCircuit G A S' :=
  let ⟨s, k, hk, r⟩ := h; ⟨s, k, hk.trans le, r⟩

/-- CCA security at S implies it at every smaller positive bound. -/
theorem Pke.BiasedNoise.ccaAt_mono (G : Gates) {μ : ℕ → ℕ} {E : _root_.Notions.StringEncryption μ} {n S S' : ℕ}
    (h : Notions.StringEncryption.CCAAt G E n S) (pos : 0 < S') (le : S' ≤ S) :
    Notions.StringEncryption.CCAAt G E n S' :=
  have loss : (1 : ℚ) / S ≤ 1 / S' := one_div_le_one_div_of_le (Nat.cast_pos.2 pos) (Nat.cast_le.2 le)
  ⟨h.1.trans loss, fun σ M A hM hA => (h.2 σ M A (hoc_mono hM le) (hoc_mono hA le)).trans loss⟩

/-- The same for a single scheme. -/
theorem ThreeXors.Bridge.cca_mono (G : Gates) {E : _root_.ThreeXors.Scheme} {S T : Nat} (h : CCA G E T) (hS : 0 < S)
    (le : S ≤ T) : CCA G E S := by
  have q : (1 : ℚ) / (T : ℚ) ≤ 1 / (S : ℚ) := one_div_le_one_div_of_le (Nat.cast_pos.2 hS) (Nat.cast_le.2 le)
  exact ⟨le_trans h.1 q,
    fun σ M A hM hA => let g := h.2 σ M A (hoc_mono hM le) (hoc_mono hA le); ⟨le_trans g.1 q, le_trans g.2 q⟩⟩

namespace ThreeXors.Bridge
open _root_.ThreeXors _root_.ThreeXors.Bridge

/-- Replacing the inputs by other inputs and constants costs nothing. -/
theorem hasCircuit_subst (G : Gates) {ι ι' κ : Type} (σ : ι → ι' ⊕ Fin 2)
    {f : Notions.Bits ι → Notions.Bits κ} {S : Nat} (h : ExtraGates.HasCircuit G f S) :
    ExtraGates.HasCircuit G (κ := κ) (fun x => f (substituteInputs σ x)) S := by
  obtain ⟨s, k, hk, C, out, h⟩ := h
  have wv {s : ℕ} (x : ThreeXors.Bits ι') (g : ThreeXors.Bits (Fin s)) (w : Wire ι s) :
      (substituteInWire σ w).val x g = w.val (substituteInputs σ x) g :=
    (substituteInWire_val σ x g w).trans (wire_val_eq ..).symm
  have : ∃ D : ExtraGates.Circuit G ι' Empty Empty s k, ∀ O x, D.gates O x = C.gates O (substituteInputs σ x) := by
    clear h hk out
    induction C with
    | nil => exact ⟨.nil, fun _ _ => rfl⟩
    | gate C op a b ih =>
      obtain ⟨D, h⟩ := ih
      exact ⟨.gate D op (substituteInWire σ a) (substituteInWire σ b), fun O x => by
        simp only [ExtraGates.Circuit.gates, wv, h]⟩
    | query C q j => exact j.elim
    | extra C w r g hg a neg ih =>
      obtain ⟨D, h⟩ := ih
      exact ⟨.extra D w r g hg (fun i => substituteInWire σ (a i)) neg, fun O x => by
        simp only [ExtraGates.Circuit.gates, wv, h]⟩
  obtain ⟨D, e⟩ := this
  exact ⟨s, k, hk, D, fun j => substituteInWire σ (out j), fun O x j => by rw [wv, e]; exact h O _ j⟩

/-- The classical proof translates between two definitions of oracle circuits. With extra gates there is only one, so
there is nothing to prove. -/
theorem hasOracleCircuit (G : Gates) {ι κ Q R : Type}
    {A : (ThreeXors.Bits Q → ThreeXors.Bits R) → ThreeXors.Bits ι → ThreeXors.Bits κ} {S : Nat}
    (h : ExtraGates.HasOracleCircuit G A S) : ExtraGates.HasOracleCircuit G (ι := ι) (κ := κ) (Q := Q) (R := R) A S := h

end ThreeXors.Bridge

/-- A circuit without extra gates is one with the gates G. The copying program uses this where an honest map becomes
part of an attacker. -/
theorem mono.WithGates.Pke.Circuit (G : Gates) {X : Type} (A : Set (X → F2)) (n : ℕ) (S : Set (X → F2))
    (h : _root_.WithGates.Pke.Circuit noGates A n S) : _root_.WithGates.Pke.Circuit G A n S := by
  induction h with
  | start => exact .start
  | gate op _ ha hb ih => exact ih.gate op ha hb
  | extra _ _ _ _ _ _ hg => exact hg.elim

/-- The same for lists of gates. -/
theorem mono.ExtraGates.HasOracleCircuit (G : Gates) {ι κ Q R : Type}
    (A : (ThreeXors.Bits Q → ThreeXors.Bits R) → ThreeXors.Bits ι → ThreeXors.Bits κ) (S : Nat)
    (h : _root_.ExtraGates.HasOracleCircuit noGates A S) : _root_.ExtraGates.HasOracleCircuit G A S := by
  obtain ⟨s, k, hk, C, out, h⟩ := h
  have : ∃ D : _root_.ExtraGates.Circuit G ι Q R s k, ∀ O x, D.gates O x = C.gates O x := by
    clear h hk out
    induction C with
    | nil => exact ⟨.nil, fun _ _ => rfl⟩
    | gate C op a b ih =>
      obtain ⟨D, h⟩ := ih; exact ⟨.gate D op a b, fun O x => by simp only [_root_.ExtraGates.Circuit.gates, h]⟩
    | query C q j ih =>
      obtain ⟨D, h⟩ := ih; exact ⟨.query D q j, fun O x => by simp only [_root_.ExtraGates.Circuit.gates, h]⟩
    | extra C w r g hg => exact hg.elim
  obtain ⟨D, e⟩ := this
  exact ⟨s, k, hk, D, out, fun O x j => by rw [e]; exact h O x j⟩

end WithGates
