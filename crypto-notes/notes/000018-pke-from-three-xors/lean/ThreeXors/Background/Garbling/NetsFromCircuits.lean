import Foundations.Circuit.Gates
import Foundations.Extra

/-! # Programmable circuits

Definition 12.37 and Lemma 12.38. A programmable circuit (`Net`) is a graph of gates on the public inputs, whose truth
tables consist of constants and bits of the hidden input. Garbling hides the truth tables, and so the hidden input.
Every circuit with at least two public inputs is computed by a programmable circuit with one gate for each of its hidden
inputs, gates and outputs (`Gates.computes_net`). -/

open scoped Classical

noncomputable section

namespace Pke

/-- The data of a programmable circuit with hidden inputs X, public inputs I, gates Γ and outputs O. Each gate has two
predecessors, and a truth table whose entries are constants or hidden inputs. The conditions of Definition 12.37 are
part of `Net.Computes`. -/
structure Net (X I Γ O : Type) : Type where
  (left right : Γ → I ⊕ Γ)
  table : Γ → F2 → F2 → F2 ⊕ X
  out : O → Γ

namespace Net
variable {X X' I Γ Γ' O : Type} (N : Net X I Γ O)

/-- The programmable circuit is well formed and computes f of the hidden and the public input. Well formed means that
the two predecessors of a gate differ, that there is no cycle, and that the outputs are different gates. -/
structure Computes (f : (X → F2) → (I → F2) → O → F2) : Prop where
  ne : ∀ g, N.left g ≠ N.right g
  acyclic : ∃ rk : Γ → ℕ, ∀ g g', N.left g = .inr g' ∨ N.right g = .inr g' → rk g' < rk g
  injective : Function.Injective N.out
  value : ∀ x y, ∃ val : Γ → F2,
    (∀ g, val g = (N.table g ((N.left g).elim y val) ((N.right g).elim y val)).elim id x) ∧
      f x y = fun q => val (N.out q)

/-- The programmable circuit of the same topology whose hidden input is first passed through the projection π. -/
def comap (π : X → F2 ⊕ X') : Net X' I Γ O :=
  { N with table g a b := (N.table g a b).elim .inl π }

/-- The same circuit on a larger set of gates. The old gates are renamed along e, whose partial inverse is d, and each
new gate reads i₀ and i₁ and computes 0. -/
def rename (e : Γ → Γ') (d : Γ' → Option Γ) (i₀ i₁ : I) : Net X I Γ' O where
  left g := (d g).elim (.inl i₀) fun g => (N.left g).map id e
  right g := (d g).elim (.inl i₁) fun g => (N.right g).map id e
  table g := (d g).elim (fun _ _ => .inl 0) N.table
  out q := e (N.out q)

variable {N} {f : (X → F2) → (I → F2) → O → F2}

/-- Lemma 12.38(b): a projection of the hidden input can be substituted in the truth tables. -/
theorem Computes.comap (h : N.Computes f) (π : X → F2 ⊕ X') :
    (N.comap π).Computes fun x => f fun r => (π r).elim id x := by
  refine ⟨h.ne, h.acyclic, h.injective, fun x y => ?_⟩
  obtain ⟨val, step, out⟩ := h.value (fun r => (π r).elim id x) y
  refine ⟨val, fun g => (step g).trans ?_, out⟩
  have subst (t : F2 ⊕ X) : (t.elim id fun r => (π r).elim id x) = (t.elim .inl π).elim id x := by cases t <;> rfl
  exact subst _

/-- Renaming the gates and adding unused ones does not change what is computed. -/
theorem Computes.rename (h : N.Computes f) {e : Γ → Γ'} {d : Γ' → Option Γ} (inv : ∀ g g', d g' = some g ↔ e g = g')
    {i₀ i₁ : I} (ne : i₀ ≠ i₁) : (N.rename e d i₀ i₁).Computes f := by
  have back (g : Γ) : d (e g) = some g := (inv g _).2 rfl
  have inj : Function.Injective e := fun g g' same => Option.some.inj (by rw [← back, same, back])
  refine ⟨fun g => ?_, ?_, inj.comp h.injective, fun x y => ?_⟩
  · cases hd : d g with
    | none => simpa [Net.rename, hd] using ne
    | some g => simpa [Net.rename, hd, (Function.injective_id.sumMap inj).eq_iff] using h.ne g
  -- The old gates keep their ranks, and the new ones read only public inputs.
  · obtain ⟨rk, lt⟩ := h.acyclic
    refine ⟨fun g => (d g).elim 0 rk, fun g g' read => ?_⟩
    have source {v : I ⊕ Γ} (hv : v.map id e = .inr g') : ∃ g₀, v = .inr g₀ ∧ e g₀ = g' := by
      cases v <;> simp_all
    cases hd : d g with
    | none => simp [Net.rename, hd] at read
    | some g =>
      simp only [Net.rename, hd, Option.elim_some] at read ⊢
      obtain read | read := read <;> obtain ⟨g₀, hg₀, rfl⟩ := source read <;> rw [back]
      exacts [lt g g₀ (.inl hg₀), lt g g₀ (.inr hg₀)]
  -- The old gates keep their values, and the new ones are 0.
  · obtain ⟨val, step, out⟩ := h.value x y
    have read (v : I ⊕ Γ) : (v.map id e).elim y (fun g => (d g).elim 0 val) = v.elim y val := by
      cases v <;> simp [back]
    refine ⟨fun g => (d g).elim 0 val, fun g => ?_, by simpa [Net.rename, back] using out⟩
    cases hd : d g with
    | none => simp [Net.rename, hd]
    | some g => simpa only [Net.rename, hd, Option.elim_some, read] using step g

end Net

/-! ## Two different predecessors

A gate of a circuit reads two sources, which may be constants or equal. A gate of a programmable circuit must have two
different nodes as predecessors, so the spare public inputs `i₀` and `i₁` fill in. -/

namespace Sources
variable {ν : Type} (i₀ i₁ : ν) (u : (F2 ⊕ ν) × (F2 ⊕ ν))

/-- The first of the sources that is a node, and `i₀` if there is none. -/
def first : ν := u.1.elim (fun _ => u.2.elim (fun _ => i₀) id) id

variable [DecidableEq ν]

/-- The second source when it is a node other than the first node; one of `i₀`, `i₁` in the remaining cases. -/
def second : ν :=
  let other := if first i₀ u = i₀ then i₁ else i₀
  u.2.elim (fun _ => other) fun v => if v = first i₀ u then other else v

/-- The value of a source, which is a constant or a node, when the node l has the value a and the other predecessor has
the value b. -/
def read (l : ν) (a b : F2) (v : F2 ⊕ ν) : F2 := v.elim id fun v => if v = l then a else b

variable {i₀ i₁ u}

/-- The two chosen predecessors are different. -/
theorem first_ne_second (ne : i₀ ≠ i₁) : first i₀ u ≠ second i₀ i₁ u := by
  unfold second
  rcases u.2 with _ | _ <;> grind

/-- Each chosen predecessor is one of the sources or one of the two spare inputs. -/
theorem eq_of_eq_first_or_second {w : ν} (h : first i₀ u = w ∨ second i₀ i₁ u = w) :
    w = i₀ ∨ w = i₁ ∨ u.1 = .inr w ∨ u.2 = .inr w := by
  obtain ⟨_ | _, _ | _⟩ := u <;> grind [first, second]

/-- The values at the two predecessors determine the value of the first source. -/
theorem read_fst (val : ν → F2) :
    read (first i₀ u) (val (first i₀ u)) (val (second i₀ i₁ u)) u.1 = u.1.elim id val := by
  obtain ⟨_ | _, _⟩ := u <;> simp [read, first]

/-- They also determine the value of the second source. -/
theorem read_snd (val : ν → F2) :
    read (first i₀ u) (val (first i₀ u)) (val (second i₀ i₁ u)) u.2 = u.2.elim id val := by
  obtain ⟨_, _ | v⟩ := u
  · rfl
  · simp only [read, second, Sum.elim_inr]
    split_ifs with h
    exacts [congrArg val h.symm, rfl]

end Sources

namespace Gates
open Sources
variable {X I O : Type} {s : ℕ} (C : Gates (X ⊕ I) O s) (i₀ i₁ : I)

/-- The node of the programmable circuit that carries a wire of the circuit, or the constant on that wire. Only the
gates in `ok` may be read, and the others count as 0. -/
def node (ok : Fin s → Prop) [DecidablePred ok] : (X ⊕ I) ⊕ F2 ⊕ Fin s → F2 ⊕ (I ⊕ X ⊕ Fin s ⊕ O)
  | .inl (.inl r) => .inr (.inr (.inl r))
  | .inl (.inr i) => .inr (.inl i)
  | .inr (.inl c) => .inl c
  | .inr (.inr g) => if ok g then .inr (.inr (.inr (.inl g))) else .inl 0

/-- The two values on which a gate of the programmable circuit depends. The gate of a hidden input depends on none, and
the gate of an output on one. -/
def sources : X ⊕ Fin s ⊕ O → (F2 ⊕ (I ⊕ X ⊕ Fin s ⊕ O)) × (F2 ⊕ (I ⊕ X ⊕ Fin s ⊕ O)) :=
  Sum.elim (fun _ => (.inl 0, .inl 0)) (Sum.elim (fun g => (node (· < g) (C.left g), node (· < g) (C.right g)))
    fun q => (node (fun _ => True) (C.out q), .inl 0))

/-- The order of the gates of the programmable circuit: first those of the hidden inputs, then the circuit's own, and
last those of the outputs. -/
def rank : X ⊕ Fin s ⊕ O → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun g => g + 1) fun _ => s + 1)

/-- A gate depends only on gates of smaller rank. -/
theorem rank_lt {j j' : X ⊕ Fin s ⊕ O} (h : (C.sources j).1 = .inr (.inr j') ∨ (C.sources j).2 = .inr (.inr j')) :
    rank j' < rank j := by
  have below {ok : Fin s → Prop} [DecidablePred ok] {w : (X ⊕ I) ⊕ F2 ⊕ Fin s} {k : ℕ}
      (le : ∀ g, ok g → g < k) (hw : node ok w = .inr (.inr j')) : rank j' < k + 1 := by
    obtain (_ | _) | _ | g := w <;> simp only [node] at hw
    · cases hw
      exact k.succ_pos
    · cases hw
    · cases hw
    · split_ifs at hw with ok
      cases hw
      exact Nat.succ_lt_succ (le g ok)
  obtain _ | g | q := j
  · simp [sources] at h
  · exact h.elim (below fun _ => id) (below fun _ => id)
  · exact h.elim (below fun g _ => g.2) nofun

/-- The value at the node of a wire is the value of that wire. -/
theorem elim_node (ok : Fin s → Prop) [DecidablePred ok] (x : X → F2) (y : I → F2) (val : Fin s → F2) (z : O → F2)
    (w : (X ⊕ I) ⊕ F2 ⊕ Fin s) : (node ok w).elim id (Sum.elim y (Sum.elim x (Sum.elim val z))) =
      w.elim (Sum.elim x y) (Sum.elim id fun g => if ok g then val g else 0) := by
  obtain (_ | _) | _ | g := w <;> try rfl
  by_cases h : ok g <;> simp [node, h]

variable [DecidableEq X] [DecidableEq I] [DecidableEq O]

/-- The programmable circuit of Lemma 12.38(a), with one gate for each hidden input, each gate and each output of the
circuit. The public inputs i₀ and i₁ fill in for missing predecessors. -/
def net : Net X I (X ⊕ Fin s ⊕ O) O where
  left j := first (.inl i₀) (C.sources j)
  right j := second (.inl i₀) (.inl i₁) (C.sources j)
  table j a b :=
    let read := Sources.read (first (.inl i₀) (C.sources j)) a b
    j.elim .inr (Sum.elim (fun g => .inl (C.op g (read (C.sources j).1) (read (C.sources j).2)))
      fun _ => .inl (read (C.sources j).1))
  out q := .inr (.inr q)

/-- Lemma 12.38(a): this programmable circuit computes what the circuit does. -/
theorem computes_net (ne : i₀ ≠ i₁) : (C.net i₀ i₁).Computes fun x y => C.run (Sum.elim x y) := by
  refine ⟨fun j => first_ne_second (Sum.inl_injective.ne ne), ⟨rank, fun j j' h => C.rank_lt ?_⟩,
    Sum.inr_injective.comp Sum.inr_injective, fun x y => ?_⟩
  · simpa using eq_of_eq_first_or_second h
  · refine ⟨Sum.elim x (Sum.elim (C.value (Sum.elim x y)) (C.run (Sum.elim x y))), ?_, rfl⟩
    simp only [net, read_fst, read_snd]
    rintro (_ | g | q)
    · rfl
    · simp only [sources, Sum.elim_inl, Sum.elim_inr, elim_node, id]
      rw [value]
    · simp [sources, elim_node, run]

end Gates

end Pke
