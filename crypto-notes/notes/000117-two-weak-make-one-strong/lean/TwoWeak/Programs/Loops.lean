import TwoWeak.Programs.Runs

/-!
# Loops and subroutines

A machine can write polynomially many circuits, one after the other. Each gets ancillas of its own, because it need not restore
them, and the errors add up. In particular, a machine can replace every oracle gate of a circuit by a subroutine.
-/

noncomputable section
namespace TwoWeak.Programs
open Complexity Function Matrix Shared.Quantum

/-! ## Fresh ancillas for each factor -/

section Factors
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m : ℕ} {δ : ℝ}

theorem onWires_listProd (w : κ ↪ ι) (l : List (Op (κ → Bool))) : onWires w l.prod = (l.map (onWires w)).prod := by
  induction l <;> simp [onWires_mul, *]

theorem isUnitary_prod_map {X : Type} (U : X → Op ι) (unitary : ∀ x, IsUnitary (U x)) (l : List X) : IsUnitary (l.map U).prod :=
  List.prod_induction IsUnitary (fun _ _ => .mul) isUnitary_one (List.forall_mem_map.2 fun x _ => unitary x)

theorem isUnitary_prod_ofFn {U : Fin m → Op ι} (unitary : ∀ j, IsUnitary (U j)) : IsUnitary (List.ofFn U).prod :=
  List.ofFn_eq_map (f := U) ▸ isUnitary_prod_map U unitary _

theorem approximates_prod {V : Fin m → Op (ι ⊕ κ → Bool)} {U : Fin m → Op (ι → Bool)} (hV : ∀ j, IsUnitary (V j))
    (hU : ∀ j, IsUnitary (U j)) (close : ∀ j, Approximates δ (V j) (U j)) :
    Approximates (m * δ) (List.ofFn fun j => onWires ((Embedding.refl ι).sumMap (.sectR j κ)) (V j)).prod (List.ofFn U).prod := by
  induction m with
  | zero => simpa using Approximates.of_implements implements_one
  | succ m ih =>
    let registers : κ ⊕ Fin m × κ ↪ Fin (m + 1) × κ :=
      ⟨Sum.elim (0, ·) fun r => (r.1.succ, r.2), by rintro (_ | _) (_ | _) <;> simp [Prod.ext_iff, Fin.ext_iff]⟩
    have rest := ih (fun j => hV j.succ) (fun j => hU j.succ) fun j => close j.succ
    have all := ((close 0).mul rest (hV 0) (isUnitary_prod_ofFn fun j => hU j.succ)).relabel (.refl ι) registers
    have nested {κ₁ κ₂ κ₃ : Type} (u : κ₁ ↪ κ₂) (v : κ₂ ↪ κ₃) :
        ((Embedding.refl ι).sumMap u).trans ((Embedding.refl ι).sumMap v) = (Embedding.refl ι).sumMap (u.trans v) :=
      Embedding.ext (by rintro (_ | _) <;> rfl)
    simp only [onWires_refl] at all
    simp only [onWires_mul, onWires_listProd, List.map_ofFn, comp_def, onWires_onWires, nested] at all
    rw [List.ofFn_succ, List.ofFn_succ, Nat.cast_succ, add_one_mul, add_comm _ δ]
    exact all

end Factors

/-! ## Loops -/

namespace Runs
variable {α Name : Type} [Coded Name] {e : α → Tree} {E : α → Env Name} {X : α → Type} [∀ a, Coded (X a)]
  {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] [∀ a, Coded (ι a)]

/-- One number of ancillas serves for all values of a parameter of polynomial length. -/
theorem common {U : ∀ a, X a → Op (ι a → Bool)} {E : (Σ a, X a) → Env Name} (h : Runs (ext e X) E fun p => U p.1 p.2)
    (hX : Bounded e X) : ∃ s : α → ℕ, PTime e s ∧ RunsWith (ext e X) E (fun p => s p.1) fun p => U p.1 p.2 := by
  obtain ⟨s, hs, runs⟩ := h.circuit
  obtain ⟨t, ht, le⟩ := exists_ptime_bound hs hX
  exact ⟨t, ht, runs.mono le⟩

theorem prod_ofFn {m : α → ℕ} {U : ∀ a, Fin (m a) → Op (ι a → Bool)}
    (h : Runs (ext e fun a => Fin (m a)) (fun p => E p.1) fun p => U p.1 p.2) (hm : PTime e m) (hι : Listed e ι) :
    Runs e E fun a => (List.ofFn (U a)).prod := by
  obtain ⟨s, hs, C, written, close⟩ := h.common (Listed.fin hm).bounded
  refine of_code (κ := fun a => Fin (m a) × Fin (s a))
    (C := fun a => (List.finRange (m a)).reverse.flatMap fun j => relabel ((Embedding.refl _).sumMap (.sectR j _)) (C ⟨a, j⟩))
    ?_ hι (by ptime) (hm.mulNat hs) (fun a => isUnitary_prod_ofFn fun j => h.unitary ⟨a, j⟩) fun a => ?_
  · exact .flatMap (by ptime) (ptime_relabel_sumMap written .var (.pair PTime.var.weaken .var))
  · simp only [run_flatMap, List.reverse_reverse, run_relabel, ← List.ofFn_eq_map, Nat.cast_mul, mul_assoc]
    exact approximates_prod (fun _ => isUnitary_run (E a).unitary _) (fun j => h.unitary ⟨a, j⟩) fun j => close ⟨a, j⟩

/-- A product of polynomially many unitaries, which one machine can run, runs in polynomial time. -/
protected theorem listProd {U : ∀ a, X a → Op (ι a → Bool)} {l : ∀ a, List (X a)}
    (h : Runs (ext e X) (fun p => E p.1) fun p => U p.1 p.2) (hl : PTime e l) (hι : Listed e ι) :
    Runs e E fun a => ((l a).map (U a)).prod :=
  (prod_ofFn (U := fun a j => U a ((l a).get j)) h⟪fun p => ⟨p.1, (l p.1).get p.2⟩⟫ hl.length hι).congr fun a => by
    rw [← comp_def (U a), ← List.map_ofFn, List.ofFn_get]

/-! ## Subroutines -/

/-- A choice among finitely many machines. -/
protected theorem cases {I : Type} [Coded I] [Finite I] {U : I → ∀ a, Op (ι a → Bool)} {i : α → I} (h : ∀ i, Runs e E (U i))
    (hi : PTime e i) (hι : Listed e ι) : Runs e E fun a => U (i a) a := by
  classical
  suffices among : ∀ l : List I, Runs e E fun a => if i a ∈ l then U (i a) a else 1 by simpa using among (allOf I)
  intro l
  induction l with
  | nil => simpa using Runs.one hι
  | cons j l ih => exact (Runs.ite (.eq hi (.const j)) (h j) ih).congr fun a => by by_cases same : i a = j <;> simp [same]

protected theorem placed {g : α → QGate} {l : ∀ a, List (ι a)} (h : Runs e E fun a => (g a).matrix) (hl : PTime e l)
    (hι : Listed e ι) : Runs e E fun a => placed (g a) (l a) := by
  have arity := PTime.of_listed_fin h.listed
  refine branch (c := fun a => (l a).length = (g a).arity ∧ (l a).Nodup) (.and (by ptime) (.nodup hl)) ?_
    ((Runs.one (by ptime)).congr fun a => placed_of_invalid a.2)
  choose w hw using fun a : {a // (l a).length = (g a).arity ∧ (l a).Nodup} => exists_eq_ofFn a.2
  refine ((h.pull Subtype.val ptree_sub).onWires w ?_ (by ptime)).congr fun a => by rw [hw a, placed_ofFn]
  exact .of_some (.congr (f := fun p => (l p.1.1)[p.2.val]?) (by ptime) fun p => by simp [hw p.1])

/-- If every oracle of a circuit runs in polynomial time, then so does the circuit. -/
theorem substitute {M : Type} [Coded M] [Finite M] {O : α → M → QGate} {C : ∀ a, Code M (ι a)}
    (h : ∀ m, Runs e E fun a => (O a m).matrix) (written : PTime e C) (hι : Listed e ι) : Runs e E fun a => run (O a) (C a) := by
  refine .listProd (X := fun a => (ℕ ⊕ M) × List (ι a)) ?_ written.reverse hι
  have each (m : Option M) : Runs (ext e fun a => (ℕ ⊕ M) × List (ι a)) (fun p => E p.1) fun p =>
      placed (m.elim (numberedGate (p.2.1.getLeft?.getD 0)) (O p.1)) p.2.2 := by
    cases m with
    | none => exact .placed (.gate (by ptime)) (by ptime) (by ptime)
    | some m => exact .placed ((h m).pull Sigma.fst ptree_ext) (by ptime) (by ptime)
  exact (Runs.cases each (i := fun p => p.2.1.getRight?) (by ptime) (by ptime)).congr (by rintro ⟨a, _ | _, l⟩ <;> rfl)

end Runs

end TwoWeak.Programs
