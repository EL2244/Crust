import Shared.Complexity.PolyTime.Calculus.Parse
import Shared.Complexity.PolyTime.Machine.Compile
import Shared.Complexity.PolyTime.Machine.Locality
import Shared.Complexity.PolyTime.Machine.PolyBd
import Shared.Complexity.PolyTime.Machine.StacksIn

noncomputable section

/-! A map computed in polynomial time has circuits whose descriptions are produced in polynomial time. -/

namespace Complexity

open Turing TM2 Function

universe u

/-- There are only finitely many columns with all symbols in a given finite set. -/
theorem finite_columns {K Λ σ : Type} {Γ : K → Type} [Finite K] [Finite Λ] [Finite σ] {G : Set (Σ k, Γ k)}
    (fin : G.Finite) : {v : Option Λ × σ × ∀ k, Option (Γ k) | ∀ k, ∀ b ∈ v.2.2 k, ⟨k, b⟩ ∈ G}.Finite := by
  have cell (k) : (insert none (some '' (Sigma.mk k ⁻¹' G))).Finite :=
    ((fin.preimage sigma_mk_injective.injOn).image _).insert _
  refine (Set.finite_univ.prod (Set.finite_univ.prod (.pi' cell))).subset fun v hv => ⟨trivial, trivial, fun k => ?_⟩
  cases h : v.2.2 k with
  | none => exact .inl rfl
  | some b => exact .inr ⟨b, hv k b h, rfl⟩

variable {α : Type u} {e : α → Tree} {ι κ X : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Finite (κ a)]
  {val : ∀ a, X a → ι a → F2}

/-- The tableau of a machine that takes its input from a list of wires. -/
theorem TM2PolyOn.hasUGates {inp out : (Σ a, X a) → List Bool} (h : TM2PolyOn inp out) {W : ∀ a, List (ι a ⊕ F2)}
    (hW : PTime e W) (input : ∀ a x, inp ⟨a, x⟩ = (W a).map fun w => decide (w.elim (val a x) id = 1))
    (hκ : Listed e κ) {o : ∀ a, κ a → ℕ} (ho : PTime (ext e κ) fun p => o p.1 p.2) {f : ∀ a, X a → κ a → F2}
    (output : ∀ a x j, (out ⟨a, x⟩)[o a j]? = some (decide (f a x j = 1))) :
    ∃ g, HasUGates e g ∧ ∀ a x, g a (val a x) = f a x := by
  obtain ⟨⟨tm, inpE, outE⟩, time, bd, runs⟩ := h
  have := tm.kFin
  have := tm.ΛFin
  have := tm.σFin
  obtain ⟨D, near⟩ := exists_localStep_next tm.m
  obtain ⟨T, hT, le⟩ := (hW.length.pbound.polyBd bd).exists_ptime
  refine ⟨_, near.hasUGates (finite_columns (finite_symbols ⟨tm, inpE, outE⟩))
    (c := fun a z => initList tm (((W a).map fun w => decide (w.elim z id = 1)).map inpE.symm))
    (fun a z t i k b hb => ?_) hW (letter := fun z => (some tm.main, tm.initialState,
      update (fun _ => none) tm.k₀ (z.map fun z => inpE.symm (decide (z = 1)))))
    (fun a z i => ?_) hT hκ ho (read := fun v => if (v.2.2 tm.k₁).map outE = some true then 1 else 0)
    fun _ _ _ => rfl, fun a x => funext fun j => ?_⟩
  · refine Iterate.rec (motive := fun c : tm.Cfg => StacksIn (symbols tm) c.stk) ?_
      (fun _ => .next (pushed_subset_symbols tm)) t k b (List.mem_of_getElem? hb)
    exact initList_eq tm _ ▸ StacksIn.update (fun _ => nofun) fun b _ => input_mem_symbols tm b
  · refine initList_eq tm _ ▸ congrArg (Prod.mk _ <| Prod.mk _ ·) (funext fun k => ?_)
    by_cases hk : k = tm.k₀
    · subst hk
      simp [comp_def]
    · simp [hk]
  · rw [← input, iterate_next_eq_haltList tm (runs ⟨a, x⟩).some (by simpa [input] using le a)]
    rcases F2.eq_zero_or_one (f a x j) with z | z <;> simp [column, haltList_stk, output, z]

variable [∀ a, Finite (ι a)]

/-- The entries of a tuple of bits, ordered by the codes of their positions. -/
noncomputable def entries {ι : Type} [Coded ι] [Finite ι] (x : ι → F2) : List Bool :=
  (allOf ι).map fun i => decide (x i = 1)

theorem getElem?_entries {ι : Type} [Coded ι] [Finite ι] [DecidableEq ι] (x : ι → F2) (i : ι) :
    (entries x)[(allOf ι).idxOf i]? = some (decide (x i = 1)) := by
  rw [entries, List.getElem?_map, List.getElem?_idxOf (mem_allOf _), Option.map_some]

/-- It suffices that the map is computed on the tuples `val a x`. The input of the machine is the word of the
code of the parameters, then the bits of the argument. -/
theorem PTime.exists_uGates_on {f : ∀ a, X a → κ a → F2}
    (hf : PTime (fun p : Σ a, X a => .node (e p.1) (enc (val p.1 p.2))) fun p => f p.1 p.2) (hι : Listed e ι)
    (hκ : Listed e κ) :
    ∃ (s : α → ℕ) (C : ∀ a, Gates (ι a) (κ a) (s a)), UGates e C ∧ ∀ a x, (C a).run (val a x) = f a x := by
  classical
  let inp (p : Σ a, X a) : List Bool := (e p.1).word ++ entries (val p.1 p.2)
  have input : PTime (fun p => .ofBits (inp p)) inp := PTree.self
  have base : PTree (fun p => .ofBits (inp p)) fun p => e p.1 :=
    (PTree.parse input).fst.congr fun p => by rw [Tree.parse_word_append]; rfl
  have rest : PTime (fun p => .ofBits (inp p)) fun p => entries (val p.1 p.2) :=
    ((ptime_size.pull _ base).drop input).congr fun p => (List.drop_left' (Tree.length_word _)).symm
  have arg : PTime (fun p => .ofBits (inp p)) fun p => val p.1 p.2 := by
    have idx := hι.pull _ base
    refine .lam idx (PTime.congr
      (f := fun q => if (entries (val q.1.1 q.1.2))[(Complexity.allOf _).idxOf q.2]? = .some true then (1 : F2) else 0)
      (by ptime) fun q => ?_)
    rcases F2.eq_zero_or_one (val q.1.1 q.1.2 q.2) with h | h <;> simp [getElem?_entries, h]
  have output : PTime (fun p => .ofBits (inp p)) fun p => entries (f p.1 p.2) := by
    have value := hf.pull (fun p => p) (base.node arg)
    have idx := hκ.pull _ base
    unfold entries
    ptime
  have word : PTime e fun a => (e a).word := PTree.self.word
  obtain ⟨g, ⟨s, C, hC, run⟩, eq⟩ := (PTree.tm2PolyOn output).hasUGates (val := val)
    (W := fun a => ((e a).word.map fun b => .inr (bif b then 1 else 0)) ++ (Complexity.allOf (ι a)).map .inl) (by ptime)
    (fun a x => by
      simp only [inp, entries, List.map_append, List.map_map]
      exact congrArg (· ++ _) ((List.map_id _).symm.trans (List.map_congr_left fun b _ => by cases b <;> simp)))
    hκ (o := fun a j => (Complexity.allOf (κ a)).idxOf j) (by ptime) fun a x j => getElem?_entries ..
  exact ⟨s, C, hC, fun a x => run a ▸ eq a x⟩

theorem PTime.exists_uGates {f : ∀ a, (ι a → F2) → κ a → F2}
    (hf : PTime (ext e fun a => ι a → F2) fun p => f p.1 p.2) (hι : Listed e ι) (hκ : Listed e κ) :
    ∃ (s : α → ℕ) (C : ∀ a, Gates (ι a) (κ a) (s a)), UGates e C ∧ ∀ a, (C a).run = f a :=
  let ⟨s, C, hC, run⟩ := exists_uGates_on (val := fun _ x => x) hf hι hκ
  ⟨s, C, hC, fun a => funext (run a)⟩

end Complexity
