import Shared.Complexity.PolyTime.Calculus.Table
import Shared.Complexity.PolyTime.Machine.Compile
import Shared.Complexity.PolyTime.Machine.PolyBd
import Shared.Complexity.PolyTime.Machine.StacksIn

noncomputable section

/-! Simulation of a Turing machine: each string function that the machine computes in polynomial time is a
polynomial-time function of the calculus. -/

namespace Complexity

open Turing TM2 Function

universe u

variable {α : Type u} {e : α → Tree}

/-! ## Values in a finite set -/

theorem exists_injOn_tree {X : Type} {G : Set X} (fin : G.Finite) : ∃ code : X → Tree, G.InjOn code :=
  open Classical in
  let _ : Coded G := @Coded.ofFinite G fin
  ⟨fun x => if h : x ∈ G then enc (⟨x, h⟩ : G) else .nil, fun x hx y hy h =>
    congrArg Subtype.val (enc_injective (β := G) ((dite_eq_left hx).symm.trans (h.trans (dite_eq_left hy))))⟩

/-- Case distinction over a finite set of values. -/
theorem PTree.cases {X : Type} {G : Set X} {code : X → Tree} {x : α → X} {g : α → X → Tree} (fin : G.Finite)
    (inj : G.InjOn code) (mem : ∀ a, x a ∈ G) (hx : PTree e fun a => code (x a))
    (hg : ∀ v, PTree e fun a => g a v) : PTree e fun a => g a (x a) :=
  have := fin.to_subtype
  let _ : Coded G := ⟨fun v => code v, fun v w h => Subtype.ext (inj v.2 w.2 h)⟩
  PTime.constCases (f := fun (v : G) a => g a v) (i := fun a => ⟨x a, mem a⟩) (fun v => hg v) hx

/-- Evaluation of a fixed function with finite domain at a computed argument. -/
theorem PTime.table {X Y : Type} [Finite X] [Coded X] [Coded Y] (g : X → Y) {x : α → X} (hx : PTime e x) :
    PTime e fun a => g (x a) := .app (fun _ => g) x (.const g) hx

/-- Change of the code for a list over a finite alphabet. -/
theorem PTree.recode {X : Type} [Finite X] {code code' : X → Tree} {l : α → List X} (inj : Injective code)
    (hl : PTree e fun a => .ofList ((l a).map code)) : PTree e fun a => .ofList ((l a).map code') :=
  let _ : Coded X := ⟨code, inj⟩
  PTree.congr (PTime.map (β := fun _ => X) (l := l) (f := fun _ => code') hl (.of_finite code')) fun _ =>
    congrArg _ (List.map_id _).symm

/-- The size of the code of a table when each entry grows by a bounded amount. -/
theorem size_enc_table_le {K : Type} [Finite K] [Coded K] {g g' : K → Tree} {D : ℕ}
    (h : ∀ k, (g' k).size ≤ (g k).size + D) : (enc g').size ≤ (enc g).size + (allOf K).length * D := by
  change (enc ((allOf K).map fun k => (⟨k, g' k⟩ : Σ _, Tree))).size ≤
    (enc ((allOf K).map fun k => (⟨k, g k⟩ : Σ _, Tree))).size + _
  induction allOf K with
  | nil => simp
  | cons k ks ih =>
    have := h k
    have pair (x : Tree) : (enc (⟨k, x⟩ : Σ _, Tree)).size = (enc k).size + x.size + 1 := rfl
    simp only [List.map_cons, size_enc_cons, pair, List.length_cons, Nat.succ_mul]
    omega

/-! ## Coding configurations by trees -/

variable {K : Type} {Γ : K → Type} {Λ σ : Type} {G : Set (Σ k, Γ k)} {M : Λ → Stmt Γ Λ σ} [DecidableEq K]

/-- A coding of the symbols of a finite set `G`. -/
structure Codes (G : Set (Σ k, Γ k)) : Type where
  sym : (Σ k, Γ k) → Tree
  sym_injOn : G.InjOn sym
  finite : G.Finite

variable {C : Codes G}

/-- The tree that codes a stack. -/
def Codes.stack (C : Codes G) (k : K) (l : List (Γ k)) : Tree := .ofList (l.map fun b => C.sym ⟨k, b⟩)

theorem Codes.ptree_update {S : α → ∀ k, List (Γ k)} (hS : ∀ k, PTree e fun a => C.stack k (S a k)) {k : K}
    {l : α → List (Γ k)} (hl : PTree e fun a => C.stack k (l a)) (j : K) :
    PTree e fun a => C.stack j (update (S a) k (l a) j) := by
  by_cases e : j = k
  · subst e; simpa using hl
  · simpa [e] using hS j

variable [Finite σ]

variable (C) in
/-- Executing a statement increases the size of the code of a stack by a bounded amount. -/
theorem Codes.size_stepAux (q : Stmt Γ Λ σ) :
    ∃ D, ∀ v S k, (C.stack k ((stepAux q v S).stk k)).size ≤ (C.stack k (S k)).size + D := by
  have upd {S : ∀ k, List (Γ k)} {k l D} (h : (C.stack k l).size ≤ (C.stack k (S k)).size + D) (j) :
      (C.stack j (update S k l j)).size ≤ (C.stack j (S j)).size + D := by
    by_cases e : j = k
    · subst e; simpa using h
    · simp [e]
  induction q with
  | push k f q ih =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨D', hD'⟩ := Tree.exists_size_le fun v => C.sym ⟨k, f v⟩
    refine ⟨D' + 1 + D, fun v S j => (hD ..).trans ?_⟩
    have := upd (S := S) (l := f v :: S k) (D := D' + 1)
      (by have := hD' v; simp only [stack, List.map_cons, Tree.ofList, Tree.size]; omega) j
    omega
  | peek _ _ _ ih | load _ _ ih => exact ih.imp fun _ h _ _ _ => h _ _ _
  | pop k f q ih =>
    refine ih.imp fun D h v S j => (h ..).trans (Nat.add_le_add_right (upd (D := 0) ?_ j) D)
    cases S k
    exacts [le_rfl, Tree.size_snd_le (.node _ _)]
  | branch f _ _ ih ih' =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨D', hD'⟩ := ih'
    refine ⟨D + D', fun v S j => ?_⟩
    rw [TM2.stepAux]
    cases f v
    exacts [(hD' ..).trans (by omega), (hD ..).trans (by omega)]
  | goto | halt => exact ⟨0, fun _ _ _ => le_rfl⟩

variable [Coded σ]

omit [DecidableEq K] in
/-- A new state determined by the current state and the top of a stack. -/
theorem Codes.ptree_read {k : K} (f : σ → Option (Γ k) → σ) {v : α → σ} {l : α → List (Γ k)}
    (mem : ∀ a, ∀ b ∈ l a, ⟨k, b⟩ ∈ G) (hv : PTime e v) (hl : PTree e fun a => C.stack k (l a)) :
    PTime e fun a => f (v a) (l a).head? := by
  let code (o : Option (Γ k)) : Tree := o.elim .nil fun b => .node (C.sym ⟨k, b⟩) .nil
  have top : PTree e fun a => code (l a).head? :=
    (hl.cond (hl.fst.node (.const .nil)) (.const .nil)).congr fun a => by cases l a <;> rfl
  have fin : (Sigma.mk k ⁻¹' G).Finite := C.finite.preimage sigma_mk_injective.injOn
  refine top.cases (G := insert none (some '' (Sigma.mk k ⁻¹' G))) (g := fun a o => enc (f (v a) o))
    ((fin.image _).insert _) ?_ (fun a => ?_) fun o => hv.table (f · o)
  · rintro _ (rfl | ⟨b, hb, rfl⟩) _ (rfl | ⟨b', hb', rfl⟩) h
    · rfl
    · cases h
    · cases h
    · exact congrArg _ (sigma_mk_injective (C.sym_injOn hb hb' (Tree.node.inj h).1))
  · cases h : (l a).head? with
    | none => exact .inl rfl
    | some b => exact .inr ⟨b, mem a b (List.mem_of_head? h), rfl⟩

variable [Finite K] [Coded K] [Coded Λ]

variable (C) in
/-- A configuration is coded by its label, its state and the table of its stacks. -/
noncomputable def Codes.cfg (c : Cfg Γ Λ σ) : Tree := enc (c.l, c.var, fun k => C.stack k (c.stk k))

omit [DecidableEq K] [Finite σ] in
theorem Codes.size_cfg (c : Cfg Γ Λ σ) :
    (C.cfg c).size = (enc c.l).size + ((enc c.var).size + (enc fun k => C.stack k (c.stk k)).size + 1) + 1 := rfl

omit [DecidableEq K] [Finite σ] in
theorem Codes.ptree_stack {c : α → Cfg Γ Λ σ} (hc : PTree e fun a => C.cfg (c a)) (k : K) :
    PTree e fun a => C.stack k ((c a).stk k) := PTime.app (fun a k => C.stack k ((c a).stk k)) _ hc.snd.snd (.const k)

theorem Codes.ptree_stepAux {q : Stmt Γ Λ σ} (hq : pushed q ⊆ G) {v : α → σ} {S : α → ∀ k, List (Γ k)}
    (mem : ∀ a, StacksIn G (S a)) (hv : PTime e v) (hS : ∀ k, PTree e fun a => C.stack k (S a k)) :
    PTree e fun a => C.cfg (stepAux q (v a) (S a)) := by
  induction q generalizing v S with
  | push k f q ih =>
    exact ih (Set.union_subset_iff.1 hq).2
      (fun a => (mem a).update (List.forall_mem_cons.2 ⟨hq (.inl ⟨v a, rfl⟩), mem a k⟩)) hv
      (ptree_update hS (PTree.node (hv.table fun v => C.sym ⟨k, f v⟩) (hS k)))
  | peek k f q ih => exact ih hq mem (ptree_read f (mem · k) hv (hS k)) hS
  | pop k f q ih =>
    exact ih hq (fun a => (mem a).update fun b hb => mem a k b (List.mem_of_mem_tail hb))
      (ptree_read f (mem · k) hv (hS k)) (ptree_update hS ((hS k).snd.congr fun a => by cases S a k <;> rfl))
  | load f q ih => exact ih hq mem (hv.table f) hS
  | branch f q q' ih ih' =>
    refine (PTime.cond (β := fun _ => Tree) (hv.table f) (ih (Set.union_subset_iff.1 hq).1 mem hv hS)
      (ih' (Set.union_subset_iff.1 hq).2 mem hv hS)).congr fun a => ?_
    rw [TM2.stepAux]
    cases f (v a) <;> rfl
  | goto f => exact (hv.table f).some.pair (hv.pair (.pi_const hS))
  | halt => exact PTime.none.pair (hv.pair (.pi_const hS))

variable [Finite Λ]

variable (C M) in
theorem Codes.size_next : ∃ D, ∀ c, (C.cfg (next M c)).size ≤ (C.cfg c).size + D := by
  choose D hD using fun l => C.size_stepAux (M l)
  obtain ⟨D', hD'⟩ := (Set.finite_range D).bddAbove
  obtain ⟨A, hA⟩ := Tree.exists_size_le (enc : Option Λ → Tree)
  obtain ⟨B, hB⟩ := Tree.exists_size_le (enc : σ → Tree)
  refine ⟨A + B + (allOf K).length * D', ?_⟩
  rintro ⟨_ | l, v, S⟩
  · exact Nat.le_add_right ..
  · have := size_enc_table_le fun k => (hD l v S k).trans (Nat.add_le_add_left (hD' ⟨l, rfl⟩) _)
    have := hA (stepAux (M l) v S).l
    have := hB (stepAux (M l) v S).var
    simp only [next, step, Option.getD_some, size_cfg]
    omega

theorem Codes.ptree_next (hM : ∀ l, pushed (M l) ⊆ G) {c : α → Cfg Γ Λ σ} (mem : ∀ a, StacksIn G (c a).stk)
    (hc : PTree e fun a => C.cfg (c a)) : PTree e fun a => C.cfg (next M (c a)) := by
  refine (PTime.constCases (f := fun l a => C.cfg (Option.elim l (c a) fun l => stepAux (M l) (c a).var (c a).stk))
    (i := fun a => (c a).l) ?_ hc.fst).congr fun a => ?_
  · rintro (_ | l)
    exacts [hc, ptree_stepAux (hM l) mem hc.snd.fst (ptree_stack hc)]
  · obtain ⟨_ | l, v, S⟩ := c a <;> rfl

/-- A run that has halted after a polynomial number of steps. -/
theorem Codes.ptree_run (hM : ∀ l, pushed (M l) ⊆ G) {c : α → Cfg Γ Λ σ} {T : α → ℕ} (mem : ∀ a, StacksIn G (c a).stk)
    (hc : PTree e fun a => C.cfg (c a)) (hT : PBound e T) (halts : ∀ a, ((next M)^[T a] (c a)).l = none) :
    PTree e fun a => C.cfg ((next M)^[T a] (c a)) := by
  obtain ⟨D, hD⟩ := C.size_next M
  let State := {p : Cfg Γ Λ σ × ℕ // StacksIn G p.1.stk ∧ ((next M)^[p.2] p.1).l = none}
  have later (s : State) : (next M)^[s.1.2 - 1] (next M s.1.1) = (next M)^[s.1.2] s.1.1 := by
    obtain ⟨⟨c, _ | j⟩, -, h⟩ := s
    exacts [next_of_halted M c h, rfl]
  refine PTree.while (S := State) (code := fun s => C.cfg s.1.1) (live := fun s => .ofBool s.1.1.l.isSome)
    (val := fun s => C.cfg ((next M)^[s.1.2] s.1.1))
    (next := fun s => ⟨(next M s.1.1, s.1.2 - 1), s.2.1.next hM, later s ▸ s.2.2⟩)
    (Φ := fun s => (C.cfg s.1.1).size + (D + 1) * s.1.2) (x := fun a => ⟨(c a, T a), mem a, halts a⟩) hc
    (hc.size.add ((PBound.const _).mul hT)) (fun _ => Nat.le_add_right ..)
    (PTime.table Option.isSome (x := fun s : State => s.1.1.l) PTree.self.fst)
    (ptree_next hM (fun s => s.1.2.1) .self) (fun s live => ⟨?_, congrArg _ (later s)⟩) (PTree.self.congr ?_)
  · obtain ⟨⟨c, _ | j⟩, mem, h⟩ := s
    · exact absurd (by rw [show c.l = none from h]; rfl) live
    · have := hD c
      simp only [Nat.add_sub_cancel, Nat.mul_succ]
      omega
  · rintro ⟨⟨⟨⟨_ | l, v, S⟩, j⟩, h⟩, dead⟩
    exacts [congrArg _ (iterate_fixed (next_of_halted M _ rfl) j), nomatch dead]

/-- If a Turing machine maps each promised input `x a` to `y a` in polynomial time, then the calculus computes
this map in polynomial time. -/
theorem TM2PolyOn.ptree {x y : α → List Bool} (h : TM2PolyOn x y) :
    PTree (fun a => .ofBits (x a)) fun a => .ofBits (y a) := by
  obtain ⟨⟨tm, inp, out⟩, time, bd, runs⟩ := h
  have := tm.kFin
  have := Finite.of_equiv _ out.symm
  let _ := Coded.ofFinite tm.K
  let _ := Coded.ofFinite tm.Λ
  let _ := Coded.ofFinite tm.σ
  have fin : (symbols tm).Finite := finite_symbols ⟨tm, inp, out⟩
  obtain ⟨sym, inj⟩ := exists_injOn_tree fin
  let C : Codes (symbols tm) := ⟨sym, inj, fin⟩
  have start : PTree (fun a => .ofBits (x a)) fun a => C.cfg (initList tm ((x a).map inp.symm)) := by
    simp only [initList_eq]
    refine (PTime.const _).pair ((PTime.const _).pair (.pi_const
      (Codes.ptree_update (S := fun _ _ => []) (fun _ => .const _) ?_)))
    exact (PTree.self.recode (code' := fun b => C.sym ⟨_, inp.symm b⟩) Tree.ofBool_injective).congr fun _ => by
      simp [Codes.stack, comp_def]
  have length : PBound (fun a => .ofBits (x a)) fun a => (x a).length := (PTime.length (l := x) PTree.self).pbound
  have last (a : α) : (next tm.m)^[time (x a).length] (initList tm ((x a).map inp.symm)) =
      haltList tm ((y a).map out.symm) := iterate_next_eq_haltList tm (runs a).some le_rfl
  have run := Codes.ptree_run (C := C) (pushed_subset_symbols tm)
    (fun x => initList_eq tm _ ▸ StacksIn.update (fun _ => nofun) fun b _ => input_mem_symbols tm b) start
    (length.polyBd bd) fun a => congrArg Cfg.l (last a)
  have output : PTree (fun a => .ofBits (x a)) fun a => C.stack tm.k₁ ((y a).map out.symm) :=
    (Codes.ptree_stack run tm.k₁).congr fun x => by rw [last, haltList_stk]
  exact (output.recode (code' := fun b => .ofBool (out b)) fun b b' h =>
    sigma_mk_injective (inj (output_mem_symbols tm b) (output_mem_symbols tm b') h)).congr fun x => by
      simp [Tree.ofBits, comp_def]

end Complexity
