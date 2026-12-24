import Extraction.AllWitnesses
/-! A main line from a program that keeps G as a table: its tree samples only new queries, and an answer with
g = 0 that was not programmed is on the log. The chained-digest bridge. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems
variable {Qry Ans Gb Out : Type} [Fintype Ans] [Fintype Gb]

/-- An answer is (g, a) with g = none for g = 0. ask samples a new query; program sets its answer; peek reads the table. -/
inductive Prog (Qry Ans Gb Out : Type) where
  | done (o : Out)
  | coin (n : ℕ) (μ : Law (Fin n)) (next : Fin n → Prog Qry Ans Gb Out)
  | ask (q : Qry) (next : Option Gb × Ans → Prog Qry Ans Gb Out)
  | program (q : Qry) (a : Option Gb × Ans) (next : Option Gb × Ans → Prog Qry Ans Gb Out)
  | peek (next : (Qry → Option (Option Gb × Ans)) → Prog Qry Ans Gb Out)

namespace Prog
noncomputable def failed (i : Fin (Fintype.card (Gb × Ans))) : Option Gb × Ans :=
  Prod.map some id ((Fintype.equivFin _).symm i)
/-- The tree of a program from the table tb, with the final table, the programmed queries and the output of each
run. fl q is the law of the answer given g ≠ 0. -/
noncomputable def tree (fl : Qry → Law (Gb × Ans)) : Prog Qry Ans Gb Out → (Qry → Option (Option Gb × Ans)) →
    Σ t : Tree Qry Ans, t.Run → (Qry → Option (Option Gb × Ans)) × Set Qry × Out
  | done o, tb => ⟨.leaf, fun _ => (tb, ∅, o)⟩
  | coin n μ nx, tb => ⟨.coin n μ fun i => (tree fl (nx i) tb).1, fun H => (tree fl (nx H.1) tb).2 H.2⟩
  | ask q nx, tb => (tb q).elim
      (let c := fun a => tree fl (nx a) (Function.update tb q (some a))
       ⟨.sample q (.coin _ ((fl q).map (Fintype.equivFin _)) fun i => (c (failed i)).1) fun a => (c (none, a)).1,
        Sum.elim (fun H => (c (failed H.1)).2 H.2) fun H => (c (none, H.1)).2 H.2⟩)
      fun a => tree fl (nx a) tb
  | program q a nx, tb => (tb q).elim
      (let c := tree fl (nx a) (Function.update tb q (some a))
       ⟨c.1, fun H => ((c.2 H).1, insert q (c.2 H).2.1, (c.2 H).2.2)⟩)
      fun b => tree fl (nx b) tb
  | peek nx, tb => tree fl (nx tb) tb

def Good (tb : Qry → Option (Option Gb × Ans)) (l : List (Qry × Ans)) (fin : Qry → Option (Option Gb × Ans))
    (pr : Set Qry) : Prop :=
  (∀ e ∈ l, tb e.1 = none) ∧ (l.map Prod.fst).Nodup ∧ (∀ q a, tb q = some a → fin q = some a) ∧
    ∀ q a, fin q = some (none, a) → tb q = none → q ∉ pr → (q, a) ∈ l
theorem Good.step {tb : Qry → Option (Option Gb × Ans)} {l fin pr q a} (h0 : tb q = none)
    (h : Good (Function.update tb q (some a)) l fin pr) : (∀ e ∈ l, tb e.1 = none ∧ e.1 ≠ q) ∧ fin q = some a ∧
    (∀ q a, tb q = some a → fin q = some a) ∧ ∀ q' b, q' ≠ q → fin q' = some (none, b) → tb q' = none → q' ∉ pr → (q', b) ∈ l := by
  refine ⟨fun e he => ?_, h.2.2.1 q a (by simp), fun q' b hb => h.2.2.1 q' b ?_,
    fun q' b ne h1 h2 => h.2.2.2 q' b h1 (by rwa [Function.update_of_ne ne])⟩
  · have := h.1 e he
    by_cases c : e.1 = q
    · simp [c] at this
    · exact ⟨by rwa [Function.update_of_ne c] at this, c⟩
  · rwa [Function.update_of_ne (by rintro rfl; simp [h0] at hb)]
def GoodT (tb : Qry → Option (Option Gb × Ans))
    (c : Σ t : Tree Qry Ans, t.Run → (Qry → Option (Option Gb × Ans)) × Set Qry × Out) : Prop :=
  ∀ H, Good tb (c.1.qlog H) (c.2 H).1 (c.2 H).2.1
theorem good (fl : Qry → Law (Gb × Ans)) (p : Prog Qry Ans Gb Out) : ∀ tb, GoodT tb (tree fl p tb) := by
  have qc : ∀ {n μ} {nx : Fin n → Tree Qry Ans} i H, (Tree.coin n μ nx).qlog ⟨i, H⟩ = (nx i).qlog H :=
    fun i H => List.map_map
  have qf : ∀ {q} {f : Tree Qry Ans} {k} H, (Tree.sample q f k).qlog (.inl H) = f.qlog H := fun H => List.map_map
  have qk : ∀ {q f} {k : Ans → Tree Qry Ans} a H, (Tree.sample q f k).qlog (.inr ⟨a, H⟩) = (q, a) :: (k a).qlog H :=
    fun a H => congrArg (List.cons _) List.map_map
  induction p with
  | done o => intro tb H; exact ⟨by simp [tree, Tree.qlog, Tree.log], List.nodup_nil, fun _ _ h => h, fun q a h h' => by
      cases h'.symm.trans h⟩
  | coin n μ nx ih => rintro tb ⟨i, H⟩; exact (congrArg (Good tb · _ _) (qc (nx := fun i => (tree fl (nx i) tb).1) i H)).mpr (ih i tb H)
  | ask q nx ih =>
    intro tb
    show GoodT tb (Option.elim (tb q) _ _)
    cases h : tb q with
    | some a => exact ih a tb
    | none =>
      rintro (⟨i, H⟩ | ⟨a, H⟩)
      · obtain ⟨h1, h2, h3, h4⟩ := (ih _ _ H).step h
        refine (congrArg (Good tb · _ _) ((qf _).trans (qc (nx := fun i =>
          (tree fl (nx (failed i)) (Function.update tb q (some (failed i)))).1) i H))).mpr
          ⟨fun e he => (h1 e he).1, (ih _ _ H).2.1, h3, fun q' b f => h4 q' b ?_ f⟩
        rintro rfl; cases h2.symm.trans f
      · obtain ⟨h1, h2, h3, h4⟩ := (ih _ _ H).step h
        refine (congrArg (Good tb · _ _) (qk (k := fun a =>
          (tree fl (nx (none, a)) (Function.update tb q (some (none, a)))).1) a H)).mpr ⟨List.forall_mem_cons.mpr ⟨h, fun e he => (h1 e he).1⟩,
          List.nodup_cons.mpr ⟨fun m => ?_, (ih _ _ H).2.1⟩, h3, fun q' b f n p => ?_⟩
        · obtain ⟨e, he, ee⟩ := List.mem_map.mp m; exact (h1 e he).2 ee
        · by_cases c : q' = q
          · subst c; cases h2.symm.trans f; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h4 q' b c f n p)
  | program q a nx ih =>
    intro tb
    show GoodT tb (Option.elim (tb q) _ _)
    cases h : tb q with
    | some b => exact ih b tb
    | none =>
      intro H
      obtain ⟨h1, -, h3, h4⟩ := (ih _ _ H).step h
      exact ⟨fun e he => (h1 e he).1, (ih _ _ H).2.1, h3, fun q' b f n p =>
        h4 q' b (fun e => p (Or.inl e)) f n fun m => p (Or.inr m)⟩
  | peek nx ih => intro tb; exact ih tb tb
end Prog

/-- The two facts that Game asks of the tree. Derive accepted: the final table holds the trace with g = 0.
Untouched: no programmed query has the triple (id, x, d_1). -/
theorem machine {S : Sys} (fl : S.Query → Law (Gb × S.Ans)) (p : Prog S.Query S.Ans Gb Out)
    (H : (p.tree fl fun _ => none).1.Run) : (((p.tree fl fun _ => none).1.qlog H).map Prod.fst).Nodup ∧
    ∀ π : S.Proof, (∀ e ∈ π.trace, ((p.tree fl fun _ => none).2 H).1 e.1 = some (none, e.2)) →
      (∀ q ∈ ((p.tree fl fun _ => none).2 H).2.1, ¬ (q.id = π.id ∧ q.x = π.x ∧ q.ds.getLast? = some (π.d 0))) →
      π.trace ⊆ (p.tree fl fun _ => none).1.qlog H := by
  refine ⟨(p.good fl _ H).2.1, fun π h1 h2 e he => (p.good fl _ H).2.2.2 e.1 e.2 (h1 e he) rfl fun m => h2 _ m ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
  refine ⟨Sys.Proof.q_id i, Sys.Proof.q_x i, ?_⟩
  rw [Sys.Proof.q_ds]
  clear * -
  induction i with
  | zero => rfl
  | succ i ih => simp [Sys.Proof.ds, List.getLast?_cons, ih]

section chain
variable {Port Hash Nonce Msg Str : Type} (h : Str → Hash) (enc : (Port × Hash × Nonce) ⊕ (Hash × Msg × Nonce) → Str)
/-- The input of the last call of a chained digest, and all its inputs. -/
def lastIn : Tau Port Hash Nonce Msg → Str
  | .first y rt ν => enc (.inl (y, rt, ν))
  | .next τ m ν => enc (.inr (h (lastIn τ), m, ν))
def allIn : Tau Port Hash Nonce Msg → List Str
  | .first y rt ν => [enc (.inl (y, rt, ν))]
  | .next τ m ν => lastIn h enc (.next τ m ν) :: allIn τ
/-- Chained-digest bridge: two inputs that share the last call give a collision among their calls. -/
theorem chained (inj : Function.Injective enc) (τ : Tau Port Hash Nonce Msg) : ∀ τ', τ ≠ τ' →
    lastIn h enc τ = lastIn h enc τ' → ∃ a ∈ allIn h enc τ, ∃ b ∈ allIn h enc τ', Coll h (a, b) := by
  have m : ∀ τ, lastIn h enc τ ∈ allIn h enc τ := fun τ => by cases τ <;> exact List.mem_cons_self
  induction τ with
  | first y rt ν => intro τ' ne e; cases τ' <;> cases inj e; exact absurd rfl ne
  | next τ a ν ih =>
    intro τ' ne e
    cases τ' with
    | first => cases inj e
    | next τ' a' ν' =>
      obtain ⟨e1, ⟨⟩⟩ := Prod.mk.inj (Sum.inr.inj (inj e))
      by_cases c : lastIn h enc τ = lastIn h enc τ'
      · obtain ⟨x, hx, y, hy, r⟩ := ih τ' (fun e => ne (e ▸ rfl)) c
        exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, r⟩
      · exact ⟨_, List.mem_cons_of_mem _ (m τ), _, List.mem_cons_of_mem _ (m τ'), c, e1⟩
end chain
end TapeTheorems
