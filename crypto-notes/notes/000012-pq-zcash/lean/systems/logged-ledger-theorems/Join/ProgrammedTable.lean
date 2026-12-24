import Join.JointBinding
/-! The main line from a program that keeps G as a table, with programmed answers on the log. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys
section
variable {Q Md Ans Gb Out : Type} [Fintype Ans] [Fintype Gb]
/-- Any probabilistic program. An answer is (g, a), with g = none for zero bits. A query carries a mode (sample, or
program), which matters only if the query is new. peek tells whether a query was asked. -/
inductive Prog (Q Md Ans Gb Out : Type) where
  | done (o : Out)
  | coin (n : ℕ) (μ : Law (Fin n)) (next : Fin n → Prog Q Md Ans Gb Out)
  | ask (q : Q × Md) (next : Option Gb × Ans → Prog Q Md Ans Gb Out)
  | peek (q : Q) (next : Bool → Prog Q Md Ans Gb Out)
abbrev Table (Q Ans Gb : Type) := Q → Option (Option Gb × Ans)
namespace Prog
noncomputable def failed (i : Fin (Fintype.card (Gb × Ans))) : Option Gb × Ans :=
  Prod.map some id ((Fintype.equivFin _).symm i)
/-- The tree from the table tb, with the last table and the output of each run. fl q is the law given g ≠ 0. -/
noncomputable def tree (fl : Q × Md → Law (Gb × Ans)) : Prog Q Md Ans Gb Out → Table Q Ans Gb →
    Σ t : Tree (Q × Md) Ans, t.Run → Table Q Ans Gb × Out
  | done o, tb => ⟨.leaf, fun _ => (tb, o)⟩
  | coin n μ nx, tb => ⟨.coin n μ fun i => (tree fl (nx i) tb).1, fun H => (tree fl (nx H.1) tb).2 H.2⟩
  | ask q nx, tb => (tb q.1).elim
      (let c := fun a => tree fl (nx a) (Function.update tb q.1 (some a))
       ⟨.sample q (.coin _ ((fl q).map (Fintype.equivFin _)) fun i => (c (failed i)).1) fun a => (c (none, a)).1,
        Sum.elim (fun H => (c (failed H.1)).2 H.2) fun H => (c (none, H.1)).2 H.2⟩)
      fun a => tree fl (nx a) tb
  | peek q nx, tb => tree fl (nx (tb q).isSome) tb
/-- At most n queries on any path, all meeting P. -/
def Asks (P : Q × Md → Prop) : Prog Q Md Ans Gb Out → ℕ → Prop
  | done _, _ => True
  | coin _ _ nx, n => ∀ i, Asks P (nx i) n
  | ask q nx, n => P q ∧ 0 < n ∧ ∀ a, Asks P (nx a) (n - 1)
  | peek _ nx, n => ∀ b, Asks P (nx b) n

def Good (tb : Table Q Ans Gb) (l : List ((Q × Md) × Ans)) (fin : Table Q Ans Gb) : Prop :=
  (∀ e ∈ l, tb e.1.1 = none) ∧ (l.map (·.1.1)).Nodup ∧ (∀ q a, tb q = some a → fin q = some a) ∧
    ∀ q a, fin q = some (none, a) → tb q = none → ∃ m, ((q, m), a) ∈ l
theorem Good.step {tb : Table Q Ans Gb} {l : List ((Q × Md) × Ans)} {fin q a} (h0 : tb q = none)
    (h : Good (Function.update tb q (some a)) l fin) : (∀ e ∈ l, tb e.1.1 = none ∧ e.1.1 ≠ q) ∧ fin q = some a ∧
    (∀ q a, tb q = some a → fin q = some a) ∧ ∀ q' b, q' ≠ q → fin q' = some (none, b) → tb q' = none → ∃ m, ((q', m), b) ∈ l := by
  refine ⟨fun e he => ?_, h.2.2.1 q a (by simp), fun q' b hb => h.2.2.1 q' b ?_,
    fun q' b ne h1 h2 => h.2.2.2 q' b h1 (by rwa [Function.update_of_ne ne])⟩
  · have := h.1 e he
    by_cases c : e.1.1 = q
    · simp [c] at this
    · exact ⟨by rwa [Function.update_of_ne c] at this, c⟩
  · rwa [Function.update_of_ne (by rintro rfl; simp [h0] at hb)]
def GoodT (p : Prog Q Md Ans Gb Out) (tb : Table Q Ans Gb) (c : Σ t : Tree (Q × Md) Ans, t.Run → Table Q Ans Gb × Out) : Prop :=
  ∀ H, Good tb (c.1.qlog H) (c.2 H).1 ∧ ∀ P n, p.Asks P n → c.1.nq H ≤ n ∧ ∀ e ∈ c.1.qlog H, P e.1
theorem good (fl : Q × Md → Law (Gb × Ans)) (p : Prog Q Md Ans Gb Out) : ∀ tb, GoodT p tb (tree fl p tb) := by
  have qc : ∀ {n μ} {nx : Fin n → Tree (Q × Md) Ans} i H, (Tree.coin n μ nx).qlog ⟨i, H⟩ = (nx i).qlog H :=
    fun i H => List.map_map
  have qf : ∀ {q} {f : Tree (Q × Md) Ans} {k} H, (Tree.sample q f k).qlog (.inl H) = f.qlog H := fun H => List.map_map
  have qk : ∀ {q f} {k : Ans → Tree (Q × Md) Ans} a H, (Tree.sample q f k).qlog (.inr ⟨a, H⟩) = (q, a) :: (k a).qlog H :=
    fun a H => congrArg (List.cons _) List.map_map
  induction p with
  | done o => intro tb H; exact ⟨⟨by simp [tree, Tree.qlog, Tree.log], List.nodup_nil, fun _ _ h => h, fun q a h h' => by
      cases h'.symm.trans h⟩, fun _ _ _ => ⟨Nat.zero_le _, by simp [tree, Tree.qlog, Tree.log]⟩⟩
  | peek q nx ih => exact fun tb H => ⟨(ih _ tb H).1, fun P n x => (ih _ tb H).2 P n (x _)⟩
  | coin n μ nx ih =>
    rintro tb ⟨i, H⟩
    have e := qc (μ := μ) (nx := fun i => (tree fl (nx i) tb).1) i H
    exact ⟨(congrArg (Good tb · _) e).mpr (ih i tb H).1, fun P n h => ⟨((ih i tb H).2 P n (h i)).1, fun x hx =>
      ((ih i tb H).2 P n (h i)).2 x ((congrArg (x ∈ ·) e).mp hx)⟩⟩
  | ask q nx ih =>
    intro tb
    show GoodT _ tb (Option.elim (tb q.1) _ _)
    cases h : tb q.1 with
    | some a => exact fun H => ⟨(ih a tb H).1, fun P n x => ((ih a tb H).2 P _ (x.2.2 a)).imp_left (·.trans (Nat.sub_le _ _))⟩
    | none =>
      rintro (⟨i, H⟩ | ⟨a, H⟩)
      · obtain ⟨h1, h2, h3, h4⟩ := (ih _ _ H).1.step h
        have e := (qf (q := q) (k := fun a => (tree fl (nx (none, a)) (Function.update tb q.1 (some (none, a)))).1) _).trans
          (qc (μ := (fl q).map (Fintype.equivFin _)) (nx := fun i =>
          (tree fl (nx (failed i)) (Function.update tb q.1 (some (failed i)))).1) i H)
        refine ⟨(congrArg (Good tb · _) e).mpr ⟨fun e he => (h1 e he).1, (ih _ _ H).1.2.1, h3, fun q' b f => h4 q' b ?_ f⟩,
          fun P n x => ⟨Nat.add_le_of_le_sub x.2.1 ((ih _ _ H).2 P _ (x.2.2 _)).1, fun y hy =>
            ((ih _ _ H).2 P _ (x.2.2 _)).2 y ((congrArg (y ∈ ·) e).mp hy)⟩⟩
        rintro rfl; cases h2.symm.trans f
      · obtain ⟨h1, h2, h3, h4⟩ := (ih _ _ H).1.step h
        have e := qk (q := q) (f := .coin _ ((fl q).map (Fintype.equivFin _)) fun i =>
          (tree fl (nx (failed i)) (Function.update tb q.1 (some (failed i)))).1)
          (k := fun a => (tree fl (nx (none, a)) (Function.update tb q.1 (some (none, a)))).1) a H
        refine ⟨(congrArg (Good tb · _) e).mpr ⟨List.forall_mem_cons.mpr ⟨h, fun e he => (h1 e he).1⟩,
          List.nodup_cons.mpr ⟨fun m => ?_, (ih _ _ H).1.2.1⟩, h3, fun q' b f n => ?_⟩,
          fun P n x => ⟨Nat.add_le_of_le_sub x.2.1 ((ih _ _ H).2 P _ (x.2.2 _)).1, fun y hy =>
            (List.mem_cons.mp ((congrArg (y ∈ ·) e).mp hy)).elim (fun z => z ▸ x.1) (((ih _ _ H).2 P _ (x.2.2 _)).2 y)⟩⟩
        · obtain ⟨e, he, ee⟩ := List.mem_map.mp m; exact (h1 e he).2 ee
        · by_cases c : q' = q.1
          · subst c; cases h2.symm.trans f; exact ⟨_, List.mem_cons_self⟩
          · exact (h4 q' b c f n).imp fun _ => List.mem_cons_of_mem _
end Prog
end

variable {S : Sys}
theorem acc_mono {L L' : List (S.Ask × S.Ans)} (h : ∀ q m a, ((q, m), a) ∈ L → ∃ m', ((q, m'), a) ∈ L') (o : S.Occ) :
    Acc L o → Acc L' o := by
  induction o with
  | mk rc cnt kid ih =>
    rintro ⟨⟨⟨a0, a1⟩, a2, a3, a4⟩, k⟩
    refine ⟨⟨⟨a0, fun i hi => (a1 i hi).elim fun _ => h _ _ _⟩, a2, a3, fun c R e => ⟨(a4 c R e).1, fun n => ?_⟩⟩,
      fun c j => ih c j (k c j)⟩
    obtain ⟨b1, ⟨m, ρ, b2⟩, b3⟩ := (a4 c R e).2 n
    exact ⟨b1, (h _ _ _ b2).imp fun _ x => ⟨ρ, x⟩, b3⟩
/-- V accepts the tree o on answers with zero bits that it reads from the table. -/
def AccT {Gb : Type} (tb : Table S.Qry S.Ans Gb) (o : S.Occ) : Prop :=
  ∃ L : List (S.Ask × S.Ans), (∀ e ∈ L, tb e.1.1 = some (none, e.2)) ∧ Acc L o

/-- Only leaf queries are programmed, and q_i only if lk_(i-1) was. -/
def Programs (L : List (S.Ask × S.Ans)) : Prop := ∀ q ρ a, ((q, some ρ), a) ∈ L → ∃ id i prev d cl, q = .step id i prev d cl ∧
  S.leaf id ∧ ∀ lk, prev = .inr lk → ∃ q' ρ' ρ'', ((q', some ρ'), lk, ρ'') ∈ L
theorem never_programs {Gb Out : Type} [Fintype Gb] (fl) {p : Prog S.Qry (Option S.Chal) S.Ans Gb Out} {Q}
    (h : p.Asks (·.2 = none) Q) (H) : Programs ((p.tree fl fun _ => none).1.qlog H) := fun _ _ _ m => by
  cases ((p.good fl _ H).2 _ _ h).2 _ m
/-- A program that runs all parties, V and the seals' readers. shown lists trees with the bodies shown or read for their
tops; Rd is the rest of what the readers must return. -/
structure Run (S : Sys) where
  (Gb Out : Type)
  [finGb : Fintype Gb]
  fl : S.Ask → Law (Gb × S.Ans)
  p : Prog S.Qry (Option S.Chal) S.Ans Gb Out
  Q : ℕ
  asks : p.Asks (fun _ => True) Q
  prog : ∀ H, Programs ((p.tree fl fun _ => none).1.qlog H)
  shown : Out → List (S.Occ × S.Body)
  Rd : Table S.Qry S.Ans Gb → Out → Prop
attribute [instance] Run.finGb
namespace Run
variable (R : Run S)
noncomputable def t : Tree S.Ask S.Ans := (R.p.tree R.fl fun _ => none).1
noncomputable def tab (H : R.t.Run) : Table S.Qry S.Ans R.Gb := ((R.p.tree R.fl fun _ => none).2 H).1
noncomputable def out (H : R.t.Run) : R.Out := ((R.p.tree R.fl fun _ => none).2 H).2
noncomputable def tops (H : R.t.Run) : List (S.Occ × S.Body) := (R.shown (R.out H)).filter fun z => AccT (R.tab H) z.1
noncomputable def flds (s : R.t.Fork) : Finset S.Link :=
  {k | S.Field k (R.t.qry s).1 ∨ ∃ e ∈ R.t.past s, S.Field k (R.t.qry e.1).1}
def Read (H : R.t.Run) : Prop := (∀ z ∈ R.tops H, S.Check z.1.rc z.2) ∧ R.Rd (R.tab H) (R.out H)
def Needed (H : R.t.Run) (a : S.Item) : Prop := (¬ Clash R.t R.flds H ∧ R.Read H) ∧ Placed (R.tops H) a.o a.par ∧
  S.Fresh (R.t.qlog H) a.rc ∧ a.o.content a.c ≠ none
theorem rule (H) : type_of% (need_exists R.t H (R.Needed H) fun _ h => h.2.2.1) := need_exists _ H _ fun _ h => h.2.2.1
theorem budget (H) : R.t.nq H ≤ R.Q := ((R.p.good R.fl _ H).2 _ _ R.asks).1
noncomputable def main : Main S where
  t := R.t
  fresh H := (R.p.good R.fl _ H).1.2.1
  prog := R.prog
  flds := R.flds
  flds_own s k h := mem_filter.mpr ⟨mem_univ _, .inl h⟩
  flds_mono s e he k hk := mem_filter.mpr ⟨mem_univ _, .inr ((mem_filter.mp hk).2.elim (fun h => ⟨e, he, h⟩)
    fun ⟨x, hx, h⟩ => ⟨x, Toy.past_trans _ s e he hx, h⟩)⟩
  tops := R.tops
  sims _ := []
  Read := R.Read
  accepted H _ _ h := (acc_placed _ (fun z hz => by
    obtain ⟨L, a, b⟩ := of_decide_eq_true (List.mem_filter.mp hz).2
    exact acc_mono (fun q m x hx => (R.p.good R.fl _ H).1.2.2.2 q x (a _ hx) rfl) _ b) h).2
  top_ok H h := h.1
  sim_ok _ _ h := by cases h
  Need H := (R.rule H).choose
  need_ok H := (R.rule H).choose_spec.1
  need_one H := (R.rule H).choose_spec.2.1
  need_all H nc rd o p c pl fr lv := (R.rule H).choose_spec.2.2 ⟨o, c, p⟩ ⟨⟨nc, rd⟩, pl, fr, lv⟩
/-- An occurrence is fresh if the program never programs a query of its type. -/
theorem fresh {H o p n} (h : Placed (R.tops H) o p)
    (np : R.p.Asks (fun q => ∀ i x d cl, q.1 = .step o.rc.id i x d cl → q.2 = none) n) : S.Fresh (R.main.L H) o.rc := by
  obtain ⟨m, x⟩ := (R.main.accepted H o p h).1.2 0 (Nat.zero_le _)
  obtain rfl : m = none := ((R.p.good R.fl _ H).2 _ _ np).2 _ x _ _ _ _ rfl
  exact ⟨_, x⟩
end Run
end LoggedLedger
