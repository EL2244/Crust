import Vrf.Core.Witness.Committee
/-! # The committee: prediction -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins Common.Hop Quantum Vrf.Core.Proof
open scoped ENNReal
theorem Holds.serve_each {Z Q α σ : Type} {V : Z → Type} {R : Q → Type} {g : (z : Z) → V z} {I : σ → Prop}
    {host : (x : Q) → σ → Prog Z V (R x × σ)} {n : ℕ} {p : Fin n → Prog Q R α} {v : Fin n → α}
    (h : ∀ i s, I s → Holds g (fun r => r.1 = v i ∧ I r.2) ((p i).serve host s)) {s} (u : I s) :
    Holds g (fun r => r.1 = v ∧ I r.2) ((Common.each n p).serve host s) := by
  induction n generalizing s with
  | zero => exact .pure ⟨funext fun i => i.elim0, u⟩
  | succ n ih =>
    simp only [each_succ, serve_seq]
    exact (h 0 s u).bind fun a ha => (ih (fun i => h i.succ) ha.2).bind fun w hw =>
      .pure ⟨by rw [ha.1, hw.1]; exact Fin.cons_self_tail v, hw.2⟩
variable {n N : ℕ} {K C Y : Type} [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]
variable {h : Fin N × K → C} {h' : Outs N K C Y}
/-- The keys are these, and the entries in `F` are fresh. -/
def Keeps (pk : Fin n → Fin N → C) (σ : Fin n → (Fin N → K) × (Fin N → K)) (F : Fin n × Fin N → Prop) (t : (users n N K C Y).State) : Prop := t.1 = pk ∧ t.2.1 = σ ∧ ∀ e, F e → System.Fresh t.2.2 e
omit [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] in
theorem ask_at {pk σ F i x} (ne : ¬ F (i, x)) (t) (u : Keeps pk σ F t) :
    Holds (join h h') (fun r => r.1 = some (h' ((pk i, x), (σ i).1 x)) ∧ Keeps pk σ F r.2)
      ((call (R := Two (Answer N K C Y) (users n N K C Y).Reply) (.inr (.output (i, x)))).serve (users n N K C Y).host t) := by
  obtain ⟨rfl, rfl, u⟩ := u
  exact .plain (fun _ => trivial) ⟨rfl, rfl, rfl, fun e f => fresh_output.2 ⟨u e f, fun q => ne (q ▸ f)⟩⟩
variable [AddCommGroup Y] [NeZero n] {may : List (committee n N K C Y).Act → Fin n → Prop}
omit [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] in
theorem last_at {pk σ} (acts) (F : Fin n × Fin N → Prop) (hF : ∀ e, F e → e.1 = silent n N K C Y acts e.2) (k m a) (t) (u : Keeps pk σ F t) :
    Holds (join h h') (fun r => r.1 = (a.take m).map (fun g => let j := silent n N K C Y acts g.1.2
        ((j, g.1.2), g.2 - ∑ i, (if i = j then none else some (h' ((pk i, g.1.2), (σ i).1 g.1.2))).getD 0)) ∧ Keeps pk σ F r.2)
      (((subtracts n N K C Y may m).last a (k, acts)).serve (users n N K C Y).host t) := by
  simp only [subtracts]
  induction a.take m generalizing t with
  | nil => exact .pure ⟨rfl, u⟩
  | cons g l ih =>
    simp only [List.foldr_cons, serve_seq, Common.serve_map]
    refine (Holds.serve_each (I := Keeps pk σ F) (v := fun i => if i = silent n N K C Y acts g.1.2 then none else
      some (h' ((pk i, g.1.2), (σ i).1 g.1.2))) (fun i s v => ?_) u).bind fun r v => (ih _ v.2).map fun w z => ⟨by rw [z.1, v.1]; rfl, z.2⟩
    split
    exacts [.pure ⟨rfl, v⟩, ask_at (fun f => ‹¬ _› (hF _ f)) s v]
theorem subtracts_le (m A) : (Threshold.system (rules n N K C Y may)).chance (rom N K C Y) ((Threshold.system (rules n N K C Y may)).predicts m) A ≤
    (users n N K C Y).chance (rom N K C Y) ((users n N K C Y).predicts m) ((subtracts n N K C Y may m).run A) := by
  refine le_tables fun h h' => ?_
  let Rel (s : (Threshold.system (rules n N K C Y may)).State) (t : ((Fin n → Fin N → C) × List (committee n N K C Y).Act) × (users n N K C Y).State) :=
    t.1 = (s.1, s.2.1.acts) ∧ Keeps s.1 (fun i => ((s.2.1.st i).2, (s.2.1.st i).2))
      (fun e => .corrupt e.1 ∉ s.2.1.acts ∧ .vote e.1 e.2 ∉ s.2.1.acts ∧ ∀ r, ⟨.output (s.1, e.2), r⟩ ∉ s.2.2) t.2 ∧
    (∀ i, (s.2.1.st i).1 = s.1) ∧ s.2.1.bad = {i | .corrupt i ∈ s.2.1.acts} ∧ ∀ a ∈ s.2.1.acts, (a, true) ∈ System.acts s.2.2
  rw [run_run]
  simp only [System.game, Code.run, bind_map_left, Functor.map_map]
  rw [fixed_then, fixed_then]
  refine mean_mono _ fun k _ => le_serve (Rel := Rel) ?_ ?_ (A _)
    ⟨rfl, ⟨rfl, rfl, fun e _ => fresh_users.2 (by simp [System.acts])⟩, fun _ => rfl, by simp, by simp⟩
  · rintro x ⟨_, ⟨st, w, ac, _⟩, l⟩ ⟨_, pk, _, l'⟩ ⟨e₁, ⟨e₂, e₃, u⟩, hk, e₄, ha⟩
    dsimp only at e₁ e₂ e₃ e₄ u hk ha; subst e₁ e₂ e₃ e₄
    rcases x with x | ⟨k, x⟩ | (⟨i, r⟩ | r | ⟨i, x⟩ | i) | p
    · exact ⟨_, _, .plain (fun _ => trivial) rfl, .plain (fun _ => trivial) ⟨rfl, rfl, ⟨rfl, rfl, u⟩, hk, rfl, ha⟩⟩
    · have e : (⟨st, w, ac, {i | .corrupt i ∈ ac}⟩ : (committee n N K C Y).State).Held k ↔ k = pk ∧ ∃ i, .corrupt i ∉ ac := by
        simp [Threshold.State.Held, hk, eq_comm, and_comm]
      by_cases c : k = pk ∧ ∃ i, .corrupt i ∉ ac
      · simp only [nest, subtracts, System.host, if_pos c, if_pos (e.2 c), Common.serve_map, Functor.map_map]
        obtain ⟨rfl, -⟩ := c
        refine ⟨_, _, (Holds.eachAt fun i => eval_at (k i) (st i).2 x).map fun v hv => by rw [total_some hv],
          ?_⟩
        refine (Holds.serve_each (v := fun i => some (h' ((k i, x), (st i).2 x))) (I := Keeps k (fun i => ((st i).2, (st i).2)) fun e => (.corrupt e.1 ∉ ac ∧ .vote e.1 e.2 ∉ ac ∧
            ∀ r, ⟨.output (k, e.2), r⟩ ∉ l) ∧ e.2 ≠ x) (fun i => ask_at fun f => f.2 rfl) ⟨rfl, rfl, fun e f => u e f.1⟩).map fun r v => ?_
        exact ⟨total_some fun i => congrFun v.1 i, rfl, ⟨v.2.1, v.2.2.1, fun e f => v.2.2.2 e
            ⟨⟨f.1, f.2.1, fun r m => f.2.2 r (.tail _ m)⟩, fun q => f.2.2 _ (by rw [q]; exact .head _)⟩⟩, hk, rfl, ha⟩
      · simp only [nest, subtracts, System.host, if_neg c, if_neg (mt e.1 c)]
        exact ⟨_, _, .pure rfl, .pure ⟨rfl, rfl, ⟨rfl, rfl, fun e f => u e ⟨f.1, f.2.1, fun r m => f.2.2 r (.tail _ m)⟩⟩, hk, rfl, ha⟩⟩
    · refine ⟨_, _, .pure rfl, .pure ⟨rfl, rfl, ⟨rfl, by simp, fun e f => u e ⟨fun m => f.1 (.tail _ m), fun m => f.2.1 (.tail _ m),
        fun r m => f.2.2 r (.tail _ m)⟩⟩, by simpa using hk, by simp, fun a m => ?_⟩⟩
      exact (List.mem_cons.1 m).elim (fun e => by subst e; exact .head _) fun m => .tail _ (ha a m)
    · refine ⟨_, _, .pure rfl, .pure ⟨rfl, rfl, ⟨rfl, rfl, fun e f => u e ⟨fun m => f.1 (.tail _ m), fun m => f.2.1 (.tail _ m),
        fun r m => f.2.2 r (.tail _ m)⟩⟩, hk, by simp, fun a m => ?_⟩⟩
      exact (List.mem_cons.1 m).elim (fun e => by subst e; exact .head _) fun m => .tail _ (ha a m)
    · refine ⟨_, _, .pure rfl, .pure ⟨rfl, rfl, ⟨rfl, by simp, fun ⟨i', x'⟩ f => ?_⟩, by simpa using hk, by simp, fun a m => ?_⟩⟩
      · have ne : ¬ (i' = i ∧ x' = x) := by rintro ⟨rfl, rfl⟩; exact f.2.1 (.head _)
        exact fresh_after (u (i', x') ⟨fun m => f.1 (.tail _ m), fun m => f.2.1 (.tail _ m), fun r m => f.2.2 r (.tail _ m)⟩) nofun (by simpa using ne)
      · exact (List.mem_cons.1 m).elim (fun e => by subst e; exact .head _) fun m => .tail _ (ha a m)
    · by_cases c : may ac i
      · simp only [nest, subtracts, System.host, if_pos c]
        refine ⟨_, _, .pure rfl, .pure ⟨by simp [← hk i], rfl, ⟨rfl, rfl, fun ⟨i', x'⟩ f => ?_⟩, hk, by ext; simp, fun a m => ?_⟩⟩
        · have ne : i' ≠ i := by rintro rfl; exact f.1 (.head _)
          exact fresh_after (u (i', x') ⟨fun m => f.1 (.tail _ m), fun m => f.2.1 (.tail _ m), fun r m => f.2.2 r (.tail _ m)⟩) (by simpa using ne) nofun
        · exact (List.mem_cons.1 m).elim (fun e => by subst e; exact .head _) fun m => .tail _ (ha a m)
      · simp only [nest, subtracts, System.host, if_neg c]
        exact ⟨_, _, .pure rfl, .pure ⟨rfl, rfl, ⟨rfl, rfl, fun e f => u e ⟨f.1, f.2.1, fun r m => f.2.2 r (.tail _ m)⟩⟩, hk, rfl,
          fun a m => .tail _ (ha a m)⟩⟩
    · exact p.elim
  · rintro a ⟨_, ⟨st, w, ac, _⟩, l⟩ ⟨_, pk, _, l'⟩ ⟨e₁, ⟨e₂, e₃, u⟩, hk, e₄, ha⟩
    dsimp only at e₁ e₂ e₃ e₄ u hk ha; subst e₁ e₂ e₃ e₄
    refine le_of_holds (Holds.anyOf_imp (P := fun c => System.Fresh l c.1 ∧ c.1.1 = pk ∧ ∑ i, h' ((pk i, c.1.2), (st i).2 c.1.2) = c.2)
      fun c => ?_) ?_
    · dsimp only
      split
      · obtain ⟨i, -, e⟩ := ‹Threshold.State.Held _ _›
        have e : c.1.1 = pk := (Option.some.inj e).symm.trans (hk i)
        refine (sum_eval (may := may) ⟨st, w, ac, {i | .corrupt i ∈ ac}⟩ c.1.1 c.1.2).map fun y hy => ?_
        exact fun w => ⟨w.1, e, by rw [← e]; exact Option.some.inj (hy.symm.trans w.2)⟩
      · exact .pure fun w => nomatch w.2
    · rintro ⟨⟨⟨k, x⟩, y⟩, m, f, ek, e⟩
      dsimp only at ek e; subst ek
      have ex : ∃ j, .corrupt j ∉ ac ∧ .vote j x ∉ ac := by
        by_contra! all
        refine f.1 ⟨_, List.suffix_rfl, le_of_eq ?_⟩
        rw [Set.eq_univ_of_forall (s := _ ∪ _) fun j => ?_]; · simp
        by_cases c : .corrupt j ∈ ac
        exacts [.inl (ha _ c), .inr ⟨x, ha _ (all j c), .inl rfl⟩]
      have sp := epsilon_spec ex
      refine (last_at ac (fun e => e.1 = silent n N K C Y ac e.2 ∧ System.Fresh l' e) (fun _ f => f.1) _ _ a _ ⟨rfl, rfl, fun _ f => f.2⟩).bind
        fun r ⟨v, v₁, v₂, v₃⟩ => ?_
      rw [System.predicts, v, List.take_of_length_le (by simp), v₁, v₂]
      refine Holds.anyOf_of (List.mem_map_of_mem m) ((eval_at _ _ _).map fun z hz => ⟨v₃ _ ⟨rfl, u _ ⟨sp.1, sp.2, f.2⟩⟩, hz.trans (congrArg some ?_)⟩)
      dsimp only
      rw [← e, eq_sub_iff_add_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (silent n N K C Y ac x)),
        ← Finset.add_sum_erase _ (fun i => h' _) (Finset.mem_univ (silent n N K C Y ac x)), if_pos rfl, Option.getD_none, zero_add]
      exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]; rfl)
theorem hidden : Hidden n N K C Y may := by
  refine ⟨subtracts_le, fun m q d h M A hA hM => (subtracts_le m _).trans
    (many_via (subtracts n N K C Y may m) (fun _ _ => rfl) (fun _ => trivial) ?_ (fun a s => ?_) A hA hM)⟩
  · have p : 1 ≤ n := Nat.pos_of_neZero n
    rintro (e | (⟨i, r⟩ | r | ⟨i, x⟩ | i) | p) s
    · exact Hop.calls_ite (Many.calls_fmap _ (calls_mono (Hop.calls_each (n := 1) fun x => ⟨le_rfl, fun _ => trivial⟩) (mul_one _).le)) trivial
    exacts [trivial, trivial, calls_map_call _ _ p, Hop.calls_ite (calls_map_call _ _ p) trivial, p.elim]
  · refine calls_mono (a := (a.take m).length * n) ?_ (Nat.mul_le_mul_right _ (List.length_take_le _ _))
    simp only [subtracts]
    induction a.take m with
    | nil => trivial
    | cons g l ih =>
      exact Hop.calls_le (Hop.calls_each (n := 1) fun x => Hop.calls_ite trivial ⟨le_rfl, fun _ => trivial⟩) (fun _ => Many.calls_fmap _ ih)
        (by rw [List.length_cons, Nat.succ_mul, mul_one, add_comm])
end Vrf.Core.Table
