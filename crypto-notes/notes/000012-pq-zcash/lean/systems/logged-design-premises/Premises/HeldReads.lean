import Join.BlockTests
import Join.SheafBounds
/-! Each finder's win is a pair among strings of bodies held in the main run or in a run on its tapes.
Held: read off a seal (a top), simulated, or sliced from Read's word. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys TapeTheorems.CompiledLine.Main
variable {S : Sys} {M : Main S} {ω : M.X} {tp : M.Tapes} {a : S.Item}
theorem prf_held {x b} (h : M.prf x ω = some (a, b)) : M.Held ω a.rc b := (opn_spec (prf_eq.mp h).1.2.1 (prf_eq.mp h).2).2
theorem dev_reads {B : Bind S} (h : B.DevWin M ω tp a) : ∃ x, ∃ ω' ∈ tp x, ∃ r b r' b' i, M.Held ω r b ∧ M.Held ω' r' b' ∧
    ¬ NoColl (B.g (B.cls a.rc.id)) (B.all a.rc.id (b.τ i) ++ B.all a.rc.id (b'.τ i)) := by
  obtain ⟨x, u, U, -, hv, hf, u', hu, f⟩ := h
  obtain ⟨ω', m, hv'⟩ := (fail_spec _ _ _ _ _ hf).2 u' hu
  obtain ⟨_, b, p, rfl⟩ := val_eq.mp hv
  obtain ⟨_, b', p', rfl⟩ := val_eq.mp hv'
  exact ⟨x, ω', List.mem_of_mem_take m, _, b, _, b', _, prf_held p, prf_held p', found_iff.mp f⟩
theorem table_held {x u p b} : ∀ {l : List M.X}, M.table x u p l = some b → ∃ ω' ∈ l, ∃ r, M.Held ω' r b ∧ p ∈ S.rpos r
  | ω' :: l, h => by
    rw [table] at h; split_ifs at h with c
    · obtain ⟨⟨a, _⟩, q, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨ω', .head _, _, prf_held q, (prf_eq.mp q).1.pos ▸ c.2⟩
    · exact (table_held h).imp fun _ z => ⟨.tail _ z.1, z.2⟩
theorem col_reads (h : M.ColWin ω tp a) : ∃ x, ∃ ω' ∈ tp x, ∃ r b r' b' p, M.Held ω r b ∧ M.Held ω' r' b' ∧ p ∈ S.rpos r ∧ p ∈ S.rpos r' ∧
    Coll S.h (clashH S.h (S.encNode r.id) 0 (S.encLeaf r.id (b'.salt p, b'.col p)) (S.encLeaf r.id (b.salt p, b.col p)) p (b'.path p) (b.path p)) := by
  obtain ⟨x, -, a, b, b', p, q, -, m, t, c⟩ := h
  obtain ⟨ω', m', r', h', p'⟩ := table_held t
  exact ⟨x, ω', List.mem_of_mem_take m', _, b, r', b', p, prf_held q, h', m, p', c⟩
/-- Witnesses are decoded from sure lists of columns that bodies held on the tape open. -/
theorem wide_reads {B : Heads S} {U : Use B M} (h : U.Solved ω tp) : ¬ NoColl U.g (U.brk ω.1 (U.wits ω tp)) ∧ ∀ w ∈ U.wits ω tp,
    ∃ a b ps x, M.Held ω a.rc b ∧ w = dec a b ps ∧ Sure a.rc (b.τ (S.last a.rc.id)) ps ∧
      ∀ y ∈ ps, ∃ ω' ∈ tp x, ∃ r' b', M.Held ω' r' b' ∧ y.1 ∈ S.rpos r' ∧ y.2 = b'.col y.1 := by
  refine ⟨found_iff.mp h.2, fun w m => ?_⟩
  obtain ⟨z, hz, e⟩ := List.mem_filterMap.mp m
  obtain ⟨a, i, f⟩ := Option.bind_eq_some_iff.mp e
  unfold item at i; split_ifs at i with ex
  obtain ⟨ha, k⟩ := ex.choose_spec
  rw [Option.some.inj i] at ha k
  obtain ⟨b, hb, l, -⟩ := h.1.1.2 a ha
  rw [fill, hb, Option.bind_some] at f
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp f
  refine ⟨a, b, _, x, (opn_spec ha hb).2, rfl, (l ((Rec.of_q (Prod.mk.inj k).1).1 ▸ (U.cover _ h.1.1.1 h.1.2 z hz).leaf)).2 x hx,
    List.forall_mem_map.mpr fun y my => ?_⟩
  replace my := List.mem_of_mem_take my
  obtain ⟨v, p, -⟩ := (grow_spec _ _ _ _ _).1 y my
  obtain ⟨a', b', q, -⟩ := val_eq.mp v
  exact ⟨y.1, List.mem_of_mem_take ((grow_sublist _ _ _ _ _).subset (List.mem_map_of_mem my)), _, b', prf_held q,
    (prf_eq.mp q).1.pos ▸ p, by simp [pair, q]⟩
/-- In a game, the selected heads were read off seals, or are d0's; tops are shown by marked blocks. -/
theorem Game.head_reads {F : Fmt S} {is : F.Is} {P : WitnessLedger.Par S.Hash} (Γ : Game is P) (H) : (∀ z ∈ Γ.ledgerGame.use.sel H, ∀ η ∈ z.2,
    (z.1, η) = Γ.d0 ∨ Γ.Seen H z.1 η) ∧ ∀ z ∈ Γ.M.tops H, ∃ b ∈ (Γ.out H).sealed, z ∈ b.shown := by
  refine ⟨fun z hz η m => ?_, fun z hz => List.mem_flatMap.mp (List.mem_filter.mp hz).1⟩
  rcases List.mem_append.mp hz with h | h <;> obtain ⟨i, -, rfl⟩ := List.mem_map.mp h <;> cases m
  show (Γ.pick H i.1.1 i.2).1 = _ ∨ Γ.Seen H (Γ.pick H i.1.1 i.2).1.1 (Γ.pick H i.1.1 i.2).1.2
  unfold Game.pick; split_ifs with h; exacts [.inr h.choose_spec.2, .inl rfl]
namespace Flat
variable {B : Bind S} {U : Flat B M} {H : M.Run} {tp : M.Fork → List M.Run}
theorem table_out {s u p π} : ∀ {l}, U.table s u p l = some π → ∃ H' ∈ l, U.At s H' π ∧ p ∈ S.rpos π.rc
  | a :: l, h => by
    rw [table] at h; split_ifs at h with c
    exacts [⟨a, .head _, pick_mem h, (At.val (pick_mem h)).2 ▸ c.2⟩, (table_out h).imp fun _ z => ⟨.tail _ z.1, z.2⟩]
/-- Both sides of the collision come from groups that are present in octets (sheaves) which the run and a replay output. -/
theorem dev_reads (h : U.Dev H tp) : ∃ s, ∃ H' ∈ tp s, ∃ π π' c i, U.Out H π ∧ U.Out H' π' ∧ c ∈ U.gs π.rc.id π.rc.hd ∧ c ∈ U.gs π'.rc.id π'.rc.hd ∧
    ¬ NoColl (B.g U.k) (B.all π.rc.id ((π.bd c).τ i) ++ B.all π.rc.id ((π'.bd c).τ i)) := by
  obtain ⟨s, π, V, a, f, u, m, c, τ, t, x⟩ := h
  obtain ⟨H', m', v⟩ := (fail_spec _ _ _ _ _ f).2 u m
  obtain ⟨π', a', rfl⟩ := of_val v
  unfold vl at t; split_ifs at t with g <;> cases t
  exact ⟨s, H', List.mem_of_mem_take m', π, π', c, _, a.2.1, a'.2.1, (a.cand a').1 ▸ (a.cand a').2.1 ▸ g, g, found_iff.mp x⟩
theorem col_reads (h : U.Col H tp) : ∃ s, ∃ H' ∈ tp s, ∃ π π' c p, U.Out H π ∧ U.Out H' π' ∧ c ∈ U.gs π.rc.id π.rc.hd ∧ c ∈ U.gs π'.rc.id π'.rc.hd ∧
    p ∈ S.rpos π.rc ∧ p ∈ S.rpos π'.rc ∧ Coll (fun a => U.cut (S.h a)) (clashH S.h (S.encNode π.rc.id) 0
      (S.encLeaf π.rc.id ((π'.bd c).salt p, (π'.bd c).col p)) (S.encLeaf π.rc.id ((π.bd c).salt p, (π.bd c).col p)) p ((π'.bd c).path p) ((π.bd c).path p)) := by
  obtain ⟨π, s, π', c, p, f, t, ⟨g, m⟩, x⟩ := h
  obtain ⟨H', m', a', p'⟩ := table_out t
  exact ⟨s, H', List.mem_of_mem_take m', π, π', c, p, f.1.2.1, a'.2.1, g, (f.1.cand a').1 ▸ (f.1.cand a').2.1 ▸ g, m, p', x⟩
theorem part_reads {π c p y} (g : c ∈ U.gs π.rc.id π.rc.hd) (h : U.part H tp π c p = some y) :
    ∃ s, ∃ H' ∈ tp s, ∃ π', U.Out H' π' ∧ c ∈ U.gs π'.rc.id π'.rc.hd ∧ p ∈ S.rpos π'.rc ∧ y = (π'.bd c).col p := by
  unfold part at h
  cases e : pick (U.First H π) <;> rw [e] at h
  · cases h
  obtain ⟨π', t, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨H', m', a', p'⟩ := table_out t
  have f := (pick_mem e).1.cand a'
  exact ⟨_, H', List.mem_of_mem_take m', π', a'.2.1, f.1 ▸ f.2.1 ▸ g, p', rfl⟩
end Flat
end LoggedLedger
#print axioms LoggedLedger.dev_reads
#print axioms LoggedLedger.col_reads
#print axioms LoggedLedger.wide_reads
#print axioms LoggedLedger.Game.head_reads
#print axioms LoggedLedger.Flat.dev_reads
#print axioms LoggedLedger.Flat.col_reads
#print axioms LoggedLedger.Flat.part_reads
