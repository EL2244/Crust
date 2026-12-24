import Proofs.LiveNames
/-! The cut, trees as node lists, and the way from Tot to Then. -/
namespace PrimeDesign
variable {α β : Type} {E : Env} {C : Ev → Prop} {c : Cfg} {Hi : Hist}
theorem cap_spec : ∀ (p : Pg α) (n : Nat), (∀ x, .call x ∈ (p.log E).take n → .call x ∈ (cap p n).log E) ∧ Cost E (cap p n) n ∧
    (∀ a, (cap p n).run E = some a → p.run E = some a ∧ Cost E p n) ∧ (Cost E p n → ∀ a, p.run E = some a → (cap p n).run E = some a)
  | .done a, n => by simp [cap, Pg.log, Pg.run, Cost]
  | .fail, n => by simp [cap, Pg.log, Pg.run, Cost]
  | .ask u k, 0 => by simp [cap, Pg.log, Pg.run, Cost]
  | .say l r k, 0 => by simp [cap, Pg.log, Pg.run, Cost]
  | .sig a y m g k, 0 => by simp only [cap, Pg.log, Pg.run, Cost]; split <;> simp
  | .ask u k, n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := cap_spec (k (E.H u)) n
    simp only [cap, Pg.log, Pg.run, Cost, List.take_succ_cons, List.mem_cons, List.length_cons, Nat.add_le_add_iff_right] at *
    exact ⟨fun x hx => hx.imp id (h1 x), h2, h3, h4⟩
  | .say l r k, n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := cap_spec k n
    simp only [cap, Pg.log, Pg.run, Cost, List.take_succ_cons, List.mem_cons, List.length_cons, Nat.add_le_add_iff_right] at *
    exact ⟨fun x hx => hx.imp id (h1 x), h2, h3, h4⟩
  | .sig a y m g k, n + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := cap_spec k n
    simp only [cap, Pg.log, Pg.run, Cost] at *
    split
    · simp only [List.take_succ_cons, List.mem_cons, List.length_cons, Nat.add_le_add_iff_right]
      exact ⟨fun x hx => hx.imp id (h1 x), h2, h3, h4⟩
    · simp
/-- The events allowed by a log: its calls, all signature events, true product tests. -/
def CL (X : List Ev) : Ev → Prop | .call x => .call x ∈ X | .sig .. => True | .same l r => l.Perm r
def Comm : Prop := ∀ a b l r, List.Perm l r → prod a b l = prod a b r
theorem fine_of (hm : Comm) {X : List Ev} (h1 : ¬ Pair E X) : Fine E (CL X) where
  inj x y hx hy e := Classical.byContradiction fun n => h1 ⟨x, hx, .inr ⟨y, hy, n, e⟩⟩
  perm _ _ h := h
  nz x hx e := h1 ⟨x, hx, .inl e⟩
  sg _ _ _ := trivial
  sm _ _ h := h
  comm := hm
theorem ok_of {X : List Ev} {p : Pg α} {a : α} (h1 : p.run E = some a) (h2 : Quiet E p) (h3 : p.log E ⊆ X) : Ok E (CL X) p a :=
  ⟨h1, fun e he => by cases e with | call x => exact h3 he | sig => trivial | same l r => exact absurd he (h2 l r)⟩
/-- A host is K cut at N, then f; if f costs at most N more than p's log and K is total, with f succeeding, on fine logs, Then holds at any n with 2 * N ≤ n. -/
theorem then_of (hm : Comm) {L : List Ev} {p : Pg Unit} {K : Pg α} {f : α → Pg Unit} {N n : Nat} (hn : 2 * N ≤ n)
    (h1 : p.run E = some () → ∀ y, K.run E = some y → Cost E K N → Cost E (f y) ((p.log E).length + N))
    (h2 : p.run E = some () → ∀ X, Fine E (CL X) → L ⊆ X → p.log E ⊆ X → Tot E (CL X) K (fun y => (f y).run E = some ()) N) :
    Then E L p (cap K N >>= f) n := fun hp => by
  obtain ⟨c1, c2, c3, c4⟩ := cap_spec (E := E) K N
  refine ⟨Nat.le_trans (c2.bind fun y hy => h1 hp y (c3 y hy).1 (c3 y hy).2) (by omega), Classical.or_iff_not_imp_right.mpr fun np => ?_⟩
  obtain ⟨y, h3, h4, h5⟩ := h2 hp _ (fine_of hm np) (fun _ h => by simp [h]) (fun _ h => by simp [h]) fun x hx =>
    List.mem_append_right _ (by show _ ∈ (Pg.bind _ _).log E; rw [log_bind]; exact List.mem_append_left _ (c1 x hx))
  rw [run_ok (c4 h4 y h3.1)]; exact h5
def evalFrom (c : Cfg) (obs : List (Obj Hi)) (D : Dag Hi) : Pg (List (Obj Hi)) :=
  D.foldlM (fun obs n => do pure (obs ++ [← step c n.1 (← child obs n.2.1) (← child obs n.2.2)])) obs
theorem eval_app (D D' : Dag Hi) : eval c (D ++ D') = eval c D >>= fun obs => evalFrom c obs D' := List.foldlM_append ..
theorem from_app (obs) (D D' : Dag Hi) : evalFrom c obs (D ++ D') = evalFrom c obs D >>= fun obs => evalFrom c obs D' := List.foldlM_append ..
theorem run_some {p : Pg α} {f : α → Pg β} {b : β} (h1 : (p >>= f).run E = some b) : ∃ a, p.run E = some a ∧ (f a).run E = some b := by
  change (p.bind f).run E = _ at h1; rw [run_bind] at h1; exact Option.bind_eq_some_iff.mp h1
theorem flat_ok {ob : Nat → Option (Obj Hi)} : ∀ (t : Tr Hi) (obs : List (Obj Hi)) (o), (∀ i x, ob i = some x → obs[i]? = some x) → (t.ev c ob).run E = some o →
    ∃ ext, (evalFrom c obs (t.flat obs.length).1).run E = some (obs ++ ext) ∧ ext.length = (t.flat obs.length).1.length ∧
      (evalFrom c obs (t.flat obs.length).1).log E = (t.ev c ob).log E ∧ (∀ more, child (obs ++ ext ++ more) (t.flat obs.length).2 = pure o) ∧ ∀ z ∈ o, z ∈ obs ++ ext
  | .nil, obs, o, _, h1 => by cases h1; exact ⟨[], by simp [Tr.flat, evalFrom, Pure.pure, Pg.run], rfl, rfl, fun _ => rfl, nofun⟩
  | .old i, obs, o, hs, h1 => by
    cases hx : ob i with
    | none => simp [Tr.ev, hx, get, Bind.bind, Pg.bind, Pg.run] at h1
    | some x =>
      have h2 := hs i x hx
      simp only [Tr.ev, hx] at h1 ⊢; cases h1
      refine ⟨[], by simp [Tr.flat, evalFrom, Pure.pure, Pg.run], rfl, rfl, fun more => ?_, fun z hz => ?_⟩
      · simp only [Tr.flat, child, List.append_nil]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1, h2]; rfl
      · cases hz; simpa using List.mem_of_getElem? h2
  | .node w l r, obs, o, hs, h1 => by
    obtain ⟨x, hx, h2⟩ := run_some h1
    obtain ⟨y, hy, h2⟩ := run_some h2
    obtain ⟨z, hz, h2⟩ := run_some h2
    cases h2
    obtain ⟨e1, a1, a2, a3, a4, _⟩ := flat_ok l obs x hs hx
    obtain ⟨e2, b1, b2, b3, b4, _⟩ := flat_ok r (obs ++ e1) y (fun i x h => by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp (hs i x h)).1]; exact hs i x h) hy
    rw [List.length_append, a2] at b1 b2 b3 b4
    have b4 := b4 []
    rw [List.append_nil] at b4
    have e : evalFrom c (obs ++ e1 ++ e2) [(w, (l.flat obs.length).2, (r.flat (obs.length + (l.flat obs.length).1.length)).2)] =
        step c w x y >>= fun z => pure (obs ++ e1 ++ e2 ++ [z]) := by
      simp only [evalFrom, List.foldlM_cons, List.foldlM_nil, a4, b4, pure_bind, bind_pure]
    refine ⟨e1 ++ e2 ++ [z], ?_, by simp [Tr.flat, a2, b2], ?_, fun more => ?_, fun z hz => by cases hz; simp⟩
    · simp only [Tr.flat, from_app, bind_assoc]; rw [run_ok a1, run_ok b1, e, run_ok hz]; simp [Pure.pure, Pg.run]
    · simp only [Tr.flat, from_app, bind_assoc, Tr.ev]
      rw [log_ok a1, log_ok b1, e, log_ok hz, log_ok hx, log_ok hy, log_ok hz, a3, b3]; rfl
    · simp only [Tr.flat, child]; rw [← b2, ← a2]
      rw [show obs ++ (e1 ++ e2 ++ [z]) ++ more = (obs ++ e1 ++ e2) ++ z :: more by simp, List.getElem?_append_right (by simp; omega)]
      rw [show obs.length + e1.length + e2.length - (obs ++ e1 ++ e2).length = 0 by simp; omega]; rfl
end PrimeDesign
