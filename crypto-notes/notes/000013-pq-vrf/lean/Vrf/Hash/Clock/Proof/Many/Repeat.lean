import Vrf.Hash.Clock.Proof.Many.Ideal
/-! Repeated digits, for many owners. -/
noncomputable section
namespace Vrf.Hash.Clock.Crowd
open Classical Common Common.Ahead Function Shape Vrf.Ahead
open scoped ENNReal
variable {s : Shape} {Msg α O P : Type} {L : Place O s Msg P}
variable {y : Vals O s} {D D' : Grid O s Msg} {a : All O s Msg} {T : P ⊕ O × Name s → Node}

theorem cell_keep {D : Rows s Msg} {u : Abs s Msg} {i k b} (x) (h : u.cell i k = some b) : (u.step D x).cell i k = some b := by
  cases m : u.mark k with
  | some b => exact (Abs.cell_some (Abs.mark_keep m)).trans ((Abs.cell_some m).symm.trans h)
  | none =>
    have st : u.stolen := by by_contra n; simp [Abs.cell, m, n] at h
    rw [← h]
    cases x <;> simp [Abs.step, Abs.cell, st, Abs.Shut]
theorem cell_new {D : Rows s Msg} {u : Abs s Msg} {i k} (x) (h : u.cell i k = none) :
    (u.step D x).cell i k = none ∨ (u.step D x).cell i k = some (u.next i (.send x)) := by
  obtain ⟨m, n⟩ := Abs.cell_none.1 h
  obtain a | ⟨b, rfl, a⟩ := Abs.mark_new (D := D) (x := x) m
  · by_cases st : x = .steal
    · subst st; exact .inr (by simp [Abs.step, Abs.cell, m, Abs.next])
    · exact .inl (Abs.cell_none.2 ⟨a, fun j => (Abs.step_stolen.1 j).elim n st⟩)
  · exact .inr (Abs.cell_some a)
theorem send_rows {x} (h : ∀ u m, x = .one u (.sign m) → ¬ (a.1 u).Shut → ∀ o ∈ ((a.1 u).tries (curry D u) m).2.2,
    D' (u, (a.1 u).key o) ((a.1 u).ix m ((a.1 u).key o)) = D (u, (a.1 u).key o) ((a.1 u).ix m ((a.1 u).key o))) :
    send y D' x a = send y D x a := by
  cases x with
  | keys => rfl
  | one u x =>
    exact congrArg (fun r : x.Reply × Abs s Msg => (r.1, update a.1 u r.2, u))
      (Abs.send_congr (y := curry y u) (D := curry D u) (D' := curry D' u) fun c m j => h u m (congrArg _ j) c)
theorem read_rows {p} (h : ∀ k i, (a.1 k.1).mark k.2 = some i → D k i = D' k i)
    (h' : ∀ v : Cell O s Msg, Seen D a (v.1.1, .clock v.1.2 v.2.1.1) → DPT L y v = p → D v.1 v.2.1 v.2.2 = D' v.1 v.2.1 v.2.2) :
    read L y D T a false p = read L y D' T a false p := by
  have e : ∀ u, (a.1 u).Seen (curry D u) = (a.1 u).Seen (curry D' u) := fun u => funext fun z => by
    cases z with
    | chain => exact propext (or_congr_right (exists_congr fun a => and_congr_right fun k => by rw [curry, curry, h (u, _) _ k]))
    | _ => rfl
  refine look_congr (fun z => by simp only [Abs.Open, e]) (fun _ _ _ => rfl)
    (look_congr (fun v => by simp only [Seen, e]) (fun v a b => h' v (by simpa using a) (Sum.inl.inj b)) rfl)
def cell (i : Ix s Msg) (a : All O s Msg) (k : O × s.Key) : Option (Ix s Msg) := (a.1 k.1).cell i k.2
def next (i : Ix s Msg) (a : All O s Msg) : Hide.Call (Tell s Msg O) P → Ix s Msg
  | .send (.one u x) => (a.1 u).next i (.send x)
  | _ => i
def cur : (Cell O s Msg → Node) ≃ Grid O s Msg := ⟨fun f k i c => f (k, i, c), fun D v => D v.1 v.2.1 v.2.2, fun _ => rfl, fun _ => rfl⟩
def pre (i : Ix s Msg) (D : Grid O s Msg) (r : O × s.Key → Fin s.tries → Node) (a : All O s Msg) (j : Ix s Msg) : Grid O s Msg :=
  fun k => update (D k) ((cell i a k).getD j) (r k)
def Again (D : Grid O s Msg) (a : All O s Msg) : Prop := (a.1 a.2).Again (curry D a.2)
variable [Nonempty O]
variable (L) in
def spot (i : Ix s Msg) (p : P) : Cell O s Msg := (((src L p).1, (Abs.spot i (src L p).2).1), (Abs.spot i (src L p).2).2)
theorem spot_dpt (i) (v : Cell O s Msg) : spot L i (DPT L y v) = v := by
  rw [spot, DPT, src_salted (by exact id), Abs.spot_dpt]

variable [Finite Msg] [Finite O] {A : Player (Tell.Reply (s := s) (Msg := Msg) (O := O)) P Node α} {x e : ℝ}
theorem again_swap (i : Ix s Msg) (y T) :
    (mean (U (Grid O s Msg)) fun D => val (host (send y D) fun a => read L y D T a false) (fun _ a => ind (Again D a)) A begin) ≤
    mean (U (O × s.Key → Fin s.tries → Node)) fun r => mean (U (Grid O s Msg)) fun D =>
      val (host (fun x a => send y (pre i D r a (next (P := P) i a (.send x))) x a) fun a => read L y (pre i D r a i) T a false)
        (fun _ a => ind (Again (pre i D r a i) a)) A begin := by
  have := Fintype.ofFinite (O × s.Key)
  refine (swap (fun D => host (send y D) fun a => read L y D T a false) (fun D _ a => ind (Again D a)) (cell i) (next i) i
    (fun D c a k b h => ?_) (fun D c a k h => ?_) (fun D r c a k h => ?_) (fun D r _ a k h => ?_) A begin
    fun _ => by simp [cell, Abs.cell, begin, Abs.start]).trans (le_of_eq ?_)
  · rcases c with (_ | ⟨u, x⟩) | _ | _ <;> try exact h
    simp only [Vrf.Ahead.host, send, cell] at h ⊢
    by_cases e : k.1 = u
    · subst e; rw [update_self]; exact cell_keep x h
    · rw [update_of_ne e]; exact h
  · rcases c with (_ | ⟨u, x⟩) | _ | _ <;> try exact .inl h
    simp only [Vrf.Ahead.host, send, cell, next] at h ⊢
    by_cases e : k.1 = u
    · subst e; rw [update_self]; exact cell_new x h
    · rw [update_of_ne e]; exact .inl h
  · have rd : ∀ p, cell i a k = none → read L y (update D k r) T a false p = read L y D T a false p := fun p h => by
      obtain ⟨m, n⟩ := Abs.cell_none.1 h
      refine read_rows (fun k' a b => by rw [update_of_ne (by rintro rfl; rw [m] at b; cases b)]) fun v a _ => ?_
      rw [update_of_ne]; rintro rfl
      exact a.elim (fun a => n a.1) fun ⟨_, b, _⟩ => by rw [m] at b; cases b
    cases c with
    | send x =>
      refine send_rows fun u m j c o b => ?_
      subst j
      rw [update_of_ne]; rintro rfl
      have := (Abs.cell_none.1 h).1
      simp only [Vrf.Ahead.host, send, update_self, Abs.step, if_neg c, Abs.sign_mark, Abs.spent] at this
      rw [if_pos ⟨o, b, rfl⟩] at this; cases this
    | ask p | look p => exact Prod.ext (rd p h) rfl
  · refine ind_congr (exists_congr fun f => and_congr_right fun _ => exists_congr fun j => and_congr_right fun b => ?_)
    simp only [Abs.dig, curry]
    rw [update_of_ne]; rintro rfl
    rw [(Abs.cell_none.1 h).1] at b; cases b
  · refine mean_congr _ fun a _ => mean_congr _ fun D _ => ?_
    congr 1; funext c u; cases c <;> rfl

theorem again [Finite P] (hP : Rule A μ x e) : (mean (U (Vals O s)) fun y => mean (U (P ⊕ O × Name s → Node)) fun T =>
    mean (U (Grid O s Msg)) fun D => val (host (send y D) fun a => read L y D T a false) (fun _ a => ind (Again D a)) A begin) ≤
      .ofReal ((√(μ + e) + x) ^ 2) := by
  obtain n | ⟨⟨m⟩⟩ := isEmpty_or_nonempty Msg
  · exact mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => val_le _ (fun _ _ => by
      rw [ind_neg fun ⟨f, _⟩ => n.elim f.2.1]; exact zero_le) _ _
  let i : Ix s Msg := (0, m)
  have sub : ∀ (row : Fin s.tries → Node) (v : Node), (∃ c, pick row = some (c, s.c.read v)) →
      s.c.read v = ((pick row).map (·.2)).getD 0 := fun row v ⟨c, h⟩ => by rw [h]; rfl
  have key := search hP (by positivity) (U (Vals O s × (P ⊕ O × Name s → Node) × (O × s.Key → Fin s.tries → Node)))
    (begin : All O s Msg) (fun w (v : Cell O s Msg) => {n | ∃ c, pick (w.2.2 v.1) = some (c, s.c.read n)})
    (fun w D x a => send w.1 (pre i (cur D) w.2.2 a (next (P := P) i a (.send x))) x a)
    (fun w D a => read L w.1 (pre i (cur D) w.2.2 a i) w.2.1 a false) (fun _ _ => spot L i)
    (fun w D _ a => Again (pre i (cur D) w.2.2 a i) a)
    (fun _ _ _ a => (a.1 a.2).last.elim [] fun f => [((a.2, f.2.2.key f.1), (.ofNat _ f.1, f.2.1), f.2.2.ctr)]) 1
    (fun w v => (read_ne _).imp fun n h k => h (sub _ _ k)) (fun w v => (mean_ind_mono _ fun n _ => sub _ n).trans (read_rare _))
    (fun w D D' _ => funext₂ fun x a => send_rows fun u m j c o _ => ?_) (fun w D D' u p _ h => read_rows (fun k a b => ?_) fun v _ b => ?_)
    (fun _ _ _ a => by cases (a.1 a.2).last <;> simp) fun w D D' _ u av ag ⟨f, l, a, b, n, c, p⟩ => ?_
  · rw [Nat.cast_one, one_mul] at key
    refine le_trans ?_ key
    simp only [U_prod]
    refine mean_mono _ fun y _ => mean_mono _ fun T _ => (again_swap i y T).trans (le_of_eq (mean_congr _ fun a _ => ?_))
    exact (U_equiv cur _).symm
  · subst j
    have : ∀ k, (cell i a (u, k)).getD (next (P := P) i a (.send (.one u (.sign m)))) = (a.1 u).ix m k := fun k => by
      simp [cell, Abs.cell, show ¬ (a.1 u).stolen from fun a => c (.inl a), Abs.ix, next, Abs.next]
    simp only [pre, this, update_self]
  · simp only [pre, cell, Abs.cell_some b, Option.getD_some, update_self]
  · subst b
    rw [spot_dpt] at h
    simp only [pre, update_apply]
    split_ifs; exacts [rfl, h]
  · simp only [Abs.dig, curry, pre, cell, Abs.cell_some b, Option.getD_some, update_self, update_of_ne n.symm] at p
    refine av ((u.2, _), (.ofNat _ f.1, f.2.1), f.2.2.ctr) ⟨c, p.trans ?_⟩
    rw [← ag _ (.inr (by rw [show (u.1 u.2).last = some f from l]; exact .head _))]; rfl
end Vrf.Hash.Clock.Crowd
