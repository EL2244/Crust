import Vrf.Hash.Clock.Proof.Unseen
import Vrf.Math.Ahead.Swap
/-! Repeated digits: the digests that a key signs are drawn ahead, and then equal digits are a rare value. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Common.Ahead Function Shape Vrf.Ahead
open scoped ENNReal
variable {s : Shape} {Msg α : Type}

theorem cut_ne (d : Half) : ∃ v : Node, cut 16 v ≠ d := ⟨fun _ => d 0 + 1, fun e => by simpa [cut] using congrFun e 0⟩
namespace Abs
variable {y : Name s → Node} {D D' : Rows s Msg} {u : Abs s Msg} {T : Point s Msg ⊕ Name s → Node}
theorem send_congr {x} (h : ¬ u.Shut → ∀ m, x = .sign m → ∀ o ∈ (u.tries D m).2.2,
    D' (u.key o) (u.ix m (u.key o)) = D (u.key o) (u.ix m (u.key o))) : send y D' x u = send y D x u := by
  cases x <;> try rfl
  by_cases c : u.Shut
  · simp only [send, reply, step, if_pos c]
  · have e : u.tries D' _ = u.tries D _ := choose_congr (h c _ rfl)
    simp only [send, reply, step, sign, spent, e]
theorem read_rows {p} (h : ∀ k a, u.mark k = some a → D k a = D' k a)
    (h' : ∀ v, u.Seen D (.clock v.1 v.2.1.1) → dpt y v = p → D v.1 v.2.1 v.2.2 = D' v.1 v.2.1 v.2.2) :
    u.read y D T false p = u.read y D' T false p := by
  have e : u.Seen D = u.Seen D' := funext fun z => by
    cases z with
    | chain => exact propext (or_congr_right (exists_congr fun a => and_congr_right fun k => by rw [h _ _ k]))
    | _ => rfl
  refine look_congr (fun z => by simp only [Open, e]) (fun _ _ _ => rfl)
    (look_congr (fun v => by rw [e]) (fun v a b => h' v (by simpa using a) (Sum.inl.inj b)) rfl)
/-- The cell at which a key's digests were first read. A theft closes all keys. -/
def cell (i : Ix s Msg) (u : Abs s Msg) (k : s.Key) : Option (Ix s Msg) := (u.mark k).or (if u.stolen then some i else none)
def next (i : Ix s Msg) (u : Abs s Msg) : Hide.Call (Say s Msg) (Point s Msg) → Ix s Msg
  | .send (.sign m) => (.ofNat _ u.now, m)
  | _ => i
def spot (i : Ix s Msg) : Point s Msg → s.Key × Ix s Msg × Fin s.tries
  | .digest k _ t m c => (k, (.ofNat _ t, m), c)
  | _ => (0, i, 0)
theorem spot_dpt (i) (v : s.Key × Ix s Msg × Fin s.tries) : spot i (dpt y v) = v := by
  obtain ⟨k, ⟨j, m⟩, c⟩ := v
  simp only [spot, dpt, ofNat_val (slot_lt k j)]; congr 3
  exact Fin.ext (by simp [Nat.mod_eq_of_lt j.2])
theorem step_stolen {x} : (u.step D x).stolen ↔ u.stolen ∨ x = .steal := by
  cases x <;> simp only [step] <;> (try split_ifs) <;> simp [sign_stolen, tick]
theorem cell_none {i k} : u.cell i k = none ↔ u.mark k = none ∧ ¬ u.stolen := by simp [cell]
theorem cell_some {i k a} (h : u.mark k = some a) : u.cell i k = some a := by simp [cell, h]
def cur : (s.Key × Ix s Msg × Fin s.tries → Node) ≃ Rows s Msg :=
  ⟨fun f k i c => f (k, i, c), fun D v => D v.1 v.2.1 v.2.2, fun _ => rfl, fun _ => rfl⟩
/-- The digests D, with the cell of each key drawn ahead as a. -/
def pre (i : Ix s Msg) (D : Rows s Msg) (a : s.Key → Fin s.tries → Node) (u : Abs s Msg) (j : Ix s Msg) : Rows s Msg :=
  fun k => update (D k) ((u.cell i k).getD j) (a k)

variable [Finite Msg] {P : Player (Say.Reply (s := s) (Msg := Msg)) (Point s Msg) Node α} {x e : ℝ}
theorem again_swap (i : Ix s Msg) (y T) :
    (mean (U (Rows s Msg)) fun D => val (host (send y D) fun u => u.read y D T false) (fun _ u => ind (u.Again D)) P start) ≤
    mean (U (s.Key → Fin s.tries → Node)) fun a => mean (U (Rows s Msg)) fun D =>
      val (host (fun x u => send y (pre i D a u (u.next i (.send x))) x u) fun u => u.read y (pre i D a u i) T false)
        (fun _ u => ind (u.Again (pre i D a u i))) P start := by
  refine (swap (fun D => host (send y D) fun u => u.read y D T false) (fun D _ u => ind (u.Again D)) (cell i) (next i) i
    (fun D c u k a h => ?_) (fun D c u k h => ?_) (fun D r c u k h => ?_) (fun D r _ u k h => ?_) P start
    fun _ => by simp [cell, start]).trans (le_of_eq ?_)
  · cases c <;> try exact h
    cases m : u.mark k with
    | some b => exact (cell_some (mark_keep m)).trans ((cell_some m).symm.trans h)
    | none =>
      have st : u.stolen := by by_contra n; simp [cell, m, n] at h
      rename_i x; rw [← h]
      cases x <;> simp [Vrf.Ahead.host, send, step, cell, st, Shut]
  · cases c <;> try exact .inl h
    obtain ⟨m, n⟩ := cell_none.1 h
    rename_i x
    obtain a | ⟨b, rfl, a⟩ := mark_new (D := D) (x := x) m
    · by_cases st : x = .steal
      · subst st; exact .inr (by simp [Vrf.Ahead.host, send, step, cell, m, next])
      · exact .inl (cell_none.2 ⟨a, fun j => (step_stolen.1 j).elim n st⟩)
    · exact .inr (cell_some a)
  · have rd : ∀ p, u.cell i k = none → u.read y (update D k r) T false p = u.read y D T false p := fun p h => by
      obtain ⟨m, n⟩ := cell_none.1 h
      refine read_rows (fun k' a b => by rw [update_of_ne (by rintro rfl; rw [m] at b; cases b)]) fun v a _ => ?_
      rw [update_of_ne]; rintro rfl
      exact a.elim (fun a => n a.1) fun ⟨_, b, _⟩ => by rw [m] at b; cases b
    cases c with
    | send x =>
      refine send_congr fun c m j o a => ?_
      subst j
      rw [update_of_ne]; rintro rfl
      have := (cell_none.1 h).1
      simp only [Vrf.Ahead.host, send, step, if_neg c, sign_mark, spent] at this
      rw [if_pos ⟨o, a, rfl⟩] at this; cases this
    | ask p | look p => exact Prod.ext (rd p h) rfl
  · refine ind_congr (exists_congr fun f => and_congr_right fun _ => exists_congr fun a => and_congr_right fun b => ?_)
    rw [dig, dig, update_of_ne]; rintro rfl
    rw [(cell_none.1 h).1] at b; cases b
  · refine mean_congr _ fun a _ => mean_congr _ fun D _ => ?_
    congr 1; funext c u; cases c <;> rfl

theorem again (hP : Rule P μ x e) : (mean (U (Name s → Node)) fun y => mean (U (Point s Msg ⊕ Name s → Node)) fun T =>
    mean (U (Rows s Msg)) fun D => val (host (send y D) fun u => u.read y D T false) (fun _ u => ind (u.Again D)) P start) ≤
      .ofReal ((√(μ + e) + x) ^ 2) := by
  obtain n | ⟨⟨m⟩⟩ := isEmpty_or_nonempty Msg
  · exact mean_le _ fun _ _ => mean_le _ fun _ _ => mean_le _ fun _ _ => val_le _ (fun _ _ => by
      rw [ind_neg fun ⟨f, _⟩ => n.elim f.2.1]; exact zero_le) _ _
  let i : Ix s Msg := (0, m)
  have sub : ∀ (row : Fin s.tries → Node) (v : Node), (∃ c, pick row = some (c, s.c.read v)) →
      s.c.read v = ((pick row).map (·.2)).getD 0 := fun row v ⟨c, h⟩ => by rw [h]; rfl
  have key := search hP (by positivity) (U ((Name s → Node) × (Point s Msg ⊕ Name s → Node) × (s.Key → Fin s.tries → Node)))
    (start : Abs s Msg) (fun w (v : s.Key × Ix s Msg × Fin s.tries) => {n | ∃ c, pick (w.2.2 v.1) = some (c, s.c.read n)})
    (fun w D x u => send w.1 (pre i (cur D) w.2.2 u (u.next i (.send x))) x u)
    (fun w D u => u.read w.1 (pre i (cur D) w.2.2 u i) w.2.1 false) (fun _ _ => spot i)
    (fun w D _ u => u.Again (pre i (cur D) w.2.2 u i))
    (fun _ _ _ u => u.last.elim [] fun f => [(f.2.2.key f.1, (.ofNat _ f.1, f.2.1), f.2.2.ctr)]) 1
    (fun w v => (read_ne _).imp fun n h k => h (sub _ _ k)) (fun w v => (mean_ind_mono _ fun n _ => sub _ n).trans (read_rare _))
    (fun w D D' _ => funext₂ fun x u => send_congr fun c m j o _ => ?_) (fun w D D' u p _ h => read_rows (fun k a b => ?_) fun v _ b => ?_)
    (fun _ _ _ u => by cases u.last <;> simp) fun w D D' _ u av ag ⟨f, l, a, b, n, c, p⟩ => ?_
  · rw [Nat.cast_one, one_mul] at key
    refine le_trans ?_ key
    simp only [U_prod]
    refine mean_mono _ fun y _ => mean_mono _ fun T _ => (again_swap i y T).trans (le_of_eq (mean_congr _ fun a _ => ?_))
    exact (U_equiv cur _).symm
  · subst j
    have : ∀ k, (u.cell i k).getD (u.next i (.send (.sign m))) = u.ix m k := fun k => by
      simp [cell, show ¬ u.stolen from fun a => c (.inl a), ix, next]
    simp only [pre, this, update_self]
  · simp only [pre, cell_some b, Option.getD_some, update_self]
  · subst b
    rw [spot_dpt] at h
    simp only [pre, update_apply]
    split_ifs; exacts [rfl, h]
  · simp only [dig, pre, cell_some b, Option.getD_some, update_self, update_of_ne n.symm] at p
    refine av (_, (.ofNat _ f.1, f.2.1), f.2.2.ctr) ⟨c, p.trans ?_⟩
    rw [← ag _ (.inr (by rw [show u.last = some f from l]; exact .head _))]; rfl
end Abs
end Vrf.Hash.Clock
