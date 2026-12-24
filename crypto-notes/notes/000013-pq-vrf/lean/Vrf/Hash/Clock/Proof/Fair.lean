import Vrf.Hash.Clock.Proof.JoinedTable
import Vrf.Hash.Bias.Main
import Vrf.Hash.ChainTree.Proof.Unique
/-! Uniqueness and bias above the signing keys. After Vrf.Hash.ChainTree.Proof.Unique and Vrf.Hash.Bias.Proof.Trees. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum Quantum.Textbook Vrf.Core Vrf.Hash.Bias
variable {X Pk K Sc Msg In : Type}

def holds : Hash.Point Pk Sc Msg ⊕ Top → Node → Prop
  | .inl (.step a), y | .inr (.join a _), y => y = a
  | .inr (.wide l r), y => y = l ∨ y = r
  | _, _ => False
def inner : Hash.Point Pk Sc Msg ⊕ Top → Prop | .inl (.output ..) => False | _ => True
variable (e : Hash.Point Pk Sc Msg ⊕ Top ↪ X) (out : K × In → Sc → Hash.Point Pk Sc Msg ⊕ Top) (inj : Function.Injective out.uncurry)
  (top : K → Node) (h : ℕ) (path : K × In → Sc → Half × List Node → Program X Node Node)
@[reducible] def spotPaths : Paths X Node K In where
  Dg := Empty
  Sec := Sc
  Pf := Half × List Node
  keyed := ⟨fun u => u.2.elim Empty.elim fun s => e (out u.1 s), by
    rintro ⟨a, ⟨⟨⟩⟩ | s⟩ ⟨a', ⟨⟨⟩⟩ | s'⟩ h
    cases inj (a₁ := (a, s)) (a₂ := (a', s')) (e.injective h); rfl⟩
  opens a s π := if π.2.length = h then path a s π >>= fun r => pure (decide (r = top a.1)) else pure false
  feeds _ y := Sum.elim (fun x => ∃ p, x = e p ∧ holds p y) fun pk => y = top pk
theorem spotPaths_ok [Finite Sc] [Nonempty Sc] (outer : ∀ a s, ¬ inner (out a s))
    (log : (_ → Node) → K × In → Sc → Half × List Node → Log (Hash.Point Pk Sc Msg ⊕ Top) Node)
    (runs : ∀ H a s π, (Bias.logged e H).rel (path a s π) (log (H ∘ e) a s π)) (leads : ∀ g a s π, Leads g inner holds (log g a s π))
    (meet : ∀ g a s π s' π', π.2.length = π'.2.length → Meet g (log g a s π) (log g a s' π') (s = s')) :
    (spotPaths e out inj top h path).Ok (2 / 2 ^ 256) := by
  have pl p (hp : inner p) : (spotPaths e out inj top h path).Plain (e p) := by
    rintro ⟨⟨a, ⟨⟨⟩⟩ | s⟩, k⟩; exact outer a s (e.injective k ▸ hp)
  have one (y : Node) : pr (unif Node) (· = y) = 1 / 2 ^ 256 := by rw [pr_eq_value, Bias.card_node]
  refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, ?_, ?_, ?_, by positivity, ?_⟩
  · rintro H a s T ⟨π, r⟩ x hx
    obtain ⟨-, -, rfl⟩ := guarded (runs ..) r
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact .inl (pl p (leads _ _ _ _ p hp).1)
  · rintro H a s T ⟨π, r⟩ x hx -
    obtain ⟨-, k, rfl⟩ := guarded (runs ..) r
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (leads _ _ _ _ p hp).2.imp (·.trans k) fun ⟨p', a, b⟩ =>
      ⟨_, List.mem_map_of_mem a, pl p' (leads _ _ _ _ p' a).1, p', rfl, b⟩
  · rintro H a s T s' T' ⟨π, r⟩ ⟨π', r'⟩
    obtain ⟨l, k, rfl⟩ := guarded (runs ..) r
    obtain ⟨l', k', rfl⟩ := guarded (runs ..) r'
    refine or_iff_not_imp_left.2 fun n => ?_
    obtain ⟨w, -, c, u, v⟩ := (meet _ a s π s' π' (l.trans l'.symm)).collides (k.trans k'.symm) n
    exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem u), _, List.mem_append_right _ (List.mem_map_of_mem v),
      pl _ (leads _ _ _ _ _ u).1, pl _ (leads _ _ _ _ _ v).1, e.injective.ne c.1, c.2⟩
  · rintro x (t | pk)
    · by_cases k : ∃ p, t = e p
      · obtain ⟨p, rfl⟩ := k
        obtain ⟨l, r, b⟩ : ∃ l r, ∀ y, holds p y → y = l ∨ y = r := by
          rcases p with p | ⟨a, _⟩ | ⟨l, r⟩
          · cases p with
            | step a => exact ⟨a, a, fun _ => .inl⟩
            | _ => exact ⟨default, default, fun _ => False.elim⟩
          exacts [⟨a, a, fun _ => .inl⟩, ⟨l, r, fun _ => id⟩]
        refine (pr_mono _ fun y ⟨p', u, v⟩ => b y (e.injective u ▸ v)).trans ((pr_or ..).trans ?_)
        rw [one, one]; norm_num
      · exact (pr_false _ fun y ⟨p, u, _⟩ => k ⟨p, u⟩).trans_le (by positivity)
    · exact (one _).trans_le (by norm_num)
theorem spotPaths_checks {a s π n} (c : π.2.length = h → Law.Plain (fun _ => true) (path a s π) n)
    (v : ∀ H, ∃ r, fixed H (path a s π) = .pure r) :
    (spotPaths e out inj top h path).Checks (n + 1) (fun _ : Unit => some a) ((fun y => (y.map ((), ·)).toList) <$> do
      if π.2.length = h ∧ (← path a s π) = top a.1 then some <$> oracle e (out a s) else pure none) := by
  have k : Law.Plain (fun _ => true) ((spotPaths e out inj top h path).opens a s π) n := by
    dsimp only; split
    exacts [(c ‹_›).bind (b := 0) fun _ => trivial, trivial]
  refine ⟨(fun y => (y.map ((), ·)).toList) <$> do
      if ← (spotPaths e out inj top h path).opens a s π then some <$> oracle e (out a s) else pure none, fun H => ?_,
    (k.bind fun b => ?_).bind (b := 0) fun _ => trivial, fun H L T r z hz => ?_⟩
  · obtain ⟨r, v⟩ := v H
    rw [Hop.fixed_map, Hop.fixed_map, fixed_bind, fixed_bind, v, PMF.pure_bind]
    by_cases l : π.2.length = h
    · simp only [l, if_true, true_and, fixed_bind, v, PMF.pure_bind, fixed_pure, decide_eq_true_eq]
    · simp only [l, if_false, false_and, fixed_pure, PMF.pure_bind, Bool.false_eq_true]
  · cases b
    · trivial
    · exact plain_oracle e (out a s)
  obtain ⟨⟨b, U⟩, hw⟩ := run_some H k
  rw [run_map, run_bind, hw] at r
  cases b <;> cases r
  · cases hz
  · cases List.mem_singleton.1 hz
    exact ⟨a, rfl, s, U, List.mem_append_right _ List.mem_cons_self, rfl, ⟨π, hw⟩, fun x hx _ => List.mem_append_left _ hx⟩
omit e out inj top h path
theorem leads_top (g : Hash.Point Pk Sc Msg ⊕ Top → Node) (c x r p) :
    let u := noted g (.inr (.join x r)) >>= fun z => climb (fun _ _ a b => noted g (.inr (.wide a b))) 0 c z p
    Leads g inner holds u ∧ Carries holds x u :=
  have k := fun z => leads_climb (g := g) (ok := inner) (holds := holds) (pt := fun _ _ a b => .inr (.wide a b))
    (fun _ _ _ _ => ⟨trivial, Or.inl rfl, Or.inr rfl⟩) 0 c z p
  ⟨(Leads.noted trivial).bind (k _).1 (k _).2, .inr ⟨_, List.mem_cons_self, rfl⟩⟩
theorem plain_top (e : Hash.Point Pk Sc Msg ⊕ Top ↪ X) (c x r p) : Law.Plain (fun _ => true) (oracle e (.inr (.join x r)) >>= fun z =>
    climb (fun _ _ a b => oracle e (.inr (.wide a b))) 0 c z p) (1 + p.length) :=
  (plain_oracle e _).bind fun _ => plain_climb (fun _ _ _ _ => plain_oracle e _) ..

namespace Joined
def paths (e : Spot Msg ↪ X) (s : ChainTree.Shape) : Paths X Node Node (s.Pos × Msg) :=
  spotPaths e (fun a x => .inl (.output a.1 (ix a.2.1.1) (ix (a.2.1.2 + 1)) x a.2.2)) (by
    rintro ⟨⟨pk, ⟨c, j⟩, m⟩, x⟩ ⟨⟨pk', ⟨c', j'⟩, m'⟩, x'⟩ h
    injection Sum.inl.inj h with h1 h2 h3 h4 h5
    have := j.2; have := j'.2; have := s.hL.2
    cases h1; cases h4; cases h5; cases Fin.ext (Bias.ix_inj (fin_lt s.hh c) (fin_lt s.hh c') h2)
    cases Fin.ext (Nat.add_right_cancel (Bias.ix_inj (by omega) (by omega) h3)); rfl) id s.h fun a x π => root (oracle e) s a.2.1 (x, π)
theorem paths_ok (e : Spot Msg ↪ X) (s) : (paths e s).Ok (2 / 2 ^ 256) := by
  unfold paths
  refine spotPaths_ok e _ _ _ _ _ (fun _ _ => id) (fun g (a : Node × s.Pos × Msg) x π => root (noted g) s a.2.1 (x, π))
    (fun H a x π => sim_root (Bias.logged e H) (H := oracle e) (H' := noted (H ∘ e)) (fun _ => rfl) a.2.1 (x, π)) (fun g _ _ _ => ?_)
    fun g a x π x' π' l => by convert meet g (p := a.2.1) (π := (x, π)) (π' := (x', π')) l
  exact (leads_walk (pt := fun _ x => (.inl (.step x) : Spot Msg)) (fun _ _ => ⟨trivial, rfl⟩) ..).1.bind (leads_top ..).1 (leads_top ..).2
theorem fair : Fair := fun X Msg _ e s => three ▸ Bias.main.2.2.1 X Node _ _ _ _ (paths e s) _ _ (paths_ok e s) fun pk i π => by
  unfold paths
  exact spotPaths_checks (a := (pk, i)) (s := π.1) (π := π.2) (n := s.L + s.h + 1) _ _ _ _ _ _
    (fun l => ((plain_walk (fun _ _ => plain_oracle e _) ..).bind fun _ => plain_top e ..).mono (by have := i.1.2.2; dsimp only; omega))
    fun H => ⟨_, sim_root (Sim.fixed H) (sim_oracle e H) ..⟩
theorem unique : Unique := fun X Msg e s => by
  have c (p : s.Pos) (π : Proof) : (Cost.state _ _ All).le (root (logged e) s p (π.1, π.2.1, π.2.2.take s.h)) (s.L + 1 + s.h) :=
    (Cost.state ..).mono ((Cost.state ..).bind ((Cost.state ..).walk (fun _ _ => cost_logged e _) _ _) fun _ => (Cost.state ..).bind
      (cost_logged e _) fun _ => (Cost.state ..).climb (fun _ _ _ _ => cost_logged e _) _ _ _ _) (by have := p.2.2; simp; omega)
  have a : Adds (finder e s) All All (2 * (s.L + 1 + s.h)) :=
    adds_finally fun ⟨_, π⟩ => Law.calls_mono (calls_compare _ (c _ _) (c _ _)) (by omega)
  have k E A (hE : Tabled E All) : (scheme e s 0).forks E A ≤ collision E (oracle e) ((finder e s).run A ()) := tabled_le hE fun g => by
    rw [fixed_collision, finder, run_finally, fixed_bind, fixed_bind, PMF.bind_bind]
    refine bind_true_le _ fun ⟨c, π⟩ _ => ?_
    simp only [fixed_bind, show ∀ a b c d, fixed g _ = _ from sim_verify _ (sim_oracle e g), PMF.pure_bind, fixed_pure]
    rw [fixed_compare _ (sim_root _ (sim_logged e g) _ _) (sim_root _ (sim_logged e g) _ _), PMF.pure_bind]
    refine pure_true_le fun ⟨a, b, n⟩ => ?_
    obtain ⟨y, a⟩ := Option.ne_none_iff_exists'.1 a
    obtain ⟨y', b⟩ := Option.ne_none_iff_exists'.1 b
    obtain ⟨u, hu, hc⟩ := binds _ _ _ _ _ _ _ _ _ _ a b fun e => n (by rw [a, b, e])
    rw [List.take_of_length_le (verify_some a).1.le, List.take_of_length_le (verify_some b).1.le]
    exact getD_collides (by convert hu) hc
  exact ⟨k, a, rare_of e (fun A => k _ A (tabled_rom X)) a⟩
end Joined

namespace JoinedTable
def paths (e : Spot Msg ↪ X) {h : ℕ} (hh : h ≤ 32) : Paths X Node Table.Key (Fin (2 ^ h) × Msg) :=
  spotPaths e (fun a x => .inl (.output a.1 (ix a.2.1) (ix 1) x a.2.2)) (by
    rintro ⟨⟨pk, c, m⟩, x⟩ ⟨⟨pk', c', m'⟩, x'⟩ h
    injection Sum.inl.inj h with h1 h2 h3 h4 h5
    cases h1; cases h4; cases h5; cases Fin.ext (Bias.ix_inj (fin_lt hh c) (fin_lt hh c') h2); rfl)
    Table.Key.root h fun a x π => root (oracle e) h a.1 a.2.1 (x, π)
theorem paths_ok (e : Spot Msg ↪ X) {h : ℕ} (hh : h ≤ 32) : (paths e hh).Ok (2 / 2 ^ 256) := by
  unfold paths
  refine spotPaths_ok e _ _ _ _ _ (fun _ _ => id) (fun g (a : Table.Key × Fin (2 ^ h) × Msg) x π => root (noted g) h a.1 a.2.1 (x, π))
    (fun H a x π => sim_root (Bias.logged e H) (H := oracle e) (H' := noted (H ∘ e)) (fun _ => rfl) a.1 a.2.1 (x, π)) (fun g _ _ _ => ?_)
    fun g a x π x' π' l => by convert meet g (k := a.1) (c := a.2.1) (π := (x, π)) (π' := (x', π')) l
  exact (Leads.noted (x := (.inl (.leaf ..) : Spot Msg)) trivial).bind (leads_top ..).1 (leads_top ..).2
theorem fair : Fair := fun X Msg _ e h hh => three ▸ Bias.main.2.2.1 X Node _ _ _ _ (paths e hh) _ _ (paths_ok e hh) fun pk i π => by
  unfold paths
  exact spotPaths_checks (a := (pk, i)) (s := π.1) (π := π.2) (n := h + 2) _ _ _ _ _ _
    (fun l => ((plain_oracle e _).bind fun _ => plain_top e ..).mono (by dsimp only; omega))
    fun H => ⟨_, sim_root (Sim.fixed H) (sim_oracle e H) ..⟩
theorem unique : Unique := fun X Msg e s => by
  have c pk p (π : Proof) : (Cost.state _ _ All).le (root (logged e) s pk p (π.1, π.2.1, π.2.2.take s)) (2 + s) :=
    (Cost.state ..).mono ((Cost.state ..).bind (cost_logged e _) fun _ => (Cost.state ..).bind
      (cost_logged e _) fun _ => (Cost.state ..).climb (fun _ _ _ _ => cost_logged e _) _ _ _ _) (by simp; omega)
  have a : Adds (finder e s) All All (2 * (2 + s)) :=
    adds_finally fun ⟨_, π⟩ => Law.calls_mono (calls_compare _ (c _ _ _) (c _ _ _)) (by omega)
  have k E A (hE : Tabled E All) : (scheme e s 0).forks E A ≤ collision E (oracle e) ((finder e s).run A ()) := tabled_le hE fun g => by
    rw [fixed_collision, finder, run_finally, fixed_bind, fixed_bind, PMF.bind_bind]
    refine bind_true_le _ fun ⟨c, π⟩ _ => ?_
    simp only [fixed_bind, show ∀ a b c d, fixed g _ = _ from sim_verify _ (sim_oracle e g), PMF.pure_bind, fixed_pure]
    rw [fixed_compare _ (sim_root _ (sim_logged e g) _ _ _) (sim_root _ (sim_logged e g) _ _ _), PMF.pure_bind]
    refine pure_true_le fun ⟨a, b, n⟩ => ?_
    obtain ⟨y, a⟩ := Option.ne_none_iff_exists'.1 a
    obtain ⟨y', b⟩ := Option.ne_none_iff_exists'.1 b
    obtain ⟨u, hu, hc⟩ := binds _ _ _ _ _ _ _ _ _ _ a b fun e => n (by rw [a, b, e])
    rw [List.take_of_length_le (verify_some a).1.le, List.take_of_length_le (verify_some b).1.le]
    exact getD_collides (by convert hu) hc
  exact ⟨k, a, rare_of e (fun A => k _ A (tabled_rom X)) a⟩
end JoinedTable
end Vrf.Hash.Clock
