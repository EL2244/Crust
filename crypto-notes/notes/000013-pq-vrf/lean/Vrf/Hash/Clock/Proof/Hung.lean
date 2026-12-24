import Vrf.Hash.Clock.Proof.Listed
import Quantum.Lift.Proof.Gains
/-! The keys under a VRF's tree: a wrong root that is accepted gives a collision among the 256-bit hashes. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Common.Ahead Function Vrf.Ahead
open scoped ENNReal
variable {s : Shape} {X Msg Pk Aux α : Type}

instance : Finite Top := .of_injective (fun | .join x r => Sum.inl (x, r) | .wide l r => Sum.inr (l, r)) (by
  rintro (_ | _) (_ | _) <;> simp)
section Trees
variable (g : Top → Node) (leaf : ℕ → Top)
abbrev upper (l i : ℕ) : Log Top Node := node (fun _ _ x y => noted g (.wide x y)) (fun c => noted g (leaf c)) l i
abbrev rise (l c : ℕ) (x : Node) (p : List Node) : Log Top Node := climb (fun _ _ x y => noted g (.wide x y)) l c x p
theorem rise_meets (L : List Top) (p : List Node) (l c : ℕ) (x : Node) (h : ∀ a ∈ (upper g leaf (l + p.length) (c / 2 ^ p.length)).2, a ∈ L)
    (e : (rise g l c x p).1 = (upper g leaf (l + p.length) (c / 2 ^ p.length)).1) :
    (x = (upper g leaf l c).1 ∧ ∀ a ∈ (upper g leaf l c).2, a ∈ L) ∨ ∃ a ∈ (rise g l c x p).2, ∃ b ∈ L, a ≠ b ∧ g a = g b := by
  induction p generalizing l c x with
  | nil => simp only [List.length_nil, pow_zero, Nat.div_one, add_zero] at h e; exact .inl ⟨e, h⟩
  | cons y p ih =>
    rw [List.length_cons, pow_succ', ← Nat.div_div_eq_div_mul, show l + (p.length + 1) = l + 1 + p.length by omega] at h e
    have key : ∀ u v, rise g l c x (y :: p) = (noted g (.wide u v) >>= fun z => rise g (l + 1) (c / 2) z p) →
        (u = (upper g leaf l (2 * (c / 2))).1 ∧ v = (upper g leaf l (2 * (c / 2) + 1)).1 ∧ (∀ a ∈ (upper g leaf l (2 * (c / 2))).2, a ∈ L) ∧
          ∀ a ∈ (upper g leaf l (2 * (c / 2) + 1)).2, a ∈ L) ∨ ∃ a ∈ (rise g l c x (y :: p)).2, ∃ b ∈ L, a ≠ b ∧ g a = g b := fun u v k => by
      rw [k] at e ⊢
      obtain ⟨a, b⟩ | ⟨a, m, r⟩ := ih (l + 1) (c / 2) _ h e
      · by_cases q : Top.wide u v = .wide (upper g leaf l (2 * (c / 2))).1 (upper g leaf l (2 * (c / 2) + 1)).1
        · exact .inl ⟨(Top.wide.inj q).1, (Top.wide.inj q).2, fun a m => b a (List.mem_append_left _ m),
            fun a m => b a (List.mem_append_right _ (List.mem_append_left _ m))⟩
        · exact .inr ⟨_, .head _, _, b _ (List.mem_append_right _ (List.mem_append_right _ (.head _))), q, a⟩
      · exact .inr ⟨a, .tail _ m, r⟩
    by_cases o : c % 2 = 0
    · refine (key x y (by rw [rise, climb, if_pos o])).imp_left fun k => ?_
      rw [show 2 * (c / 2) = c by omega] at k; exact ⟨k.1, k.2.2.1⟩
    · refine (key y x (by rw [rise, climb, if_neg o])).imp_left fun k => ?_
      rw [show 2 * (c / 2) + 1 = c by omega] at k; exact ⟨k.2.1, k.2.2.2⟩
end Trees
section Counts
variable {c : X → Bool} {par : ℕ → ℕ → Node → Node → Calls X Node} (hp : ∀ l i x y, (par l i x y).Calls c 1)
include hp
theorem node_calls {leaf : ℕ → Calls X Node} (hl : ∀ i, (leaf i).Calls c 1) (l i) : (node par leaf l i).Calls c (2 * 2 ^ l - 1) := by
  induction l generalizing i with
  | zero => exact hl i
  | succ l ih =>
    have := Nat.two_pow_pos l
    exact ((ih _).bind fun _ => (ih _).bind fun _ => hp ..).mono (by rw [pow_succ]; omega)
theorem climb_calls (p : List Node) (l i x) : (climb par l i x p).Calls c p.length := by
  induction p generalizing l i x with
  | nil => trivial
  | cons y p ih => exact ((Prog.Calls.ite (hp ..) (hp ..)).bind fun _ => ih ..).mono (by simp [add_comm])
end Counts

variable (e : Point s (Pk × Msg) ↪ X) (t : Top ↪ X) (other : Calls X (Aux × (ℕ → Node))) (pk : Node → Pk)
abbrev Rec := List ((_ : Top) × Node)
abbrev Under : Probe Top ⊕ X → Type := Two (fun _ => Node) fun _ => Node
def looks : X → Prog (Probe Top ⊕ X) Under Node := route t fun p => call (R := Under) (.inl (.look p))
def peeks : X → Prog (Probe Top ⊕ X) Under Node := route t fun p => call (R := Under) (.inl (.ask p))
theorem some_leaf (p : Calls X α) : Nonempty α := by
  induction p with
  | ret a => exact ⟨a⟩
  | draw p _ ih => exact ih p.support_nonempty.some
  | ask _ _ ih => exact ih 0
/-- The relay runs the game's own code, and shows its 256-bit hashes to the game Collide. -/
def finder : Relay (Frame.Reply (α := (Sch e (.hung t other pk)).Forgery) (Two (fun _ : X => Node) (Sch e (.hung t other pk)).Reply)
    (Sch e (.hung t other pk)).Pub) fun _ : Probe Top => Node where
  σ := (Sch e (.hung t other pk)).Time
  Z := X
  V _ := Node
  ν _ := unif Node
  start := (some_leaf (first' e (.hung t other pk))).some.2
  answer
    | .start, _ => (first' e (.hung t other pk)).via (looks t)
    | .call (.inl x), u => (·, u) <$> peeks t x
    | .call (.inr c), u => ((Sch e (.hung t other pk)).answer c u).via (looks t)
    | .finish f, u => (fun _ => (false, u)) <$> (view e (.hung t other pk) f u).via (looks t)
def logs (g : Top → Node) (c : Probe Top) (l : Rec) : Node × Rec := (g c.point, if c matches .look _ then ⟨c.point, g c.point⟩ :: l else l)
variable {e t other pk}
def Sim.off {P : Type} (t : P ↪ X) : Sim (Calls X) (Calls X) :=
  ⟨fun p _ => Off t p, fun _ => trivial, fun h k => Prog.Calls.bind (a := 0) (b := 0) h k⟩
def Sim.shown (t : Top ↪ X) (g : Top → Node) : Sim (Calls X) (Log Top) where
  rel p u := (∀ T, lawWith (Ahead.split t g) p T = .pure (u.1, T)) ∧ ∀ l T, ∃ l', lawWith (flank (logs g)) (p.via (looks t)) (l, T) =
    .pure (u.1, l', T) ∧ (∀ a ∈ l, a ∈ l') ∧ ∀ q ∈ u.2, ⟨q, g q⟩ ∈ l'
  pure _ := ⟨fun _ => rfl, fun l _ => ⟨l, rfl, fun _ => id, fun _ h => by cases h⟩⟩
  bind := fun {_ _ _ u _ _} h k => ⟨fun T => by rw [lawWith_seq, h.1, PMF.pure_bind]; exact (k _).1 T, fun l T => by
    obtain ⟨l', a, b, c⟩ := h.2 l T
    obtain ⟨l'', a', b', c'⟩ := (k u.1).2 l' T
    refine ⟨l'', by rw [via_bind, lawWith_seq, a, PMF.pure_bind]; exact a', fun _ m => b' _ (b _ m), fun q m => ?_⟩
    exact (List.mem_append.1 m).elim (fun m => b' _ (c q m)) (c' q)⟩
theorem shown_oracle (g : Top → Node) (q) : (Sim.shown t g).rel (oracle t q) (noted g q) :=
  And.intro (fun _ => (lawWith_call ..).trans (split_at ..)) fun l T => ⟨⟨q, g q⟩ :: l, by
    rw [oracle, via_call, looks, route_at]; exact lawWith_call .., fun _ => .tail _, fun _ m => by cases List.mem_singleton.1 m; exact .head _⟩
theorem off_call {P P' : Type} {e : P ↪ X} {t : P' ↪ X} {p} (h : e p ∉ Set.range t) : (Sim.off t).rel (oracle e p) (oracle e p) :=
  And.intro (by simp only [decide_eq_false h]; rfl) fun _ => trivial
variable (dis : Disjoint (Set.range e) (Set.range t))
include dis
theorem off_oracle (p) : (Sim.off t).rel (oracle e p) (oracle e p) :=
  off_call (Set.disjoint_left.1 dis ⟨p, rfl⟩)
theorem off_answer (c u) : Off t ((Sch e (.hung t other pk)).answer c u) := by
  cases c <;> simp only [Evolving.answer] <;> (try split_ifs) <;> try trivial
  exacts [.map (sim_sign (Sim.off t) (off_oracle dis) ..), .map (sim_tick (Sim.off t) (off_oracle dis) ..)]
theorem finder_fits (off : Off t other) (A : (Sch e (.hung t other pk)).Thief) {a : Probe Top → Bool} (ha : ∀ p, a (.ask p) = true) :
    (finder e t other pk).Fits (Frame.mark Sum.isLeft) a (fun _ => true) (framed A) 1 (2 * 2 ^ (s.h - s.g) + (s.h - s.g)) := by
  have one : ∀ q, (oracle t q).Calls (· ∈ Set.range t) 1 := fun _ => Prog.Calls.call_one _
  have via : ∀ {β : Type} {p : Calls X β} {n}, p.Calls (· ∈ Set.range t) n →
      (p.via (looks t)).Calls (Sum.elim (fun _ => true) fun _ => false) n :=
    route_calls (fun _ => rfl) fun _ => Prog.Calls.call_one _
  refine fits_of_own _ ?_ ?_
  · rintro (_ | ⟨x | _⟩ | _) p h <;> cases h
    refine ⟨peeks t x, ?_, rfl⟩
    unfold peeks route; split_ifs; exacts [⟨ha _, one_pos, fun _ => trivial⟩, ⟨rfl, one_pos, fun _ => trivial⟩]
  have := Nat.two_pow_pos (s.h - s.g)
  refine spends_of (k := 2 * 2 ^ (s.h - s.g) - 1) (n := 1 + (s.h - s.g)) (via (.map ?_)) (fun r m l => ?_) (by omega)
  · refine .sample_bind fun x => .bind_le (sim_keygen (Sim.off t) (off_oracle dis) x) (fun k => .bind_le (.bind_le off
      (fun v => .map (node_calls (fun _ _ _ _ => one _) (fun _ => one _) ..)) (zero_add _).le) (fun _ => .pure _ 0) le_rfl) (zero_add _).le
  · show Law.Own _ _ _ (rest (A r.1)) r.2 m
    generalize A r.1 = a; generalize r.2 = u
    induction a generalizing u m with
    | ret f =>
      refine spends_of (n := 0) (.map (via (.bind_le (sim_root (Sim.off t) (off_oracle dis) ..) (fun r => .map ?_) (zero_add _).le)))
        (fun _ _ _ => trivial) l
      cases r with
      | none => trivial
      | some x =>
        simp only [Option.elim]; split_ifs with h; · trivial
        exact (one _).bind fun _ => .map ((climb_calls (fun _ _ _ _ => one _) ..).mono (not_not.1 h).le)
    | draw _ _ ih => exact fun b _ => ih b m l u
    | ask x k ih =>
      rcases x with x | c
      · exact fun r => ih r m l u
      · exact spends_of (via (off_answer dis c u)) (fun r m l => ih r.1 m l r.2) (by omega)
def Clash (l : Rec) : Prop := ∃ a ∈ l, ∃ b ∈ l, a.1 ≠ b.1 ∧ a.2 = b.2
def Holding (g : Top → Node) (u : (Sch e (.hung t other pk)).Time) (l : Rec) : Prop :=
  let r := upper g (fun c => .join (u.pub.1.1.2 c) (u.pub.2 (.ofNat _ c))) (s.h - s.g) 0
  u.pub.1.2 = r.1 ∧ ∀ q ∈ r.2, ⟨q, g q⟩ ∈ l
theorem chase (g : Top → Node) (a : Prog _ _ (Sch e (.hung t other pk)).Forgery) {u l} (T) (i : Holding g u l) :
    (mean (lawWith (Ahead.split t g) (a.serve (host' e (.hung t other pk)) u >>= fun r => view e (.hung t other pk) r.1 r.2) T)
      fun r => ind (r.1.2.2.2 = true ∧ ¬ r.1.Right)) ≤
    mean (lawWith (flank (logs g)) (Prod.fst <$> (rest a).serve (finder e t other pk).answer u) (l, T)) fun r => ind (Clash r.2.1) := by
  induction a generalizing u T with
  | ret f =>
    have r : ∀ φ : Rec → ℝ≥0∞, mean (lawWith (flank (logs g)) (Prod.fst <$> (rest (.ret f)).serve (finder e t other pk).answer u) (l, T))
        (fun r => φ r.2.1) = mean (lawWith (flank (logs g)) ((view e (.hung t other pk) f u).via (looks t)) (l, T)) fun r => φ r.2.1 :=
      fun φ => (mean_lawWith_map ..).trans ((mean_lawWith_seq _ _ ((finder e t other pk).answer (.finish f) u) _ _).trans
        ((mean_congr _ fun _ _ => mean_pure ..).trans (mean_lawWith_map ..)))
    rw [r fun l => ind (Clash l), view, via_bind]
    refine le_trans (le_of_eq (mean_lawWith_seq _ _ (root (oracle e) f.1 _ f.2.2.1) _ T)) (le_trans (mean_mono _ fun r _ => ?_)
      ((mean_lawWith_seq ..).trans (route_off _ _ g (sim_root (Sim.off t) (off_oracle dis) ..) ..)).ge)
    obtain ⟨_ | x, T'⟩ := r <;> simp only [Option.elim, mean_lawWith_map, via_map]
    · simp
    split_ifs with h; · simp
    let c := s.tree (f.2.2.1.key f.1)
    have S := (Sim.shown t g).bind (shown_oracle g (.join f.2.2.2.1 x)) fun z => (Sim.shown t g).map (fun z => decide (z = u.pub.1.2))
      ((Sim.shown t g).climb (fun _ _ x y => shown_oracle g (.wide x y)) 0 c z f.2.2.2.2)
    obtain ⟨l', a, b, d⟩ := S.2 l T'
    rw [S.1, a, mean_pure, mean_pure]
    refine ind_mono fun ⟨v, n⟩ => ?_
    have len : f.2.2.2.2.length = s.h - s.g := not_not.1 h
    have m := rise_meets g (fun c => .join (u.pub.1.1.2 c) (u.pub.2 (.ofNat _ c))) _ f.2.2.2.2 0 c (g (.join f.2.2.2.1 x))
      (by rw [len, zero_add, Nat.div_eq_of_lt c.2]; exact fun _ => id)
      (by rw [len, zero_add, Nat.div_eq_of_lt c.2, ← i.1]; exact of_decide_eq_true v)
    obtain ⟨p, q⟩ | ⟨p, hp, q, hq, r⟩ := m
    · refine ⟨_, d _ (.head _), _, b _ (i.2 _ (q _ (.head _))), fun k => n ?_, p⟩
      rw [End.Right, (Top.join.inj k).2, Fin.ofNat_val_eq_self]
    · exact ⟨_, d p (List.mem_cons_of_mem _ (by rw [Log.map_snd]; exact hp)), _, b _ (i.2 q hq), r⟩
  | draw q k ih => exact (mean_bind ..).trans_le ((mean_mono _ fun c _ => ih c T i).trans_eq (mean_bind ..).symm)
  | ask x k ih =>
    refine le_trans (le_of_eq ((congrArg (fun q => mean (lawWith _ q T) _) (LawfulMonad.bind_assoc (host' e _ x u) _ _)).trans
      (mean_lawWith_seq ..))) (le_trans ?_ ((congrArg (fun q => mean (lawWith _ q (l, T)) _)
        (_root_.map_bind _ ((finder e t other pk).answer (.call x) u) _)).trans (mean_lawWith_seq ..)).ge)
    rcases x with x | c
    · simp only [host', finder, Evolving.game, mean_lawWith_map, lawWith_call]
      unfold peeks route Ahead.split
      split_ifs <;> simp only [lawWith_call, flank, mean_pure, mean_map, logs]
      exacts [ih _ _ i, mean_mono _ fun r _ => ih _ _ i]
    · refine le_trans (mean_mono _ fun r hr => ih _ _ ?_) (Eq.ge (route_off _ _ g (off_answer dis c u) ..))
      have : Leaves (·.2.pub = u.pub) ((Sch e (.hung t other pk)).answer c u) := by
        cases c <;> simp only [Evolving.answer] <;> (try split_ifs) <;> first | rfl | exact leaves_map fun _ => by (try split_ifs) <;> rfl
      rw [Holding, lawWith_leaves this T r hr]; exact i
omit dis in
theorem chance_eq (P : Prog (Probe Top) (fun _ => Node) Unit) :
    Collide.chance (.pure ()) (fun _ => unif Node) (fun _ _ y => y) (fun _ => P) =
      (mean (U (Top → Node)) fun g => val (logs g) (fun _ l => ind (Clash l)) P []).toReal := by
  have all : ∀ g l T (φ : Rec → ℝ≥0∞), (mean (lawWith (Ahead.split (.refl Top) g) (P.serve Collide.answer l) T) fun r => φ r.1.2) =
      val (logs g) (fun _ l => φ l) P l := fun g l T φ => by
    induction P generalizing l with
    | ret a => exact mean_pure ..
    | draw p k ih => exact (mean_bind ..).trans (mean_congr _ fun b _ => ih b l)
    | ask c k ih =>
      refine (mean_lawWith_seq _ _ (Collide.answer c l) _ T).trans ?_
      rw [Collide.answer, mean_lawWith_map, lawWith_call, show Ahead.split (.refl Top) g c.point T = _ from split_at (.refl Top) g _ T,
        mean_pure, val_ask]
      cases c <;> exact ih ..
  rw [Collide.chance, ← mean_ind_eq, ← Env.law_random, early (.refl Top)]
  refine congrArg _ (mean_congr _ fun g _ => ?_)
  rw [mean_lawWith_sample_seq, mean_pure, mean_lawWith_seq, ← all g [] fun _ => none]
  exact mean_congr _ fun r _ => (mean_pure ..).trans (ind_congr (by simp only [decide_eq_true_eq]; rfl))
theorem wrong_le (off : Off t other) (A : (Sch e (.hung t other pk)).Thief) (v : Gains) (hv : v.Bounds Sum.isLeft A) :
    (rom X).Pr ((fun r => r.2.2.2 = true ∧ ¬ r.Right) <$> full e (.hung t other pk) A) ≤
      v.collide 1 (2 * 2 ^ (s.h - s.g) + (s.h - s.g)) (1 / 2 ^ 256) := by
  refine le_trans ?_ (((hv 1 _).1 _ (by positivity)).2.2.1 Unit Top Node _ (.pure ()) (fun _ => unif Node) (fun _ _ y => y)
    (fun _ => finder e t other pk) (fun _ _ _ y _ => ?_) fun _ => finder_fits dis off A fun _ => rfl)
  swap
  · rw [← mean_ind, mean_ind_eq, ← U_eq, U_apply, card_node, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity)]; simp
  rw [chance_eq, Env.Pr]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => val_le _ (fun _ _ => ind_le_one _) _ _) ?_
  rw [← mean_ind_true, Env.law_map, mean_map, rom, early t]
  refine mean_mono _ fun g _ => ?_
  rw [val_eq, mean_lawWith_map, ← val_eq _ fun _ l => ind (Clash l), Relay.run]
  refine le_trans ?_ (val_aside ..).ge
  refine le_trans (le_of_eq (mean_lawWith_seq ..)) (le_trans ?_ ((congrArg (fun q => mean (lawWith _ q _) _) (_root_.map_bind _
    ((first' e (.hung t other pk)).via (looks t)) _)).trans (mean_lawWith_seq ..)).ge)
  have fv : ∀ φ, mean (lawWith (flank (logs g)) ((first' e (.hung t other pk)).via (looks t)) ([], fun _ => none)) φ =
      mean (unif Node) fun x => mean (lawWith (flank (logs g)) ((keygen (oracle e) x).via (looks t)) ([], fun _ => none)) fun k =>
      mean (lawWith (flank (logs g)) (other.via (looks t)) k.2) fun w => mean (lawWith (flank (logs g))
        ((node (fun _ _ x y => oracle t (.wide x y)) (fun c => oracle t (.join (w.1.2 c) (k.1.1 (.ofNat _ c)))) (s.h - s.g) 0).via
          (looks t)) w.2) fun r => φ ((((w.1, r.1), k.1.1), ⟨((w.1, r.1), k.1.1), k.1.2, 0, [], False⟩), r.2) := fun φ => by
    simp only [first', Evolving.game, via_map, via_bind, via_sample, via_pure, mean_lawWith_map, mean_lawWith_seq,
      mean_lawWith_sample, mean_lawWith_pure]
  refine le_trans ?_ (fv _).ge
  simp only [first', Evolving.game, mean_lawWith_map, mean_lawWith_seq _ _ (sample _),
    mean_lawWith_sample, mean_lawWith_seq _ _ (keygen _ _), mean_lawWith_seq _ _ (_ >>= _),
    mean_lawWith_seq _ _ other, mean_lawWith_seq _ _ (_ <$> _), mean_lawWith_pure, LawfulMonad.bind_assoc]
  refine mean_mono _ fun x _ => le_trans (mean_mono _ fun k _ => ?_)
    (route_off _ _ g (sim_keygen (Sim.off t) (off_oracle dis) x) ..).ge
  refine le_trans (mean_mono _ fun w _ => ?_) (route_off _ _ g off ..).ge
  have S := (Sim.shown t g).node (fun _ _ x y => shown_oracle g (.wide x y))
    (fun c => shown_oracle g (.join (w.1.2 c) (k.1.1 (.ofNat _ c)))) (s.h - s.g) 0
  obtain ⟨l, a, -, b⟩ := S.2 [] w.2
  dsimp only
  rw [S.1, a, mean_pure, mean_pure]
  exact chase dis g _ _ ⟨rfl, b⟩
omit dis in
theorem hung : Hung := fun s X Msg Pk Aux _ _ e t other pk dis off off' => by
  intro n P
  have all : Quantum.FromGains Sum.isLeft P := fun A v hv => by
    refine (forges_eq _ A).trans_le ((Env.pr_le_add_of_imp _ _ fun r _ w => ?_).trans (add_le_add
      (right_le (e := e) (T := .hung t other pk) (fun r => ?_) (fun _ _ _ => congrArg Prod.snd) A v hv) (wrong_le dis off' A v hv)))
    · by_cases c : r.Right
      exacts [.inl ⟨c, w.2⟩, .inr ⟨w.1, c⟩]
    · have o : ∀ q, (Sim.off e).rel (oracle t q) (oracle t q) := fun q =>
        off_call fun h => Set.disjoint_left.1 dis h ⟨q, rfl⟩
      exact Prog.Calls.bind (a := 0) (b := 0) off fun _ => .map ((Sim.off e).node (fun _ _ _ _ => o _) (fun _ => o _) ..)
  exact ⟨all, Quantum.Lifting.bothWays _ _ _ _ _ _ all⟩
end Vrf.Hash.Clock
