import Vrf.Hash.Audit.Proof.Truncated
/-! # Small runs that fix the games -/
noncomputable section
namespace Vrf.Hash.Audit.Witness
open Classical Common Vrf.Core
open Quantum hiding mean mean_bind mean_map

/-! ## SM-TCR -/
abbrev Z := Bool × Unit × Bool
abbrev Moves := Two (fun _ : Z => Bool) (Move.Reply (T := Unit) (In := Bool) Bool Bool)
def hash (P : Bool) (t : Unit) (x : Bool) : Prog Z (fun _ => Bool) Bool := id <$> call (P, t, x)
/-- Makes the listed moves and names the input x. -/
def moves (l : List (Move Unit Bool)) (x : Bool) : Finder (fun _ : Z => Bool) Bool Unit Bool Bool :=
  fun _ => l.foldr (fun m p => .ask (.inr m) fun _ => p) (.ret ((), x))
/-- Under the constant hash another input wins. The target itself, a repeated tweak, a target after the salt and no target
lose. On a random oracle with one-bit values a guess wins with chance 1/2, which is the bound. -/
def Tcr : Prop := let w := smtcr (.fixed fun _ => false) hash
  w (moves [.target () false, .reveal] true) = 1 ∧ w (moves [.target () false] false) = 0 ∧
  w (moves [.target () false, .target () false] true) = 0 ∧ w (moves [.reveal, .target () false] true) = 0 ∧ w (moves [] true) = 0 ∧
  Targets (moves [.target () false] true) 1 ∧ ¬ Targets (moves [.target () false] true) 0 ∧
  Spread (unif Bool) (1 / 2) ∧ smtcr (.random fun _ => unif Bool) hash (moves [.target () false] true) = 1 / 2

/-! ## The audit -/
abbrev one : Kind := .table 1 (by decide)
abbrev Y (Salt : Type) := Pt one Salt Unit
abbrev id' (Salt : Type) : Y Salt ↪ Y Salt := .refl _
def fork (x y : Half) (a b : Half) (c : Fin (2 ^ 1) := 0) : Fork one := ((c, 0), (x, [a]), (y, [b]))
def owner (sends : Bool) (f : Fork one) : Owner (Y Half) one Half :=
  fun _ => if sends then .ask (.inr (0, 0)) fun _ => .ret f else .ret f
/-- Under the constant hash two proofs open, at either slot. Equal proofs and an owner with no key lose. Two paths for one secret need the
term for SM-TCR, and the reductions need their calls and targets. -/
def Audited : Prop := let E := Env.fixed (R := Nodes (Y Half)) fun _ => 0; let e := id' Half
  (∀ c, forks (oracle e) E (owner true (fork 0 1 0 0 c)) = 1) ∧ forks (oracle e) E (owner true (fork 0 0 0 0)) = 0 ∧
  forks (oracle e) E (owner false (fork 0 1 0 0)) = 0 ∧
  collision E (oracle e) ((toCollision e).run (owner true (fork 0 0 0 1)) ()) = 0 ∧
  smtcr E (th (oracle e)) ((toTarget e).run (owner true (fork 0 0 0 1))) = 1 ∧
  ¬ AddsCalls (toCollision e) Sum.isLeft All 1 ∧ ¬ AddsCalls (toTarget e) Sum.isLeft Sum.isLeft 5 ∧
  ¬ Targets ((toTarget e).run (owner true (fork 0 0 0 1))) 2 ∧
  (∀ c, forksHashed (id' Node) (.fixed fun _ => 0) (pure (0, 0, fork 0 1 0 0 c)) = 1) ∧
  forksHashed (id' Node) (.fixed fun _ => 0) (pure (0, 0, fork 0 0 0 0)) = 0

/-! ## The deadline -/
def steps (l : List (Unit ⊕ Step Unit Bool)) (r : Claim Unit Bool Bool 0) :
    Unit → Prog _ (Two (fun _ : Unit => Bool) (Step.Reply (Acc := Unit) (N := Bool) Bool)) (Claim Unit Bool Bool 0) :=
  fun _ => l.foldr (fun m p => .ask m fun _ => p) (.ret r)
abbrev clock (q₀ : ℕ) := deadline (S := Bool) (Acc := Unit) (fun _ _ _ => call (R := fun _ : Unit => Bool) ()) .inl .inr (unif Bool) 0 q₀
/-- Under the constant hash two proofs open. A call too many before the deadline, a root before the beacon, another root
and equal proofs lose. Calls at other times are free. -/
def Timed : Prop :=
  let w (q₀ l r) := (Env.fixed fun _ => false).Pr ((clock q₀).run (steps l r) ())
  let two : Claim Unit Bool Bool 0 := ((), 0, (false, []), (true, []))
  w 0 [.inl (), .inr .beacon, .inr (.register fun _ => false), .inl ()] two = 1 ∧
  w 0 [.inr .beacon, .inl (), .inr (.register fun _ => false)] two = 0 ∧
  w 1 [.inr .beacon, .inl (), .inr (.register fun _ => false)] two = 1 ∧
  w 0 [.inr (.register fun _ => false), .inr .beacon] two = 0 ∧
  w 0 [.inr .beacon, .inr (.register fun _ => true), .inr (.register fun _ => false)] two = 0 ∧
  w 0 [.inr .beacon, .inr (.register fun _ => false)] ((), 0, (true, []), (true, [])) = 0
/-- The types in the claims have members. -/
def Members : Prop := (∀ k : Kind, Nonempty k.Pos) ∧ Nonempty (Fin (2 ^ 64) ↪ Half) ∧
  ∃ A : Attacker Unit _ (Desk (Y Half) one Half) (Fork one), A.Caps Sum.isLeft 1 1 1 0 ∧ ∀ d h, ¬ A.Caps Sum.isLeft 1 0 d h

theorem pr_eq {Q : Type} {R : Q → Type} (g : (x : Q) → R x) {p : Prog Q R Prop} {a : Prop} (h : fixed g p = .pure a) :
    (a → (Env.fixed g).Pr p = 1) ∧ (¬ a → (Env.fixed g).Pr p = 0) := by
  rw [Env.Pr, Env.law_fixed, h]; exact ⟨fun t => by simp [t], fun t => by simp [t, PMF.pure_apply]⟩
theorem fixed_moves (l x) (s : List (Unit × Bool) × Bool) (h : ∀ P, fixed (fun _ => false)
    ((moves l x ()).serve (challenge hash).host (P, [], false)) = .pure (((), x), P, s)) :
    fixed (fun _ => false) ((challenge hash).run (moves l x) ()) =
        .pure (∃ y, ((), y) ∈ s.1 ∧ (s.1.map Prod.fst).Nodup ∧ x ≠ y ∧ false = false) := by
  refine (congrArg (unif Bool).bind (funext fun P => (fixed_bind _
    ((moves l x ()).serve (challenge hash).host (P, [], false)) _).trans ?_)).trans (PMF.bind_const ..)
  erw [h P, PMF.pure_bind]
  exact fixed_last (Th := hash) (f := fun _ _ _ => false) (fun _ _ _ => rfl) ..
theorem tcr : Tcr := by
  refine ⟨(pr_eq _ (fixed_moves _ _ ([((), false)], true) fun _ => rfl)).1 (by simp),
    (pr_eq _ (fixed_moves _ _ ([((), false)], false) fun _ => rfl)).2 (by simp),
    (pr_eq _ (fixed_moves _ _ ([((), false), ((), false)], false) fun _ => rfl)).2 (by simp),
    (pr_eq _ (fixed_moves _ _ ([], true) fun _ => rfl)).2 (by simp), (pr_eq _ (fixed_moves _ _ ([], false) fun _ => rfl)).2 (by simp),
    ⟨le_rfl, fun _ => trivial⟩, fun h => absurd h.1 (by decide), spread_unif _ (by simp), ?_⟩
  have (P : Bool) : lazy (fun _ : Z => unif Bool) ((moves [.target () false] true ()).serve (challenge hash).host (P, [], false) >>=
      fun r => (challenge hash).last r.1 r.2) (fun _ => none) = (unif Bool).bind fun a => (unif Bool).bind fun b => .pure (b = a) := by
    refine congrArg (unif Bool).bind (funext fun a => ?_)
    show lazy _ ((challenge hash).last ((), true) (P, [((), false)], false)) _ = _
    simp only [challenge, List.lookup_cons_self, Option.elim]
    show lazy _ (.ask (P, (), true) fun _ => .ask (P, (), false) fun _ => .ret _) _ = _
    simp [lazy]
  rw [smtcr, Env.Pr, Env.law_random]
  refine (congrArg (fun l : PMF Prop => (l True).toReal) ((congrArg (unif Bool).bind (funext this)).trans (PMF.bind_const ..))).trans ?_
  simp only [← mean_ind_true, mean_bind, mean_pure, mean_ind_eq, unif_apply, Common.mean_const]; simp
theorem ne01 : (0 : Half) ≠ 1 := fun h => absurd (congrFun h 0) (by decide)
theorem forked_iff {Salt : Type} (s : Salt) (x y a b c) : forked (M := Id) (fun _ : Y Salt => (0 : Node))
    (audit (M := Id) (fun _ : Y Salt => (0 : Node)) 0 0 s) (fork x y a b c) ↔ (x, a) ≠ (y, b) :=
  ⟨fun h t => h.2.2 (by cases t; rfl), fun h => ⟨(opens_iff ..).2 ⟨rfl, by fin_cases c <;> rfl⟩,
    (opens_iff ..).2 ⟨rfl, by fin_cases c <;> rfl⟩, fun t => h (by cases t; rfl)⟩⟩
theorem fixed_forks (x y a b c) :
    fixed (fun _ => 0) ((around call (fun ρ v => sample (unif Half) >>= fun s => (s, ·) <$> audit (oracle (id' Half)) ρ v s)
    False (forked (oracle (id' Half)))).run (owner true (fork x y a b c)) ()) = .pure ((x, a) ≠ (y, b)) := by
  have H := sim_oracle (id' Half) fun _ => 0
  rw [fixed_around _ _ (t := fun s m => audit (M := Id) (fun _ => 0) m.1 m.2 s) fun s m => by rw [fixed_map, sim_audit _ H, PMF.pure_map]]
  refine (congrArg _ (funext fun s => ?_)).trans (PMF.bind_const ..)
  simp only [owner, if_true, lawWith, play, PMF.pure_bind, Option.none_or, Option.elim]
  rw [sim_forked _ H]; exact congrArg _ (propext (forked_iff ..))
theorem fixed_hashed (x y a b c) : fixed (fun _ => 0) (do
    let (ρ, v, f) ← (pure (0, 0, fork x y a b c) : Prog _ (Nodes _)
        (Str one.own × one.Heads × Fork one)); let salt ← oracle (id' Node) (.heads v)
    forked (oracle (id' Node)) (← audit (oracle (id' Node)) ρ v salt) f) = .pure ((x, a) ≠ (y, b)) := by
  have H := sim_oracle (id' Node) fun _ => 0
  refine (fixed_bind _ (audit (oracle (id' Node)) 0 0 0) _).trans ?_
  rw [sim_audit _ H, PMF.pure_bind, sim_forked _ H]; exact congrArg _ (propext (forked_iff ..))
theorem audited : Audited := by
  have c : collision (Env.fixed (R := Nodes (Y Half)) fun _ => 0) (oracle (id' Half))
      ((toCollision (id' Half)).run (owner true (fork 0 0 0 1)) ()) = 0 := tabled_zero (Lifting.tabled_fixed ..) fun g => by
    rw [fixed_collision]
    refine bind_true_zero fun u hu => ?_
    obtain ⟨s, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    erw [fixed_compare _ (sim_head _ (sim_logged _ g) _ _ _) (sim_head _ (sim_logged _ g) _ _ _), lastDiff_self] at hu
    cases (PMF.mem_support_pure_iff ..).1 hu
    simp [Collides, PMF.pure_apply]
  have f := (pr_eq _ (fixed_forks 0 0 0 1 0)).1 (by simp [ne01])
  have r := forks_le (id' Half) _ (owner true (fork 0 0 0 1)) (Lifting.tabled_fixed (fun _ => 0) _)
  refine ⟨fun _ => (pr_eq _ (fixed_forks ..)).1 (by simp [ne01]), (pr_eq _ (fixed_forks ..)).2 (by simp),
      (pr_eq _ (a := False) rfl).2 id, c,
    le_antisymm (Env.pr_le_one ..) (by rw [c, zero_add] at r; exact f.ge.trans r), fun h => ?_, fun h => ?_, fun h => ?_,
    fun _ => (pr_eq _ (fixed_hashed ..)).1 (by simp [ne01]), (pr_eq _ (fixed_hashed ..)).2 (by simp)⟩
  · exact absurd ((h (owner true (fork 0 0 0 1)) 0 ⟨le_rfl, fun _ => trivial⟩ 0 (by simp)).2 0).1 (by decide)
  · have := h (owner true (fork 0 0 0 1)) 0 ⟨le_rfl, fun _ => trivial⟩
    exact absurd ((((((((((this.2 none).2 none).2 none).2 0).2 0).2 0).2 0).2 0).2 0).1) (by decide)
  · exact absurd ((h.2 none).2 none).1 (by decide)
theorem fixed_steps (q₀ l r) (s : Option (Unit → Bool) × ℕ) (h : fixed (fun _ => false) ((steps l r ()).serve (clock q₀).host
    (none, none, 0)) =
      (unif Bool).bind fun b => .pure (r, some b, s)) (e₁ : r.2.2.1.2 = []) (e₂ : r.2.2.2.2 = []) :
    fixed (fun _ => false) ((clock q₀).run (steps l r) ()) =
      .pure (∃ v ∈ s.1, s.2 ≤ q₀ ∧ false = v () ∧ r.2.2.1 ≠ r.2.2.2) := by
  refine (fixed_bind _ ((steps l r ()).serve (clock q₀).host (none, none, 0)) _).trans ?_
  erw [h, PMF.bind_bind]
  refine (congrArg _ (funext fun b => (PMF.pure_bind ..).trans ?_)).trans (PMF.bind_const ..)
  obtain ⟨a, c, ⟨x, p⟩, y, p'⟩ := r
  obtain ⟨_ | v, n⟩ := s
  · exact congrArg PMF.pure (by simp)
  · cases e₁; cases e₂
    exact congrArg PMF.pure (by simp)
theorem timed : Timed :=
  ⟨(pr_eq _ (fixed_steps _ _ _ (some fun _ => false, 0) rfl rfl rfl)).1 (by simp),
    (pr_eq _ (fixed_steps _ _ _ (some fun _ => false, 1) rfl rfl rfl)).2 (by simp),
    (pr_eq _ (fixed_steps _ _ _ (some fun _ => false, 1) rfl rfl rfl)).1 (by simp),
    (pr_eq _ (fixed_steps _ _ _ (none, 0) rfl rfl rfl)).2 (by simp),
    (pr_eq _ (fixed_steps _ _ _ (some fun _ => true, 0) rfl rfl rfl)).2 (by simp),
    (pr_eq _ (fixed_steps _ _ _ (some fun _ => false, 0) rfl rfl rfl)).2 (by simp)⟩
theorem members : Members := by
  refine ⟨fun k => ⟨(0, k.first)⟩, Function.Embedding.nonempty_of_card_le (by simp), ?_⟩
  obtain ⟨A, c, -, n, -⟩ := Hop.Witness.slot _ _ _ _ Sum.isLeft (owner true (fork 0 0 0 0)) 0 (.inl (.heads 0)) rfl
    fun _ => ⟨le_rfl, fun _ => trivial⟩
  exact ⟨A, c, n ⟨()⟩⟩
end Vrf.Hash.Audit.Witness
