import Vrf.Hash.Lms.Witness.Forks
import Vrf.Hash.Secrecy.Witness.Pins
/-! # Pins, honest runs and attacks on secrecy -/
noncomputable section
namespace Vrf.Hash.Lms.Witness
open Classical Common Vrf.Core Vrf.Hash.Delay Vrf.Hash.Secrecy.Witness
variable {Sg Msg X : Type} {s : Shape} (e : Point s.p Sg Msg ↪ X)

theorem opens : Opens := fun _ _ _ s e n c l ⟨u, a, m⟩ => (opened_users _ _ (fun _ => rfl) ..).trans (or_congr_right
  ⟨by rintro ⟨⟨_, m'⟩, _, x, y | rfl⟩; exacts [by cases y; exact ⟨_, _, x⟩, ⟨m', _, x⟩], fun ⟨_, _, x⟩ => ⟨_, _, x, .inr rfl⟩⟩)
theorem tags : Tags := by unfold Tags; decide +kernel
theorem pins : Pins := ⟨by decide +kernel, by decide +kernel, fun _ _ => rfl, fun _ _ => rfl, ⟨stock 0 (by decide)⟩,
  fun _ _ _ => ⟨⟨.leaf 0 0 0⟩, ⟨.seed⟩, ⟨.inl 0⟩⟩⟩
theorem strings : Strings := fun p L hL => by
  refine ⟨List.finite_length_lt (Fin 256) L, ⟨fun a => (plain a).bytes, fun a b h => ?_⟩, fun _ => rfl⟩
  have short (m : Short L) : m.1.length < 2 ^ 64 := m.2.trans_le hL
  rcases encoded p (plain a) (plain b) (by cases a <;> first | trivial | exact short _) (by cases b <;> first | trivial | exact short _)
    (by rw [show (plain a).bytes = _ from h]) with k | ⟨_, _, _, _, x, n, u, v⟩
  · cases a <;> cases b <;> simp_all [plain, Subtype.ext_iff]
  · have : (plain a).bytes = (plain b).bytes := h
    rw [u, v] at this
    simp [Point.bytes, n] at this
/-- A run from any secrets and identifiers. -/
theorem from_keys {n} {S : System X (Nodes X)} {g : X → Node} {f : (Fin n → Key × Private s) → S.Pub × S.σ}
    (st : S.start = f <$> each n fun _ => (scheme s e).keygen) {α} {win : S.Goal α} {A : S.Player α}
    (h : ∀ (k : Fin n → Private s) (id : Fin n → Half), let z := f fun u => (key s (M := Id) (g ∘ e) (k u) (id u), k u)
      fixed g ((A z.1).serve S.host (z.1, z.2, []) >>= fun r => win r.1 r.2) = .pure True) :
    fixed g ((S.game win).run A ()) = .pure True := by
  refine (fixed_bind ..).trans ?_
  rw [show fixed g ((S.game win).first ()) = _ from fixed_map g S.start fun y : S.Pub × S.σ => (y.1, y.1, y.2, []), st, fixed_map,
    OneInput.fixed_each g _ _ _ fun _ => fixed_keygen g, PMF.map_comp, PMF.map_comp]
  exact (PMF.bind_map ..).trans ((congrArg _ (funext fun z => h _ _)).trans (PMF.bind_const ..))
theorem serve_left {S : System X (Nodes X)} {α : Type} (r : Prog X (Nodes X) α) (t : S.State) :
    (left r : Prog (X ⊕ S.Ask) _ α).serve S.host t = (·, t) <$> r := by
  induction r with
  | ret a => rfl
  | draw p c ih => exact congrArg _ (funext ih)
  | ask y c ih => exact congrArg _ (funext ih)
variable (g : X → Node)
theorem at_call (x) : (Sim.fixed g).rel (oracle e x) ((g ∘ e) x) := rfl
/-- The last part of a run calls the oracle alone. -/
theorem ends_left {S : System X (Nodes X)} {α β : Type} {r : Prog X (Nodes X) α} {a} (h : fixed g r = .pure a) (t : S.State)
    (w : α × S.State → Prog X (Nodes X) β) : fixed g ((left r : Prog (X ⊕ S.Ask) _ α).serve S.host t >>= w) = fixed g (w (a, t)) := by
  rw [serve_left, fixed_bind, fixed_map, h, PMF.pure_map, PMF.pure_bind]
theorem signs (Z : (scheme s e).Users) (U : Fin Z.n → Private s × Private s) (pk u x a) :
    fixed g (((scheme s e).system Z).act pk (.prove u x a) U) =
    .pure ((some (sign s (M := Id) (g ∘ e) (U u).2 (pk u) x.1 a.1 a.2), ()), U) :=
  (OneInput.fixed_map_pure _ (OneInput.fixed_map_pure _ (sim_sign s _ (at_call e g) ..))).trans (by simp)
theorem honest : Honest := fun _ _ X _ _ s e n b => by
  refine ⟨fun u x a => ?_, fun due A => ((correct_of (scheme s e) (tabled_rom X) fun g k hk x a => ?_).2 _ due A).1⟩
  · rw [System.chance, Env.Pr, rom, Env.law_random, lazy_of_fixed _ (p' := pure True) fun g => from_keys e rfl fun k id => ?_]
    · simp [lazy_pure]
    refine (step (signs e g _ _ _ u x a) ..).trans ((fixed_bind g (verify s (oracle e) _ x.1 x.2 _) _).trans ?_)
    rw [show fixed g (verify ..) = _ from sim_verify s _ (at_call e g) .., PMF.pure_bind, fixed_bind,
      show fixed g (System.output ..) = _ from OneInput.fixed_map_pure _ (sim_eval s _ (at_call e g) ..), PMF.pure_bind, correct.1]
    exact congrArg PMF.pure (eq_true ⟨nofun, rfl⟩)
  · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_keygen g ▸ hk)
    have p : fixed g ((scheme s e).prove _ _ x a) = _ := OneInput.fixed_map_pure _ (sim_sign s _ (at_call e g) (keep s z.2.1 z.2.2)
      (key s (M := Id) (g ∘ e) (keep s z.2.1 z.2.2) (cut 16 z.1)) ..)
    refine ⟨fun r hr => by rw [p] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; rfl, fun b => ?_⟩
    rw [Scheme.fails, fixed_bind, show fixed g ((scheme s e).eval ..) = _ from OneInput.fixed_map_pure _ (sim_eval s _ (at_call e g) ..),
      PMF.pure_bind, fixed_bind, p, PMF.pure_bind]
    refine (OneInput.fixed_map_pure _ (sim_verify s _ (at_call e g) ..)).trans ?_
    rw [correct.1]; simp
theorem level : Level := fun b => by
  have v : calls (stock 20 (by decide) b) = 8694 := by norm_num [calls]
  have m : made (stock 20 (by decide) b) = 2 ^ 20 * 8707 := by norm_num [made]
  simp only [v, m]
  refine ⟨trivial, by norm_num [Hash.birthday], (div_le_div_of_nonneg_right (min_le_left ..) (by positivity)).trans_lt ?_, by norm_num,
    by norm_num, fun _ _ _ _ s e n c A hn => ?_, by norm_num, by norm_num [Hash.birthday], by norm_num [Hash.birthday]⟩
  · have : √(2 * 2 ^ 64 * 2 ^ 64 : ℝ) ≤ 1.5 * 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    refine lt_of_le_of_lt (by gcongr) (?_ : (2 * (1.5 * 2 ^ 64) + _) ^ 2 * _ / _ < (_ : ℝ))
    norm_num
  · have n' : (n : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hn
    have k : (n ^ 2 / 2 ^ 129 : ℝ) ≤ (2 ^ 20) ^ 2 / 2 ^ 129 := by gcongr
    have r : √(((2 ^ 64 : ℕ) : ℝ) * (2 ^ 64 : ℕ) * (1 / 2 ^ 256)) = 1 / 2 ^ 64 :=
        Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity) |>.2 (by norm_num)
    have one {q d h : ℕ} (u : Plays Sum.isLeft q d h A) := ((secret _ _ _ s e n c).ideal A q d h u).2
    refine ⟨fun u => lt_of_le_of_lt (one u) ?_, fun u => lt_of_le_of_lt (one u) ?_⟩
    · norm_num at k ⊢; linarith
    · rw [r]; norm_num at k ⊢; linarith
theorem one_call (x) : (Cost.calls _ All).le (oracle e x) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem exposed : Exposed := fun Sg Msg X _ _ s e => by
  obtain ⟨m, m', ne⟩ := exists_pair_ne Msg
  let q : Fin (2 ^ s.h) := 0
  refine ⟨loses_of card_node (fun pk => .ask (.inr (.act (.prove 0 (q, m) (Classical.arbitrary _, 0)))) fun π =>
      π.1.elim (pure []) fun π => left do
      pure [((0, q, m'), ← oracle e (.output (pk 0) (ix q) (← extract s (oracle e) (pk 0).salt q π) m'))])
      (fun _ => ⟨Nat.zero_le _, fun ⟨π, _⟩ => ?_⟩) fun g => from_keys e rfl fun k id => ?_,
    loses_of card_node (fun pk => .ask (.inr (.act (.corrupt 0))) fun k => k.elim (pure []) fun k => left do
      pure [((0, q, m), ← eval s (oracle e) k (pk 0) q m)])
      (fun _ => ⟨Nat.zero_le _, fun k => ?_⟩) fun g => from_keys e rfl fun k id => ?_⟩
  · cases π
    · trivial
    · exact Core.Proof.calls_left.2 (Law.calls_mono (n := 1 + (s.p * s.top + 1) + 1) (calls_seq (cost_extract s _ (one_call e) ..) fun _ =>
        ⟨le_rfl, fun _ => trivial⟩) (by simp; omega))
  · refine (step (signs e g _ _ _ 0 _ _) ..).trans ((ends_left g ((fixed_bind ..).trans ((congrArg (PMF.bind · _)
      (sim_extract s _ (at_call e g) ..)).trans (PMF.pure_bind ..))) ..).trans ?_)
    refine (fixed_bind ..).trans ((congrArg (PMF.bind · _) (OneInput.fixed_map_pure _ (OneInput.fixed_map_pure _
      (sim_eval s _ (at_call e g) ..)))).trans ((PMF.pure_bind ..).trans (win ⟨⟨?_, by simp⟩, ?_⟩)))
    · simp [System.Opened, System.acts, List.suffix_cons_iff, ne.symm]
    · refine congrArg (fun K => some (g (e (.output _ (ix q) K m'))))
          (?_ : once s (M := Id) (g ∘ e) (k 0) (key s (M := Id) (g ∘ e) (k 0) (id 0)).salt q =
        extractI s (g ∘ e) (key s (M := Id) (g ∘ e) (k 0) (id 0)).salt q _)
      rw [show (key s (M := Id) (g ∘ e) (k 0) (id 0)).salt = _ from Table.salt_append ..]
      exact (extract_sign ..).symm
  · cases k
    · trivial
    · exact Core.Proof.calls_left.2
          ((Cost.calls _ All).bind_pure (calls_seq (b := 1) (cost_once s _ (one_call e) ..) fun _ => one_call e _))
  · refine (step (S := (scheme s e).system { n := 1, shows := fun x y => y.1 = x.1, corrupt := true, theft := fun _ => ∅ })
      (a := .corrupt 0) (r := some (k 0)) (σ' := fun i => (k i, k i)) rfl ..).trans
          ((ends_left g (OneInput.fixed_map_pure _ (sim_eval s _ (at_call e g) ..)) ..).trans ?_)
    refine (fixed_bind ..).trans ((congrArg (PMF.bind · _) (OneInput.fixed_map_pure _ (OneInput.fixed_map_pure _
      (sim_eval s _ (at_call e g) ..)))).trans ((PMF.pure_bind ..).trans (win ⟨⟨?_, by simp⟩, rfl⟩)))
    simp [System.Opened, System.acts, List.suffix_cons_iff]
theorem guessed {S : System X (Nodes X)} {x a t} {f : Node → S.Out} (h : fixed g (S.output t.1 a t.2.1) = .pure (some (f (g x))))
    (k : System.Fresh t.2.2 a) :
        fixed g ((Prog.ask (.inl x) fun y => .ret [(a, f y)]).serve S.host t >>= fun r => S.predicts 1 r.1 r.2) = .pure True :=
  (fixed_bind g ((fun y => System.Fresh t.2.2 a ∧ y = some (f (g x))) <$> S.output t.1 a t.2.1) _).trans
    ((congrArg (PMF.bind · _) (OneInput.fixed_map_pure _ h)).trans ((PMF.pure_bind ..).trans (win ⟨k, rfl⟩)))
theorem head_path (g : Point s.p Sg Msg → Node) (hs : 0 < s.h) (k pk msg C) :
    (sign s (M := Id) g k pk 1 msg C).2.2.2.headD 0 = leaf s (M := Id) g k pk.salt 0 := by
  show (siblingsI _ _ s.h 1).headD 0 = _
  obtain ⟨h, k⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [siblingsI_eq, k, List.range_succ_eq_map]; rfl
theorem needsK : NeedsK := fun Sg Msg X _ _ s e => by
  obtain ⟨m⟩ : Nonempty Msg := inferInstance
  obtain ⟨a⟩ : Nonempty Sg := inferInstance
  refine ⟨loses_of card_node (fun pk => .ask (.inl (e (.output (pk 0) (ix 0) 0 m))) fun y => .ret [((0, 0, m), y)])
      (fun _ => ⟨le_rfl, fun _ => trivial⟩) fun g => from_keys e rfl fun k id => win ⟨⟨by simp [System.Opened, System.acts], by simp⟩, rfl⟩,
    fun hs => ?_⟩
  have one : 1 < 2 ^ s.h := Nat.one_lt_two_pow hs.ne'
  refine loses_of card_node (fun pk => .ask (.inr (.act (.prove 0 (⟨1, one⟩, m) (a, 0)))) fun π =>
      .ask (.inl (e (.output (pk 0) (ix 0) (π.1.elim 0 (·.2.2.2.headD 0)) m))) fun y => .ret [((0, 0, m), y)])
    (fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun g => from_keys e rfl fun k id => ?_
  have ev (pk z) : fixed g ((other s e (leaf s (oracle e))).output pk (0, 0, m) z) =
      .pure (some (g (e (.output (pk 0) (ix 0) (leaf s (M := Id) (g ∘ e) (z 0).1 (pk 0).salt 0) m)))) :=
    (fixed_bind ..).trans ((congrArg (PMF.bind · _) (sim_leaf s _ (at_call e g) ..)).trans (PMF.pure_bind ..))
  refine (step (S := other s e _) (signs e g { n := 1, shows := fun x y => y.1 = x.1, corrupt := false } _ _
      (0 : Fin 1) (⟨1, one⟩, m) (a, 0)) ..).trans ?_
  refine guessed (S := other s e _) g (f := fun y => y) ((ev ..).trans (congrArg (fun K => PMF.pure (some (g (e (.output _ (ix 0) K m)))))
    (head_path (g ∘ e) hs ..).symm)) ⟨?_, by simp⟩
  exact fun o => ((opens _ _ _ s e 1 false [(.prove 0 (⟨1, one⟩, m) (a, 0), true)] (0, 0, m)).1 o).elim (by simp) fun ⟨_, _, u⟩ => by
    have := List.mem_singleton.1 u; injection this with v; injection v with _ w; exact absurd (congrArg (·.1.1) w) zero_ne_one
end Vrf.Hash.Lms.Witness
