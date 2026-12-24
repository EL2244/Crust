import Vrf.Hash.Lottery.Proof.Small
import Vrf.Hash.Lottery.Proof.Real
/-! # Variants that give away a later slot lose the game on secrecy -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Common.Prog Quantum Quantum.Textbook Function Terms
open scoped ENNReal
variable {X : Type} (e : Point Node Node Draw ↪ X)
def guess (seed : Node) (t : Fin 2) : Program X Node (Option Candidate) := do
  (small 2 half).candidate ((small 2 half).outputs (oracle e) seed (← ChainTree.key (oracle e) (small 2 half).shape seed))
    (fun _ => 0) (known [fun _ => 0]) t
theorem sees_eq (seed t) : sees e seed t = Core.left (guess e seed t) >>= fun c =>
    .ask (.inr (.value 0 t)) fun y => .ret (c.isSome = y.isSome) := rfl
theorem calls_sees (seed t) : Law.Calls Sum.isLeft (sees e seed t) 32 := by
  have : Law.Plain (fun _ => true) (guess e seed t) 32 := (((small 2 half).plain_key e _).bind fun pk =>
    (plain_map ((small 2 half).plain_run (fun _ => plain_map ((small 2 half).plain_outputs e ..) _)
      (fun _ => (small 2 half).plain_outputs e ..) ..) _).mono (show _ ≤ 16 by
        have := t.2; simp [small, shape, per]; omega)).mono (by decide)
  rw [sees_eq]
  refine Hop.calls_add (m := 0) (n := 32) ?_ fun _ => by exact ⟨le_rfl, fun _ => trivial⟩
  rw [← one_mul 32]
  exact Hop.calls_via this.calls fun _ => by exact ⟨le_rfl, fun _ => trivial⟩
theorem serve_left {Q' Z σ α : Type} {R' : Q' → Type} {V : Z → Type} (h : (x : X ⊕ Q') → σ → Prog Z V (Two (fun _ => Node) R' x × σ))
    (p : Program X Node α) (s : σ) : (Core.left p).serve h s = p.serve (fun x => h (.inl x)) s := by
  rw [Core.left, Common.serve_via]; simp only [serve_call]
/-- Under each hash the attacker who holds the seed is right. -/
theorem fixed_sees (H : X → Node) (c : Variant X) (s : c.σ) (seed pk) (t : Fin 2)
    (hk : pk = ChainTree.key (M := Id) (H ∘ e) (small 2 half).shape seed) (h1 : ∀ x s, c.host (.inl x) s = (·, s) <$> call x)
    (h2 : c.host (.inr (.value 0 t)) s = (fun y => (y.map (·.output), s)) <$> (small 2 half).candidate
      ((small 2 half).outputs (oracle e) seed pk) (fun _ => 0) (known [fun _ => 0]) t) :
    fixed H ((sees e seed t).serve c.host s) = .pure (True, s) := by
  have a (pk) := (small 2 half).sim_candidate (Hash.Sim.fixed H) ((small 2 half).sim_outputs (Hash.Sim.fixed H)
    (H := oracle e) (H' := H ∘ e) (fun _ => rfl) seed pk) (fun _ => 0) (known [fun _ => 0]) t
  rw [sees_eq, serve_seq, serve_left, funext₂ h1, serve_still, via_self, bind_map_left, Bias.fixed_seq, guess, Bias.fixed_seq, fixed_key,
    PMF.pure_bind, a, PMF.pure_bind, Prog.serve, h2, ← Common.bind_eq, bind_map_left, Bias.fixed_seq, hk, a, PMF.pure_bind]
  simp [Prog.serve, fixed]
theorem due (t : Fin 2) : (small 2 half).Due [fun _ => 0] t := Nat.div_lt_one_iff two_pos |>.2 t.2
theorem sure {p : Program X Node Prop} (h : ∀ H, fixed H p = .pure True) : (rom X).Pr p = 1 := by
  have := Bias.random_le (p := (pure True : Program X Node Prop)) (p' := p) (φ := ind) (φ' := ind) fun H => by rw [h]; exact le_rfl
  rw [show random (pure True : Program X Node Prop) = .pure True from rfl, Common.mean_pure, ind_true, mean_ind_true] at this
  rw [Env.Pr, rom, Env.law_random]
  exact congrArg ENNReal.toReal (le_antisymm (PMF.coe_le_one ..) this)
theorem fixed_first (H : X → Node) {α} (f : _ → Program X Node α) (a : α)
    (h : ∀ k : Fin 1 → Node × Node, (k 0).1 = ChainTree.key (M := Id) (H ∘ e) (small 2 half).shape (k 0).2 → fixed H (f k) = .pure a) :
    fixed H (each 1 (fun _ => (ChainTree.scheme e (small 2 half).shape).keygen) >>= f) = .pure a := by
  simp only [each, LawfulMonad.bind_assoc, pure_bind, Bias.fixed_seq, fixed_sample, fixed_key, PMF.pure_bind]
  rw [show (fun s => fixed H (f (Fin.cons (_, s) Fin.elim0))) = fun _ => PMF.pure a from funext fun s => h _ rfl, PMF.bind_const]
theorem small_lottery : (small 2 half).lottery =
    (small 2 half).trial.bind fun a => (small 2 half).trial.map fun b => (small 2 half).pick 0 0 [a, b] := by
  rw [lottery, trials, show (small 2 half).slots / (small 2 half).window = 1 by simp [small], show (small 2 half).window = 2 from rfl]
  simp [List.replicate, PMF.monad_map_eq_map, PMF.map_bind, Bind.bind, Pure.pure, PMF.pure_map]
  rfl
theorem mean_coin (φ : Option Node → ℝ≥0∞) : mean (small 2 half).trial φ = 2⁻¹ * mean (unif Node) (fun y => φ (some y)) + 2⁻¹ * φ none := by
  have p : (small 2 half).cap.real = 2⁻¹ := by simp [small, half, Rate.real]
  rw [mean_trial, Terms.q, p, show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos]; simp
theorem half_right (c : Bool) : mean (small 2 half).trial (fun b => ind (c = b.isSome)) = 2⁻¹ := by
  rw [mean_coin]; cases c <;> simp
variable (M : Terms.Sim X 1)
/-- In the ideal game the guess reads only what lies below u. -/
theorem ideal_sees (seed t σ L u) : Prod.fst <$> (sees e seed t).serve (M.game (small 2 half)).host (σ, [fun _ => 0], L, u) =
    (fun c => c.1.isSome = ((L 0).find? (·.slot = t.val)).isSome) <$> (guess e seed t).serve (fun x σ => M.oracle x σ ((small 2 half).below L u)) σ := by
  erw [sees_eq, serve_seq, serve_left, ← serve_abs (fun σ => (σ, [fun _ => 0], L, u)) (h := fun x σ => M.oracle x σ ((small 2 half).below L u))
    (fun _ _ => rfl), bind_map_left, _root_.map_bind, ← bind_pure_comp]
  refine congrArg _ (funext fun c => ?_)
  simp only [Prog.serve, Sim.game, if_pos (due t)]
  simp [Prog.pure_eq, Prog.bind, Law.map_eq]
theorem ideal_eq (A : (small 2 half).Player 1 X) : M.ideal (small 2 half) A = (mean (small 2 half).trial fun a => mean (small 2 half).trial fun b =>
    mean (lazy M.ν (M.start >>= fun y => Prod.fst <$> (A y.1).serve (M.game (small 2 half)).host
      (y.2, [], fun _ => (small 2 half).pick 0 0 [a, b], fun _ _ => 0)) fun _ => none) ind).toReal := by
  rw [Sim.ideal, Env.Pr, Env.law_random, ← mean_ind_true]
  refine congrArg _ ((Common.mean_bind ..).trans ?_)
  simp only [each, small_lottery, mean_bind', Common.mean_bind, Common.mean_map, mean_pure']
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg (mean · ind) (congrArg (lazy _ · _) ?_)))
  refine (bind_map_left (m := Prog _ M.V) ..).trans (congrArg _ (funext fun y => (bind_pure_comp ..).trans ?_))
  rw [show Fin.cons ((small 2 half).pick 0 0 [a, b]) Fin.elim0 = fun _ : Fin 1 => (small 2 half).pick 0 0 [a, b] from
    funext fun i => by fin_cases i; rfl]
theorem serve_ask {Q Q' σ α : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {x s r s'}
    (k : R x → Prog Q R α) (e : h x s = .ret (r, s')) : (Prog.ask x k).serve h s = (k r).serve h s' := by rw [Prog.serve, e]; rfl
theorem fixed_last (H : X → Node) {σ} {p : Program X Node (Prop × σ)} {s} (h : fixed H p = .pure (True, s)) :
    fixed H (p >>= fun r => pure r.1) = .pure True := by rw [Bias.fixed_seq, h, PMF.pure_bind]; rfl
theorem seer_real : (rom X).Pr ((careless e).run (seer e) ()) = 1 := sure fun H => by
  have : (careless e).run (seer e) () = each 1 (fun _ => (ChainTree.scheme e (small 2 half).shape).keygen) >>= fun k =>
      (seer e fun i => (k i).2).serve (careless e).host (k, []) >>= fun r => pure r.1 :=
    (bind_map_left ..).trans (bind_map_left ..)
  rw [this]
  refine fixed_first e H _ _ fun k hk => fixed_last H (s := (k, [fun _ => 0])) ?_
  erw [seer, serve_ask (h := (careless e).host) (s' := (k, [fun _ => 0])) _ rfl]
  exact fixed_sees e H (careless e) _ _ _ 0 hk (fun _ _ => rfl) (if_pos (due 0))
theorem reader_real : (rom X).Pr ((leaky e).run (reader e) ()) = 1 := sure fun H => by
  have : (leaky e).run (reader e) () = each 1 (fun _ => (ChainTree.scheme e (small 2 half).shape).keygen) >>= fun k =>
      (reader e fun i => (k i).1).serve (leaky e).host (k, []) >>= fun r => pure r.1 := bind_map_left ..
  rw [this]
  refine fixed_first e H _ _ fun k hk => fixed_last H (s := (k, [fun _ => 0])) ?_
  have hh : (leaky e).host (.inr (.claim 0 (0 : Fin 2) half)) (k, [fun _ => 0]) = (fun c => (c.map fun z => (z.1, (k 0).2, []), k, [fun _ => 0])) <$>
      (small 2 half).claim (oracle e) (k 0).2 (k 0).1 (fun _ => 0) (known [fun _ => 0]) (0 : Fin 2) half := by
    simp only [leaky, alone, game, if_pos (show (small 2 half).Due [fun _ => 0] (0 : Fin 2) from one_pos), Functor.map_map]
  erw [reader, serve_ask (h := (leaky e).host) (s' := (k, [fun _ => 0])) _ rfl, Prog.serve, hh, Law.map_bind, ← Common.bind_eq,
    Bias.fixed_seq, fixed_claim, PMF.pure_bind]
  generalize (small 2 half).claim (M := Id) (H ∘ e) (k 0).2 (k 0).1 (fun _ => 0) (known [fun _ => 0]) (0 : Fin 2) half = c
  cases c with
  | none => rfl
  | some z =>
    erw [Option.map_some, Option.elim_some]
    exact fixed_sees e H (leaky e) _ _ _ 1 hk (fun _ _ => rfl) (if_pos (due 1))
theorem seer_ideal : M.ideal (small 2 half) (seer e) = 1 / 2 := by
  have (a b) (y : _ × M.σ) : Prod.fst <$> (seer e y.1).serve (M.game (small 2 half)).host
      (y.2, [], fun _ => (small 2 half).pick 0 0 [a, b], fun _ _ => 0) = (fun c => c.1.isSome = a.isSome) <$>
        (guess e (y.1 0) 0).serve (fun x σ => M.oracle x σ fun _ => []) (M.beacon (fun _ => 0) y.2) := by
    refine (ideal_sees e M ..).trans ?_
    congr 2
    · cases a <;> cases b <;> simp [pick, small]
    · rw [show (small 2 half).below (fun _ : Fin 1 => (small 2 half).pick 0 0 [a, b]) (fun _ _ => 0) = fun _ => [] from funext fun _ => by simp [below]]
  rw [ideal_eq]; simp only [this, ← _root_.map_bind, lazy_seq, lazy_map', Common.mean_bind, Common.mean_map, Common.mean_const]
  rw [mean_comm]; simp only [mean_comm (small 2 half).trial, half_right, Common.mean_const]; norm_num
theorem reader_ideal : M.ideal (small 2 half) (reader e) = 3 / 4 := by
  have (a b) (y : _ × M.σ) : Prod.fst <$> (reader e y.1).serve (M.game (small 2 half)).host
      (y.2, [], fun _ => (small 2 half).pick 0 0 [a, b], fun _ _ => 0) = a.elim (pure True) fun v =>
        M.ticket 0 ⟨0, 0, v⟩ (M.beacon (fun _ => 0) y.2) (fun _ => [⟨0, 0, v⟩]) >>= fun π => (fun c => c.1.isSome = b.isSome) <$>
          (guess e π.1.1 1).serve (fun x σ => M.oracle x σ fun _ => [⟨0, 0, v⟩]) π.2 := by
    show Prod.fst <$> Prog.bind ((M.game (small 2 half)).host (.inr (.claim 0 (0 : Fin 2) half))
      (M.beacon (fun _ => 0) y.2, [fun _ => 0], _, _)) _ = _
    cases a with
    | none => cases b <;> rfl
    | some v =>
      have ad : (small 2 half).Due [fun _ => 0] (0 : Fin 2) ∧ (small 2 half).allows half ∧ (small 2 half).admits half v :=
        ⟨one_pos, by decide, by have := val_lt v; exact decide_eq_true (show val v * (1 * 2) / 2 ^ 256 < 1 * 2 by omega)⟩
      have f : ((small 2 half).pick 0 0 [some v, b]).find? (·.slot = (0 : Fin 2).val) = some ⟨0, 0, v⟩ := by simp [pick, small]
      have bl : (small 2 half).below (fun _ : Fin 1 => (small 2 half).pick 0 0 [some v, b])
          (fun j k => if j = 0 ∧ k = (small 2 half).chain (0 : Fin 2).val then max 0 ((0 : Fin 2).val + 1) else 0) =
          fun _ => [⟨0, 0, v⟩] := by funext i; fin_cases i; cases b <;> simp [below, chain, per, pick, small]
      simp only [Sim.game, f, if_pos ad, bl, ← Common.bind_eq, bind_map_left, _root_.map_bind, Option.elim]
      refine congrArg _ (funext fun π => (ideal_sees e M ..).trans ?_)
      rw [bl]; congr 2; cases b <;> simp [pick, small]
  rw [ideal_eq]; simp only [this]
  rw [mean_coin]
  simp only [Option.elim, lazy_seq, lazy_map', Common.mean_bind, Common.mean_map, mean_comm (small 2 half).trial, half_right,
    Common.mean_const, show ∀ T, lazy M.ν (pure True) T = .pure True from fun _ => rfl, Common.mean_pure, ind_true]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)]; norm_num
theorem loseSecret : LoseSecret := fun _ e => ⟨fun _ => ⟨⟨Nat.zero_le _, fun _ => calls_sees e ..⟩, Nat.zero_le _, fun _ =>
  ⟨Nat.zero_le _, fun | none => trivial | some _ => calls_sees e ..⟩⟩, seer_real e, reader_real e, fun M => ⟨seer_ideal e M, reader_ideal e M⟩⟩
end Vrf.Hash.Lottery
