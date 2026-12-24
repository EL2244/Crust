import VrfRefine.TableVrf.Proof.LotteryRuns
import Vrf.Hash.Lottery.Proof.Bias
import Vrf.Hash.Lottery.Proof.Errs
import Vrf.Hash.Secrecy.Proof.Base
/-! From the lottery's calls to its games. -/
noncomputable section
namespace VrfRefine.TableVrf.Lottery
open Classical table_vrf Vrf.Hash Vrf.Hash.Lottery Vrf.Core Common Quantum Quantum.Textbook lottery
variable {α : Type}
theorem avg_fixed {p : (Bytes → Node) → Program Bytes Node Prop} {p₀ : Program Bytes Node Prop} (h : ∀ g, fixed g (p g) = fixed g p₀) :
    avg (fun g => (Env.fixed g).Pr (p g)) = (rom Bytes).Pr p₀ := avg_of fun g => by rw [Env.Pr, Env.Pr, Env.law_fixed, Env.law_fixed, h]
theorem avg_random {p : (Bytes → Node) → Program Bytes Node Prop} {p₀ : Program Bytes Node Prop} (h : ∀ g, fixed g (p g) = fixed g p₀) :
    avg (fun g => (Env.fixed g).Pr (p g)) = pr (random p₀) id := (avg_fixed h).trans (Bias.env_pr p₀)
/-- Two hosts whose states are matched by φ give the same answers. -/
theorem serve_map {Q G σ σ' : Type} {R : Q → Type} {V : G → Type} (g : (x : G) → V x) (φ : σ → σ')
    {h : (x : Q) → σ → Prog G V (R x × σ)} {h' : (x : Q) → σ' → Prog G V (R x × σ')}
    (e : ∀ x s, fixed g (h' x (φ s)) = (fixed g (h x s)).map (Prod.map id φ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve h' (φ s)) = (fixed g (p.serve h s)).map (Prod.map id φ) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_map (Prod.map id φ) (a, s)).symm
  | draw l k ih => simp only [Prog.serve, fixed, ih, PMF.map_bind]
  | ask x k ih =>
    show fixed g (h' x (φ s) >>= _) = (fixed g (h x s >>= _)).map _
    rw [fixed_bind, fixed_bind, e, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

theorem plays_of (R : Runs) : Plays := by
  intro e he F hF t T h
  have H g : (g : Bytes → Node) ∘ e = onDraws g := funext fun p => congrArg g (he p)
  have run g := R g (F g) (hF g) t T h
  have acc g {ι k} (on : ι → Node × Node × Beacons) (l : Fin k → ι × T.Claim) :
      fixed g (T.accepted e on l) = .pure (accepted (F g) t T on l) := by
    rw [T.fixed_accepted, H]; simp only [accepted, (run g ..).1]; rfl
  refine ⟨fun A => avg_random fun g => ?_, fun k A => ?_, fun a N χ W k A => avg_random fun g => ?_, fun n account A => avg_fixed fun g => ?_⟩
  · simp only [fixed_bind, T.fixed_key, H, PMF.pure_bind]
    refine congrArg _ (funext fun s => congrArg _ (funext fun ⟨a, β, c, ρ⟩ => ?_))
    simp only [T.fixed_claim, H, PMF.pure_bind, (run g ..).1, ((run g a β c).2 s).1, ((run g a β c).2 s).2.1]
    cases T.claim (M := Id) (onDraws g) s _ a β c ρ with
    | none => simp [fixed_pure]
    | some u => simp only [fixed_map, T.fixed_verify, H, PMF.pure_map, fixed_pure]; simp
  · have := avg_random (p := fun g => do let σ ← A; pure (T.Forked (accepted (F g) t T (fun _ => σ.1) σ.2)))
      (p₀ := T.Forked <$> (A >>= fun σ => T.accepted e (fun _ => σ.1) σ.2)) fun g => by
        simp only [fixed_map, fixed_bind, acc, PMF.map_bind, PMF.pure_map, fixed_pure]
    refine this.trans ?_
    rw [← Bias.env_pr, Env.Pr, Env.law_map, Env.law_random, Terms.forks, Bias.pr_mean, ← mean_ind_true, Common.mean_map]; rfl
  · simp only [fixed_bind]
    refine congrArg _ (funext fun ⟨l, f⟩ => ?_)
    cases f with
    | none => rfl
    | some f => simp only [Option.elim, fixed_map, acc, PMF.pure_map, fixed_pure]
  · let φ (s : (Fin n → Node) × List Node) : (Fin n → Node × Node) × List Node :=
      (fun i => (ChainTree.key (M := Id) (onDraws g) T.shape (s.1 i), s.1 i), s.2)
    have key s a : keyOf (F g) t s a = ChainTree.key (M := Id) (onDraws g) T.shape s :=
      ((run g a (fun _ => 0) ⟨0, T.size.1⟩).2 s).1
    have host : ∀ x s, fixed g ((T.game e account).host x (φ s)) =
        (fixed g ((game (F g) t T account).host x s)).map (Prod.map id φ) := by
      rintro (x | b | ⟨i, c⟩ | ⟨i, c, ρ⟩) s
      · simp only [Terms.game, game, fixed_map, PMF.map_comp]; rfl
      · exact (PMF.pure_map (Prod.map id φ) ((), s.1, s.2 ++ [b])).symm
      · simp only [Terms.game, game, fixed_pure, PMF.pure_map, ((run g ..).2 _).2.2.2]
        split_ifs with d
        · rw [fixed_map, show fixed g _ = _ from T.sim_candidate (Sim.fixed g) (T.sim_outputs _ (H' := g ∘ e) (fun _ => rfl) _ _) .., H,
            PMF.pure_map]; rfl
        · rfl
      · simp only [Terms.game, game, fixed_pure, PMF.pure_map, ((run g ..).2 _).2.1]
        split_ifs with d
        · rw [fixed_map, T.fixed_claim, H, PMF.pure_map]; rfl
        · rfl
    have first : fixed g (each n fun _ => (ChainTree.scheme e T.shape).keygen) =
        (unif (Fin n → Node)).map fun s i => (ChainTree.key (M := Id) (onDraws g) T.shape (s i), s i) :=
      Secrecy.fixed_each (V := Nodes Bytes) g (P := fun s => ChainTree.key (oracle e) T.shape s >>= fun pk => pure (pk, s))
        (f := fun s => (ChainTree.key (M := Id) (onDraws g) T.shape s, s)) (fun s => by rw [fixed_bind, T.fixed_key, H, PMF.pure_bind]; rfl) n
    have first' : fixed g (each n fun _ => (sample (unif Node) : Program Bytes Node Node)) = unif (Fin n → Node) := by
      have := Secrecy.fixed_each (V := Nodes Bytes) g (Y := Node) (P := pure) (f := id) (fun _ => rfl) n
      simp only [bind_pure] at this; exact this.trans (PMF.map_id _)
    simp only [Code.run, fixed_bind]
    show (fixed g (_ <$> _)).bind _ = (fixed g (_ <$> _)).bind _
    erw [fixed_map, fixed_map, first, first', PMF.map_comp, PMF.bind_map, PMF.bind_map]
    refine congrArg _ (funext fun s => ?_)
    have := serve_map g φ host (A fun i => ChainTree.key (M := Id) (onDraws g) T.shape (s i)) (s, [])
    simp only [Function.comp, key]
    refine Eq.trans ?_ (congrArg (PMF.bind · _) this.symm)
    exact (PMF.bind_map _ (Prod.map id φ) fun a => fixed g ((T.game e account).last a.1 a.2)).symm
theorem safe_of (P : Plays) : Safe := fun F hF t T h =>
  let e : Point Node Node Draw ↪ Bytes := ⟨_, encoded⟩
  have p := P e (fun _ => rfl) F hF t T h
  ⟨fun A => (p.1 A).trans_le (noFalse _ T e A), fun k => ⟨fun A q c => (p.2.1 k A).trans_le ((noFork _ T e k).1 A q c),
    fun A q d c u => (p.2.1 k _).trans_le ((noFork _ T e k).2 A q d c u)⟩⟩
theorem fair_of (P : Plays) (U : Unbiased) : Fair := fun F hF t T h N a k χ W μ h0 hμ => by
  let e : Point Node Node Draw ↪ Bytes := ⟨_, encoded⟩
  simp only [(P e (fun _ => rfl) F hF t T h).2.2.1]
  exact U _ N T e a k χ W μ h0 hμ
theorem secret_of (P : Plays) (H : Hidden) : Secret := fun e he F hF t T h n account A q d k p => by
  rw [(P e he F hF t T h).2.2.2]
  exact (H _ T n e account).2 A q d k p
end VrfRefine.TableVrf.Lottery
