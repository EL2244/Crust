import Vrf.Hash.Bias.Witness.Broken
import Vrf.Hash.Bias.Main
import Vrf.Hash.ChainTree.Proof.Bytes
import Quantum.Textbook.Witness.Examples
/-! # The witnesses and controls hold -/
noncomputable section
namespace Vrf.Hash.Bias.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core
theorem sure {X Y : Type} [Fintype Y] [Nonempty Y] {p : Program X Y Prop} (h : ∀ H, fixed H p = .pure True) : pr (random p) id = 1 :=
  le_antisymm (pr_one ..) (le_of_eq_of_le (by simp [pr_mean]) (random_ge (ι := Empty) (pt := Empty.elim) (fun a => a.elim)
    (good := fun _ => True) fun H _ => ⟨_, h H, trivial⟩))
theorem honest : Honest := by
  intro X Msg e s x seed S
  have k H := ChainTree.sim_key (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) s seed
  have p H := ChainTree.sim_prove (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) s seed x.1
  have v H pk π := ChainTree.sim_verify (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) s pk x.1 x.2 π
  simp only [Sim.fixed] at k p v
  have pu (H : X → Node) (α : Type) (a : α) : fixed H (pure a : Program X Node α) = .pure a := rfl
  constructor
  · rw [Verifier.displays, rom, env_pr]
    refine sure fun H => ?_
    simp only [S, fixed_seq, fixed_map, k, p, v, pu, PMF.pure_bind, List.foldr, ChainTree.verify_prove, PMF.pure_map]
    exact congrArg _ (eq_true ⟨_, _, rfl⟩)
  · rw [Verifier.steers, rom, core_late, late]
    refine sure fun H => ?_
    have l {α : Type} (q : Program X Node α) t : (Core.left q : Owner X Node _ _ α).serve
        (register fun _ : (Fin 1 → Node) × Unit => PMF.pure fun _ : Fin 1 => x) t = (·, t) <$> q := by
      rw [Core.left, Common.serve_via]; exact (serve_still call q t).trans (by rw [via_self])
    have one {α : Type} (f : Fin 1 → α) : Function.Injective f := fun _ _ _ => Subsingleton.elim ..
    simp only [serve_seq, Common.serve_map, serve_call, l, register, Option.elim, fixed_seq, fixed_map, k, PMF.pure_bind, PMF.pure_map,
      show ∀ (α : Type) (q : PMF α), fixed H (sample q : Program X Node α) = q from fun _ q => PMF.bind_pure q, p, one, if_true,
      each_succ, each_zero, S, v, pu, ChainTree.verify_prove]
    exact congrArg _ (eq_true (by simp))
theorem halves : Halves := by
  obtain ⟨c, -, value, small⟩ := Textbook.Witness.grover_holds
  refine ⟨fun Q α R o c p h A q k => ⟨h.1 A q k, ?_⟩, fun A q k e => small A (e ▸ k), fun h => ?_⟩
  · exact (one_half (c := p) (b := true) h.2 A q k).elim id id
  · have := h Textbook.Witness.grover 1 1 0 c rfl
    rw [value] at this; norm_num at this
theorem fixed_all {X Y α : Type} (H : X → Y) {t : ℕ} {p : Fin t → Program X Y α} {f : Fin t → α} (h : ∀ i, fixed H (p i) = .pure (f i)) :
    fixed H (each t p) = .pure f := by
  induction t with
  | zero => exact congrArg PMF.pure (funext (·.elim0))
  | succ t ih =>
    rw [each_succ, fixed_seq, h, PMF.pure_bind, fixed_seq, ih (f := fun i => f i.succ) fun i => h i.succ, PMF.pure_bind]
    exact congrArg _ (Fin.cons_self_tail f)
/-- A run that wins under each hash and after each draw wins surely. -/
theorem always {X Y : Type} [Fintype Y] [Nonempty Y] {p : Program X Y Prop} (h : ∀ H, ∀ a ∈ (fixed H p).support, a) :
    pr (random p) id = 1 := by
  refine le_antisymm (pr_one ..) (le_of_eq_of_le (sure (X := X) (Y := Y) (p := pure True) fun _ => rfl).symm
    (pr_le_of (random_le fun H => ?_)))
  exact le_trans (Common.mean_le _ fun _ _ => ind_le_one _) (le_mean _ fun a m => (ind_pos (h H a m)).ge)
theorem shown : Shown := by
  refine ⟨fun X Msg e h x seed => ?_, fun X e s p seed => ?_⟩
  · have k H := Table.sim_key (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) h seed
    have p H pk := Table.sim_prove (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) h seed pk x.1
    have v H pk π := Table.sim_verify (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) h pk x.1 x.2 π
    simp only [Sim.fixed] at k p v
    rw [Verifier.displays, rom, env_pr]
    refine sure fun H => ?_
    have pu (α : Type) (a : α) : fixed H (pure a : Program X Node α) = .pure a := rfl
    simp only [fixed_seq, fixed_map, k, p, v, pu, PMF.pure_bind, List.foldr, Table.verify_prove, PMF.pure_map]
    exact congrArg _ (eq_true ⟨_, _, rfl⟩)
  · have k H j := ChainTree.sim_key (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) s (seed j)
    have q H j := ChainTree.sim_prove (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) s (seed j) p
    have v H pk m π := ChainTree.sim_verify (Sim.fixed H) (H := oracle e) (H' := H ∘ e) (fun _ => rfl) s pk p m π
    simp only [Sim.fixed] at k q v
    rw [registered, steers, late]
    refine always fun H a m => ?_
    have l {α : Type} (q : Program X Node α) t : (Core.left q : Owner X Node _ _ α).serve
        (register fun _ : Fin 2 → Node => unif (Fin 2 → Node)) t = (·, t) <$> q := by
      rw [Core.left, Common.serve_via]; exact (serve_still call q t).trans (by rw [via_self])
    have q' (u : Fin 2 → Node) : fixed H (each 2 fun j => ((p, j, u j), ·) <$> ChainTree.prove (oracle e) s (seed j) p) =
        .pure fun j => ((p, j, u j), ChainTree.prove (M := Id) (H ∘ e) s (seed j) p) :=
      fixed_all H fun j => by rw [fixed_map, q, PMF.pure_map]
    simp only [serve_seq, serve_call, l, register, Option.elim, fixed_seq, fixed_map, fixed_all H (k H), q', PMF.pure_bind,
      PMF.pure_map, show ∀ (α : Type) (q : PMF α), fixed H (sample q : Program X Node α) = q from fun _ q => PMF.bind_pure q,
      PMF.bind_bind, PMF.bind_map, PMF.mem_support_bind_iff] at m
    obtain ⟨u, -, m⟩ := m
    have d (j : Fin 2) : ∃ i, u j = u i := ⟨j, rfl⟩
    simp only [Function.comp, PMF.mem_support_pure_iff, exists_eq_left, accepted, fixed_map, if_pos (d _), Option.elim] at m
    rw [fixed_all H (f := fun j => some ((p, j, u j), ChainTree.eval (M := Id) (H ∘ e) s (seed j)
      (ChainTree.key (M := Id) (H ∘ e) s (seed j)) p (j, u j))) fun j => by
      simp only [fixed_map, v, ChainTree.verify_prove, PMF.pure_map]; rfl, PMF.pure_map, PMF.pure_map,
      PMF.mem_support_pure_iff] at m
    exact m ▸ ⟨_, ⟨_, _, rfl⟩, fun _ h => h⟩
theorem named : Named := by
  constructor <;> rw [registered, steers]
  · refine (late_first _ _ _ fun u => .ret _).trans (le_antisymm (pr_one ..) (le_pr_bind fun u => (sure fun H => ?_).ge))
    have d (j : Fin 2) : ∃ i, u j = u i := ⟨j, rfl⟩
    simp only [Prog.ret_seq, accepted, if_pos (d _), Option.elim]
    exact congrArg PMF.pure (eq_true ⟨_, rfl, fun _ h => h⟩)
  · refine (late_first _ _ _ fun u => .ret _).trans (le_antisymm (pr_bind_le le_rfl fun u => ?_) (pr_pos ..))
    have d : ¬ ∃ j, (fun i => u (if i = 0 then 0 else 1) i + 1) = u j := fun ⟨j, e⟩ => by
      fin_cases j
      · simpa using congrFun e 0
      · simpa using congrFun e 1
    simp only [Prog.ret_seq, accepted, if_neg d, Option.elim]
    show pr (.pure (Holds _ [])) _ ≤ 0
    simp [pr_mean, Holds]
def short (a b n : ℕ) : Point (Str a) (Str b) (Short n) ↪ Bytes := ⟨fun p => (widen p).bytes, fun x y h => by
  have := (separated a b _ _).1 h
  cases x <;> cases y <;> simp_all [widen, Subtype.ext_iff]⟩
theorem atBytes : AtBytes := fun n =>
  ⟨⟨short 32 32 n, fun _ => rfl, main.2.2.2.1 _ _ _⟩, short 48 16 n, fun _ => rfl, main.2.2.2.2 _ _ _⟩
theorem pins : Pins := by
  refine ⟨?_, fun _ _ => ?_, sure fun H => ?_, ?_⟩
  · show pr (.pure []) _ = 1; simp [pr_mean]
  · show pr (.pure False) _ = 0; simp [pr_mean]
  · show (PMF.pure true).bind _ = _; rw [PMF.pure_bind]; exact congrArg PMF.pure (eq_true ⟨rfl, rfl⟩)
  · refine (late_first _ _ () .ret).trans ?_
    rw [PMF.pure_bind, Prog.ret_seq, random, lazy_map, pr_map, show lazy _ (sample _) _ = _ from PMF.bind_pure _]
    simp only [Meets, id, exists_eq_left, List.mem_singleton, forall_eq]
    rw [pr_point () (· = true), pr_eq_value]; simp
theorem sizes : Sizes := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have : √(10 * (2 ^ 60) ^ 3 * (3 / 2 ^ 256)) ≤ (6 / 2 ^ 38 : ℝ) := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  exact (add_le_add_left this _).trans_lt (by norm_num)
theorem lives : Lives :=
  ⟨fun _ _ e s => ⟨chainPaths e s, chainPaths_ok e s, fun pk i π => by
    unfold chainPaths; exact treePaths_checks (a := (pk, i)) (s := π.1) (π := π.2) _ _ _ _ _ (chain_plain ..)⟩,
   ⟨⟨10, 1024, by norm_num, by norm_num⟩⟩, fun _ _ _ _ => ⟨.ret ()⟩,
   fun Q R o => (covers Unit Q Unit R o (fun _ => .ret ()) 1 0 fun _ => trivial).imp fun _ h => h.2⟩
theorem witnesses : Claim := ⟨fun b => ⟨keyless_loses b, accounts_loses b, unbiased_loses b⟩,
    halves, honest, shown, named, atBytes, pins, sizes, lives⟩
end Vrf.Hash.Bias.Witness
