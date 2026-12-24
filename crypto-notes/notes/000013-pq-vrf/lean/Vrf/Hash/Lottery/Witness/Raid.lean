import Vrf.Hash.Lottery.Main
import Vrf.Hash.Lottery.Witness.Secret
/-! # Pins and a control for secrecy with corruption -/
noncomputable section
namespace Vrf.Hash.Lottery.Witness
open Classical Common Common.Prog Function Quantum Quantum.Textbook Terms
/-- A corruption gives the owner's seed at any time. Owners that were not taken answer as in the game on secrecy. -/
def Takes : Prop := ∀ (X : Type) (T : Terms) (n : ℕ) (e : Point Node Node Draw ↪ X) (account : Fin n → Node),
  let G := T.raid e account; let G' := T.game e account
  (∀ A, T.raided e account A = (rom X).Pr (G.run A ())) ∧ G.first () = (fun y => (y.1, y.2, [])) <$> G'.first () ∧
  (∀ a s, G.last a s = pure a) ∧ ∀ s C, (∀ i, G.host (.inr (.inr i)) (s, C) = pure ((s.1 i).2, s, i :: C)) ∧
    (∀ x, G.host (.inl x) (s, C) = (fun r => (r.1, r.2, C)) <$> G'.host (.inl x) s) ∧
    (∀ b, G.host (.inr (.inl (.beacon b))) (s, C) = (fun r => (r.1, r.2, C)) <$> G'.host (.inr (.beacon b)) s) ∧
    ∀ i ∉ C, ∀ t, G.host (.inr (.inl (.value i t))) (s, C) = (fun r => (r.1, r.2, C)) <$> G'.host (.inr (.value i t)) s ∧
      ∀ r, G.host (.inr (.inl (.claim i t r))) (s, C) = (fun r => (r.1, r.2, C)) <$> G'.host (.inr (.claim i t r)) s
/-- A corruption shows the simulator nothing more of any other owner, then or later. -/
def Spares : Prop := ∀ (X : Type) (T : Terms) (n : ℕ) i σ l L upto C,
  let G := Robbed.game T ⟨spy X n, fun _ _ L => pure (0, L)⟩
  ∃ upto', G.host (.inr (.inr i)) ((σ, l, L, upto), C) = pure (0, (T.below L upto', l, L, upto'), i :: C) ∧
    ∀ j ≠ i, upto' j = upto j
variable {X : Type} (e : Point Node Node Draw ↪ X)
/-- Two owners, where a corruption gives the seed of the second. -/
def linked := seized ((small 2 half).game e fun (_ : Fin 2) (_ : Fin 32) => 0)
  fun _ (s : (Fin 2 → Node × Node) × List Node) => pure ((s.1 1).2, s)
/-- It corrupts the first owner after the beacon, and foretells slot 0 of the second from the seed that it gets. -/
def raider : (small 2 half).Raider 2 X := fun _ => .ask (.inr (.inl (.beacon fun _ => 0))) fun _ => .ask (.inr (.inr 0)) fun seed =>
  Core.left (guess e seed 0) >>= fun c => .ask (.inr (.inl (.value 1 (0 : Fin 2)))) fun y => .ret (c.isSome = y.isSome)
/-- That attacker is always right in the variant, and half of the time against any simulator. -/
def LoseRaid : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X),
  (rom X).Pr ((linked e).run (raider e) ()) = 1 ∧ ∀ M : Robbed X 2, M.ideal (small 2 half) (raider e) = 1 / 2
/-- With 2^40 owners, 2^100 classical hashes and 2^40 quantum ones, the gap is at most 2^-22 at each row. -/
def AtRows : Prop := ∀ T ∈ [oneBeacon, oneChain, eightChains, sixteenChains], ∀ (X : Type) (e : Point Node Node Draw ↪ X)
  (account : Fin (2 ^ 40) → Node) A, Delay.Plays Sum.isLeft (2 ^ 40) (2 ^ 40) (2 ^ 100) A →
    |T.raided e account A - (T.robber e account).ideal T A| ≤ 1 / 2 ^ 22
theorem takes : Takes := fun _ _ _ _ _ => ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨fun _ => rfl, fun _ => rfl,
  fun _ => if_neg id, fun _ h _ => ⟨if_neg h, fun _ => if_neg h⟩⟩⟩
theorem spares : Spares := fun _ _ _ _ _ _ _ _ _ => ⟨_, rfl, fun _ h => funext fun _ => if_neg h⟩
theorem atRows : AtRows := fun T hT X e account A p => (corruption.2 T hT X _ e account le_rfl A _ _ _ p).trans (by
  rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]; norm_num)
theorem raid_real : (rom X).Pr ((linked e).run (raider e) ()) = 1 := sure fun H => by
  have : (linked e).run (raider e) () = each 2 (fun _ => (ChainTree.scheme e (small 2 half).shape).keygen) >>= fun k =>
      (raider e fun i => (k i).1).serve (linked e).host ((k, []), []) >>= fun r => pure r.1 :=
    (congrArg (· >>= _) (map_twice ..)).trans (bind_map_left ..)
  rw [this]
  simp only [each, LawfulMonad.bind_assoc, pure_bind, Bias.fixed_seq, fixed_sample, fixed_key, PMF.pure_bind]
  refine (congrArg _ (funext fun s0 => (congrArg _ (funext fun s1 => ?_)).trans (PMF.bind_const ..))).trans (PMF.bind_const ..)
  generalize hk : (Fin.cons _ _ : Fin 2 → Node × Node) = k
  have k1 : k 1 = (ChainTree.key (M := Id) (H ∘ e) (small 2 half).shape s1, s1) := by rw [← hk]; rfl
  have a (pk) := (small 2 half).sim_candidate (Hash.Sim.fixed H) ((small 2 half).sim_outputs (Hash.Sim.fixed H)
    (H := oracle e) (H' := H ∘ e) (fun _ => rfl) s1 pk) (fun _ => 0) (known [fun _ => 0]) (0 : Fin 2)
  have h2 : (linked e).host (.inr (.inl (.value 1 (0 : Fin 2)))) ((k, [fun _ => 0]), [0]) =
      (fun y => (y.map (·.output), (k, [fun _ => 0]), [0])) <$> (small 2 half).candidate
        ((small 2 half).outputs (oracle e) (k 1).2 (k 1).1) (fun _ => 0) (known [fun _ => 0]) (0 : Fin 2) :=
    (if_neg (show (1 : Fin 2) ∉ [0] by decide)).trans ((congrArg _ (if_pos (due 0))).trans (map_twice ..))
  have h1 : ∀ x s, (linked e).host (.inl x) s = (·, s) <$> call x := fun _ _ => rfl
  have h0 : (linked e).host (.inr (.inl (.beacon fun _ => 0))) ((k, []), []) = .ret ((), (k, [fun _ => 0]), []) := if_neg id
  erw [raider, serve_ask _ h0,
    serve_ask (h := (linked e).host) (s' := ((k, [fun _ => 0]), [0])) (r := (k 1).2) _ rfl,
    serve_seq, serve_left, funext₂ h1, serve_still, via_self, bind_map_left, Bias.fixed_seq, guess, k1, Bias.fixed_seq, fixed_key,
    PMF.pure_bind, a, PMF.pure_bind, Prog.serve, h2, ← Common.bind_eq, bind_map_left, Bias.fixed_seq, k1, a, PMF.pure_bind]
  simp [Prog.serve, fixed]; rfl
theorem raid_ideal (M : Robbed X 2) : M.ideal (small 2 half) (raider e) = 1 / 2 := by
  let T := small 2 half
  let u (j : Fin 2) (_ : ℕ) : ℕ := if j = 0 then T.slots else 0
  have k (L : Held 2) (y : _ × M.σ) : Prod.fst <$> (raider e y.1).serve (M.game T).host ((y.2, [], L, fun _ _ => 0), []) =
      M.seed 0 (M.beacon (fun _ => 0) y.2) (T.below L u) >>= fun r => (fun c => c.1.isSome = ((L 1).find? (·.slot = 0)).isSome) <$>
        (guess e r.1 0).serve (fun x σ => M.oracle x σ (T.below L u)) r.2 := by
    have h0 : (M.game T).host (.inr (.inl (.beacon fun _ => 0))) ((y.2, [], L, fun _ _ => 0), []) =
        .ret ((), (M.beacon (fun _ => 0) y.2, [fun _ => 0], L, fun _ _ => 0), []) := if_neg id
    erw [raider, serve_ask _ h0,
      Prog.serve, show (M.game T).host (.inr (.inr 0)) ((M.beacon (fun _ => 0) y.2, [fun _ => 0], L, fun _ _ => 0), []) =
        (fun r => (r.1, (r.2, [fun _ => 0], L, u), [0])) <$> M.seed 0 (M.beacon (fun _ => 0) y.2) (T.below L u) from map_twice ..,
      ← Common.bind_eq, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun r => ?_)
    erw [serve_seq, serve_left, ← serve_abs (fun σ => ((σ, [fun _ => 0], L, u), [0])) (h := fun x σ => M.oracle x σ (T.below L u))
      (fun x σ => (map_twice (fun r : Node × _ => (r.1, r.2, [0])) (fun r => (r.1, r.2, [fun _ => 0], L, u))
        (M.oracle x σ (T.below L u))).symm), bind_map_left, _root_.map_bind, ← bind_pure_comp]
    refine congrArg _ (funext fun c => ?_)
    have h2 : (M.game T).host (.inr (.inl (.value 1 (0 : Fin 2)))) ((c.2, [fun _ => 0], L, u), [0]) =
        .ret (((L 1).find? (·.slot = 0)).map (·.output), (c.2, [fun _ => 0], L, u), [0]) := by
      refine (if_neg (show (1 : Fin 2) ∉ [0] by decide)).trans ?_
      simp only [Sim.game]; erw [if_pos (due 0)]; rfl
    erw [serve_ask _ h2]
    simp [Prog.serve, Prog.pure_eq]; rfl
  have b (a a' : List Candidate) : T.below (Fin.cons a (Fin.cons a' Fin.elim0)) u = T.below (fun _ => a) u := by
    funext j; fin_cases j <;> simp [below, u]
  have run : (Env.random M.ν).law ((M.game T).run (raider e) ()) = (each 2 fun _ => T.lottery).bind fun L => lazy M.ν (M.start >>=
      fun y => Prod.fst <$> (raider e y.1).serve (M.game T).host ((y.2, [], L, fun _ _ => 0), [])) fun _ => none := by
    rw [Env.law_random]
    refine congrArg (PMF.bind _) (funext fun L => congrArg (lazy _ · _) ?_)
    show ((fun y => (y.1, y.2, ([] : List (Fin 2)))) <$> ((fun y => (y.1, y.2, [], L, fun _ _ => 0)) <$> M.start)) >>=
      (fun y => (raider e y.1).serve (M.game T).host y.2 >>= fun r => pure r.1) = _
    exact (congrArg (· >>= _) (map_twice ..)).trans ((bind_map_left (m := Prog _ M.V) ..).trans
      (congrArg _ (funext fun y => bind_pure_comp ..)))
  have hf (c : Bool) : mean T.lottery (fun a => Common.ind (c = (a.find? (·.slot = 0)).isSome)) = 2⁻¹ := by
    have v (a b) : ((T.pick 0 0 [a, b]).find? (·.slot = 0)).isSome = a.isSome := by cases a <;> cases b <;> simp [T, pick, small]
    simp only [T, small_lottery, Common.mean_bind, Common.mean_map] at v ⊢
    simp only [v, Common.mean_const, half_right]
  rw [Robbed.ideal, Env.Pr, run, ← mean_ind_true]
  simp only [k, each, mean_bind', Common.mean_bind, mean_pure', b, lazy_seq, lazy_map', Common.mean_map,
    show ∀ a a' : List Candidate, (Fin.cons a (Fin.cons a' Fin.elim0) : Held 2) 1 = a' from fun _ _ => rfl]
  simp only [mean_comm T.lottery (lawWith _ _ _), mean_comm T.lottery (lazy _ _ _), hf, Common.mean_const]
  norm_num
theorem raids : Takes ∧ Spares ∧ LoseRaid ∧ AtRows := ⟨takes, spares, fun _ e => ⟨raid_real e, raid_ideal e⟩, atRows⟩
end Vrf.Hash.Lottery.Witness
