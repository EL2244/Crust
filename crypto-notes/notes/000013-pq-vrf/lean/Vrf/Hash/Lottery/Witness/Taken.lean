import Vrf.Hash.Lottery.Witness.Page
import Vrf.Hash.Lottery.Witness.Raid
/-! # Pins: the claims on a thief and on corruption, spelled out -/
noncomputable section
namespace Vrf.Hash.Lottery.Witness
open Classical Common Quantum Quantum.Textbook Terms
/-- The points that check the owner's opening of the position p. -/
def opened (T : Terms) (g : Fn) (seed : Node) (p : T.shape.Pos) : List (Point Node Node Draw) :=
  (ChainTree.root (noted g) T.shape p (ChainTree.prove (M := Id) g T.shape seed p)).2
/-- These lists are short. With no collision among them and the verifier's points, an accepted ticket is the owner's claim. A
ticket hashes to the tickets of all earlier slots on its chain, also in earlier windows. -/
def Loot : Prop := ∀ (T : Terms) (g : Fn) seed, (∀ p, (opened T g seed p).length ≤ T.shape.L + T.h) ∧ ∀ account β (t : Fin T.slots) r π y,
  (let pk := ChainTree.key (M := Id) g T.shape seed; T.verify (M := Id) g pk account β t r π = some y →
    (∀ n < T.m, ¬ Clash g (T.checked g pk account β t r π ++ opened T g seed (T.position (t / T.window) n))) →
    T.claim (M := Id) g seed pk account β t r = some (y, π)) ∧
  ∀ pk (t' : Fin T.slots) r' π' y', T.claim (M := Id) g seed pk account β t r = some (y, π) →
    T.claim (M := Id) g seed pk account β t' r' = some (y', π') → t' ≤ t → t'.1 / T.window / T.per = t / T.window / T.per →
    π'.2 = π.2 ∧ ∃ k < T.shape.L, π'.1 = ChainTree.down (M := Id) g k π.1
/-- A hash under which a ticket is accepted with no such collision, and the owner's tickets for two slots of a chain differ. -/
def Clean : Prop := let T := small 2 half; let z : Node := fun _ => 0
  let g : Fn := fun | .step x => fun i => x i + 1 | .output _ _ _ _ d => fun _ => if d.value then 254 else 255 | _ => z
  let pk := ChainTree.key (M := Id) g T.shape z; let π : Ticket := (fun _ => 1, [])
  T.verify (M := Id) g pk z (fun _ => z) (0 : Fin 2) half π = some (fun _ => 254) ∧
  (∀ n < T.m, ¬ Clash g (T.checked g pk z (fun _ => z) (0 : Fin 2) half π ++ opened T g z (T.position 0 n))) ∧
  ∀ t : Fin 2, T.claim (M := Id) g z pk z (fun _ => z) t half = some (fun _ => 254, if t = 0 then π else (z, []))
/-- After any trials l of a window, the next slot wins at a rate r up to the cap with chance at most r + 2^-256, and at least r
while positions are left. A later slot without a candidate can raise the chance from 1/2 to 2/3. -/
def Odds : Prop := (∀ (T : Terms) (r : Rate) w (l l' : List (Option Node)), r.real ≤ T.cap.real →
    let c := pr T.trial fun v => ∃ n y, ⟨w * T.window + l.length, n, y⟩ ∈ T.pick (w * T.window) 0 (l ++ v :: l') ∧ T.admits r y
    c ≤ r.real + 2 ^ (-256 : ℤ) ∧ (l.reduceOption.length < T.m → r.real ≤ c)) ∧ single.cap.real = 1 / 2 ∧
  pr single.lottery (fun L => (∀ c ∈ L, c.slot ≠ 1) ∧ ∃ c ∈ L, c.slot = 0) = 2 / 3 * pr single.lottery (fun L => ∀ c ∈ L, c.slot ≠ 1) ∧
  0 < pr single.lottery fun L => ∀ c ∈ L, c.slot ≠ 1
/-- The same under the law of a window's trials, given any event E of the j slots before. -/
def Given : Prop := ∀ (T : Terms) (r : Rate) (t j k : ℕ) (E : List (Option Node) → Prop), r.real ≤ T.cap.real →
  pr (T.trials (j + (k + 1))) (fun l => E (l.take j) ∧ ∃ c ∈ T.pick t 0 l, c.slot = t + j ∧ T.admits r c.output) ≤
    (r.real + 2 ^ (-256 : ℤ)) * pr (T.trials (j + (k + 1))) fun l => E (l.take j)
/-- The ideal game starts as on secrecy, and owners that were not taken answer as there. A corruption moves the bounds of its
owner alone, for each simulator and number of owners. -/
def Robs : Prop := ∀ (X : Type) (T : Terms) (n : ℕ) (M : Robbed X n), let G := M.game T; let G' := M.toSim.game T
  (∀ A, M.ideal T A = (Env.random M.ν).Pr (G.run A ())) ∧ G.first () = (fun y => (y.1, y.2, [])) <$> G'.first () ∧
  (∀ a s, G.last a s = pure a) ∧ ∀ s C, (∀ x, G.host (.inl x) (s, C) = (fun r => (r.1, r.2, C)) <$> G'.host (.inl x) s) ∧
    (∀ b, G.host (.inr (.inl (.beacon b))) (s, C) = (fun r => (r.1, r.2, C)) <$> G'.host (.inr (.beacon b)) s) ∧
    (∀ i ∉ C, ∀ t, G.host (.inr (.inl (.value i t))) (s, C) = (fun r => (r.1, r.2, C)) <$> G'.host (.inr (.value i t)) s ∧
      ∀ r, G.host (.inr (.inl (.claim i t r))) (s, C) = (fun r => (r.1, r.2, C)) <$> G'.host (.inr (.claim i t r)) s) ∧
    ∀ i, ∃ upto, (∀ j ≠ i, upto j = s.2.2.2 j) ∧ G.host (.inr (.inr i)) (s, C) =
      (fun y => (y.1, (y.2, s.2.1, s.2.2.1, upto), i :: C)) <$> M.seed i s.1 (T.below s.2.2.1 upto)
/-- In both games on secrecy the attacker's answer counts and its hashes are served. The ideal owner gives its held value. -/
def Ends : Prop := ∀ (X : Type) (T : Terms) (n : ℕ) (e : Point Node Node Draw ↪ X) (account : Fin n → Node) (M : Terms.Sim X n),
  (∀ a s, (T.game e account).last a s = pure a) ∧ (∀ x s, (T.game e account).host (.inl x) s = (·, s) <$> call x) ∧
  (∀ A, M.ideal T A = (Env.random M.ν).Pr ((M.game T).run A ())) ∧ (∀ a s, (M.game T).last a s = pure a) ∧
  ∀ s, (∀ x, (M.game T).host (.inl x) s = (fun r => (r.1, r.2, s.2)) <$> M.oracle x s.1 (T.below s.2.2.1 s.2.2.2)) ∧
    ∀ i t, t.1 / T.epoch < s.2.1.length →
      (M.game T).host (.inr (.value i t)) s = pure (((s.2.2.1 i).find? (·.slot = t.val)).map (·.output), s)
/-- The bound for all terms and owners, and at the rows. The simulator answers a hash by one call, and the reduction keeps the
counts. The attacker on the variant is counted, and on the lottery itself it is right half of the time. -/
def Bounds : Prop := (∀ (X : Type) (T : Terms) (n : ℕ) (e : Point Node Node Draw ↪ X) (account : Fin n → Node),
    Law.Pointwise Sum.isLeft (fun _ => true) 1 ((T.robber e account).game T).host ∧ ∀ A q d h, Delay.Plays Sum.isLeft q d h A →
      let gap := |T.raided e account A - (T.robber e account).ideal T A|; let δ : ℝ := n * 2 ^ T.h * T.shape.L / 2 ^ 256
      Delay.Plays Sum.isLeft q d h ((T.raidLayer e account).run A) ∧
      gap ≤ 2 * √(q * d * δ) + h * δ + (n * (2 ^ T.h * (T.shape.L + 2) + 1)) ^ 2 / 2 ^ 257 + n * T.slots * T.slip ∧
      (T ∈ rows → n ≤ 2 ^ 40 → gap ≤ 2 * √(q * d) / 2 ^ 64 + h / 2 ^ 128 + 2 ^ (-140 : ℤ))) ∧
  ∀ (X : Type) (e : Point Node Node Draw ↪ X), Delay.Plays Sum.isLeft 0 0 32 (raider e) ∧
    |(small 2 half).raided e (fun _ _ => 0) (raider e) - 1 / 2| ≤ 2 ^ (-240 : ℤ)

theorem loot : Loot := fun T g seed => ⟨fun p => by
    have a : Law.Plain (fun _ => true) (ChainTree.root (oracle (Function.Embedding.refl (Point Node Node Draw))) T.shape p
        (ChainTree.prove (M := Id) g T.shape seed p)) (p.2 + 1 + (ChainTree.prove (M := Id) g T.shape seed p).2.length) :=
      (Bias.plain_walk (fun _ _ => Bias.plain_oracle _ _) ..).bind fun _ => Bias.plain_climb (fun _ _ _ _ => Bias.plain_oracle _ _) ..
    have := run_length g a (show _ = _ from ChainTree.sim_root (Bias.logged (Function.Embedding.refl _) g)
      (H := oracle (.refl _)) (H' := noted g) (fun _ => rfl) T.shape p (ChainTree.prove (M := Id) g T.shape seed p))
    have l : (ChainTree.prove (M := Id) g T.shape seed p).2.length = T.h := siblingsI_length ..
    have := p.2.2
    rw [List.length_map] at *; unfold opened; omega,
  fun a β t r π y => ⟨fun h no => (thief.1 T g seed a β t r π y h).resolve_right fun ⟨n, hn, c⟩ => no n hn c,
    fun pk t' r' π' y' h h' l c => (thief.2.1 T g seed pk a β t t' r r' y y' π π' h h' l c).elim fun k u =>
      ⟨by rw [u.2], k, u.1, by rw [u.2]⟩⟩⟩
attribute [-instance] propDecidable in
theorem clean : Clean := by
  unfold Clean
  intro T z g pk π
  have k (l : List (Point Node Node Draw)) (h : (l.all fun a => l.all fun b => val (g a) != val (g b) || bytes a == bytes b) = true) :
      ¬ Clash g l := fun ⟨a, ha, b, hb, c⟩ => c.1 (tickets.2.2.2.2.2 (by
    simpa [show g a = g b from c.2] using List.all_eq_true.1 (List.all_eq_true.1 h a ha) b hb))
  refine ⟨show @Eq (Option Node) _ _ by decide +kernel, fun n hn => k _ ?_,
    show ∀ t : Fin 2, @Eq (Option (Node × Node × List Node)) _ _ by decide +kernel⟩
  obtain rfl | rfl : n = 0 ∨ n = 1 := by have : n < 2 := hn; omega
  all_goals decide +kernel
theorem odds : Odds := by
  refine ⟨fun T r w l l' h => ?_, by simp [single, half, Rate.real], by rw [thief.2.2.2.1, thief.2.2.2.2]; norm_num,
    by rw [thief.2.2.2.1]; norm_num⟩
  have := thief.2.2.1 T r (w * T.window) l l' ((values.2.2.2.2 T r).1.2 h)
  have k (L : List Candidate) (t) : (∃ n y, ⟨t, n, y⟩ ∈ L ∧ T.admits r y) ↔ ∃ c ∈ L, c.slot = t ∧ T.admits r c.output :=
    ⟨fun ⟨_, _, a, b⟩ => ⟨_, a, rfl, b⟩, fun ⟨c, a, b, d⟩ => ⟨c.spent, c.output, b ▸ a, d⟩⟩
  simpa only [k] using this
theorem mean_split (T : Terms) (j n) (φ : List (Option Node) → ENNReal) :
    mean (T.trials (j + n)) φ = mean (T.trials j) fun l => mean (T.trials n) fun l' => φ (l ++ l') := by
  induction j generalizing φ with
  | zero => rw [Nat.zero_add, show T.trials 0 = .pure [] from rfl, Common.mean_pure]; rfl
  | succ j ih => rw [Nat.succ_add, T.trials_succ, T.trials_succ]; simp only [Common.mean_bind, Common.mean_map, ih, List.cons_append]
theorem trials_length (T : Terms) {j l} (h : l ∈ (T.trials j).support) : l.length = j := by
  induction j generalizing l with
  | zero => rw [show T.trials 0 = .pure [] from rfl, PMF.mem_support_pure_iff] at h; rw [h]; rfl
  | succ j ih =>
    rw [T.trials_succ, PMF.mem_support_bind_iff] at h
    obtain ⟨v, -, h⟩ := h
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    rw [List.length_cons, ih hu]
theorem given : Given := fun T r t j k E h => by
  have r0 : 0 ≤ r.real + 2 ^ (-256 : ℤ) := by unfold Rate.real; positivity
  rw [Bias.pr_mean, Bias.pr_mean, ← ENNReal.toReal_ofReal r0, ← ENNReal.toReal_mul, ← Common.mean_mul]
  refine ENNReal.toReal_mono ?_ ?_
  · rw [Common.mean_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Common.mean_ind_ne_top _ _)
  rw [mean_split, mean_split]
  refine Common.mean_mono _ fun l hl => ?_
  obtain rfl := trials_length T hl
  simp only [List.take_left', Common.mean_const, Common.ind_and, Common.mean_mul]
  rw [mul_comm]
  refine mul_le_mul_left ?_ _
  rw [T.trials_succ]
  simp only [Common.mean_bind, Common.mean_map]
  rw [Common.mean_comm]
  refine Common.mean_le _ fun l' _ => (ENNReal.le_ofReal_iff_toReal_le (Common.mean_ind_ne_top _ _) r0).2 ?_
  rw [← Bias.pr_mean]; exact (thief.2.2.1 T r t l l' ((values.2.2.2.2 T r).1.2 h)).1
theorem robs : Robs := fun _ _ _ _ => ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => ⟨fun _ => rfl, fun _ => if_neg id,
  fun _ h _ => ⟨if_neg h, fun _ => if_neg h⟩, fun _ => ⟨_, fun _ h => funext fun _ => if_neg h, map_twice ..⟩⟩⟩
theorem ends : Ends := fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
  fun s => ⟨fun _ => rfl, fun _ _ h => congrArg (fun y => pure (y, s)) (if_pos h)⟩⟩
theorem plain_guess {X : Type} (e : Point Node Node Draw ↪ X) (seed t) : Law.Plain (fun _ => true) (guess e seed t) 32 :=
  (((small 2 half).plain_key e _).bind fun pk => (plain_map ((small 2 half).plain_run (fun _ => plain_map
    ((small 2 half).plain_outputs e ..) _) (fun _ => (small 2 half).plain_outputs e ..) ..) _).mono (show _ ≤ 16 by
      have := t.2; simp [small, shape, per]; omega)).mono (by decide)
theorem raider_plays {X : Type} (e : Point Node Node Draw ↪ X) : Delay.Plays Sum.isLeft 0 0 32 (raider e) :=
  (Delay.playsAll ..).1 _ 32 fun k => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun s => by
    refine Hop.calls_add (m := 0) (n := 32) ?_ fun _ => by exact ⟨le_rfl, fun _ => trivial⟩
    rw [← one_mul 32]
    exact Hop.calls_via (plain_guess e s 0).calls fun _ => by exact ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem raider_gap {X : Type} (e : Point Node Node Draw ↪ X) :
    |(small 2 half).raided e (fun _ _ => 0) (raider e) - 1 / 2| ≤ 2 ^ (-240 : ℤ) := by
  rw [← raid_ideal e ((small 2 half).robber e fun _ _ => 0)]
  refine ((corruption.1 X _ 2 e _).2 _ 0 0 32 (raider_plays e)).2.trans ?_
  simp only [small, Terms.shape, Terms.per, Terms.slip, show (2 : ℝ) ^ 257 = 2 ^ 256 * 2 from pow_succ ..]; norm_num
theorem bounds : Bounds := ⟨fun X T n e account => ⟨(corruption.1 X T n e account).1, fun A q d h p =>
    ⟨((corruption.1 X T n e account).2 A q d h p).1, ((corruption.1 X T n e account).2 A q d h p).2,
      fun hT hn => corruption.2 T hT X n e account hn A q d h p⟩⟩, fun _ e => ⟨raider_plays e, raider_gap e⟩⟩
theorem taken : Loot ∧ Clean ∧ Odds ∧ Given ∧ Robs ∧ Ends ∧ Bounds :=
  ⟨loot, clean, odds, given, robs, ends, bounds⟩
end Vrf.Hash.Lottery.Witness
