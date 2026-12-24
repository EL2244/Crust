import ShortCollisions.Statements
import ShortCollisions.Attack.StoredEnds
import ShortCollisions.Attack.SpongeCollisions

/-!
# The attack extends to the sponge

An attacker who knows the outer part of the state can cancel it with the next block. So the inner part walks as a Merkle–Damgård hash
does, and the attack with chains applies to it. The birthday attack applies to whichever part is smaller.
-/

noncomputable section
namespace ShortCollisions
open Fintype Equiv Cryptography

namespace Attack.Sponge
variable {V G α : Type}

/-- Execute `A` on the inner parts, by forward queries. -/
def onInnerParts (A : Strategy (V × G) V α) : Strategy (Bool × (G × V)) (G × V) Unit :=
  ⟨fun view => (true, (A.next (view.map Prod.snd)).swap), fun _ => ()⟩

theorem asks_onInnerParts {A : Strategy (V × G) V α} {π : Perm (G × V)} {T : ℕ} {x : V × G} (asks : A.Asks (innerPart π) T x) :
    (onInnerParts A).Asks (bothWays π) T (true, x.swap) := by
  have view (t) : ((onInnerParts A).view (bothWays π) t).map Prod.snd = A.view (innerPart π) t := by
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg (fun view => innerPart π (A.next view) :: view) ih
  obtain ⟨t, lt, rfl⟩ := asks
  exact ⟨t, lt, congrArg (fun view => (true, (A.next view).swap)) (view t)⟩

variable [AddCommGroup G]

/-- Whoever has queried a walk of the inner parts knows a message that follows it. -/
theorem exists_message {π : Perm (G × V)} {asked : V × G → Prop} {v : V} {inputs : List G}
    (walk : MD.IsWalk (innerPart π) asked v inputs) (ρ : G) :
    ∃ (m : List G) (ρ' : G), m.length = inputs.length ∧ ∀ π' : Perm (G × V), (∀ x, asked x → π' x.swap = π x.swap) →
      m.foldl (fun state m => π' (state.1 + m, state.2)) (ρ, v) = (ρ', mdHash (innerPart π) v inputs) := by
  induction inputs generalizing v ρ with
  | nil => exact ⟨[], ρ, rfl, fun _ _ => rfl⟩
  | cons x inputs ih =>
    obtain ⟨m, ρ', length, follows⟩ := ih walk.2 (π (x, v)).1
    refine ⟨(x - ρ) :: m, ρ', congrArg (· + 1) length, fun π' agree => ?_⟩
    rw [List.foldl_cons, add_sub_cancel, show π' (x, v) = π (x, v) from agree _ walk.1]
    exact follows π' agree

variable [Fintype G] {N S T B : ℕ} [NeZero N]

/-- **The term for the table.** With each of the `k` ends, store two outer parts that collide there. -/
theorem table_term (hB : 2 ≤ B) (hBT : B ≤ T) (slow : 2 ^ 10 * T ^ 2 ≤ min N (card G)) {k : ℕ}
    (space : (N * (card G * card G)) ^ k ≤ 2 ^ S) : min 1 (k * T * B / N : ℝ) / 2 ^ 11 - 1 / N ≤ (spongeGame G N B).advantage S T := by
  have hT := Nat.one_le_pow 2 T (by omega)
  have near := nearlyUniform_innerPart (V := Fin N) (G := G) (by omega)
  obtain ⟨ends, online, found⟩ := near.findsStored hB hBT (by rw [card_fin]; omega) (by omega) k
  have rare := near.pr_one_head_le (by omega) (by rw [card_fin]; omega)
  rw [card_fin] at found rare
  let Found (a : Fin N) (H : Fin N × G → Fin N) (v : Fin N) : Prop :=
    ∃ j, ends H j = v ∧ MD.Reaches H ((online a).Asks H T) (B - 1) a v
  -- The walks reach a stored end, and half of the time there is a collision at it.
  have likely (a) : min 1 (k * T * B / N : ℝ) / 2 ^ 11 - 1 / N ≤
      (unif (Perm (G × Fin N))).pr fun π => ∃ v, Found a (innerPart π) v ∧ ¬Function.Injective fun y => (π (y, v)).1 := by
    have := (found a).trans ((Law.pr_le_add _ fun H ⟨j, reaches⟩ => or_iff_not_imp_right.2 fun branches =>
      ⟨_, ⟨j, rfl, reaches⟩, 0, not_forall.1 fun same => branches ⟨(ends H j, H (ends H j, 0)), same⟩⟩).trans
        (add_le_add (le_pr_collision (Found a)) rare))
    linarith [show (0 : ℝ) ≤ 1 / N by positivity]
  choose pair collides distinct using fun (π : Perm (G × Fin N)) v => exists_best_pair fun y => (π (y, v)).1
  refine le_trans ?_ ((spongeGame G N B).knows_le_advantage (fun π j => (ends (innerPart π) j, pair π (ends (innerPart π) j)))
    (by simpa using space) fun a => onInnerParts (online a))
  refine le_trans (Law.const_le_ex _ fun a => ?_) (Law.ex_comm (unif (Fin N)) (unif (Perm (G × Fin N))) _).le
  refine (likely a).trans (Law.pr_mono _ ?_)
  -- A message that follows the walk, with either of two last blocks, is a collision.
  rintro π ⟨v, ⟨j, last, inputs, short, walk, arrives⟩, collision⟩
  obtain ⟨m, ρ, length, follows⟩ := exists_message walk 0
  have fits (c : G) : 1 ≤ (m ++ [c]).length ∧ (m ++ [c]).length ≤ B := by simp; omega
  refine ⟨(m ++ [(pair π v).1 - ρ], m ++ [(pair π v).2 - ρ]), fun π' stored agree =>
    ⟨by simpa using distinct π v collision, fits _, fits _, ?_⟩⟩
  obtain ⟨same_end, same_pair⟩ := Prod.mk.inj (congrFun stored j)
  rw [same_end, last] at same_pair
  simp only [spongeHash, List.foldl_append, List.foldl_cons, List.foldl_nil,
    follows π' fun x asked => agree _ (asks_onInnerParts asked), add_sub_cancel, arrives, ← same_pair]
  exact collides π' v

/-- **The birthday attack** tries `w` blocks at the salt. Equal outer parts are a collision, and equal inner parts give one with a
second block. -/
theorem birthday {w : ℕ} (time : w ≤ T) (hB : 2 ≤ B) (block : ℕ → G) {p : ℝ} (likely : ∀ a, p ≤ (unif (Perm (G × Fin N))).pr fun π =>
    ∃ i j : Fin w, block i ≠ block j ∧ ((π (block i, a)).1 = (π (block j, a)).1 ∨ (π (block i, a)).2 = (π (block j, a)).2)) :
    p ≤ (spongeGame G N B).advantage S T := by
  refine le_trans ?_ ((spongeGame G N B).knows_le_advantage (fun _ => ()) (by simpa using Nat.one_le_two_pow)
    fun a => Strategy.fixed fun i => (true, block i, a))
  refine le_trans (Law.const_le_ex _ fun a => ?_) (Law.ex_comm (unif (Fin N)) (unif (Perm (G × Fin N))) _).le
  refine (likely a).trans (Law.pr_mono _ ?_)
  have asks (i : Fin w) {O : Bool × (G × Fin N) → G × Fin N} :=
    Strategy.asks_fixed (O := O) (fun i => (true, block i, a)) (i.2.trans_le time)
  rintro π ⟨i, j, ne, same | same⟩
  · refine ⟨([block i], [block j]), fun π' _ agree => ?_⟩
    have known (i : Fin w) : π' (block i, a) = π (block i, a) := agree _ (asks i)
    simp [spongeGame, IsCollision, spongeHash, known, same, ne, one_le_two.trans hB]
  · refine ⟨([block i, -(π (block i, a)).1], [block j, -(π (block j, a)).1]), fun π' _ agree => ?_⟩
    have known (i : Fin w) : π' (block i, a) = π (block i, a) := agree _ (asks i)
    simp [spongeGame, IsCollision, spongeHash, known, same, ne, hB]

/-- The birthday attack on either part, outer or inner. -/
theorem birthday_on_part {Y : Type} [Fintype Y] [Nonempty Y] {part : G × Fin N → Y} (even : law part = unif Y)
    (useful : ∀ p q, part p = part q → p.1 = q.1 ∨ p.2 = q.2) (proper : 4 * card Y ≤ card G * N) (two : 2 ≤ card Y)
    (blocks : card Y ≤ card G) (hB : 2 ≤ B) (hT : 2 ≤ T) : min 1 (T ^ 2 / card Y : ℝ) / 2 ^ 6 ≤ (spongeGame G N B).advantage S T := by
  have pos : (0 : ℝ) < card Y := Nat.cast_pos.2 card_pos
  -- Try `T` blocks, or about the square root of the number of parts if that is fewer.
  obtain ⟨w, two_le, time, le, few, enough⟩ : ∃ w, 2 ≤ w ∧ w ≤ T ∧ w ≤ card Y ∧ (w - 1) ^ 2 ≤ card Y ∧ (w = T ∨ card Y ≤ w ^ 2) := by
    have := Nat.sqrt_lt_self two
    have := Nat.sqrt_pos.2 (card_pos (α := Y))
    refine ⟨min T ((card Y).sqrt + 1), by omega, by omega, by omega, le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.sqrt_le' _),
      (min_choice _ _).imp_right fun e => (Nat.sqrt_lt'.1 (by omega)).le⟩
  have hw : (2 : ℝ) ≤ w := by exact_mod_cast two_le
  have few : ((w : ℝ) - 1) ^ 2 ≤ card Y := by rw [← Nat.cast_pred (by omega)]; exact_mod_cast few
  have enough : min 1 (T ^ 2 / card Y : ℝ) ≤ w ^ 2 / card Y := by
    obtain rfl | full := enough
    exacts [min_le_right _ _, (min_le_left _ _).trans ((one_le_div pos).2 (by exact_mod_cast full))]
  have pairs : (w : ℝ) ^ 2 ≤ 16 * w.choose 2 := by rw [Nat.cast_choose_two]; nlinarith only [hw]
  obtain ⟨block, inj⟩ := exists_numbering G
  have distinct {i j : Fin w} (same : block i = block j) : i = j :=
    Fin.ext (inj (i.2.trans_le (le.trans blocks)) (j.2.trans_le (le.trans blocks)) same)
  refine le_trans (by linear_combination (enough + div_le_div_of_nonneg_right pairs pos.le) / 64)
    (birthday (p := w.choose 2 / card Y / 4) time hB block fun a => ?_)
  refine (le_pr_parts_collide even (by simpa using proper) (x := fun i : Fin w => (block i, a))
    (fun _ _ same => distinct (Prod.mk.inj same).1) (by rw [Nat.cast_choose_two]; nlinarith only [hw, few])).trans
    (Law.pr_mono _ fun π collision => ?_)
  obtain ⟨i, j, same, ne⟩ := Function.not_injective_iff.1 collision
  exact ⟨i, j, mt distinct ne, useful _ _ same⟩

/-- **The birthday term** comes from the smaller of the two parts. -/
theorem birthday_term (large : 4 ≤ N) (hB : 2 ≤ B) (hT : 2 ≤ T) :
    min 1 (T ^ 2 / (min N (card G) : ℕ) : ℝ) / 2 ^ 6 ≤ (spongeGame G N B).advantage S T := by
  obtain one | two := le_or_gt (card G) 1
  · -- There is only one hash value.
    refine le_trans ?_ ((spongeGame G N B).le_advantage (fun _ => ()) (by simpa using Nat.one_le_two_pow)
      (fun _ _ _ => ([0], [0, 0])) fun _ _ => .const _)
    refine Law.const_le_ex _ fun π => le_trans (b := 1) (by linarith [min_le_left 1 (T ^ 2 / (min N (card G) : ℕ) : ℝ)]) ?_
    exact (Law.pr_eq_one_iff.2 fun _ _ => ⟨by simp, ⟨le_rfl, one_le_two.trans hB⟩, ⟨one_le_two, hB⟩, card_le_one_iff.1 one _ _⟩).ge
  obtain inner | outer := le_total N (card G)
  · simpa only [min_eq_left inner, card_fin] using birthday_on_part (G := G) (N := N) (S := S) (part := Prod.snd)
      ((law_snd fun v => v).trans law_id) (fun _ _ => .inr) (by rw [card_fin]; exact Nat.mul_le_mul_right N (by omega))
      (by rw [card_fin]; omega) (by rwa [card_fin]) hB hT
  · rw [min_eq_right outer]
    exact birthday_on_part (part := Prod.fst) ((law_fst fun x => x).trans law_id) (fun _ _ => .inl)
      (by rw [mul_comm]; exact Nat.mul_le_mul_left _ large) two le_rfl hB hT

end Attack.Sponge

/-- **The known attacks achieve the sponge's conjectured bound, up to a logarithm.** -/
theorem sponge_attack_matches : SpongeAttackMatches := by
  refine ⟨2 ^ 20, by norm_num, fun G _ _ N S T B _ ⟨large, _, _, hBT⟩ hB => ?_⟩
  have hR : 0 < card G := card_pos
  have vertex : N ≤ 4 * N ^ 2 * card G := le_trans (by nlinarith only [large]) (Nat.le_mul_of_pos_right _ hR)
  have label : card G ≤ 4 * N ^ 2 * card G := Nat.le_mul_of_pos_left _ (by nlinarith only [large])
  have bound := Attack.le_of_birthday_of_table (S := S) (Z := 4 * N ^ 2 * card G) hBT (by omega) (min_le_left N (card G)) (by omega)
    (Attack.Sponge.birthday_term (by omega) hB (by omega)) (fun slow k space => Attack.Sponge.table_term hB hBT slow
      (le_trans (Nat.pow_le_pow_left (by rw [pow_three]; exact Nat.mul_le_mul vertex (Nat.mul_le_mul label label)) k) space))
    (by omega)
  push_cast at bound
  exact bound

end ShortCollisions
