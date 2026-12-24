import OneWayHelp.World.Random
import OneWayHelp.World.Hybrid
import OneWayHelp.World.Replacement

/-!
# The inverter does not break the helper

Proposition 10.1, in three steps.

1. The adversary does not guess an unsafe password. So all that it learns from the challenger is determined by the
   session, Alice's codeword and Bob's reply, which is to say by an action (`Layer.wins_le`).
2. The challenger's two keys are distributed like keys that a random action has put in (`Layer.ex_planted`).
3. The adversary cannot tell whether they have been put in, and without them Bob's address is independent of its
   view (`planted_key_hidden`).

Of the inverter we use only that its answers are stable.
-/

noncomputable section
namespace OneWayHelp
open Complexity Function
variable {κ : Param}

/-! ## Only safe blocks are opened -/

/-- The blocks of the codeword `k` whose passwords are in the table `g`. -/
def Frame.opened (F : Frame κ) (k : Label κ) (g : Table κ) : Index κ → Option (Block κ) :=
  fun j => if F.Safe j ∧ g j = some (F.passwords j) then some (F.code k (pairing κ j).1) else none

/-- What the attack outputs if it is given only safe blocks. -/
def Attack.output (A : Attack κ) (σ : Session κ) (F : Frame κ) (act : Action κ) : KeyB κ :=
  A.key ((σ, act.2), F.opened act.1 (A.passwords (σ, act.2)))

/-- The action that could have put in the entries at two addresses. -/
def SessionData.actionAt (D : SessionData κ) (a : AddressA κ) (b : AddressB κ) : Action κ :=
  ((D.entryA a).1, D.reply a b)

theorem pr_guess_masked (F : Frame κ) (g : Table κ) :
    ((unif (Masks κ)).pr fun δ => ∃ j, g j = some (F.passwords j + δ j)) ≤ (κ.val : ℝ) ^ 8 / 2 ^ κ.val := by
  refine (Law.pr_exists_le_card_mul_const (p := 1 / 2 ^ κ.val) _ fun j => ?_).trans_eq ?_
  · rw [← pr_str_eq ((g j).getD 0 - F.passwords j), ← Law.pr_pi_apply (fun _ : Index κ => unif (Password κ)) j,
      ← unif_pi]
    exact Law.pr_mono _ fun δ h => by simp [h]
  · rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring

theorem Layer.wins_le (Z : Layer κ) (A : Attack κ) : Z.toHelper.wins A ≤
    (unif (Session κ)).ex fun σ => (unif (AddressB κ)).ex fun b => (unif (AddressA κ)).ex fun a =>
      (κ.val : ℝ) ^ 8 / 2 ^ κ.val +
        if A.output σ (Z.session σ).frame ((Z.session σ).actionAt a b) = Z.bob σ b then 1 else 0 := by
  refine (Z.ex_keys _).trans_le (Law.ex_mono _ fun σ => Law.ex_mono _ fun b => ?_)
  refine (ex_unif_pair _).trans_le (Law.ex_mono _ fun a => (ex_unif_pair _).trans_le (Law.ex_le_const _ fun row => ?_))
  by_cases right : A.output σ (Z.session σ).frame ((Z.session σ).actionAt a b) = Z.bob σ b
  · rw [ite_eq_left right]
    exact (Law.pr_le_one ..).trans (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right right, add_zero]
  refine (Law.pr_mono _ fun δ win => by_contra fun unguessed => right ?_).trans
    (pr_guess_masked (Z.session σ).frame (A.passwords (σ, (Z.session σ).reply a b)))
  simp only [Helper.challenge, session_keys, message_keys] at win
  refine Eq.trans (congrArg (fun x => A.key ((σ, (Z.session σ).reply a b), x)) (funext fun j => ?_)) win
  by_cases safe : (pairing κ j).2 = (Z.session σ).frame.safe (pairing κ j).1 <;>
    simp [Helper.opened, Frame.opened, Frame.table, Frame.Safe, SessionData.blocks, SessionData.actionAt, safe,
      not_exists.1 unguessed j]

/-! ## The challenger's keys are distributed like added ones -/

namespace SessionData
variable (D : SessionData κ) (act : Action κ) (o : Outcome κ)

/-- The outcome that could have put in the entries at the addresses of `o`. -/
def outcomeAt : Outcome κ := ((o.1.1, (D.entryA o.1.1).2), (o.2.1, (D.entryB o.2.1).1))

theorem actionAt_replace : (D.replace act o).actionAt o.1.1 o.2.1 = act := by
  simp only [actionAt, reply, replace, putA, putB, Frame.newB, update_self]
  rw [← add_assoc, add_add_cancel_middle]

theorem outcomeAt_replace : (D.replace act o).outcomeAt (D.outcomeAt o) = o := by
  simp only [outcomeAt, replace, putA, putB, Frame.newB, update_self]

theorem replace_back : (D.replace act o).replace (D.actionAt o.1.1 o.2.1) (D.outcomeAt o) = D := by
  simp [outcomeAt, actionAt, reply, replace, putA, putB, Frame.newB, add_add_cancel_middle]

end SessionData

/-- Exchanging the entries of an action for those at its two addresses is an involution. -/
theorem Layer.ex_planted (σ : Session κ) (φ : Layer κ → Action κ → AddressB κ → ℝ) :
    ((unif (Layer κ)).ex fun Z => (unif (AddressB κ)).ex fun b => (unif (AddressA κ)).ex fun a =>
      φ Z ((Z.session σ).actionAt a b) b) =
    (unif (Action κ)).ex fun act => (unif (Layer κ)).ex fun Z => (unif (Outcome κ)).ex fun o =>
      φ (Z.replace σ act o) act o.2.1 := by
  let swap (p : Action κ × Layer κ × Outcome κ) : Action κ × Layer κ × Outcome κ :=
    ((p.2.1.session σ).actionAt p.2.2.1.1 p.2.2.2.1, p.2.1.replace σ p.1 p.2.2, (p.2.1.session σ).outcomeAt p.2.2)
  have involutive : Involutive swap := fun ⟨act, Z, o⟩ => by
    simp only [swap, session_replace_self, SessionData.outcomeAt_replace]
    refine Prod.ext (SessionData.actionAt_replace _ act o) (Prod.ext ?_ rfl)
    simp [Layer.replace, SessionData.replace_back]
  have := ex_unif_comp (law_bijective involutive.bijective) fun p =>
    φ p.2.1 ((p.2.1.session σ).actionAt p.2.2.1.1 p.2.2.2.1) p.2.2.2.1
  simp only [swap, session_replace_self, SessionData.outcomeAt, SessionData.actionAt_replace] at this
  refine (Law.ex_congr _ fun Z => Law.ex_comm ..).trans ?_
  simpa only [ex_unif_pair, Law.ex_const] using this.symm

/-! ## The adversary does not notice them -/

theorem World.ask_update_congr (Z : World) (x : Query (∀ κ, Helper κ)) : ∃ y : Query (Helper κ), ∀ L L' : Layer κ,
    ask L'.toHelper y = ask L.toHelper y →
      ask (World.toHelper (update Z κ L')) x = ask (World.toHelper (update Z κ L)) x := by
  obtain ⟨κ', y⟩ := x
  by_cases e : κ' = κ
  · subst e
    exact ⟨y, fun L L' h => congrArg (Sigma.mk κ') (by simpa only [World.toHelper, update_self] using h)⟩
  · exact ⟨Sum.inl (Sum.inl 0), fun L L' _ => congrArg (Sigma.mk κ') (by simp only [World.toHelper, update_of_ne e])⟩

variable {I : Type} [Finite I] {R : I → Type}

/-- Few queries do not find the key of Bob that an action has put into a good session. -/
theorem planted_key_hidden (μ : ∀ i, World → Law (R i)) {δ : ℝ} (nonneg : 0 ≤ δ) {q : ℕ}
    {f : World → (∀ i, R i) → KeyB κ} (few : Reads (fun i => StableAt κ δ (μ i)) q f) (Z : World) {L : Layer κ}
    {σ : Session κ} {act : Action κ} (good : (L.session σ).GoodFor act.1) :
    ((unif (Outcome κ)).ex fun o => (Law.pi fun i => μ i (update Z κ (L.replace σ act o))).pr fun t =>
      f (update Z κ (L.replace σ act o)) t = L.bob σ o.2.1) ≤ 1 / 2 ^ κ.val + (q * (3 / 2 ^ κ.val) + q * δ) := by
  let output (L : Layer κ) : Law (KeyB κ) := (Law.pi fun i => μ i (update Z κ L)).map (f (update Z κ L))
  have unnoticed : ((unif (Outcome κ)).ex fun o => statDist (output L) (output (L.replace σ act o))) ≤
      q * (3 / 2 ^ κ.val) + q * δ := by
    refine few.ex_statDist_le μ _ (update Z κ L) (fun o => update Z κ (L.replace σ act o)) (by positivity) nonneg
      (fun x => ?_) fun i stable => stable Z L σ act good.lacks
    obtain ⟨y, same⟩ := Z.ask_update_congr (κ := κ) x
    exact (Law.pr_mono _ fun o => mt (same _ _)).trans (Layer.pr_ask_replace_ne good y)
  have blind : ((unif (Outcome κ)).ex fun o => (output L).pr (· = L.bob σ o.2.1)) ≤ 1 / 2 ^ κ.val := by
    have guess (b : KeyB κ) : ((unif (Outcome κ)).pr fun o => b = L.bob σ o.2.1) ≤ 1 / 2 ^ κ.val :=
      (Law.pr_mono _ fun o h => by simp [h, Layer.bob]).trans (SessionData.pr_hitsB (L.keyB b).2)
    exact (Law.ex_comm ..).trans_le (Law.ex_le_const _ guess)
  refine le_trans (Law.ex_mono _ fun o => ?_) ((Law.ex_add ..).trans_le (add_le_add blind unnoticed))
  exact (close_statDist (output L) (output (L.replace σ act o))).symm.pr_le (· = L.bob σ o.2.1)

omit [Finite I] in
theorem Reads.output {allowed : I → Prop} {q : ℕ} {A : World → (∀ i, R i) → Attack κ}
    (first : ∀ c, Reads allowed q fun Z t => (A Z t).passwords c)
    (second : ∀ c, Reads allowed q fun Z t => (A Z t).key c) (σ : Session κ) (F : Frame κ) (act : Action κ) :
    Reads allowed (q + q) fun Z t => (A Z t).output σ F act :=
  (first (σ, act.2)).bind fun g => second ((σ, act.2), F.opened act.1 g)

/-- **Proposition 10.1.** Given the world, the entries of the adversary's table are drawn independently. If it reads
only stable entries, and makes `q` queries in each of its two moves, then it is very unlikely to win the game. -/
theorem helper_secure {ν : Law World} (uniform : UniformAt κ ν) (μ : ∀ i, World → Law (R i)) {δ : ℝ} (nonneg : 0 ≤ δ)
    {q : ℕ} (A : World → (∀ i, R i) → Attack κ)
    (first : ∀ c, Reads (fun i => StableAt κ δ (μ i)) q fun Z t => (A Z t).passwords c)
    (second : ∀ c, Reads (fun i => StableAt κ δ (μ i)) q fun Z t => (A Z t).key c) :
    ν.ex (fun Z => (Law.pi fun i => μ i Z).ex fun t => (Z κ).toHelper.wins (A Z t)) ≤
      2 * q * δ + (6 * q + (κ.val : ℝ) ^ 8 + 3) / 2 ^ κ.val := by
  refine uniform.ex_le fun Z => ?_
  -- The chance of finding Bob's key from the safe blocks alone.
  let finds (σ : Session κ) (L : Layer κ) (act : Action κ) (b : AddressB κ) : ℝ :=
    (Law.pi fun i => μ i (update Z κ L)).pr fun t => (A (update Z κ L) t).output σ (L.session σ).frame act = L.bob σ b
  let small : ℝ := 1 / 2 ^ κ.val + ((q + q : ℕ) * (3 / 2 ^ κ.val) + (q + q : ℕ) * δ)
  have planted (σ : Session κ) (act : Action κ) :
      ((unif (Layer κ)).ex fun L => (unif (Outcome κ)).ex fun o => finds σ (L.replace σ act o) act o.2.1) ≤
        small + 2 / 2 ^ κ.val := by
    refine le_trans (Law.ex_le_add_pr _ (by positivity) (fun L => Law.ex_le_const _ fun o => Law.pr_le_one ..)
      fun L good => ?_) (add_le_add le_rfl (Layer.pr_not_goodFor σ act.1))
    simp only [finds, Layer.session_replace_self]
    exact planted_key_hidden μ nonneg (Reads.output first second σ (L.session σ).frame act) Z (not_not.1 good)
  calc _ ≤ (unif (Layer κ)).ex fun L => (unif (Session κ)).ex fun σ => (unif (AddressB κ)).ex fun b =>
          (unif (AddressA κ)).ex fun a => (κ.val : ℝ) ^ 8 / 2 ^ κ.val + finds σ L ((L.session σ).actionAt a b) b := by
        refine Law.ex_mono _ fun L => ?_
        rw [update_self]
        refine (Law.ex_mono _ fun t => L.wins_le _).trans_eq ?_
        refine (Law.ex_comm ..).trans (Law.ex_congr _ fun σ => (Law.ex_comm ..).trans (Law.ex_congr _ fun b => ?_))
        refine (Law.ex_comm ..).trans (Law.ex_congr _ fun a => ?_)
        rw [Law.ex_add, Law.ex_const]
        exact congrArg _ (Law.pr_eq ..).symm
    _ ≤ (κ.val : ℝ) ^ 8 / 2 ^ κ.val + (small + 2 / 2 ^ κ.val) := by
        refine (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun σ => ?_)
        simp only [Law.ex_add, Law.ex_const]
        exact add_le_add le_rfl ((Layer.ex_planted σ (finds σ)).trans_le (Law.ex_le_const _ (planted σ)))
    _ = _ := by
        simp only [small]
        push_cast
        ring

end OneWayHelp
