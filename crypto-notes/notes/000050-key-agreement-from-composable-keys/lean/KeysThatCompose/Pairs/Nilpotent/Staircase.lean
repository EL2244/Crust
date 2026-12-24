import KeysThatCompose.Pairs.Hybrids
import KeysThatCompose.Pairs.Nilpotent.Layers

/-!
# The staircase for a nilpotent group

On stair `j` the offset `o` of Bob's pair is uniform in term `j` of the lower central series. Alice's list has a single
entry. If she uses one key `h` for both blocks, the offset becomes `h * o * h⁻¹`. Bob takes `o` off again, and what
remains is a commutator, which lies in the next term of the series. A fresh mask from that term makes it uniform there.

As for permutations, the transcripts that Eve has to tell apart can be made from a single challenge.
-/

noncomputable section
namespace KeysThatCompose.Pairs.Nilpotent
open Complexity Cryptography Function Derivations
open scoped commutatorElement

section
variable {G X : Type} [Group G] [MulAction G X]

/-- Encrypt the second block of a pair. -/
def nudge (o : G) (p : X × X) : X × X := (p.1, o • p.2)

variable [Finite G]

theorem nudge_randomPair (o : G) (x : X) : (randomPair G x).map (nudge o) = randomPair G x := by
  refine Eq.trans (law_congr fun γ => ?_) (law_comp (law_mul_left (1, o)) fun γ : G × G => (γ.1 • x, γ.2 • x))
  exact Prod.ext (congrArg (· • x) (one_mul γ.1).symm) (smul_smul ..)

variable (G) [DecidableEq X] (x : X) {m : ℕ}

/-- Bob's coins in round `j` are the keys of his two blocks and a mask from term `j`. In a real request the mask is the
offset. In a dummy it is used only if he relays. -/
def staircase : Staircase Unit ((G × G) × G) (G × G) (X × X) (X × X) where
  plan := .pure ()
  real _ j := (unif G).bind fun h => (uniformIn (series G j)).map fun o => ((h, o * h), o)
  dummy j := (unif (G × G)).prod (uniformIn (series G j))
  ask _ k := (k.1.1 • x, k.1.2 • x)
  choices _ a := twoKeys G a
  reply _ c q := (c.1 • q.1, c.2 • q.2)
  relay _ k r fresh := nudge fresh.2 (fresh.1.1 • r.1, fresh.1.1 • k.2⁻¹ • r.2)
  read k r := if r.1 = k.2⁻¹ • r.2 then 1 else 0

variable {G}

/-- Alice's reply after Bob has taken off his offset, given the coins of the round. -/
def remainder (k : (G × G) × G) (c : G × G) : X × X := nudge k.2⁻¹ (c.1 • k.1.1 • x, c.2 • k.1.2 • x)

/-- If Alice's bit is 1, the remainder has its offset in the next term of the series. -/
theorem remainder_of_one {j : ℕ} {k c} (hk : k ∈ ((staircase G x).real () j).support) (hc : c ∈ (twoKeys G 1).support) :
    ∃ g : G, ∃ o ∈ series G (j + 1), remainder x k c = (g • x, (o * g) • x) := by
  obtain ⟨bob, -, hk⟩ := Law.mem_support_bind.1 hk
  obtain ⟨o, ho, rfl⟩ := Law.mem_support_map.1 hk
  obtain ⟨alice, rfl⟩ := (mem_support_law (X := fun h : G => (h, h))).1 hc
  refine ⟨alice * bob, ⁅o⁻¹, alice⁆, commutator_mem_next (inv_mem (mem_support_uniformIn.1 ho)) alice, ?_⟩
  simp [remainder, nudge, smul_smul, commutatorElement_def, mul_assoc]

omit [DecidableEq X] in
/-- If her bit is 0, it is a random pair. -/
theorem remainder_of_zero (k : (G × G) × G) : (twoKeys G 0).map (remainder x k) = randomPair G x := by
  rw [← nudge_randomPair k.2⁻¹, ← encryptPair_zero_smul k.1.1 k.1.2]
  rfl

/-- To relay is to encrypt the remainder under one key and mask its offset. -/
theorem relay_eq (j : ℕ) (k : (G × G) × G) (c : G × G) :
    ((staircase G x).dummy (j + 1)).map
        ((staircase G x).relay j k ((staircase G x).reply j c ((staircase G x).ask j k))) =
      (encryptPair G 1 (remainder x k c)).bind fun p => (uniformIn (series G (j + 1))).map (nudge · p) :=
  congrArg (Law.bind · fun p => (uniformIn (series G (j + 1))).map (nudge · p)) <|
    law_fst (Ξ := G) fun g : G => (g • (remainder x k c).1, g • (remainder x k c).2)

/-- **If Alice's bit is 1, a relay is exactly a step down.** -/
theorem relayed_one (j : Fin m) : (staircase G x).relayed j 1 = (staircase G x).stop m (j + 1) 1 := by
  refine (staircase G x).relayed_eq_stop j 1 fun _ _ k hk c hc => ?_
  obtain ⟨g, o, ho, eq⟩ := remainder_of_one x hk hc
  let stair (h : G) := (uniformIn (series G (j + 1))).map fun o => (h • x, (o * h) • x)
  rw [relay_eq, eq]
  suffices ∀ h : G, (uniformIn (series G (j + 1))).map (nudge · (h • g • x, h • (o * g) • x)) =
      stair (h * g) from ((unif G).bind_congr this).trans (congrArg (Law.bind · stair) (law_mul_right g) :)
  intro h
  have absorbed := isMask_uniformIn (series G (j + 1)) (h * o * h⁻¹)
    (mem_support_uniformIn.2 (Subgroup.Normal.conj_mem inferInstance o ho h))
  refine Eq.trans ?_ (congrArg (Law.map · fun o => ((h * g) • x, (o * (h * g)) • x)) absorbed)
  exact (uniformIn _).map_congr fun w => by simp [nudge, smul_smul, mul_assoc]

/-- Read is wrong only if Alice's bit is 0 and a random pair happens to be equal. -/
theorem misread_eq (nilpotent : series G (m + 1) = ⊥) :
    (staircase G x).misread m = (randomPair G x).pr fun p => p.1 = p.2 := by
  have last (a : F2) : ((staircase G x).coins m m a).pr ((staircase G x).reading · ≠ a) =
      ((staircase G x).real () m).ex fun k =>
        ((twoKeys G a).map (remainder x k)).pr fun p => (if p.1 = p.2 then 1 else 0) ≠ a := by
    refine (Law.pr_pi_apply ((staircase G x).roundCoins () m a) (Fin.last m)
      fun kc => (if (remainder x kc.1 kc.2).1 = (remainder x kc.1 kc.2).2 then 1 else 0) ≠ a).trans ?_
    rw [Staircase.roundCoins, ite_eq_left (by simp)]
    rfl
  have never : ∀ k ∈ ((staircase G x).real () m).support,
      (((twoKeys G 1).map (remainder x k)).pr fun p => (if p.1 = p.2 then 1 else 0) ≠ (1 : F2)) = 0 := by
    refine fun k hk => (Law.pr_map ..).trans (Law.pr_eq_zero_iff.2 fun c hc => ?_)
    obtain ⟨g, o, ho, eq⟩ := remainder_of_one x hk hc
    rw [nilpotent, Subgroup.mem_bot] at ho
    simp [eq, ho]
  rw [Staircase.misread, F2.sum_univ, last, last, Law.ex_congr_support _ never]
  simp [remainder_of_zero]

/-! ## Where Eve would have to compare keys -/

/-- The first stair is a random pair, as the dummies are. So **at the top every round is a challenge.** -/
theorem stop_zero (a : F2) : (staircase G x).stop m 0 a = Law.pi fun _ => challenge G x a := by
  have top : ((staircase G x).real () 0).map (·.1) = unif (G × G) := by
    rw [unif_prod]
    exact (unif G).bind_congr fun h => law_comp (e := fun o : (⊤ : Subgroup G) => o * h)
      (law_bijective ((Equiv.mulRight h).bijective.comp Subgroup.topEquiv.bijective)) (h, ·)
  have random (i : Fin (m + 1)) :
      (if i.val ≤ 0 then (staircase G x).real () i else (staircase G x).dummy i).map (·.1) = unif (G × G) := by
    cases i using Fin.cases
    exacts [top, Law.prod_map_fst ..]
  refine congrArg Law.pi (funext fun i => ?_)
  exact congrArg (Law.bind · fun γ : G × G => (staircase G x).exchange i a (γ.1 • x, γ.2 • x)) (random i)

/-- The challenge becomes the remainder of round `j` and, once masked, the request of round `j + 1`. -/
def plantInRun (j : Fin m) (ω : Fin (m + 1) → ((G × G) × G) × (G × G)) (c : (X × X) × (X × X)) :
    Law (Fin (m + 1) → (X × X) × (X × X)) :=
  let t := (staircase G x).asPlanned ω
  (uniformIn (series G (j + 1))).bind fun o => ((staircase G x).exchange (j + 1) 0 (nudge o c.2)).map
    fun next => update (update t j.castSucc ((t j.castSucc).1, nudge (ω j.castSucc).1.2 c.1)) j.succ next

variable (G) in
def plantAtRelay (j : Fin m) (c : (X × X) × (X × X)) : Law (Fin (m + 1) → (X × X) × (X × X)) :=
  ((staircase G x).coins m j 0).bind fun ω => plantInRun x j ω c

/-- When Alice's bit is 0, the remainder is a random pair, independent of the rest of the transcript. So encrypting it
and sending it on is the same as planting a challenge. -/
theorem diverted_eq (j : Fin m) (b : F2) :
    ((staircase G x).diverted j 0 fun _ kc => (encryptPair G b (remainder x kc.1 kc.2)).bind fun p =>
      (uniformIn (series G (j + 1))).map (nudge · p)) = (challenge G x b).bind (plantAtRelay G x j) := by
  unfold plantAtRelay
  rw [Law.bind_comm (challenge G x b), Staircase.coins, Law.bind_bind, Staircase.diverted]
  refine Law.bind_congr _ fun _ => ?_
  -- Alice draws her keys afresh.
  have fresh : (((staircase G x).roundCoins () j 0 j.castSucc).bind fun kc => (twoKeys G 0).map (kc.1, ·)) =
      (staircase G x).roundCoins () j 0 j.castSucc := by
    rw [Staircase.roundCoins, Law.prod_bind]
    exact Law.bind_congr _ fun k => Law.bind_const _ ((twoKeys G 0).map (k, ·))
  conv_lhs => rw [← pi_bind_update fresh, Law.bind_bind]
  refine (Law.pi ((staircase G x).roundCoins () j 0)).bind_congr fun ω => ?_
  rw [challenge, ← remainder_of_zero x (ω j.castSucc).1]
  simp only [Law.map_bind, Law.bind_bind, Staircase.asPlanned_update, update_self, plantInRun, remainder, nudge,
    smul_inv_smul]
  rfl

/-- **A relay is a challenge under one key.** -/
theorem relayed_zero (j : Fin m) : (staircase G x).relayed j 0 = (challenge G x 1).bind (plantAtRelay G x j) := by
  simp only [← diverted_eq, Staircase.relayed_eq_diverted, relay_eq]

/-- **A stop is a challenge under two keys.** -/
theorem stopped_zero (j : Fin m) : (staircase G x).stop m j 0 = (challenge G x 0).bind (plantAtRelay G x j) := by
  have dummy : ((randomPair G x).bind fun p => (uniformIn (series G (j + 1))).map (nudge · p)) =
      ((staircase G x).dummy (j + 1)).map ((staircase G x).ask (j + 1)) :=
    calc _ = (uniformIn (series G (j + 1))).bind fun o => (randomPair G x).map (nudge o) := Law.bind_comm ..
      _ = (uniformIn (series G (j + 1))).bind fun _ => randomPair G x := by simp only [nudge_randomPair]
      _ = _ := Law.bind_comm _ (unif (G × G)) _
  have random (k : (G × G) × G) (c : G × G) : encryptPair G 0 (remainder x k c) = randomPair G x := by
    simp only [remainder, nudge, smul_smul, encryptPair_zero_smul]
  simp only [← diverted_eq, random, dummy]
  exact (staircase G x).stop_eq_diverted j 0 0

end

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {G X : α → Type} [∀ a, Coded (G a)] [∀ a, Coded (X a)] [∀ a, Group (G a)]
  [∀ a, Finite (G a)] [∀ a, MulAction (G a) (X a)] [∀ a, DecidableEq (X a)] {m : α → ℕ}
  (group : PGroup e G) (draw : PUniform e G) (action : PAction e G X)
  (masks : PApprox (ext e fun _ => ℕ) fun p => uniformIn (series (G p.1) p.2))
include group draw action masks

theorem pstaircase : PStaircase (ext e X) fun p => staircase (G p.1) p.2 := by
  constructor <;> dsimp only [staircase, nudge, twoKeys] <;> ptime

theorem papprox_plantAtRelay (hm : PTime e m) : PApprox (ext e fun a => Fin (m a) × X a × (X a × X a) × (X a × X a))
    fun p => plantAtRelay (G p.1) p.2.2.1 p.2.1 p.2.2.2 := by
  obtain ⟨plan, real, dummy, ask, choices, reply, -, -⟩ := pstaircase group draw action masks
  unfold plantAtRelay plantInRun nudge Staircase.coins Staircase.roundCoins Staircase.exchange Staircase.asPlanned
  ptime

end KeysThatCompose.Pairs.Nilpotent
