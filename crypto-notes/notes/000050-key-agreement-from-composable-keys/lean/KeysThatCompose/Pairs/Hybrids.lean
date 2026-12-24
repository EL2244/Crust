import KeysThatCompose.Pairs.Staircase

/-!
# Where Eve would have to compare keys (Section 2.2)

Eve can learn about Bob's guess in two places: at the top, by seeing Alice's bit, and lower down, by noticing a relay
when that bit is 0. In both places the transcripts that she has to tell apart can be made from a single challenge, a
pair together with its encryption under one key or under two.
-/

noncomputable section
namespace KeysThatCompose.Pairs
open Complexity Cryptography Function

/-- One of several independent samples may be changed in any way that keeps its distribution. -/
theorem pi_bind_update {ι Ω : Type} [Finite ι] [DecidableEq ι] {μ : ι → Law Ω} {i : ι} {change : Ω → Law Ω}
    (keeps : (μ i).bind change = μ i) : ((Law.pi μ).bind fun ω => (change (ω i)).map (update ω i)) = Law.pi μ := by
  calc _ = ((Law.pi μ).bind fun ω => (μ i).map (update ω i)).bind fun ω => (change (ω i)).map (update ω i) := by
        rw [Law.pi_resample_one]
    _ = (Law.pi μ).bind fun ω => ((μ i).bind change).map (update ω i) := by
        refine Law.ext' fun φ => ?_
        simp only [Law.ex_bind, Law.ex_map, update_self, update_idem]
    _ = _ := by rw [keeps, Law.pi_resample_one]

namespace Descent

section
variable {G X : Type} [Group G] [Finite G] [MulAction G X] {m : ℕ} (D : Descent G (m + 1)) (x : X)

/-! ## The top -/

/-- Alice's list for the request `q`, if she answers the move `u` as the bit `b u` dictates. -/
def mixedReply (b : D.Move → F2) (q : X × X) : Law (D.Move → X × X) :=
  Law.pi fun u => encryptPair G (b u) (q.1, u.1 • q.2)

/-- A random pair with such a list. -/
def mixedRound (b : D.Move → F2) : Law ((X × X) × (D.Move → X × X)) :=
  (randomPair G x).bind fun q => (D.mixedReply b q).map fun r => (q, r)

/-- A transcript in which every request is a random pair, and Alice has a separate bit for each round and move. -/
def mixedTop (b : Fin (m + 1) × D.Move → F2) : Law (Fin (m + 1) → (X × X) × (D.Move → X × X)) :=
  Law.pi fun i => D.mixedRound x fun u => b (i, u)

/-- The first stair is a random pair, as the dummies are. -/
theorem stop_zero [DecidableEq X] (a : F2) : (D.staircase x).stop m 0 a = D.mixedTop x fun _ => a := by
  have exchange (i q) : (D.staircase x).exchange i a q = (D.mixedReply (fun _ => a) q).map fun r => (q, r) := by
    simp only [mixedReply, encryptPair, Law.pi_map]
    rfl
  let first (o : G) := (law fun h : G => (h • x, (h * o) • x)).bind fun q =>
    (D.mixedReply (fun _ => a) q).map fun r => (q, r)
  have top : ((unif G).bind fun o => law fun h : G => (h • x, (h * o) • x)) = randomPair G x :=
    ((unif G).bind_comm (unif G) _).trans <|
      ((unif G).bind_congr fun h => law_comp (law_mul_left h) fun g : G => (h • x, g • x)).trans
        (law_prod fun γ : G × G => (γ.1 • x, γ.2 • x)).symm
  calc _ = (unif G).bind fun o => Law.pi (update (fun _ : Fin (m + 1) => D.mixedRound x fun _ => a) 0 (first o)) := by
        refine (unif G).bind_congr fun o => congrArg Law.pi (funext fun i => ?_)
        simp only [exchange]
        cases i using Fin.cases <;> rfl
    _ = (D.mixedTop x fun _ => a).bind fun t => ((unif G).bind first).map (update t 0) := by
        simp only [Law.pi_update]
        exact (unif G).bind_comm _ _
    _ = _ := by
        have random : (unif G).bind first = D.mixedRound x fun _ => a := by rw [mixedRound, ← top, Law.bind_bind]
        rw [random]
        exact Law.pi_resample_one (fun _ : Fin (m + 1) => D.mixedRound x fun _ => a) 0

variable [DecidableEq G]

/-- The challenge becomes the request and the entry for the move `u`, and the other entries are simulated. -/
def plantInRound (b : D.Move → F2) (u : D.Move) (c : (X × X) × (X × X)) : Law ((X × X) × (D.Move → X × X)) :=
  (D.mixedReply b (c.1.1, u.1⁻¹ • c.1.2)).map fun r => ((c.1.1, u.1⁻¹ • c.1.2), update r u c.2)

def plantAtTop (b : Fin (m + 1) × D.Move → F2) (place : Fin (m + 1) × D.Move) (c : (X × X) × (X × X)) :
    Law (Fin (m + 1) → (X × X) × (D.Move → X × X)) :=
  (D.mixedTop x b).bind fun t => (D.plantInRound (fun u => b (place.1, u)) place.2 c).map fun r => update t place.1 r

theorem mixedRound_update (b : D.Move → F2) (u : D.Move) (a : F2) :
    D.mixedRound x (update b u a) = (challenge G x a).bind (D.plantInRound b u) := by
  have list (q : X × X) : D.mixedReply (update b u a) q =
      (encryptPair G a (q.1, u.1 • q.2)).bind fun entry => (D.mixedReply b q).map fun r => update r u entry := by
    simp only [mixedReply, apply_update fun (u : D.Move) bit => encryptPair G bit (q.1, u.1 • q.2)]
    exact (Law.pi_update _ u _).trans (Law.bind_comm ..)
  have undo : ((randomPair G x).map fun p => (p.1, u.1⁻¹ • p.2)) = randomPair G x := by
    refine Eq.trans (law_congr fun γ => ?_) (law_comp (law_mul_left (1, u.1⁻¹)) fun γ : G × G => (γ.1 • x, γ.2 • x))
    exact Prod.ext (congrArg (· • x) (one_mul γ.1).symm) (smul_smul ..)
  rw [mixedRound, ← undo]
  simp only [Law.map_bind, list, smul_inv_smul]
  rfl

/-- **Alice's bit in one entry is the bit of a challenge.** -/
theorem mixedTop_update (b : Fin (m + 1) × D.Move → F2) (place : Fin (m + 1) × D.Move) (a : F2) :
    D.mixedTop x (update b place a) = (challenge G x a).bind (D.plantAtTop x b place) := by
  obtain ⟨i, u⟩ := place
  have rounds : (fun j => D.mixedRound x fun v => update b (i, u) a (j, v)) =
      update (fun j => D.mixedRound x fun v => b (j, v)) i (D.mixedRound x (update (fun v => b (i, v)) u a)) := by
    funext j
    rcases eq_or_ne j i with rfl | ne
    · rw [update_self]
      exact congrArg (D.mixedRound x) (funext fun v => by simp [update_apply])
    · simp [ne]
  rw [mixedTop, rounds, Law.pi_update, mixedRound_update]
  exact (D.mixedTop x b).bind_comm (challenge G x a) fun t c =>
    (D.plantInRound (fun v => b (i, v)) u c).map (update t i)

/-! ## A relay when Alice's bit is 0 -/

variable [DecidableEq X]

/-- The challenge becomes the right entry of round `j` and the request of round `j + 1`. -/
def plantInRun (j : Fin m) (ω : Fin (m + 1) → ((G × G) × D.Move) × (D.Move → G × G)) (c : (X × X) × (X × X)) :
    Law (Fin (m + 1) → (X × X) × (D.Move → X × X)) :=
  let t := (D.staircase x).asPlanned ω
  ((D.staircase x).exchange (j + 1) 0 c.2).map fun next =>
    update (update t j.castSucc ((t j.castSucc).1, update (t j.castSucc).2 (ω j.castSucc).1.2 c.1)) j.succ next

def plantAtRelay (j : Fin m) (c : (X × X) × (X × X)) : Law (Fin (m + 1) → (X × X) × (D.Move → X × X)) :=
  ((D.staircase x).coins m j 0).bind fun ω => D.plantInRun x j ω c

/-- The right entry is a random pair, independent of the rest of the transcript. So encrypting it and sending it on is
the same as planting a challenge. -/
theorem diverted_eq (j : Fin m) (b : F2) :
    ((D.staircase x).diverted j 0 fun _ kc => encryptPair G b (D.rightEntry x kc.1 kc.2)) =
      (challenge G x b).bind (D.plantAtRelay x j) := by
  unfold plantAtRelay
  rw [Law.bind_comm, Staircase.coins, Law.bind_bind, Staircase.diverted]
  refine Law.bind_congr _ fun o => ?_
  -- Alice draws the keys of that entry afresh.
  have fresh : (((D.staircase x).roundCoins o j 0 j.castSucc).bind fun kc =>
      (twoKeys G 0).map fun γ => (kc.1, update kc.2 kc.1.2 γ)) = (D.staircase x).roundCoins o j 0 j.castSucc := by
    rw [Staircase.roundCoins, Law.prod_bind]
    exact Law.bind_congr _ fun k =>
      congrArg (Law.map · fun c => (k, c)) (Law.pi_resample_one (fun _ : D.Move => twoKeys G 0) k.2)
  conv_lhs => rw [← pi_bind_update fresh, Law.bind_bind]
  refine (Law.pi ((D.staircase x).roundCoins o j 0)).bind_congr fun ω => ?_
  have list (k : (G × G) × D.Move) (c γ q i) : (D.staircase x).reply i (update c k.2 γ) q =
      update ((D.staircase x).reply i c q) k.2 (γ.1 • q.1, γ.2 • k.2.1 • q.2) :=
    funext (apply_update (fun (u : D.Move) (γ : G × G) => (γ.1 • q.1, γ.2 • u.1 • q.2)) c k.2 γ)
  rw [challenge, ← encryptPair_zero_smul (ω j.castSucc).1.1.1 ((ω j.castSucc).1.2.1 * (ω j.castSucc).1.1.2), mul_smul]
  simp only [Law.map_bind, Staircase.asPlanned_update, update_self, rightEntry, list]
  rfl

/-- **A relay is a challenge under one key.** -/
theorem relayed_zero (j : Fin m) : (D.staircase x).relayed j 0 = (challenge G x 1).bind (D.plantAtRelay x j) := by
  rw [← diverted_eq, Staircase.relayed_eq_diverted]
  exact congrArg _ (funext fun _ => funext fun kc =>
    law_fst (Ξ := G) fun g : G => (g • (D.rightEntry x kc.1 kc.2).1, g • (D.rightEntry x kc.1 kc.2).2))

/-- **A stop is a challenge under two keys.** -/
theorem stopped_zero (j : Fin m) : (D.staircase x).stop m j 0 = (challenge G x 0).bind (D.plantAtRelay x j) := by
  rw [← diverted_eq]
  simp only [rightEntry, smul_smul, encryptPair_zero_smul]
  exact (D.staircase x).stop_eq_diverted j 0 0

end

/-! ## Running time -/

variable {α : Type} {e : α → Tree} {G X : α → Type} [∀ a, Coded (G a)] [∀ a, Coded (X a)] [∀ a, Group (G a)]
  [∀ a, Finite (G a)] [∀ a, DecidableEq (G a)] [∀ a, MulAction (G a) (X a)] {m : α → ℕ}
  {D : ∀ a, Descent (G a) (m a + 1)}

theorem Efficient.plantAtTop (h : Efficient e D) (action : PAction e G X) :
    PApprox (ext e fun a => ((Fin (m a + 1) × (D a).Move → F2) × Fin (m a + 1) × (D a).Move) ×
      X a × (X a × X a) × (X a × X a)) fun p => (D p.1).plantAtTop p.2.2.1 p.2.1.1 p.2.1.2 p.2.2.2 := by
  have moves := h.listed
  obtain ⟨group, draw, steps, -, -⟩ := h
  unfold Descent.plantAtTop plantInRound mixedTop mixedRound mixedReply randomPair encryptPair twoKeys
  ptime

theorem Efficient.plantAtRelay [∀ a, DecidableEq (X a)] (h : Efficient e D) (action : PAction e G X) :
    PApprox (ext e fun a => Fin (m a) × X a × (X a × X a) × (X a × X a))
      fun p => (D p.1).plantAtRelay p.2.2.1 p.2.1 p.2.2.2 := by
  obtain ⟨plan, real, dummy, ask, choices, reply, -, -⟩ := h.staircase action
  have steps := h.steps
  unfold Descent.plantAtRelay plantInRun Staircase.coins Staircase.roundCoins Staircase.exchange Staircase.asPlanned
  ptime

end Descent
end KeysThatCompose.Pairs
