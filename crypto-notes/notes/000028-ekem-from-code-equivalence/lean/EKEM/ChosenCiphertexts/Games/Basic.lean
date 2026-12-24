import EKEM.ChosenCiphertexts.Simulation
import EKEM.ChosenCiphertexts.Trees.Attacker

/-! # The shape of the games, and what has been drawn by the time of a record -/

noncomputable section
namespace EKEM

variable {U : ℕ} {s : Record} {c : Index U} {x : List Bool} {kind : Option Query}

namespace Record

theorem Used.next (h : s.Used c) (kind : Option Query) (x : List Bool) : (s.next kind x).Used c := by
  unfold Record.next Used at *
  grind

theorem asked_eq_some : s.asked U x = some c ↔ c.1.val = keyIndex x ∧ c.2.val = s.length := by
  simp only [asked, Option.dite_none_right_eq_some, Option.some.injEq, Prod.ext_iff, Fin.ext_iff]
  grind

theorem used_next (asked : s.asked U x = some c) {c' : Index U} :
    (s.next (some .challenge) x).Used c' ↔ c' = c ∨ s.Used c' := by
  rw [asked_eq_some] at asked
  simp only [next, Used, Prod.ext_iff, Fin.ext_iff]
  grind

end Record

/-- A world with prepared challenges. -/
def gameWorld (hash : Record → Hash) (challenge : Index U → Option (List Bool))
    (decaps : Record → Fin U → List Bool → Option (List Bool)) : World where
  hash := hash
  answer s
    | .challenge, x => (s.asked U x).bind challenge
    | .decapsulate, x => if h : keyIndex x < U then some (flagged (decaps s ⟨_, h⟩ (x.drop 32))) else none

theorem gameWorld_response {hash hash'} {challenge challenge' : Index U → _} {decaps decaps'}
    (hashes : kind = none → hash s x = hash' s x)
    (challenges : kind = some .challenge → ∀ c, s.asked U x = some c → challenge c = challenge' c)
    (decapsulations : kind = some .decapsulate → ∀ i : Fin U, i.val = keyIndex x →
      decaps s i (x.drop 32) = decaps' s i (x.drop 32)) :
    (gameWorld hash challenge decaps).response s kind x = (gameWorld hash' challenge' decaps').response s kind x := by
  rcases kind with _ | _ | _
  · exact congrArg some (hashes rfl)
  · exact congrArg (Option.map padded) (Option.bind_congr (challenges rfl))
  · exact congrArg (Option.map padded) (dite_congr rfl (fun h => by rw [decapsulations rfl ⟨_, h⟩ rfl]) fun _ => rfl)

theorem Simulation.world_eq (S : Simulation U) :
    S.world = gameWorld (fun _ => S.hash) S.challenge fun _ => S.decaps := by
  simp only [Simulation.world, gameWorld, World.mk.injEq, true_and]
  funext s kind
  cases kind <;> rfl

theorem card_index (hU : U ≤ 2 ^ 32) : (Fintype.card (Index U) : ℝ) ≤ 2 ^ 64 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, maxChallenges_def]
  exact_mod_cast (by omega : U * 2 ^ 32 ≤ 2 ^ 64)

/-! ## Drawing the unused challenges again -/

variable {D : Type} [Finite D] [Nonempty D] {ω ω' : Index U → D}

open Classical in
def Record.redraw (s : Record) (ω : Index U → D) : Law (Index U → D) :=
  .pi fun c => if s.Used c then .pure (ω c) else unif D

theorem Record.redraw_nil (ω : Index U → D) : Record.redraw [] ω = unif _ := by
  simp [redraw, Used, unif_pi]

theorem Record.eq_of_mem_redraw (h : ω' ∈ (s.redraw ω).support) (used : s.Used c) : ω' c = ω c := by
  simpa only [ite_eq_left used, Law.support_pure, Finset.mem_singleton] using Law.mem_support_pi.1 h c

theorem Record.redraw_bind (s : Record) (kind : Option Query) (x : List Bool) (ω : Index U → D) :
    (s.redraw ω).bind (s.next kind x).redraw = s.redraw ω := by
  classical
  refine (Law.pi_bind _ fun c d => if (s.next kind x).Used c then .pure d else unif D).symm.trans
    (congrArg _ (funext fun c => ?_))
  by_cases h : s.Used c
  · simp [h, h.next]
  · by_cases h' : (s.next kind x).Used c <;> simp [h, h']

theorem Record.ex_redraw (unused : ¬ s.Used c) (φ : D → ℝ) : (s.redraw ω).ex (fun ω => φ (ω c)) = (unif D).ex φ := by
  rw [redraw, Law.ex_pi_apply, ite_eq_right unused]

end EKEM
