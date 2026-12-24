import SemiHonest.Vote.Protocol
import SemiHonest.Background.LookAlike

/-!
# The protocol for the vote is secure

This is Theorem 7.1(i). When the outcome contains the document and the key, a simulator draws the multiplier and computes the
view exactly. When it does not, the key is uniform and Bob has almost surely not named it. The ciphertext then looks uniform,
because the pad is the hash of a point that he and the distinguisher can only guess.
-/

noncomputable section
namespace SemiHonest
open Classical Cryptography

/-- The answer at a secret random point looks uniform, unless the distinguisher happens to query that point. -/
theorem lookAlike_answer (Z V : Type) [Fintype Z] [Nonempty Z] [Finite V] [Nonempty V] (T : ℕ) :
    LookAlike T (T / Fintype.card Z) ((unif (Z → V)).bind fun H => (unif Z).map fun s => (H, H s))
      ((unif (Z → V)).prod (unif V)) := fun D few => by
  have planted (φ : (Z → V) → V → ℝ) : ((unif (Z → V)).ex fun H => (unif Z).ex fun s => φ H (H s)) =
      (unif (Z → V)).ex fun H => (unif V).ex fun u => (unif Z).ex fun s => φ (Function.update H s u) u := by
    simp only [Law.ex_comm _ (unif Z)]
    refine Law.ex_congr _ fun s => ?_
    rw [unif_fun, Law.ex_pi_update _ s]
    simp
  have guess (H : Z → V) (u : V) : Close (T / Fintype.card Z)
      ((unif Z).map fun s => (D u).run (Function.update H s u)) ((unif Z).map fun _ => (D u).run H) := by
    refine (close_map_map _ _ _).mono ((Law.pr_mono _ (E' := (· ∈ ((D u).asked H).toFinset)) fun s => ?_).trans ?_)
    · exact not_imp_comm.1 fun h => QueryAlg.run_congr fun z hz => Function.update_of_ne (by rintro rfl; simp_all) ..
    · rw [pr_unif_mem]
      gcongr
      exact (few u).card_le H
  refine le_of_eq_of_le (congrArg (|· - _|) (planted fun H u => @ite _ ((D u).run H = true) (propDecidable _) 1 0)) ?_
  exact Law.abs_ex_sub_le_const _ fun H => Law.abs_ex_sub_le_const _ fun u =>
    Law.map_const (unif Z) ((D u).run H) ▸ guess H u <| (· = true)

namespace Vote
variable {κ : ℕ} {α : Type}

theorem pr_names_le (y : Ballot κ) : (unif (Key κ)).pr (Names y) ≤ 1 / 2 ^ κ :=
  calc _ ≤ (unif (Key κ)).pr (· = y.elim default Prod.fst) := Law.pr_mono _ (by rintro z ⟨i, rfl⟩; rfl)
    _ = 1 / 2 ^ (2 * κ) := by simp [pr_unif_eq]
    _ ≤ _ := one_div_pow_le_one_div_pow_of_le one_le_two (by omega)

theorem tally_eq_false (m : Document κ) {y : Ballot κ} {z : Key κ} (ne : y ≠ .inl true) (h : ¬Names y z) :
    tally m z y = false := by
  rcases y with v | ⟨z', i⟩ <;> simp_all [tally, Names]

namespace Scrambler
variable (S : Scrambler κ)

/-- Under a uniform key, the ciphertext looks uniform. -/
theorem lookAlike_encrypt (m : Document κ) (T : ℕ) : LookAlike T (T / 2 ^ κ)
    (S.experiment fun H z r => (H, (S.encrypt m z r).run H)) ((unif (Hash κ)).prod (unif S.Ciphertext)) := by
  let mask (pad : Document κ) : Document κ := fun i => m i ^^ pad i
  have twice : Function.Involutive mask := fun pad => by simp [mask]
  have pads := LookAlike.bind (unif S.Seed) fun r => LookAlike.bind (unif (Word κ)) fun p =>
    (lookAlike_answer (Word κ) (Document κ) T).map fun pad => (r, p, mask pad)
  refine (((LookAlike.of_close (.of_eq (Law.ext' fun φ => ?_) le_rfl)).trans pads).trans
    (.of_close (.of_eq (Law.ext' fun φ => ?_) le_rfl))).mono le_rfl (by simp)
  · refine (Law.ex_comm ((unif (Hash κ)).prod (unif (Key κ))) (unif S.Seed)
      fun w r => φ (w.1, (S.encrypt m w.2 r).run w.1)).trans (Law.ex_congr _ fun r => ?_)
    simp only [Law.ex_bind, Law.ex_map, Law.ex_prod]
    rw [Law.ex_comm (unif (Word κ))]
    exact Law.ex_congr _ fun H => (ex_unif_equiv (S.split r) fun w => φ (H, r, w.1, mask (H w.2))).trans (ex_unif_pair _)
  · refine (Law.ex_comm ((unif S.Seed).prod (unif (Word κ))) (unif (Hash κ))
      fun w H => (unif _).ex fun pad => φ (H, w.1, w.2, mask pad)).trans (Law.ex_congr _ fun H => ?_)
    simp only [Law.ex_map, Law.ex_prod, ex_unif_pair]
    exact Law.ex_congr _ fun r => Law.ex_congr _ fun p => ex_unif_equiv twice.toPerm fun c => φ (H, r, p, c)

/-! ## The simulators -/

/-- If the outcome shows a key that Alice did not supply, that key must be on her tape. -/
def simA (x : Proposal κ) : Outcome κ → Law (Hash κ × S.alice.View)
  | some (v, _, key) => S.experiment fun H z r => (H, S.viewA x v H (if x.2 = none then key else z) r)
  | none => S.experiment fun H z r => (H, S.viewA x false H z r)

/-- Bob's view, if he votes no on the ciphertext `c` and the outcome shows nothing. -/
def viewOfNo (y : Ballot κ) (c : S.Ciphertext) : S.bob.View := ⟨y, (), S.messages c false none, []⟩

/-- If the outcome shows nothing, the ciphertext is replaced by a uniform one. -/
def simB (y : Ballot κ) : Outcome κ → Law (Hash κ × S.bob.View)
  | some (v, m, key) => S.experiment fun H _ r => (H, S.viewB y m v (some (v, m, key)) H key r)
  | none => (unif _).bind fun H => (unif _).map fun c => (H, S.viewOfNo y c)

/-- A simulator that needs the oracle at one point, which its coins choose. -/
theorem onlyQueries_one {β : Type} (coins : Law β) (point : β → Word κ) (f : β → Document κ → α) :
    S.protocol.OnlyQueries 1 ((unif _).bind fun H => coins.map fun c => (H, f c (H (point c)))) := by
  refine ⟨coins.map fun c => .ask (point c) fun pad => .ret (f c pad), fun a ha => ?_, rfl⟩
  obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 ha
  exact fun _ => trivial

theorem simA_onlyQueries (x : Proposal κ) : ∀ o, S.protocol.OnlyQueries 1 (S.simA x o)
  | some (v, _, key) =>
    S.onlyQueries_one S.alice.tape (fun c => (S.split c.2 (x.2.getD (if x.2 = none then key else c.1))).2)
      fun c pad => S.viewA x v (fun _ => pad) (if x.2 = none then key else c.1) c.2
  | none => S.onlyQueries_one S.alice.tape (fun c => (S.split c.2 (x.2.getD c.1)).2)
      fun c pad => S.viewA x false (fun _ => pad) c.1 c.2

theorem simB_onlyQueries (y : Ballot κ) : ∀ o, S.protocol.OnlyQueries 1 (S.simB y o)
  | some (v, m, key) => S.onlyQueries_one S.alice.tape (fun c => (S.split c.2 key).2)
      fun c pad => S.viewB y m v (some (v, m, key)) (fun _ => pad) key c.2
  | none => S.onlyQueries_one (unif S.Ciphertext) default fun c _ => S.viewOfNo y c

/-! ## They work -/

section
variable (view : S.protocol.Execution → α) (sim : Outcome κ × Outcome κ → Law (Hash κ × α)) (T : ℕ)

/-- The requirement of Definition 6.1, for one party and one pair of inputs. -/
def Simulates (x : Proposal κ) (y : Ballot κ) : Prop :=
  LookAlike T ((T + 3) / 2 ^ κ) ((S.protocol.execute x y).map fun e => (e.oracle, view e, e.outputs))
    ((vote κ x y).bind fun o => (sim o).map fun w => (w.1, w.2, o))

variable {S view sim T}

/-- If the outcome always shows the key, the simulator can reproduce the script exactly. -/
theorem simulates_of_shown {x : Proposal κ} {y : Ballot κ}
    (exact : ((S.experiment (S.script x y)).map fun e => (e.oracle, view e, e.outputs)) =
      (vote κ x y).bind fun o => (sim o).map fun w => (w.1, w.2, o)) : S.Simulates view sim T x y := by
  unfold Simulates
  rw [← exact]
  exact .of_close (((S.close_script x y).map _).mono (by gcongr; linarith [T.cast_nonneg (α := ℝ)]))

/-- Otherwise Bob has almost surely not named the key, in the real experiment or in the ideal one, and the vote is no. -/
theorem simulates_of_hidden {m : Document κ} {y : Ballot κ} (ne : y ≠ .inl true) (no : Hash κ → Key κ → S.Seed → α)
    (same : ∀ H z r, ¬Names y z → view (S.script (m, none) y H z r) = no H z r)
    (alike : LookAlike T (T / 2 ^ κ) (S.experiment fun H z r => (H, no H z r)) (sim (none, none))) :
    S.Simulates view sim T (m, none) y := by
  have real : Close (1 / 2 ^ κ)
      (S.experiment fun H z r => (H, view (S.script (m, none) y H z r), (S.script (m, none) y H z r).outputs))
      (S.experiment fun H z r => (H, no H z r, none, none)) :=
    Close.bind _ fun H => (Close.of_bad _ fun z h => Law.map_congr _ fun r => by
      simp only [same H z r h]
      simp [script, outcome, tally_eq_false m ne h]).mono (pr_names_le y)
  have ideal : Close (1 / 2 ^ κ) (.pure (none, none)) (vote κ (m, none) y) := by
    rw [vote_drawn, ← Law.map_const (unif (Key κ))]
    exact (Close.of_bad _ fun z h => by simp [outcome, tally_eq_false m ne h]).mono (pr_names_le y)
  exact (((LookAlike.of_close (((S.close_script _ y).map fun e => (e.oracle, view e, e.outputs)).trans real)).trans
    (alike.map fun u => (u, none, none))).trans
    (.of_close (ideal.bind_left fun o => (sim o).map fun w => (w.1, w.2, o)))).mono le_rfl (le_of_eq (by ring))

end

theorem simulatedBy (T : ℕ) : S.protocol.SimulatedBy (vote κ) T ((T + 3) / 2 ^ κ) S.simA S.simB := by
  intro x y
  show S.Simulates (·.viewA) (S.simA x ·.1) T x y ∧ S.Simulates (·.viewB) (S.simB y ·.2) T x y
  obtain ⟨m, _ | key⟩ := x
  · by_cases yes : y = .inl true
    · constructor <;> refine simulates_of_shown (Law.ext' fun φ => ?_) <;>
        simpa [yes, vote_drawn, experiment, script, simA, simB, tally, outcome] using Law.ex_comm _ _ _
    · refine ⟨simulates_of_hidden yes (S.viewA (m, none) false) (fun H z r h => ?_) (.of_close (.of_eq rfl (by positivity))),
        simulates_of_hidden yes (fun H z r => S.viewOfNo y ((S.encrypt m z r).run H)) (fun H z r h => ?_)
          ((S.lookAlike_encrypt m T).map (S.viewOfNo y))⟩
      · simp [script, tally_eq_false m yes h]
      · simp [script, viewB, viewOfNo, outcome, tally_eq_false m yes h, h]
  · constructor <;> refine simulates_of_shown (Law.ext' fun φ => ?_) <;>
      simp [vote_supplied, experiment, script, simA, simB, outcome]

end Scrambler
end Vote

/-- **Theorem 7.1(i).** -/
theorem vote_with_oracle : VoteWithOracle := fun κ large =>
  let ⟨S⟩ := Vote.exists_scrambler κ
  ⟨S.protocol, S.simA, S.simB, rfl, S.one_query, fun H _ => S.asks_once H, S.card_message_le (by omega), by simp, rfl,
    S.simA_onlyQueries, S.simB_onlyQueries, S.simulatedBy⟩

end SemiHonest
