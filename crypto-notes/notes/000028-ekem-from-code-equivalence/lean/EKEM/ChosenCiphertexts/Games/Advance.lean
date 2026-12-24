import EKEM.ChosenCiphertexts.Games.Basic
import EKEM.ChosenCiphertexts.Trees.Unfolding
import EKEM.Hashing.Oracle

/-! # Drawing the challenges in advance (Step 1)

The game draws a message and a random key when a challenge is requested. It might as well draw them at the start, for
every challenge that could be requested. -/

noncomputable section
namespace EKEM
open Matrix Shared.Quantum

attribute [local irreducible] first

/-- The message and the random key of a challenge. -/
abbrev Draw : Type := Message × Chunk 512

variable {U : ℕ} (H : Hash) (sk : Fin U → SecretKey) (b : Bool)

/-- The string `ct` has been returned as a challenge under key `i`. -/
def Returned (ω : Index U → Draw) (s : Record) (i : Fin U) (ct : List Bool) : Prop :=
  ∃ j, s.Used (i, j) ∧ encrypt H (sk i).pk (ω (i, j)).1 = some ct

open Classical in
/-- The real game, with the draws `ω`. -/
def drawnGame (ω : Index U → Draw) : World :=
  gameWorld (fun _ => H)
    (fun c => (encrypt H (sk c.1).pk (ω c).1).map fun ct =>
      ct ++ if b then sharedKey H (sk c.1).pk (ω c).1 ct else (ω c).2.toList)
    fun s i ct => if Returned H sk ω s i ct then none else decaps H (sk i) ct

/-- The real game. -/
def realGame : Game Query (List (ℕ × List Bool)) := eKEM.game H (.ofFn fun i => ((sk i).pk.encode, sk i)) b

variable {H sk b} {s : Record} {ω ω' : Index U → Draw} {log : List (ℕ × List Bool)} {x : List Bool}

theorem returned_congr (same : ∀ c, s.Used c → ω' c = ω c) : Returned H sk ω' s = Returned H sk ω s :=
  funext₂ fun _ _ => propext <| exists_congr fun _ => and_congr_right fun used => by rw [same _ used]

theorem drawnGame_known {kind : Option Query} (h : ω' ∈ ((s.next kind x).redraw ω).support) :
    (drawnGame H sk b ω').response s kind x = (drawnGame H sk b ω).response s kind x := by
  refine gameWorld_response (fun _ => rfl) ?_ fun _ i _ => ?_
  · rintro rfl c asked
    rw [Record.eq_of_mem_redraw h ((Record.used_next asked).2 (.inl rfl))]
  · rw [returned_congr fun c used => Record.eq_of_mem_redraw h (used.next kind x)]

theorem HashedKEM.game_decapsulate (E : HashedKEM) (keys : Fin U → List Bool × E.Secret) :
    E.game H (.ofFn keys) b .decapsulate x log = .pure
      (if h : keyIndex x < U then
        some (flagged (if (keyIndex x, x.drop 32) ∈ log then none else E.decaps H (keys ⟨_, h⟩).2 (x.drop 32)), log)
      else none) := by
  by_cases h : number (x.take 32) < U <;> simp [game, keyIndex, h]
  congr

theorem HashedKEM.game_challenge (E : HashedKEM) (keys : Fin U → List Bool × E.Secret)
    (length : log.length = s.length) :
    E.game H (.ofFn keys) b .challenge x log = (s.asked U x).elim (.pure none) fun c =>
      (E.encaps H (keys c.1).1).bind fun r => (randomString 512).map fun random =>
        r.map fun r => (r.1 ++ if b then r.2 else random, (c.1.val, r.1) :: log) := by
  by_cases h : number (x.take 32) < U <;> by_cases room : s.length < maxChallenges <;>
    simp [game, keyIndex, h, Record.asked, length, room]

theorem realGame_decapsulate : realGame H sk b .decapsulate x log = .pure
    (if h : keyIndex x < U then
      some (flagged (if (keyIndex x, x.drop 32) ∈ log then none else decaps H (sk ⟨_, h⟩) (x.drop 32)), log)
    else none) :=
  eKEM.game_decapsulate fun i => ((sk i).pk.encode, sk i)

theorem realGame_challenge (decodes : ∀ i, decodeKey (sk i).pk.encode = some (sk i).pk)
    (length : log.length = s.length) :
    realGame H sk b .challenge x log = (s.asked U x).elim (.pure none) fun c => law fun d : Draw =>
      (encrypt H (sk c.1).pk d.1).map fun ct =>
        (ct ++ if b then sharedKey H (sk c.1).pk d.1 ct else d.2.toList, (c.1.val, ct) :: log) := by
  refine (eKEM.game_challenge (fun i => ((sk i).pk.encode, sk i)) length).trans
    (congrArg _ (funext fun c => Law.ext' fun φ => ?_))
  rw [show eKEM.encaps H _ = law (encapsWith H (sk c.1).pk.encode) from rfl]
  simp only [Law.ex_bind, Law.ex_map, ex_randomString, ex_law, ex_unif_pair, encapsWith, decodes, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]
  refine Law.ex_congr _ fun K => ?_
  cases encrypt H (sk c.1).pk K <;> simp only [Option.bind_none, Option.bind_some, Option.map_none, Option.map_some]

theorem World.pass_noMarks (W : World) : W.pass noMarks = W.response := funext₃ fun _ _ _ => ite_eq_right id

theorem plays_realGame (decodes : ∀ i, decodeKey (sk i).pk.encode = some (sk i).pk) {ι : Type} [Fintype ι]
    [DecidableEq ι] (P : Process ι) (ψ : Ket ι) (length : log.length = s.length)
    (listed : ∀ (i : Fin U) ct, (i.val, ct) ∈ log ↔ Returned H sk ω s i ct) :
    P.plays H (realGame H sk b) log ψ = (s.redraw ω).ex fun ω => P.accepts (drawnGame H sk b ω) noMarks s ψ := by
  induction P generalizing ψ log s ω with
  | halt b => exact (Law.ex_const ..).symm
  | branch K _ next ih => simp only [Process.plays, Process.accepts, Law.ex_sum, ih _ _ length listed]
  | superposed q next ih =>
    have same (ω) : q.pass (drawnGame H sk b ω) noMarks s = q.op H := by
      simp [Superposed.pass, noMarks, proj, drawnGame, gameWorld]
    simp only [Process.plays, Process.accepts, same, ih _ length listed]
  | ask kind x next ih =>
    -- The answer is known as soon as the challenge that the query asks for, if any, has been drawn.
    have draw : (s.redraw ω).ex (fun ω => (Process.ask kind x next).accepts (drawnGame H sk b ω) noMarks s ψ) =
        (s.redraw ω).ex fun ω => ((drawnGame H sk b ω).response s kind x).elim 0 fun y =>
          ((s.next kind x).redraw ω).ex fun ω => (next y).accepts (drawnGame H sk b ω) noMarks (s.next kind x) ψ := by
      conv_lhs => rw [← s.redraw_bind kind x]
      refine (s.redraw ω).ex_congr fun ω₁ => ?_
      rw [Law.ex_congr_support _ fun ω' h => by rw [Process.accepts, World.pass_noMarks, drawnGame_known h]]
      cases (drawnGame H sk b ω₁).response s kind x <;> simp
    have unchanged (same : s.next kind x = s) :
        (s.redraw ω).ex (fun ω => (Process.ask kind x next).accepts (drawnGame H sk b ω) noMarks s ψ) =
          ((drawnGame H sk b ω).response s kind x).elim 0 fun y => (next y).plays H (realGame H sk b) log ψ := by
      rw [Law.ex_congr_support _ fun ω' h => by
        rw [Process.accepts, World.pass_noMarks, drawnGame_known (ω := ω) (same.symm ▸ h), same]]
      cases (drawnGame H sk b ω).response s kind x <;> simp [ih _ _ length listed]
    rcases kind with _ | _ | _
    · exact (unchanged rfl).symm
    · rw [draw, Process.plays, realGame_challenge decodes length]
      cases asked : s.asked U x with
      | none => simp [drawnGame, gameWorld, World.response, asked]
      | some c =>
        have unused : ¬ s.Used c := by simp [Record.Used, (Record.asked_eq_some.1 asked).2]
        rw [Option.elim_some, ex_law, ← Record.ex_redraw (ω := ω) unused]
        refine Law.ex_congr_support _ fun ω₁ h => ?_
        have response : (drawnGame H sk b ω₁).response s (some .challenge) x =
            ((encrypt H (sk c.1).pk (ω₁ c).1).map fun ct =>
            ct ++ if b then sharedKey H (sk c.1).pk (ω₁ c).1 ct else (ω₁ c).2.toList).map padded := by
          simp only [drawnGame, gameWorld, World.response, asked, Option.bind_some]
        rw [response]
        cases new : encrypt H (sk c.1).pk (ω₁ c).1 with
        | none => rfl
        | some ct =>
          refine ih _ ψ (by simp [Record.next, length]) fun i ct' => ?_
          rw [List.mem_cons, listed, ← returned_congr fun _ => Record.eq_of_mem_redraw h]
          simp only [Returned, Record.used_next asked, or_and_right, exists_or, Prod.mk.injEq, Fin.val_inj]
          refine or_congr_left ⟨?_, ?_⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨c.2, rfl, new⟩
          · rintro ⟨j, rfl, eq⟩; exact ⟨rfl, Option.some.inj (eq.symm.trans new)⟩
    · rw [unchanged rfl, Process.plays, realGame_decapsulate]
      by_cases h : keyIndex x < U
      · simp only [drawnGame, gameWorld, World.response, dite_eq_left h, ← listed]
        rfl
      · simp [drawnGame, gameWorld, World.response, h]

end EKEM
