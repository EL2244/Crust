import QuantumIdealCipher.Compiler.Effects

/-! # The compiled circuit does what the program does

The proof is an induction on the translation, with one lemma for each instruction. A circuit makes all its steps even
inside a branch that is not taken, so the claim also says that it then does nothing. -/

noncomputable section
namespace QuantumIdealCipher.Machine
open OracleCircuit
variable {σ : Shape} {C W X E V : Type} {L D m k : ℕ} [Fintype W] [DecidableEq W] [AddCommGroup V] [Module F2 V]
  (O : Oracle σ V) (K : Submodule F2 V)

/-- The circuit links `s` to `t` and changes the height of the pool by at most `draws`, if the pool has room. -/
def Leads (T : OracleCircuit σ (Control C L (Stack D m)) (Words W L)) (draws : ℕ) (st : Stack D m)
    (s t : C × (W → V)) : Prop :=
  ∃ δ : ℤ, |δ| ≤ draws ∧ ∀ h : ℤ, |h| + draws ≤ L ∨ |h + δ| + draws ≤ L →
    T.Links O K (state σ L st s h) (state σ L st t (h + δ))

namespace Leads
variable {O K} {T T' : OracleCircuit σ (Control C L (Stack D m)) (Words W L)} {a b : ℕ} {st st' : Stack D m}
  {s t u : C × (W → V)}

theorem of_links (links : ∀ h, T.Links O K (state σ L st s h) (state σ L st t h)) : Leads O K T a st s t :=
  ⟨0, by simp, fun h _ => (add_zero h).symm ▸ links h⟩

theorem append (first : Leads O K T a st s t) (second : Leads O K T' b st t u) :
    Leads O K (T ++ T') (a + b) st s u := by
  obtain ⟨δ, small, first⟩ := first
  obtain ⟨δ', small', second⟩ := second
  simp only [Int.abs_eq_natAbs, Leads] at *
  refine ⟨δ + δ', by omega, fun h room => ?_⟩
  rw [← add_assoc]
  exact (first h (by omega)).append (second _ (by omega))

theorem reverse (leads : Leads O K T a st s t) : Leads O K T.reverse a st t s := by
  obtain ⟨δ, small, links⟩ := leads
  refine ⟨-δ, by rwa [abs_neg], fun h room => ?_⟩
  specialize links (h + -δ)
  rw [neg_add_cancel_right] at links
  exact (links room.symm).reverse

/-- Between a step that writes to the stack and a step that erases what was written. -/
theorem between {S S'} (leads : Leads O K T a st' s t)
    (first : ∀ h, Links O K [S] (state σ L st s h) (state σ L st' s h))
    (last : ∀ h, Links O K [S'] (state σ L st t h) (state σ L st' t h)) : Leads O K (S :: (T ++ [S'])) a st s t :=
  have ⟨δ, small, links⟩ := leads
  ⟨δ, small, fun h room => .cons (first h) ((links h room).append (last _).reverse)⟩

end Leads

theorem given_append (T T' : Circuit σ C W L D m X) (x : X) :
    CircuitFamily.given (T ++ T') x = T.given x ++ T'.given x := List.map_append

theorem given_reverse (T : Circuit σ C W L D m X) (x : X) : CircuitFamily.given T.reverse x = (T.given x).reverse :=
  List.map_reverse

theorem given_between (T : Circuit σ C W L D m X) (S S' : X → Instruction σ C W L D m) (x : X) :
    CircuitFamily.given (some S :: (T ++ [some S'])) x = some (S x) :: (T.given x ++ [some (S' x)]) :=
  congrArg (_ :: ·) List.map_append

/-- At depth `k`, the circuit follows every run of the program with the data `env`. If there are no data, it does
nothing. -/
def Correct (p : Program σ C W E) (k : ℕ) (env : X → Stack D m → Option E) (T : Circuit σ C W L D m X) : Prop :=
  ∀ x st (s t : C × (W → V)), Clean k st → (env x st).elim (t = s) (p.Runs O K · s t) →
    Leads O K (T.given x) p.draws st s t

namespace Correct
variable {O K} {p q : Program σ C W E} {env : X → Stack D m → Option E} {T T' : Circuit σ C W L D m X}

theorem skip : Correct O K .skip k env ([] : Circuit σ C W L D m X) := by
  intro x st s t _ run
  obtain rfl : t = s := by cases data : env x st <;> rwa [data] at run
  exact .of_links fun _ => .refl _

theorem seq (h : Correct O K p k env T) (h' : Correct O K q k env T') : Correct O K (p ;; q) k env (T ++ T') := by
  intro x st s t clean run
  obtain ⟨u, first, second⟩ :
      ∃ u, (env x st).elim (u = s) (p.Runs O K · s u) ∧ (env x st).elim (t = u) (q.Runs O K · u t) := by
    cases data : env x st <;> rw [data] at run
    exacts [⟨s, rfl, run⟩, run]
  rw [given_append]
  exact (h x st s u clean first).append (h' x st u t clean second)

theorem inv (h : Correct O K p k env T) : Correct O K p.inv k env T.reverse := by
  intro x st s t clean run
  rw [given_reverse]
  refine (h x st t s clean ?_).reverse
  cases data : env x st <;> rw [data] at run
  exacts [Eq.symm run, run]

theorem call {E' : Type} {p : Program σ C W E'} {f : E → E'} (h : Correct O K p k (fun x st => (env x st).map f) T) :
    Correct O K (p.call f) k env T := by
  intro x st s t clean run
  refine h x st s t clean ?_
  dsimp only
  cases data : env x st <;> rwa [data] at run

theorem when {cond : E → C → Bool} (room : k < D) (code : Codec Bool m)
    (h : Correct O K p (k + 1) (fun x st => if code.get (slot k st) = some true then env x (below k st) else none) T) :
    Correct O K (.when cond p) k env
      ((some fun x => note k fun st c => code.put ((env x st).elim false (cond · c.1))) ::
        (T ++ [some fun x => note k fun st c => code.put ((env x st).elim false (cond · c.1))])) := by
  intro x st s t clean run
  -- The condition is the same before and after, and the body runs if it holds.
  obtain ⟨same, body⟩ : (env x st).elim false (cond · t.1) = (env x st).elim false (cond · s.1) ∧
      (if some ((env x st).elim false (cond · s.1)) = some true then env x st else none).elim (t = s)
        (p.Runs O K · s t) := by
    revert run
    cases env x st with
    | none => simp
    | some e => cases holds : cond e s.1 <;> simp +contextual [Program.Runs, holds]
  rw [given_between]
  refine (h x _ s t (clean.addSlot (code.put ((env x st).elim false (cond · s.1)))) ?_).between ?_ ?_
  · dsimp only
    rwa [clean.slot room, code.get_put, below_addSlot, clean.below]
  all_goals exact fun _ => (Links.permute _ _).cast (by simp [state, clean.below, same])

theorem assign {M undo : E → C → W → Form W} : Correct O K (.assign M undo) k env
    (changeWords (L := L) (fun x st c i => (env x st).elim (.reg i) (M · c i))
      fun x st c i => (env x st).elim (.reg i) (undo · c i)) := by
  rintro x st ⟨c, y⟩ ⟨c', y'⟩ - run
  obtain ⟨rfl, forward, backward⟩ : c' = c ∧ (∀ i, y' i = combine y ((env x st).elim (.reg i) (M · c i))) ∧
      ∀ i, y i = combine y' ((env x st).elim (.reg i) (undo · c i)) := by
    revert run
    cases env x st
    exacts [by simp +contextual, id]
  exact .of_links fun _ => links_changeWords forward backward

theorem query {point : E → C → Option (Point σ (Form W))} {target} : Correct O K (.query point target) k env
    (consult (L := L) (fun x st c => ((env x st).bind (point · c)).elim (false, default) fun z => (z.back, z.tag))
      (fun x st c => ((env x st).bind (point · c)).elim (fun _ _ => 0) (·.word))
      fun x st c i l => if ((env x st).bind (point · c)).isSome ∧ target l = i then 1 else 0) := by
  rintro x st ⟨c, y⟩ ⟨c', y'⟩ - run
  obtain ⟨rfl, effect⟩ : c' = c ∧ ((env x st).bind (point · c)).elim (y' = y) fun z =>
      z.map (combine y') = z.map (combine y) ∧
        ∀ i, y' i = y i + ∑ l, if target l = i then O.answer (z.map (combine y)) l else 0 := by
    revert run
    cases env x st with
    | none => simp
    | some e =>
      simp only [Option.elim_some, Option.bind_some, Program.Runs]
      cases point e c <;> exact id
  refine .of_links fun _ => links_consult (fun i => ?_) fun i => ?_
  all_goals cases asked : (env x st).bind (point · c') <;> rw [asked] at effect
  · exact congrArg (combine · _) effect
  · exact congrFun (congrArg Point.word effect.1) i
  · simp [show y' = y from effect, combine_eq_sum]
  · exact (effect.2 i).trans (congrArg _ (Finset.sum_congr rfl fun l _ => by simp [Point.map]))

theorem observe {I J : Type} [Fintype I] [Fintype J] {kind} {test : E → C → I → Form W}
    {before after : E → C → (I → Bool) → J} {body : Program σ C W (E × J)} (room : k < D) (code : Codec J m)
    (h : Correct O K body (k + 1)
      (fun x st => (env x (below k st)).bind fun e => (code.get (slot k st)).map fun j => (e, j)) T) :
    Correct O K (.observe kind test before after body) k env
      ((some fun x => record k kind (fun st c i => (env x st).elim (fun _ => 0) (test · c i))
          fun st c o => (env x st).elim 0 fun e => code.put (before e c o)) ::
        (T ++ [some fun x => record k kind (fun st c i => (env x st).elim (fun _ => 0) (test · c i))
          fun st c o => (env x st).elim 0 fun e => code.put (after e c o)])) := by
  intro x st s t clean run
  rw [given_between, Program.draws, Program.price, zero_add]
  cases data : env x st <;> rw [data] at run
  · refine (h x _ s t (clean.addSlot 0) (by simpa [clean.below, data] using run)).between ?_ ?_
    all_goals
      simp only [state_eq]
      exact fun height => links_record (v := 0) height (by simp [clean.below, data])
  · obtain ⟨j, first, run, last⟩ := run
    refine (h x _ s t (clean.addSlot (code.put j)) ?_).between ?_ ?_
    · simpa [clean.below, data, clean.slot room, code.get_put] using run
    all_goals
      simp only [state_eq]
      exact fun height => links_record (v := code.put j) height (by simp [clean.below, data, first, last])

variable [DecidableEq C] (room : k < D) (code : Codec (Flagged C L × Flagged C L) m)
include room

theorem control {f undo : E → C → C} : Correct (W := W) O K (.control f undo) k env
    (changeControl k code (fun x st c => ((env x st).elim c.1 (f · c.1), c.2))
      fun x st c => ((env x st).elim c.1 (undo · c.1), c.2)) := by
  intro x st s t clean run
  obtain ⟨rfl, back⟩ : t = ((env x st).elim s.1 (f · s.1), s.2) ∧ (env x st).elim t.1 (undo · t.1) = s.1 := by
    cases data : env x st <;> rw [data] at run
    exacts [⟨run, congrArg Prod.fst run⟩, run]
  exact .of_links fun _ => links_changeControl clean room rfl (Prod.ext back rfl)

theorem draw {i : W} : Correct O K (.draw i) k env (drawWord k code i fun x st => (env x st).isSome) := by
  intro x st s t clean run
  cases data : env x st <;> rw [data] at run
  · obtain rfl : t = s := run
    exact .of_links fun _ => links_drawWord_off clean room (congrArg Option.isSome data) t
  obtain ⟨rfl, uniform⟩ := run
  refine ⟨1, le_rfl, fun h (space : |h| + 1 ≤ (L : ℤ) ∨ |h + 1| + 1 ≤ (L : ℤ)) => ?_⟩
  simp only [Int.abs_eq_natAbs] at space
  obtain ⟨p, rfl⟩ := exists_position (L := L) (h := h) (by omega) (by omega)
  exact links_drawWord clean room (congrArg Option.isSome data) p uniform

end Correct

/-- **The compiler is correct.** -/
theorem Compiles.correct [DecidableEq C] {p : Program σ C W E} {env : X → Stack D m → Option E}
    {T : Circuit σ C W L D m X} (compiles : Compiles p k env T) : Correct O K p k env T := by
  induction compiles with
  | skip => exact .skip
  | seq _ _ ih ih' => exact ih.seq ih'
  | inv _ ih => exact ih.inv
  | call _ ih => exact .call ih
  | when room code _ ih => exact .when room code ih
  | control room code => exact .control room code
  | assign => exact .assign
  | draw room code => exact .draw room code
  | query => exact .query
  | observe room code _ ih => exact .observe room code ih

end QuantumIdealCipher.Machine
