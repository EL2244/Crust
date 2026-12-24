import RamSpace.Background.Compile.Counters

/-!
# From terms to Turing machines

A term becomes a program with a fixed number of counters, and so a Turing machine. If no number in the evaluation has more
than `s` bits, the machine uses space `s`.
-/

namespace RamSpace

namespace Compile

open Function

/-- The program for a term whose variables are in the counters `ρ`, all below `m`. It leaves the value in the counter `m`
and uses the later counters for its own purposes. -/
def compile : Term → (ρ : List ℕ) → (m : ℕ) → Cmd
  | .zero, _, m => clear m
  | .var, ρ, m => copy (ρ.headD 0) m
  | .skip t, ρ, m => compile t ρ.tail m
  | .succ t, ρ, m => compile t ρ m ;; inc m
  | .cell t, ρ, m => compile t ρ m ;; readCell m
  | .ite c t u, ρ, m => compile c ρ m ;; .ite (nonzero m) (compile t ρ m) (compile u ρ m)
  | .bind t u, ρ, m => compile t ρ m ;; compile u (m :: ρ) (m + 1) ;; move (m + 1) m
  | .recur n start step, ρ, m =>
    compile start ρ m ;; compile n ρ (m + 1) ;; clear (m + 2) ;;
      times (m + 1) (compile step (m :: (m + 2) :: ρ) (m + 3) ;; move (m + 3) m ;; inc (m + 2))
  | .loop c step, ρ, m =>
    let test := compile c (m :: ρ.tail) (m + 1)
    copy (ρ.headD 0) m ;; test ;; .loop (nonzero (m + 1)) (compile step (m :: ρ.tail) (m + 1) ;; move (m + 1) m ;; test)

/-- The counters `ρ` are below `m` and hold the numbers `env`, which have at most `s` bits. -/
inductive Holds (s m : ℕ) (v : ℕ → ℕ) : (ρ env : List ℕ) → Prop
  | nil : Holds s m v [] []
  | cons {k a ρ env} : k < m → v k = a → a < 2 ^ s → Holds s m v ρ env → Holds s m v (k :: ρ) (a :: env)

theorem Holds.keep {s m m' v v' ρ env} (h : Holds s m v ρ env) (le : m ≤ m') (same : ∀ k < m, v' k = v k) :
    Holds s m' v' ρ env := by
  induction h with
  | nil => exact .nil
  | cons lt eq short _ ih => exact .cons (by omega) ((same _ lt).trans eq) short ih

theorem Holds.push {s m v v' ρ env a} (h : Holds s m v ρ env) (eq : v' m = a) (short : a < 2 ^ s)
    (same : ∀ k < m, v' k = v k) : Holds s (m + 1) v' (m :: ρ) (a :: env) :=
  .cons m.lt_succ_self eq short (h.keep m.le_succ same)

/-- The program of the term finds its value and keeps the earlier counters. -/
def Correct (x : List Bool) (s : ℕ) (t : Term) : Prop := ∀ ⦃env r⦄, Eval x s t env r → ∀ ⦃ρ⦄ m v, Holds s m v ρ env →
  ∃ v', Runs x s (compile t ρ m) (counters 1 v) (counters 1 v') ∧ v' m = r ∧ ∀ k < m, v' k = v k

variable {x : List Bool} {s : ℕ} {c n start step t u : Term}

theorem Correct.ite (hc : Correct x s c) (ht : Correct x s t) (hu : Correct x s u) : Correct x s (.ite c t u) := by
  intro env r ev ρ m v holds
  cases ev with
  | yes ec et =>
    obtain ⟨v₁, run₁, val₁, same₁⟩ := hc ec m v holds
    obtain ⟨v₂, run₂, _⟩ := ht et m v₁ (holds.keep le_rfl same₁)
    exact ⟨v₂, run₁.seq (.yes (nonzero_succ val₁) run₂), by grind⟩
  | no ec eu =>
    obtain ⟨v₁, run₁, val₁, same₁⟩ := hc ec m v holds
    obtain ⟨v₂, run₂, _⟩ := hu eu m v₁ (holds.keep le_rfl same₁)
    exact ⟨v₂, run₁.seq (.no (nonzero_zero val₁) run₂), by grind⟩

theorem Correct.bind (ht : Correct x s t) (hu : Correct x s u) : Correct x s (.bind t u) := by
  intro env r ev ρ m v holds
  cases ev with | bind et eu =>
  obtain ⟨v₁, run₁, val₁, same₁⟩ := ht et m v holds
  obtain ⟨v₂, run₂, val₂, _⟩ := hu eu (m + 1) v₁ (holds.push val₁ et.lt same₁)
  exact ⟨_, run₁.seq (run₂.seq (runs_move (by omega) val₂ eu.lt)), by grind⟩

theorem Correct.recur (hn : Correct x s n) (hstart : Correct x s start) (hstep : Correct x s step) :
    Correct x s (.recur n start step) := by
  intro env r ev ρ m v holds
  cases ev with | @recur _ _ _ _ N σ en estart estep =>
  have short := en.lt
  obtain ⟨v₁, run₁, val₁, same₁⟩ := hstart estart m v holds
  obtain ⟨v₂, run₂, val₂, same₂⟩ := hn en (m + 1) v₁ (holds.keep m.le_succ same₁)
  refine (runs_times (j := 0) (fun _ => 1)
    (fun i u => u (m + 1) + i = N ∧ u (m + 2) = i ∧ σ i < 2 ^ s ∧ u m = σ i ∧ ∀ k < m, u k = v k)
    short (fun _ _ h => h.1) ?_ ?_).imp fun _ h => ⟨run₁.seq (run₂.seq (runs_clear.seq h.1)), h.2.2.2.2⟩
  · intro i u r inv left
    have short' := (estep i (by omega)).lt
    obtain ⟨u', run, val, _⟩ := hstep (estep i (by omega)) (ρ := m :: (m + 2) :: ρ) (m + 3) (update u (m + 1) r)
      (.cons (by omega) (by grind) (by omega) (.cons (by omega) (by grind) (by omega) (holds.keep (by omega) (by grind))))
    exact ⟨_, run.seq ((runs_move (by omega) val short').seq (runs_inc (n := i) (by grind) (by omega))), by grind⟩
  · have := estart.lt
    grind

theorem Correct.loop (hc : Correct x s c) (hstep : Correct x s step) : Correct x s (.loop c step) := by
  have rounds {t env r} (ev : Eval x s t env r) (eq : t = .loop c step) {ρ m v} (holds : Holds s m v ρ env.tail)
      (val : v m = env.headD 0) (short : env.headD 0 < 2 ^ s) :
      ∃ v₁ v₂, Runs x s (compile c (m :: ρ) (m + 1)) (counters 1 v) (counters 1 v₁) ∧
        Runs x s (.loop (nonzero (m + 1)) (compile step (m :: ρ) (m + 1) ;; move (m + 1) m ;; compile c (m :: ρ) (m + 1)))
          (counters 1 v₁) (counters 1 v₂) ∧ v₂ m = r ∧ ∀ k < m, v₂ k = v k := by
    induction ev generalizing v with cases eq
    | done ec =>
      obtain ⟨v₁, run₁, val₁, _⟩ := hc ec (m + 1) v (holds.push val short fun _ _ => rfl)
      exact ⟨v₁, v₁, run₁, .done (nonzero_zero val₁), by grind⟩
    | again ec es _ _ _ ih =>
      obtain ⟨v₁, run₁, val₁, _⟩ := hc ec (m + 1) v (holds.push val short fun _ _ => rfl)
      obtain ⟨v₂, run₂, val₂, _⟩ := hstep es (m + 1) v₁ (holds.push (by grind) short (by grind))
      obtain ⟨v₃, v₄, run₃, run₄, _⟩ := ih rfl (v := update (update v₂ (m + 1) 0) m _)
        (holds.keep le_rfl (by grind)) (update_self ..) es.lt
      exact ⟨v₁, v₄, run₁, .again (nonzero_succ val₁) (run₂.seq ((runs_move (by omega) val₂ es.lt).seq run₃)) run₄, by grind⟩
  intro env r ev ρ m v holds
  cases holds with
  | nil => cases ev
  | cons lt eq short holds =>
    obtain ⟨v₁, run₁, val₁, same₁⟩ := runs_copy x lt eq short
    obtain ⟨v₂, v₃, run₂, run₃, _⟩ := rounds ev rfl (holds.keep le_rfl same₁) val₁ short
    clear rounds
    exact ⟨v₃, run₁.seq (run₂.seq run₃), by grind⟩

theorem correct (x : List Bool) (s : ℕ) (t : Term) : Correct x s t := by
  induction t with
  | zero =>
    rintro env r ⟨⟩ ρ m v _
    exact ⟨_, runs_clear, by grind⟩
  | var =>
    rintro env r ⟨⟩ ρ m v (_ | ⟨lt, eq, short, _⟩)
    exact runs_copy x lt eq short
  | skip t ih =>
    intro env r ev ρ m v holds
    cases ev with | skip ev =>
    cases holds with | cons _ _ _ holds =>
    exact ih ev m v holds
  | succ t ih =>
    intro env r ev ρ m v holds
    cases ev with | succ ev short =>
    obtain ⟨v', run, val, _⟩ := ih ev m v holds
    exact ⟨_, run.seq (runs_inc val short), by grind⟩
  | cell t ih =>
    intro env r ev ρ m v holds
    cases ev with | cell ev two =>
    obtain ⟨v', run, val, _⟩ := ih ev m v holds
    exact ⟨_, run.seq (runs_readCell val ev.lt two), by grind⟩
  | ite _ _ _ hc ht hu => exact hc.ite ht hu
  | bind _ _ ht hu => exact ht.bind hu
  | recur _ _ _ hn hstart hstep => exact hn.recur hstart hstep
  | loop _ _ hc hstep => exact hc.loop hstep

end Compile

open Compile in
/-- A Turing machine prints the string whose number is the value of the term, in as much space as the longest number of the
evaluation takes. -/
theorem Term.exists_machine (t : Term) : ∃ (T : Complexity.TuringMachine) (c : ℕ), ∀ x y s,
    Eval x s t [] (stringNumber y) → (∃ time, T.Outputs x y time) ∧ T.UsesSpace x (c * s + c) := by
  obtain ⟨T, carriesOut⟩ := (compile t [] 0 ;; printDigits 0).exists_machine
  refine ⟨T, 1, fun x y s ev => ?_⟩
  obtain ⟨v, run, val, _⟩ := correct x s t ev 0 (fun _ => 0) .nil
  obtain ⟨τ, print, rfl⟩ := runs_printDigits x s val
  have blank : counters 1 (fun _ => 0) = ⟨1, fun _ => [], []⟩ :=
    congrArg (State.mk 1 · []) (funext fun | 0 => rfl | _ + 1 => rfl)
  exact (carriesOut x s τ (blank ▸ run.seq print)).imp_right (·.mono (by omega))

end RamSpace
