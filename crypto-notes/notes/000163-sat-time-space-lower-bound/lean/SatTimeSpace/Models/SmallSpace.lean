import SatTimeSpace.Background.PolynomialTime.Decoding
/-!
# Small-space computation, with no machine model

All that the lower bound uses of a machine is that its configurations are short, and that the next
configuration is computed quickly from the present one and one query to the input. `SmallSpace` says
that a task is carried out in this way. It is closed under calling a subroutine in place of a query,
which is how a reduction produces the bits of a formula on demand.
-/
namespace SatTimeSpace

/-- A process has a short parameter in `α`, configurations in `σ` and an output in `β`. At each step
it makes one query in `Q` to its input, and receives an answer in `A`. -/
structure Process (α Q A β σ : Type) where
  start : α → σ
  halted : α → σ → Bool
  ask : α → σ → Q
  step : α → σ → A → σ
  out : α → σ → β

variable {α α' Q Q' A A' β β' σ : Type} [Enc α] [Enc α'] [Enc Q] [Enc Q'] [Enc A] [Enc A'] [Enc β]
  [Enc β'] [Enc σ]

/-- Each part of a step takes time polynomial in the sizes of the parameter and the
configuration. -/
structure Process.Efficient (M : Process α Q A β σ) : Prop where
  start : PolyTime M.start
  halted : PolyTime2 M.halted
  ask : PolyTime2 M.ask
  step : PolyTime3 M.step
  out : PolyTime2 M.out

/-- `M.Yields p X S y C t`: on the input `X`, from the configuration `C`, the process halts with the
output `y` within `t` steps, and its configurations have size at most `S`. -/
inductive Process.Yields (M : Process α Q A β σ) (p : α) (X : Q → A) (S : ℕ) (y : β) : σ → ℕ → Prop
  | halt {C t} : sz C ≤ S → M.halted p C = true → M.out p C = y → M.Yields p X S y C t
  | step {C t} : sz C ≤ S → M.halted p C = false →
      M.Yields p X S y (M.step p C (X (M.ask p C))) t → M.Yields p X S y C (t + 1)

/-- One process carries out the task. Whenever `task p X y T` holds, it outputs `y` on the parameter
`p` and the input `X`, in space poly(|p|) and in (T + 1) poly(|p|) steps. -/
def SmallSpace (task : α → (Q → A) → β → ℕ → Prop) : Prop :=
  ∃ (σ : Type) (_ : Enc σ) (_ : Data σ) (M : Process α Q A β σ) (S : α → ℕ), M.Efficient ∧ Poly S ∧
    ∀ p X y T, task p X y T → M.Yields p X (S p) y (M.start p) ((T + 1) * S p)

namespace Process.Yields
omit [Enc α] [Enc Q] [Enc A] [Enc β]
variable {M : Process α Q A β σ} {p : α} {X : Q → A} {S S' t t' : ℕ} {y : β} {C : σ}

theorem size_le (h : M.Yields p X S y C t) : sz C ≤ S := by cases h <;> assumption

theorem mono (h : M.Yields p X S y C t) (space : S ≤ S') (time : t ≤ t') :
    M.Yields p X S' y C t' := by
  induction h generalizing t' with
  | halt size halted out => exact .halt (size.trans space) halted out
  | step size running _ ih =>
    obtain ⟨u, rfl⟩ : ∃ u, t' = u + 1 := ⟨t' - 1, by omega⟩
    exact .step (size.trans space) running (ih (by omega))

/-- To follow a process for `T` steps, say what holds of its configuration at each time. -/
theorem of_invariant (I : ℕ → σ → Prop) {T : ℕ} (start : I 0 C)
    (size : ∀ t ≤ T, ∀ C, I t C → sz C ≤ S)
    (step : ∀ t < T, ∀ C, I t C → M.halted p C = false → I (t + 1) (M.step p C (X (M.ask p C))))
    (out : ∀ t ≤ T, ∀ C, I t C → M.halted p C = true → M.out p C = y)
    (stops : ∀ C, I T C → M.halted p C = true) : M.Yields p X S y C T := by
  suffices ∀ left t C, t + left = T → I t C → M.Yields p X S y C left from this T 0 C (by omega) start
  intro left
  induction left with
  | zero =>
    rintro t C (rfl : t = T) h
    exact .halt (size t le_rfl C h) (stops C h) (out t le_rfl C h (stops C h))
  | succ left ih =>
    intro t C sum h
    cases halted : M.halted p C
    · exact .step (size t (by omega) C h) halted (ih (t + 1) _ (by omega) (step t (by omega) C h halted))
    · exact .halt (size t (by omega) C h) halted (out t (by omega) C h halted)

end Process.Yields

/-- A polynomial in the sizes of `p` and of something polynomial in `p` is polynomial in `p`. -/
theorem Poly.on_short {n : α × σ → ℕ} {S : α → ℕ} (hn : Poly n) (hS : Poly S) :
    ∃ U : α → ℕ, Poly U ∧ ∀ p (C : σ), Enc.sz C ≤ S p → n (p, C) ≤ U p := by
  obtain ⟨U, hU, bound⟩ := Poly.uniformly hn ((Poly.sz.add hS).add (Poly.const (c := 1)))
  exact ⟨U, hU, fun p C h => bound p _ (show Enc.sz p + Enc.sz C + 1 ≤ _ by omega)⟩

namespace SmallSpace
variable {task : α → (Q → A) → β → ℕ → Prop}

/-- A bit that is computed from one query. -/
theorem query {ask : α → Q} {read : α → A → Bool} (hask : PolyTime ask) (hread : PolyTime2 read) :
    SmallSpace fun p (X : Q → A) y _ => y = read p (X (ask p)) := by
  refine ⟨Bool × Bool, _, inferInstance,
    ⟨fun _ => (false, false), fun _ C => C.1, fun p _ => ask p, fun p _ a => (true, read p a),
      fun _ C => C.2⟩, fun _ => 3, by constructor <;> dsimp only <;> pt, Poly.const, ?_⟩
  rintro p X _ T rfl
  have size : ∀ a b : Bool, sz (a, b) ≤ 3 := by decide
  exact .mono (t := 1) (.step (size _ _) rfl (.halt (size _ _) rfl rfl)) le_rfl (by dsimp only; omega)

/-- The parameter and the output may be transformed in polynomial time, and polynomially many more
steps may be taken. -/
theorem reduce (h : SmallSpace task) {task' : α' → (Q → A) → β' → ℕ → Prop} (before : α' → α)
    (after : α' → β → β') (extra : α' → ℕ) (hbefore : PolyTime before) (hafter : PolyTime2 after)
    (hextra : Small extra)
    (reduces : ∀ p X y' T, task' p X y' T →
      ∃ y T', task (before p) X y T' ∧ after p y = y' ∧ T' ≤ T + extra p) : SmallSpace task' := by
  obtain ⟨σ, _, _, M, S, ⟨_, _, _, _, _⟩, hS, yields⟩ := h
  refine ⟨σ, _, inferInstance,
    ⟨fun p => M.start (before p), fun p => M.halted (before p), fun p => M.ask (before p),
      fun p => M.step (before p), fun p C => after p (M.out (before p) C)⟩,
    fun p => (extra p + 1) * S (before p), by constructor <;> dsimp only <;> pt,
    (hextra.poly.add Poly.const).mul (hS.comp hbefore), fun p X y' T original => ?_⟩
  obtain ⟨y, T', asked, rfl, time⟩ := reduces p X y' T original
  refine .mono (S := S (before p)) (t := (T' + 1) * S (before p)) ?_
    (Nat.le_mul_of_pos_left _ (by omega)) (by rw [← mul_assoc]; gcongr; nlinarith)
  have run := yields _ _ _ _ asked
  dsimp only
  generalize M.start (before p) = C, (T' + 1) * S (before p) = t at run
  induction run with
  | halt size halted out => exact .halt size halted (congrArg _ out)
  | step size running _ ih => exact .step size running ih

theorem comp (h : SmallSpace task) (f : α' → α) (hf : PolyTime f) : SmallSpace fun p => task (f p) :=
  h.reduce f (fun _ y => y) (fun _ => 0) hf (by pt) (by pt)
    fun _ _ y T asked => ⟨y, T, asked, rfl, le_rfl⟩

theorem map (h : SmallSpace task) (f : β → β') (hf : PolyTime f) :
    SmallSpace fun p X z T => ∃ y, task p X y T ∧ f y = z :=
  h.reduce (fun p => p) (fun _ y => f y) (fun _ => 0) (by pt) (by pt) (by pt)
    fun _ _ _ T ⟨y, asked, value⟩ => ⟨y, T, asked, value, le_rfl⟩

theorem mono (h : SmallSpace task) {task' : α → (Q → A) → β → ℕ → Prop}
    (less : ∀ p X y T, task' p X y T → task p X y T) : SmallSpace task' :=
  let ⟨σ, _, _, M, S, efficient, poly, yields⟩ := h
  ⟨σ, _, inferInstance, M, S, efficient, poly, fun p X y T asked => yields p X y T (less p X y T asked)⟩

/-- **Subroutines.** Each query may be answered by a process that takes polynomially many steps. -/
theorem subroutine (outer : SmallSpace task) {answer : α × Q → (Q' → A') → A → ℕ → Prop}
    (inner : SmallSpace answer) :
    SmallSpace fun p X y T => ∃ Y, task p Y y T ∧ ∀ q, answer (p, q) X (Y q) 0 := by
  obtain ⟨σ, _, _, M, S, ⟨_, _, _, _, _⟩, hS, yieldsM⟩ := outer
  obtain ⟨τ, _, _, N, R, ⟨_, _, _, _, _⟩, hR, yieldsN⟩ := inner
  obtain ⟨U, hU, short⟩ := Poly.on_short (hR.comp (g := fun z : α × σ => (z.1, M.ask z.1 z.2)) (by pt)) hS
  -- A configuration consists of one of `M` and one of the call that answers its query.
  let call (p : α) (C : σ) := (C, N.start (p, M.ask p C))
  let both : Process α Q' A' β (σ × τ) :=
    { start p := call p (M.start p)
      halted p C := M.halted p C.1
      ask p C := N.ask (p, M.ask p C.1) C.2
      step p C a := cond (N.halted (p, M.ask p C.1) C.2)
        (call p (M.step p C.1 (N.out (p, M.ask p C.1) C.2))) (C.1, N.step (p, M.ask p C.1) C.2 a)
      out p C := M.out p C.1 }
  refine ⟨_, _, inferInstance, both, fun p => (S p + 1) * (U p + 1),
    by constructor <;> dsimp only [both, call] <;> pt, (hS.add Poly.const).mul (hU.add Poly.const), ?_⟩
  rintro p X y T ⟨Y, asked, answers⟩
  have calls : ∀ C, sz C ≤ S p →
      N.Yields (p, M.ask p C) X (U p) (Y (M.ask p C)) (call p C).2 (U p) := fun C size =>
    (yieldsN _ _ _ _ (answers _)).mono (short p C size) (by simpa using short p C size)
  have fits : ∀ {C : σ} {D : τ}, sz C ≤ S p → sz D ≤ U p → sz (C, D) ≤ (S p + 1) * (U p + 1) :=
    fun {C D} _ _ => show sz C + sz D + 1 ≤ _ by nlinarith
  suffices ∀ C t, M.Yields p Y (S p) y C t →
      both.Yields p X ((S p + 1) * (U p + 1)) y (call p C) (t * (U p + 1)) from
    (this _ _ (yieldsM _ _ _ _ asked)).mono le_rfl (by simp only [mul_assoc]; gcongr; omega)
  intro C t run
  induction run with
  | halt size halted out => exact .halt (fits size (calls _ size).size_le) halted out
  | @step C t size running _ resume =>
    suffices ∀ D u, N.Yields (p, M.ask p C) X (U p) (Y (M.ask p C)) D u →
        both.Yields p X ((S p + 1) * (U p + 1)) y (C, D) (t * (U p + 1) + u + 1) from
      (this _ _ (calls C size)).mono le_rfl (by nlinarith)
    intro D u subrun
    induction subrun with
    | halt small halted out =>
      refine .step (fits size small) running ?_
      simpa only [both, halted, out, Bool.cond_true] using resume.mono le_rfl (Nat.le_add_right _ _)
    | step small busy _ ih =>
      refine .step (fits size small) running ?_
      simpa only [both, busy, Bool.cond_false, add_assoc] using ih

/-- **Preparation.** The parameter may be extended by the output of a process that takes polynomially
many steps. -/
theorem bind (first : SmallSpace task) {rest : α × β → (Q → A) → β' → ℕ → Prop}
    (second : SmallSpace rest) : SmallSpace fun p X y T => ∃ z, task p X z 0 ∧ rest (p, z) X y T := by
  obtain ⟨σ, _, _, M, S, ⟨_, _, _, _, _⟩, hS, yieldsM⟩ := first
  obtain ⟨τ, _, _, N, R, ⟨hstart, _, _, _, _⟩, hR, yieldsN⟩ := second
  obtain ⟨U, hU, short⟩ :=
    Poly.on_short ((hR.add hstart.poly).comp (g := fun z : α × σ => (z.1, M.out z.1 z.2)) (by pt)) hS
  -- While `M` runs, `N` is kept ready to start on its output.
  let ready (p : α) (C : σ) := (C, N.start (p, M.out p C))
  let both : Process α Q A β' (σ × τ) :=
    { start p := ready p (M.start p)
      halted p C := M.halted p C.1 && N.halted (p, M.out p C.1) C.2
      ask p C := cond (M.halted p C.1) (N.ask (p, M.out p C.1) C.2) (M.ask p C.1)
      step p C a := cond (M.halted p C.1) (C.1, N.step (p, M.out p C.1) C.2 a) (ready p (M.step p C.1 a))
      out p C := N.out (p, M.out p C.1) C.2 }
  refine ⟨_, _, inferInstance, both, fun p => S p + U p + 1,
    by constructor <;> dsimp only [both, ready] <;> pt, (hS.add hU).add Poly.const, ?_⟩
  rintro p X y T ⟨z, prepared, asked⟩
  have fits : ∀ {C : σ} {D : τ}, sz C ≤ S p → sz D ≤ U p → sz (C, D) ≤ S p + U p + 1 :=
    fun {C D} _ _ => show sz C + sz D + 1 ≤ _ by omega
  suffices ∀ C t, M.Yields p X (S p) z C t →
      both.Yields p X (S p + U p + 1) y (ready p C) ((T + 1) * U p + t) from
    (this _ _ (yieldsM _ _ _ _ prepared)).mono le_rfl (by nlinarith)
  intro C t run
  induction run with
  | step size running _ ih =>
    refine .step (fits size ((Nat.le_add_left _ _).trans (short p _ size))) ?_ ?_
    · simp only [both, ready, running, Bool.false_and]
    · simpa only [both, ready, running, Bool.cond_false, Nat.add_eq] using ih
  | @halt C t size halted out =>
    subst out
    have bound := (Nat.le_add_right _ _).trans (short p C size)
    suffices ∀ D u, N.Yields (p, M.out p C) X (U p) y D u →
        both.Yields p X (S p + U p + 1) y (C, D) u from
      this _ _ ((yieldsN _ _ _ _ asked).mono bound (by nlinarith))
    intro D u rest
    induction rest with
    | halt small done out => exact .halt (fits size small) (by simp only [both, halted, done]; rfl) out
    | step small busy _ ih =>
      refine .step (fits size small) (by simp only [both, halted, busy]; rfl) ?_
      simpa only [both, halted, Bool.cond_true] using ih

end SmallSpace
end SatTimeSpace
