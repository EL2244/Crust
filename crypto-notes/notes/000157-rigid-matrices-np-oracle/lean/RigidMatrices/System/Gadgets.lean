import RigidMatrices.Checking
import RigidMatrices.System.Language

/-!
# Putting gadgets together

The conditions that a system can express are closed under the logical operations other than negation. In this file the
equations are counted exactly.
-/

noncomputable section

namespace RigidMatrices

variable {Γ Δ : Type} [Context Γ] [Context Δ] {S V : Γ → Type} [∀ γ, Data (S γ)] {L : ∀ γ, Language (S γ) (V γ)}
  {w v w' v' : Γ → ℕ} {P Q : ∀ γ, (ℕ → V γ) → Prop}

/-- The check of a gadget, as a subroutine. -/
theorem Expresses.call {R} (h : Expresses L w v P R) {T : Δ → ℕ} (g : Δ → Γ) (s : ∀ δ, S (g δ))
    (names : ∀ δ, ℕ → Fin (2 ^ logOrder (g δ)))
    (le : ∀ δ, (L (g δ)).budget (w (g δ)) (v (g δ)) ≤ T δ := by exact fun _ => le_rfl)
    (order : ∀ δ, logOrder (g δ) = logOrder δ := by exact fun _ => rfl) (hg : Accessible g := by checkable)
    (hs : Accessible s := by checkable) (hnames : Accessible names := by checkable) :
    Checks .polylog T fun δ => R (g δ) (s δ) fun k => names δ k :=
  (h.checks.comp (fun δ => ⟨g δ, s δ, names δ⟩) (by checkable) order).of_le le

namespace ExpressibleBy

theorem congr (h : ExpressibleBy L w v P) (same : ∀ γ y, Q γ y ↔ P γ y) : ExpressibleBy L w v Q :=
  (funext fun γ => funext fun y => propext (same γ y) : Q = P) ▸ h

theorem mono (h : ExpressibleBy L w v P) (hw : ∀ γ, w γ ≤ w' γ) (hv : ∀ γ, v γ ≤ v' γ) : ExpressibleBy L w' v' P :=
  Exists.imp (fun _ h => ⟨
    h.checks.of_le fun _ => Nat.add_le_add (Nat.mul_le_mul_right _ (hw _)) (Nat.mul_le_mul_right _ (hv _)),
    h.sound, fun p => (h.complete p).mono (hw _) (hv _)⟩) h

/-- A condition on known data needs no equations. -/
theorem known {P : Γ → Prop} (h : Checks .polylog (fun γ => (L γ).budget (w γ) (v γ)) P) :
    ExpressibleBy L w v fun γ _ => P γ :=
  ⟨fun γ _ _ => P γ, h.comp Sigma.fst (by checkable), fun p _ => p, fun p => .of_forall fun _ _ => p⟩

/-- Equal unknowns have the same name. -/
theorem same {a b : Γ → ℕ} (ha : Accessible a) (hb : Accessible b) : ExpressibleBy L w v fun γ y => y (a γ) = y (b γ) :=
  ⟨fun γ _ names => names (a γ) = names (b γ), by checkable, fun e _ => congrArg _ e,
    fun e => .of_forall fun _ name => congrArg name e⟩

theorem and (hP : ExpressibleBy L w v P) (hQ : ExpressibleBy L w' v' Q) :
    ExpressibleBy L (fun γ => w γ + w' γ) (fun γ => v γ + v' γ) fun γ y => P γ y ∧ Q γ y := by
  obtain ⟨R, h⟩ := hP
  obtain ⟨R', h'⟩ := hQ
  refine ⟨fun γ s names => R γ s names ∧ R' γ s names, (h.checks.of_le fun _ => ?_).and (h'.checks.of_le fun _ => ?_),
    fun r solves => ⟨h.sound r.1 solves, h'.sound r.2 solves⟩, fun p => (h.complete p.1).and (h'.complete p.2)⟩ <;>
    simp only [Language.budget, Nat.add_mul] <;> omega

/-- The prover says which of the two conditions holds. -/
theorem or (hP : ExpressibleBy L w v P) (hQ : ExpressibleBy L w v Q) :
    ExpressibleBy L w v fun γ y => P γ y ∨ Q γ y := by
  obtain ⟨R, h⟩ := hP
  obtain ⟨R', h'⟩ := hQ
  exact ⟨fun γ s names => R γ s names ∨ R' γ s names, h.checks.or h'.checks,
    fun r solves => r.imp (h.sound · solves) (h'.sound · solves),
    fun p => p.elim (fun p => (h.complete p).imp fun _ _ _ => .inl) fun p => (h'.complete p).imp fun _ _ _ => .inr⟩

theorem all {n : Γ → ℕ} {P : ∀ γ, Fin (n γ) → (ℕ → V γ) → Prop} (hn : Accessible n) (pos : ∀ γ, 0 < w γ)
    (h : ExpressibleBy (fun x : Σ γ, Fin (n γ) => L x.1) (fun x => w x.1) (fun x => v x.1) fun x => P x.1 x.2) :
    ExpressibleBy L (fun γ => n γ * w γ) (fun γ => n γ * v γ) fun γ y => ∀ i, P γ i y := by
  obtain ⟨R, h⟩ := h
  refine ⟨fun γ s names => ∀ i, R ⟨γ, i⟩ s names, ?_, fun r solves i => h.sound (r i) solves,
    fun {γ _} p => .all fun i => h.complete (γ := ⟨γ, i⟩) (p i)⟩
  refine (Checks.forall_mul (Γ := Σ γ, S γ × (ℕ → Fin (2 ^ logOrder γ))) (n := fun x => n x.1)
    (T := fun x => (L x.1).budget (w x.1) (v x.1)) (by checkable) ?_).mono ⟨1, fun ⟨γ, _⟩ => ?_⟩
  · exact h.call (Δ := Σ x : Σ γ, S γ × (ℕ → Fin (2 ^ logOrder γ)), Fin (n x.1))
      (fun x => ⟨x.1.1, x.2⟩) (·.1.2.1) (·.1.2.2)
  · have : 0 < (L γ).budget (w γ) (v γ) := Nat.add_pos_left (Nat.mul_pos (pos γ) (Nat.succ_pos _)) _
    calc n γ * ((L γ).budget (w γ) (v γ) + 1) ≤ n γ * (2 * (L γ).budget (w γ) (v γ)) := Nat.mul_le_mul_left _ (by omega)
      _ = (L γ).budget (n γ * w γ) (n γ * v γ) * 2 := by simp only [Language.budget]; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) (by simp [Slack.base])

/-- A gadget may rely on what the verifier has checked. -/
theorem andThen {C : Γ → Prop} {P : ∀ γ, C γ → (ℕ → V γ) → Prop}
    (hC : Checks .polylog (fun γ => (L γ).budget (w γ) (v γ)) C)
    (h : ExpressibleBy (fun x : Subtype C => L x.1) (fun x => w x.1) (fun x => v x.1) fun x => P x.1 x.2) :
    ExpressibleBy L w v fun γ y => ∃ c, P γ c y := by
  obtain ⟨R, h⟩ := h
  refine ⟨fun γ s names => ∃ c, R ⟨γ, c⟩ s names, .andThen (hC.comp Sigma.fst (by checkable)) ?_,
    fun ⟨c, r⟩ solves => ⟨c, h.sound r solves⟩,
    fun {γ _} ⟨c, p⟩ => (h.complete (γ := ⟨γ, c⟩) p).imp fun _ _ _ r => ⟨c, r⟩⟩
  exact h.call (Δ := {x : Σ γ, S γ × (ℕ → Fin (2 ^ logOrder γ)) // C x.1}) (fun x => ⟨x.1.1, x.2⟩) (·.1.2.1) (·.1.2.2)

/-- The prover may tell the verifier more. -/
theorem exists_known {D : Γ → Type} [∀ γ, Data (D γ)] {P : ∀ γ, D γ → (ℕ → V γ) → Prop} (hD : Guessable .polylog D)
    (h : ExpressibleBy (fun x : Σ γ, D γ => L x.1) (fun x => w x.1) (fun x => v x.1) fun x => P x.1 x.2) :
    ExpressibleBy L w v fun γ y => ∃ d, P γ d y := by
  obtain ⟨R, h⟩ := h
  refine ⟨fun γ s names => ∃ d, R ⟨γ, d⟩ s names, .exists (hD.comp Sigma.fst (by checkable)) ?_,
    fun ⟨d, r⟩ solves => ⟨d, h.sound r solves⟩,
    fun {γ _} ⟨d, p⟩ => (h.complete (γ := ⟨γ, d⟩) p).imp fun _ _ _ r => ⟨d, r⟩⟩
  exact h.call (Δ := Σ x : Σ γ, S γ × (ℕ → Fin (2 ^ logOrder γ)), D x.1) (fun x => ⟨x.1.1, x.2⟩) (·.1.2.1) (·.1.2.2)

/-- New unknowns cost nothing. -/
theorem exists_unknowns {P : ∀ γ, (ℕ → V γ) → (ℕ → V γ) → Prop}
    (h : ExpressibleBy L w v fun γ y => P γ (fun k => y (previous k)) fun k => y (2 * k + 1)) :
    ExpressibleBy L w v fun γ y => ∃ z, P γ y z := by
  obtain ⟨R, h⟩ := h
  have even (k : ℕ) : previous k % 2 = 0 ∧ previous k / 2 = k := by unfold previous; omega
  have odd (k : ℕ) : (2 * k + 1) / 2 = k := by omega
  refine ⟨fun γ s names => ∃ more : ℕ → Fin (2 ^ logOrder γ),
    R γ s fun k => if k % 2 = 0 then names (k / 2) else more (k / 2),
    .exists (by checkable) ?_, fun {γ s names X} ⟨more, r⟩ solves => ⟨fun k => X (more k), ?_⟩, fun {γ y} ⟨z, p⟩ => ?_⟩
  · simp only [← apply_ite Fin.val]
    exact h.call (Δ := Σ x : Σ γ, S γ × (ℕ → Fin (2 ^ logOrder γ)), ℕ → Fin (2 ^ logOrder x.1)) (·.1.1) (·.1.2.1)
      fun x k => if k % 2 = 0 then x.1.2.2 (k / 2) else x.2 (k / 2)
  · simpa [even, odd] using h.sound r solves
  · refine (h.complete (y := fun k => if k % 2 = 0 then y (k / 2) else z (k / 2)) (by simpa [even, odd])).imp
      fun s name small r => ⟨fun k => ⟨_, small (z k)⟩, ?_⟩
    simpa only [apply_ite name] using r

/-- A gadget can be applied to any unknowns. -/
theorem rename (h : ExpressibleBy L w v P) (f : Γ → ℕ → ℕ) (hf : Addresses f) :
    ExpressibleBy L w v fun γ y => P γ fun k => y (f γ k) := by
  obtain ⟨R, h⟩ := h
  exact ⟨fun γ s names => R γ s fun k => names (f γ k),
    h.call (Δ := Σ γ, S γ × (ℕ → Fin (2 ^ logOrder γ))) (·.1) (·.2.1) fun x k => x.2.2 (f x.1 k), h.sound, h.complete⟩

/-- A gadget can be applied to any known data. -/
theorem comp (h : ExpressibleBy L w v P) (g : Δ → Γ) (hg : Accessible g) (order : ∀ δ, logOrder (g δ) = logOrder δ) :
    ExpressibleBy (fun δ => L (g δ)) (fun δ => w (g δ)) (fun δ => v (g δ)) fun δ => P (g δ) := by
  obtain ⟨R, h⟩ := h
  exact ⟨fun δ => R (g δ), h.call (Δ := Σ δ, S (g δ) × (ℕ → Fin (2 ^ logOrder δ))) (g ·.1) (·.2.1)
    (fun x k => ⟨x.2.2 k, by rw [order]; exact (x.2.2 k).2⟩) (order := fun x => order x.1),
    h.sound, fun {δ _} p => order δ ▸ h.complete p⟩

/-- A statement that can be expressed reduces to the satisfiability of a system. -/
theorem reduction {P : Γ → Prop} (h : ExpressibleBy L w v fun γ _ => P γ) :
    ∃ R : ∀ γ, S γ → Prop, (Checks .polylog (fun x : Σ γ, S γ => (L x.1).budget (w x.1) (v x.1)) fun x => R x.1 x.2) ∧
      (∀ {γ s}, R γ s → (L γ).Satisfiable s → P γ) ∧
      ∀ {γ}, (L γ).HasRoom (2 ^ logOrder γ) (w γ) (v γ) → P γ → ∃ s, R γ s ∧ (L γ).Satisfiable s := by
  obtain ⟨R, h⟩ := h
  refine ⟨fun γ s => ∃ names : ℕ → Fin (2 ^ logOrder γ), R γ s fun k => names k,
    .exists (by checkable) (h.call (Δ := Σ x : Σ γ, S γ, ℕ → Fin (2 ^ logOrder x.1)) (·.1.1) (·.1.2) (·.2)),
    fun ⟨_, r⟩ ⟨_, solves⟩ => h.sound r solves, fun {γ} room p => ?_⟩
  obtain ⟨_, _, -, -, y, -⟩ := room [] (by simp) (by simp)
  obtain ⟨facts, length, dense, ensures⟩ := h.complete (y := y) p
  obtain ⟨s, name, small, contains, satisfiable⟩ := room facts length dense
  exact ⟨s, ⟨fun k => ⟨_, small (y k)⟩, ensures s name small contains⟩, satisfiable⟩

end ExpressibleBy

end RigidMatrices
