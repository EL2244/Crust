import ThreeXors.PublicKeys.Encryption.SchemesAndEncapsulations

/-! # From key encapsulation to chosen-ciphertext security

A secure and binding key encapsulation gives an encryption scheme that is secure against chosen ciphertexts
(`Kem.system_secure`). This is a form of the last claim of Section 14.4.

The reduction has to reject every query whose capsule has the tag of the challenge. The adversary notices this only by
guessing an authenticator in the first stage, or by forging one in the second. If the session key is uniform, then both
are rare, and the mask hides the message. -/

open scoped Classical

noncomputable section

namespace Pke.Cca

/-! ## Testing the view of a secure encapsulation -/

section Tests
variable {Ω PK R C Tag K : Type} [Finite Ω] [Nonempty Ω] [Finite R] [Nonempty R] [Finite K] [Zero K] [DecidableEq Tag]
  [Bits PK] [Bits C] [Bits K] {E : Kem Ω PK R C Tag K} {s : ℕ} {ε p : ℝ} {D D' : (C → F2 × K) → PK × C × K → F2}

/-- An event that a small oracle circuit detects, and that is rare for a uniform session key, is rare for the real
one. -/
theorem Kem.Secure.pr_le (h : E.Secure s ε) (hD : OracleCirc D s)
    (rare : ∀ O pk c, ((unif K).pr fun k => D O (pk, c, k) = 1) ≤ p) :
    ((unif (Ω × R)).pr fun w => D (E.view w.1 w.2).1 (E.view w.1 w.2).2 = 1) ≤ ε + p := by
  obtain ⟨ν, h⟩ := h
  have ideal := (ν.ex_mono fun y => rare y.1 y.2.1 y.2.2).trans_eq (ν.ex_const p)
  exact (sub_le_iff_le_add.1 (abs_le.1 (h D hD)).2).trans (add_le_add_right ideal ε)

/-- Two small oracle circuits that accept equally often for a uniform session key do so almost equally often for the
real one. -/
theorem Kem.Secure.abs_pr_sub_le (h : E.Secure s ε) (hD : OracleCirc D s) (hD' : OracleCirc D' s)
    (same : ∀ O pk c, ((unif K).pr fun k => D O (pk, c, k) = 1) = (unif K).pr fun k => D' O (pk, c, k) = 1) :
    |((unif (Ω × R)).pr fun w => D (E.view w.1 w.2).1 (E.view w.1 w.2).2 = 1) -
      (unif (Ω × R)).pr fun w => D' (E.view w.1 w.2).1 (E.view w.1 w.2).2 = 1| ≤ ε + ε := by
  obtain ⟨ν, h⟩ := h
  have ideal := congrArg ν.ex (funext fun y => same y.1 y.2.1 y.2.2)
  exact (abs_sub_le _ _ _).trans (add_le_add (h D hD) ((congrArg (|· - _|) ideal).trans_le (h.symm D' hD')))

end Tests

variable {Ω PK R C Tag M T σ : Type} [Bits C] [Bits M] [AddCommGroup M] [Fintype T]

/-! ## The experiment with an oracle for decapsulation -/

/-- A ciphertext: a capsule, a masked message and an authenticator. -/
abbrev Wrapped (C M T : Type) : Type := (C × M) × (T → F2)

/-- Decryption, with the oracle `O` in place of decapsulation. -/
noncomputable def opened (O : C → F2 × Session C M T) (q : Wrapped C M T) : F2 × M := unwrap (O q.1.1) q

section Run
variable (A₁ : (Wrapped C M T → F2 × M) → PK → (Fin 2 → M) × σ) (b : Fin 2)

/-- Runs the first stage of the adversary on a view of the encapsulation. The result is its state and the encryption of
its message number `b`. -/
noncomputable def challenge (O : C → F2 × Session C M T) (x : PK × C × Session C M T) : σ × Wrapped C M T :=
  ((A₁ (opened O) x.1).2, wrap x.2.1 x.2.2 ((A₁ (opened O) x.1).1 b))

/-- Tests whether the query `q` of the first stage has the right authenticator for the sender's session key. -/
noncomputable def guessed (q : (Wrapped C M T → F2 × M) → PK → Wrapped C M T) (O : C → F2 × Session C M T)
    (x : PK × C × Session C M T) : F2 :=
  if affineHash x.2.2.2 (q (opened O) x.1).1 = (q (opened O) x.1).2 then 1 else 0

/-- Tests whether the query `q` of the second stage has the right authenticator for the sender's session key, and
another body than the challenge. -/
noncomputable def forged [DecidableEq C] [DecidableEq M]
    (q : (Wrapped C M T → F2 × M) → σ × Wrapped C M T → Wrapped C M T) (O : C → F2 × Session C M T)
    (x : PK × C × Session C M T) : F2 :=
  let u := q (opened O) (challenge A₁ b O x)
  if u.1 ≠ (challenge A₁ b O x).2.1 ∧ affineHash x.2.2.2 u.1 = u.2 then 1 else 0

end Run

variable {A₁ : (Wrapped C M T → F2 × M) → PK → (Fin 2 → M) × σ} {b : Fin 2}

/-! ## The case of a uniform session key -/

section Uniform
variable [Finite M] {O : C → F2 × Session C M T} {pk : PK} {c : C}

/-- For a uniform session key, the ciphertext has the same distribution for all messages. -/
theorem law_wrap (c : C) (m m' : M) : (law fun k : Session C M T => wrap c k m) = law fun k => wrap c k m' :=
  have one (m : M) := law_comp_fst (fun _ => law_add_left m)
    fun k : Session C M T => ((c, k.1), affineHash k.2 (c, k.1))
  (one m).trans (one m').symm

/-- For a uniform session key, the input of the second stage does not depend on which message is encrypted. -/
theorem law_challenge (b b' : Fin 2) :
    (law fun k => challenge A₁ b O (pk, c, k)) = law fun k => challenge A₁ b' O (pk, c, k) :=
  law_comp_congr (law_wrap c ((A₁ (opened O) pk).1 b) ((A₁ (opened O) pk).1 b')) fun u => ((A₁ (opened O) pk).2, u)

/-- The first stage does not see the session key, so it can only guess an authenticator. -/
theorem pr_guessed {q : (Wrapped C M T → F2 × M) → PK → Wrapped C M T} :
    ((unif (Session C M T)).pr fun k => guessed q O (pk, c, k) = 1) ≤ 1 / 2 ^ Fintype.card T :=
  (Law.pr_mono _ fun k h => by simpa [guessed] using h).trans
    ((pr_unif_snd _).trans_le (pr_affineHash_eq (q (opened O) pk).1 (q (opened O) pk).2))

/-- The affine hash is pairwise independent, so the authenticator of the challenge does not help to find that of another
body. -/
theorem pr_forged [Faithful C] [Faithful M] [DecidableEq C] [DecidableEq M]
    {q : (Wrapped C M T → F2 × M) → σ × Wrapped C M T → Wrapped C M T} :
    ((unif (Session C M T)).pr fun k => forged A₁ b q O (pk, c, k) = 1) ≤ 1 / 2 ^ Fintype.card T := by
  rw [pr_unif_prod]
  refine (Law.ex_mono _ fun mask => ?_).trans_eq (Law.ex_const _ _)
  let x := (c, (A₁ (opened O) pk).1 b + mask)
  refine (Law.pr_mono _ fun k h => ?_).trans
    (pr_affineHash_forged x fun u => q (opened O) ((A₁ (opened O) pk).2, x, u))
  exact of_not_not fun no => zero_ne_one ((ite_eq_right no).symm.trans h)

end Uniform

/-! ## The circuits -/

section Circuits
variable [LinearBits M] [Bits PK] [Bits σ] {s : ℕ}

/-- Masking and authenticating take a number of gates that is linear in the length of the session key. -/
theorem hasCirc_wrap :
    HasCirc (fun p : (C × Session C M T) × M => wrap p.1.1 p.1.2 p.2) (2 * len (Session C M T)) := by
  have masked : HasCirc (fun p : (C × Session C M T) × M => p.2 + p.1.2.1) (0 + 0 + len M) :=
    (IsProj.hasCirc (by fun_prop)).add (IsProj.hasCirc (by fun_prop))
  have hash := hasCirc_affineHash.comp_proj
    (f := fun p : ((C × Session C M T) × M) × M => (p.1.1.2.2, p.1.1.1, p.2)) (by fun_prop)
  have := masked.share ((IsProj.hasCirc (f := fun p => (p.1.1.1, p.2)) (s := 0) (by fun_prop)).prodMk hash)
  exact this.mono (by rw [len_prod (α := M)]; omega)

/-- So do checking the authenticator and unmasking. -/
theorem hasCirc_unwrap :
    HasCirc (fun p : (F2 × Session C M T) × Wrapped C M T => unwrap p.1 p.2) (4 * len (Session C M T) + 4) := by
  have valid := hasCirc_affineHash_eq.comp_proj
    (f := fun p : (F2 × Session C M T) × Wrapped C M T => (p.1.2.2, p.2)) (by fun_prop)
  have plain : HasCirc (fun p : (F2 × Session C M T) × Wrapped C M T => p.2.1.2 + p.1.2.1) (0 + 0 + len M) :=
    (IsProj.hasCirc (by fun_prop)).add (IsProj.hasCirc (by fun_prop))
  have := ((IsProj.id.fst.fst.hasCirc (s := 0)).mul valid).ite
    (((IsProj.const (1 : F2)).hasCirc (s := 0)).prodMk plain) ((IsProj.const 0).hasCirc (s := 0))
  refine (this.congr fun p => if_congr (by simp [-mul_ite]) rfl rfl).mono ?_
  rw [len_prod (α := M), len_prod (α := F2), len_F2]
  omega

/-- A circuit with an oracle for decryption is turned into one with an oracle for decapsulation, by unwrapping after
each query. -/
theorem _root_.Pke.OracleCirc.opened {α β : Type} [Bits α] [Bits β] {A : (Wrapped C M T → F2 × M) → α → β}
    (h : OracleCirc A s) : OracleCirc (fun O => A (opened O)) (s * (4 * len (Session C M T) + 5)) :=
  h.wrap (q := fun q => q.1.1) (by fun_prop) hasCirc_unwrap

/-- The size of the circuit that runs the first stage and makes the challenge. -/
theorem oracleCirc_challenge (h : OracleCirc A₁ s) :
    OracleCirc (challenge A₁ b) (s * (4 * len (Session C M T) + 5) + 2 * len (Session C M T)) := by
  have masked := hasCirc_wrap.comp_proj
    (f := fun p : (PK × C × Session C M T) × (Fin 2 → M) × σ => (p.1.2, p.2.1 b)) (by fun_prop)
  have := (h.opened.comp_proj IsProj.id.fst).share ((IsProj.id.snd.snd.hasCirc (s := 0)).prodMk masked)
  exact this.mono (by omega)

/-- The size of the circuit that detects a guessed authenticator. -/
theorem oracleCirc_guessed {q : (Wrapped C M T → F2 × M) → PK → Wrapped C M T} (h : OracleCirc q s) :
    OracleCirc (guessed q) (s * (4 * len (Session C M T) + 5) + 4 * len (Session C M T)) := by
  have valid := hasCirc_affineHash_eq.comp_proj
    (f := fun p : (PK × C × Session C M T) × Wrapped C M T => (p.1.2.2.2, p.2)) (by fun_prop)
  exact ((h.opened.comp_proj IsProj.id.fst).share valid).mono (by rw [len_prod (α := M)]; omega)

/-- The size of the circuit that detects a forged authenticator. -/
theorem oracleCirc_forged [Faithful C] [DecidableEq C] [DecidableEq M]
    {q : (Wrapped C M T → F2 × M) → σ × Wrapped C M T → Wrapped C M T} (h₁ : OracleCirc A₁ s) (h : OracleCirc q s) :
    OracleCirc (forged A₁ b q)
      (3 * (s * (4 * len (Session C M T) + 5)) + 10 * len (Session C M T) + 2 * len C + 1) := by
  let P := (PK × C × Session C M T) × (σ × Wrapped C M T) × Wrapped C M T
  have same := (IsProj.hasCirc (f := fun p : P => p.2.2.1) (s := 0) (by fun_prop)).eqTest
    (IsProj.hasCirc (f := fun p : P => p.2.1.2.1) (s := 0) (by fun_prop))
  have valid := hasCirc_affineHash_eq.comp_proj (f := fun p : P => (p.1.2.2.2, p.2.2)) (by fun_prop)
  have first := oracleCirc_challenge (b := b) h₁
  have := (first.prodMk (h.opened.comp first)).share (same.op (fun y z => if y = 1 then 0 else z) valid)
  convert this.mono (t := _) ?_ using 3 with O x
  · simp only [forged]
    split_ifs <;> simp_all
  · rw [len_prod (α := M), len_prod (α := C)]
    omega

end Circuits

/-! ## The encryption scheme -/

namespace Kem

variable [Finite Ω] [Nonempty Ω] {E : Kem Ω PK R C Tag (Session C M T)} {s s' : ℕ} {ε δ : ℝ}

/-- The scheme is correct for every key for which the encapsulation is. -/
theorem system_correct [LinearBits M] (h : E.Correct δ) : E.system.Correct δ := by
  refine (Law.pr_mono _ fun ω ⟨m, r, wrong⟩ => ⟨r, fun right => wrong ?_⟩).trans h
  simp [system, wrap, unwrap, right, add_assoc, LinearBits.add_self]

omit [Finite Ω] [Nonempty Ω] in
/-- For a binding key, refusing the tag of the sender's capsule changes the decryption of `q` only if `q` has the right
authenticator for the sender's session key. -/
theorem dec_eq_opened [DecidableEq Tag] {ω : Ω} {r : R}
    (binds : ¬∃ r c, E.tag c = E.tag (E.capsule (E.key ω) r) ∧ (E.decap ω c).1 = 1 ∧
      (E.decap ω c).2 ≠ E.session (E.key ω) r)
    {q : Wrapped C M T} (wrong : affineHash (E.session (E.key ω) r).2 q.1 ≠ q.2) :
    E.system.dec ω q = opened (E.view ω r).1 q := by
  simp only [system, opened, view]
  split_ifs with tag
  · have : (E.decap ω q.1.1).1 = 1 → (E.decap ω q.1.1).2 = E.session (E.key ω) r := fun one =>
      of_not_not fun ne => binds ⟨r, _, tag, one, ne⟩
    have refused : ¬((E.decap ω q.1.1).1 = 1 ∧ affineHash (E.decap ω q.1.1).2.2 q.1 = q.2) :=
      fun h => wrong (this h.1 ▸ h.2)
    simp [unwrap, refused]
  · rfl

/-- **The scheme is secure against chosen ciphertexts.** In each of the two games we lose `δ` for keys that are not
binding, a guess or a forgery for each of the `2s` queries, and `ε` for making the session key uniform. -/
theorem system_secure [LinearBits M] [Finite R] [Nonempty R] [Finite M] [Bits PK] [Faithful C]
    [DecidableEq C] [DecidableEq M] [DecidableEq Tag] (secure : E.Secure s' ε) (binding : E.Binding δ)
    (hs : 100 * (s + 1) * (len C + len (Session C M T) + 1) ≤ s') :
    E.system.Secure s (2 * (δ + 2 * s * (ε + 1 / 2 ^ Fintype.card T) + ε)) := by
  rintro σ _ A₁ A₂ ⟨h₁, q₁, hq₁, run₁⟩ ⟨h₂, q₂, hq₂, run₂⟩
  have room : 3 * (s * (4 * len (Session C M T) + 5)) + 10 * len (Session C M T) + 2 * len C + 1 ≤ s' := by nlinarith
  -- `run b` plays the game with the bit `b` from a view of the encapsulation.
  let run (b : Fin 2) (O : C → F2 × Session C M T) (x : PK × C × Session C M T) : F2 :=
    A₂ (opened O) (challenge A₁ b O x)
  let μ := unif (Ω × R)
  -- It is close to the real game.
  have near (b : Fin 2) : |E.system.accept A₁ A₂ b - μ.pr fun w => run b (E.view w.1 w.2).1 (E.view w.1 w.2).2 = 1| ≤
      δ + 2 * s * (ε + 1 / 2 ^ Fintype.card T) := by
    -- Three events are rare: a guessed authenticator, a forged one, and a key that is not binding.
    have guess := μ.pr_exists_le_card_mul_const fun j =>
      secure.pr_le ((oracleCirc_guessed (hq₁ j)).mono (by omega)) fun _ _ _ => pr_guessed
    have forge := μ.pr_exists_le_card_mul_const fun j =>
      secure.pr_le ((oracleCirc_forged (b := b) h₁ (hq₂ j)).mono room) fun _ _ _ => pr_forged
    have unbound := (pr_unif_fst (Ξ := R) _).trans_le binding
    rw [Fintype.card_fin] at guess forge
    have bad := (μ.pr_or_le _ _).trans (add_le_add unbound ((μ.pr_or_le _ _).trans (add_le_add guess forge)))
    refine ((Close.of_bad μ (f := fun _ => .pure _) (g := fun _ => .pure _) ?_).mono bad (· = 1)).trans_eq (by ring)
    -- If none occurs, then the first stage gets the same answers in both games,
    rintro ⟨ω, r⟩ good
    simp only [not_or] at good
    obtain ⟨binds, no₁, no₂⟩ := good
    have first : A₁ (E.system.dec ω) (E.key ω) = A₁ (opened (E.view ω r).1) (E.key ω) :=
      run₁ _ _ _ fun j => dec_eq_opened binds fun h => no₁ ⟨j, ite_eq_left h⟩
    simp only [show E.system.key = E.key from rfl, first]
    -- and so does the second.
    refine congrArg Law.pure (run₂ _ _ _ fun j => ?_)
    split_ifs with same
    · rw [same]
      simp [opened, view, system, wrap, unwrap]
    · exact dec_eq_opened binds fun h => no₂ ⟨j, ite_eq_left ⟨fun e => same (Prod.ext e (h ▸ congrArg _ e)), h⟩⟩
  -- The two runs are close to each other, since a uniform session key hides the message.
  have circ (b : Fin 2) : OracleCirc (run b) s' := (h₂.opened.comp (oracleCirc_challenge h₁)).mono (by omega)
  have hidden := secure.abs_pr_sub_le (circ 0) (circ 1) fun O pk c =>
    congrArg (·.pr fun z => A₂ (opened O) z = 1) (law_challenge 0 1)
  have := near 0
  have := near 1
  rw [abs_le] at *
  constructor <;> linarith

end Kem

end Pke.Cca
