import TestableCodes.Light.Matchings

/-!
# The group of lifts (Lemma 6.5, Step 2)

A lift of `h` moves the whole system of lists onto itself. It sends the list at `g` to the list at `h g`, and respects
the matchings along steps on the right. A lift is defined only where both lists exist, so the composition of two lifts
has a smaller domain than it should. By Step 1 it extends to a lift.

A lift is determined by what it does to any one list. So each identity between lifts can be checked at one point.
-/

noncomputable section

namespace TestableCodes.Matchings

variable {F S : Type} [Field F] [Group S] {ν : ℕ} {O O' : Set (G F ν)} {a a' b b' c g h : G F ν} {σ σ' : S}

/-! ## Lifts -/

/-- The set `O_h` on which the lifts of `h` are defined. -/
def domain (O : Set (G F ν)) (h : G F ν) : Set (G F ν) := O ∩ {g | h * g ∈ O}

theorem mem_domain : g ∈ domain O h ↔ g ∈ O ∧ h * g ∈ O := Iff.rfl

variable [Fintype F] (M : Matchings O S)

/-- A bijection `σ` from the list at `g` to the list at `h g`, carried over to `g'` and `h g'` by the matchings. This is
the right side of equation (6.1). -/
def transport (h g g' : G F ν) (σ : S) : S := M.π (h * g) (h * g') * σ * (M.π g g')⁻¹

/-- It makes these bijections into a covering of `O_h`, because `h` takes left `H`-cosets to left `H`-cosets. -/
theorem isCovering (h : G F ν) : IsCovering (domain O h) (M.transport h) where
  refl g hg σ := by simp [transport, M.π_self hg.1, M.π_self hg.2]
  trans {k a b c} ha hb hc coset_b coset_c σ := by
    have moved {b} (coset : b ∈ window (.left k) a) : h * b ∈ window (.left k) (h * a) := by
      obtain ⟨x, rfl⟩ := coset
      exact ⟨x, mul_assoc h a (heis k x)⟩
    have below := M.trans (t := .left k) ⟨ha.1, mem_window_self ..⟩ ⟨hb.1, coset_b⟩ ⟨hc.1, coset_c⟩
    have above := M.trans ⟨ha.2, mem_window_self ..⟩ ⟨hb.2, moved coset_b⟩ ⟨hc.2, moved coset_c⟩
    simp only [transport, ← below, ← above]
    group

include M in
theorem saturated_domain (h : G F ν) : Saturated (1 / 100) (domain O h) :=
  (M.saturated.inter (M.saturated.translate h)).mono (by norm_num)

/-- A **lift** of the element `base` is a section of this covering. Outside the domain we give it the value `1`. -/
@[ext] structure Lift where
  base : G F ν
  map : G F ν → S
  isSection : IsSection (domain O base) (M.transport base) map
  map_of_notMem : ∀ g ∉ domain O base, map g = 1

variable {M} {φ φ' : M.Lift}

/-- The lift **sends** the list at `a` to the list at `b`, by the bijection `σ`. -/
structure Lift.Sends (φ : M.Lift) (a b : G F ν) (σ : S) : Prop where
  source : a ∈ O
  target : b ∈ O
  base_mul : φ.base * a = b
  map_eq : φ.map a = σ

theorem Lift.sends (φ : M.Lift) (source : g ∈ O) (target : φ.base * g ∈ O) : φ.Sends g (φ.base * g) (φ.map g) :=
  ⟨source, target, rfl, rfl⟩

/-- **Equation (6.1).** -/
theorem Lift.Sends.eq_of_adjacent (sends : φ.Sends a b σ) (sends' : φ.Sends a' b' σ') (adjacent : Adjacent a a') :
    σ' = M.π b b' * σ * (M.π a a')⁻¹ := by
  obtain ⟨source, target, rfl, rfl⟩ := sends
  obtain ⟨source', target', rfl, rfl⟩ := sends'
  exact (φ.isSection ⟨source, target⟩ ⟨source', target'⟩ adjacent).symm

variable [Alphabet F] [NeZero ν]

theorem nonempty_domain (M : Matchings O S) (h : G F ν) : (domain O h).Nonempty := by
  obtain ⟨g, source, target, -⟩ := M.exists_mul_left_mem h 1 1
  exact ⟨g, source, target⟩

theorem Lift.exists_sends (φ : M.Lift) : ∃ a b σ, φ.Sends a b σ := by
  obtain ⟨g, source, target⟩ := M.nonempty_domain φ.base
  exact ⟨_, _, _, φ.sends source target⟩

/-- Some list can be followed through any three lifts, because any four left translates of `O` meet. -/
theorem Lift.exists_path (φ₁ φ₂ φ₃ : M.Lift) :
    ∃ a b c d σ₁ σ₂ σ₃, φ₁.Sends a b σ₁ ∧ φ₂.Sends b c σ₂ ∧ φ₃.Sends c d σ₃ := by
  obtain ⟨g, h₀, h₁, h₂, h₃⟩ := M.exists_mul_left_mem φ₁.base (φ₂.base * φ₁.base) (φ₃.base * φ₂.base * φ₁.base)
  simp only [mul_assoc] at h₂ h₃
  exact ⟨_, _, _, _, _, _, _, φ₁.sends h₀ h₁, φ₂.sends h₁ h₂, φ₃.sends h₂ h₃⟩

/-- **A lift is determined by what it does to one list.** -/
theorem Lift.Sends.unique (sends : φ.Sends a b σ) (sends' : φ'.Sends a b σ) : φ = φ' := by
  have base : φ'.base = φ.base := mul_right_cancel (sends'.base_mul.trans sends.base_mul.symm)
  have ha : a ∈ domain O φ.base := by rw [mem_domain, sends.base_mul]; exact ⟨sends.source, sends.target⟩
  refine Lift.ext base.symm (funext fun g => ?_)
  by_cases hg : g ∈ domain O φ.base
  · exact φ.isSection.eq_of_eq (base ▸ φ'.isSection) (M.saturated_domain _) ha (by rw [sends.map_eq, sends'.map_eq]) hg
  · rw [φ.map_of_notMem g hg, φ'.map_of_notMem g (base ▸ hg)]

variable [Finite S]

/-- By Step 1, a family that satisfies (6.1) on a nonempty saturated set extends to a lift. -/
theorem exists_lift_extending {f : G F ν → S} (hO' : Saturated (1 / 100) O') (subset : O' ⊆ domain O h)
    (nonempty : O'.Nonempty) (hf : IsSection O' (M.transport h) f) :
    ∃ φ : M.Lift, ∀ g ∈ O', φ.Sends g (h * g) (f g) := by
  classical
  obtain ⟨f', hf', agrees⟩ := (M.isCovering h).exists_extension (M.saturated_domain h) hO' subset nonempty hf
  let φ : M.Lift :=
    { base := h
      map g := if g ∈ domain O h then f' g else 1
      isSection g g' hg hg' := by simpa only [ite_eq_left hg, ite_eq_left hg'] using hf' hg hg'
      map_of_notMem _ outside := ite_eq_right outside }
  exact ⟨φ, fun g hg => ⟨(subset hg).1, (subset hg).2, rfl, (ite_eq_left (subset hg)).trans (agrees hg)⟩⟩

theorem exists_lift {f : G F ν → S} (hf : IsSection (domain O h) (M.transport h) f) :
    ∃ φ : M.Lift, ∀ g ∈ O, h * g ∈ O → φ.Sends g (h * g) (f g) := by
  simpa only [mem_domain, and_imp] using
    exists_lift_extending (M.saturated_domain h) subset_rfl (M.nonempty_domain h) hf

namespace Lift

/-! ## The lifts form a group -/

variable (M) in
theorem exists_one : ∃ ψ : M.Lift, ∀ g ∈ O, ψ.Sends g g 1 := by
  have identity : IsSection (domain O 1) (M.transport 1) 1 := fun _ _ _ _ _ => by simp [transport]
  obtain ⟨ψ, hψ⟩ := exists_lift identity
  exact ⟨ψ, fun g hg => by simpa [hg] using hψ g hg⟩

theorem exists_inv (φ : M.Lift) : ∃ ψ : M.Lift, ∀ {a b σ}, φ.Sends a b σ → ψ.Sends b a σ⁻¹ := by
  have back {g} (hg : g ∈ domain O φ.base⁻¹) : φ.Sends (φ.base⁻¹ * g) g (φ.map (φ.base⁻¹ * g)) :=
    ⟨hg.2, hg.1, mul_inv_cancel_left .., rfl⟩
  have inverse : IsSection (domain O φ.base⁻¹) (M.transport φ.base⁻¹) fun g => (φ.map (φ.base⁻¹ * g))⁻¹ := by
    intro g g' hg hg' adjacent
    simp only [transport, (back hg).eq_of_adjacent (back hg') (adjacent.mul_left _)]
    group
  obtain ⟨ψ, hψ⟩ := exists_lift inverse
  refine ⟨ψ, ?_⟩
  rintro g _ _ ⟨source, target, rfl, rfl⟩
  simpa [source] using hψ (φ.base * g) target

theorem exists_mul (φ' φ : M.Lift) :
    ∃ ψ : M.Lift, ∀ {a b c σ σ'}, φ'.Sends b c σ' → φ.Sends a b σ → ψ.Sends a c (σ' * σ) := by
  -- The composition is defined on the intersection `O'` of three translates of `O`.
  let O' := domain O (φ'.base * φ.base) ∩ {g | φ.base * g ∈ O}
  have saturated : Saturated (1 / 100) O' :=
    ((M.saturated.inter (M.saturated.translate _)).inter (M.saturated.translate _)).mono (by norm_num)
  have nonempty : O'.Nonempty := by
    obtain ⟨g, source, middle, target, -⟩ := M.exists_mul_left_mem φ.base (φ'.base * φ.base) 1
    exact ⟨g, ⟨source, target⟩, middle⟩
  have first {g} (hg : g ∈ O') : φ.Sends g (φ.base * g) (φ.map g) := φ.sends hg.1.1 hg.2
  have second {g} (hg : g ∈ O') : φ'.Sends (φ.base * g) (φ'.base * φ.base * g) (φ'.map (φ.base * g)) :=
    ⟨hg.2, hg.1.2, (mul_assoc ..).symm, rfl⟩
  have composition : IsSection O' (M.transport (φ'.base * φ.base)) fun g => φ'.map (φ.base * g) * φ.map g := by
    intro g g' hg hg' adjacent
    simp only [transport, (first hg).eq_of_adjacent (first hg') adjacent,
      (second hg).eq_of_adjacent (second hg') (adjacent.mul_left _)]
    group
  obtain ⟨ψ, hψ⟩ := exists_lift_extending saturated Set.inter_subset_left nonempty composition
  refine ⟨ψ, ?_⟩
  rintro g _ _ _ _ ⟨middle, target, rfl, rfl⟩ ⟨source, -, rfl, rfl⟩
  rw [← mul_assoc] at target ⊢
  exact hψ g ⟨⟨source, target⟩, middle⟩

instance : One M.Lift := ⟨(exists_one M).choose⟩

instance : Inv M.Lift := ⟨fun φ => (exists_inv φ).choose⟩

instance : Mul M.Lift := ⟨fun φ' φ => (exists_mul φ' φ).choose⟩

theorem sends_one (hg : g ∈ O) : (1 : M.Lift).Sends g g 1 := (exists_one M).choose_spec g hg

theorem Sends.inv (sends : φ.Sends a b σ) : φ⁻¹.Sends b a σ⁻¹ := (exists_inv φ).choose_spec sends

theorem Sends.mul (second : φ'.Sends b c σ') (first : φ.Sends a b σ) : (φ' * φ).Sends a c (σ' * σ) :=
  (exists_mul φ' φ).choose_spec second first

/-- The group `Γ`. -/
instance : Group M.Lift := by
  refine .ofLeftAxioms (fun φ₃ φ₂ φ₁ => ?_) (fun φ => ?_) fun φ => ?_
  · obtain ⟨_, _, _, _, _, _, _, first, second, third⟩ := exists_path φ₁ φ₂ φ₃
    exact ((third.mul second).mul first).unique (by rw [mul_assoc]; exact third.mul (second.mul first))
  · obtain ⟨_, _, _, sends⟩ := φ.exists_sends
    exact ((sends_one sends.target).mul sends).unique (by rwa [one_mul])
  · obtain ⟨_, _, _, sends⟩ := φ.exists_sends
    exact (sends.inv.mul sends).unique (by rw [inv_mul_cancel]; exact sends_one sends.source)

variable (M) in
/-- The homomorphism from `Γ` to `G`. -/
def proj : M.Lift →* G F ν := .mk' base fun φ₂ φ₁ => by
  obtain ⟨a, _, _, _, _, _, _, first, second, -⟩ := exists_path φ₁ φ₂ 1
  refine mul_right_cancel (b := a) ?_
  rw [(second.mul first).base_mul, mul_assoc, first.base_mul, second.base_mul]

/-! ## The lifts inherit the symmetries -/

theorem exists_smul (τ : Torus F) (φ : M.Lift) :
    ∃ ψ : M.Lift, ∀ {a b σ}, φ.Sends a b σ → ψ.Sends (τ • a) (τ • b) (M.sym τ b * σ * (M.sym τ a)⁻¹) := by
  let f (g : G F ν) := M.sym τ (φ.base * g) * φ.map g * (M.sym τ g)⁻¹
  have sends {g} (hg : τ • g ∈ domain O (τ • φ.base)) : φ.Sends g (φ.base * g) (φ.map g) := by
    rw [mem_domain, ← smul_mul'] at hg
    exact φ.sends (by simpa using M.smul_mem τ⁻¹ hg.1) (by simpa using M.smul_mem τ⁻¹ hg.2)
  have conjugate : IsSection (domain O (τ • φ.base)) (M.transport (τ • φ.base)) fun g => f (τ⁻¹ • g) := by
    refine (MulAction.surjective τ).forall₂.2 fun g g' hg hg' moved => ?_
    have adjacent : Adjacent g g' := by simpa using moved.smul τ⁻¹
    simp only [transport, f, inv_smul_smul, ← smul_mul', (sends hg).eq_of_adjacent (sends hg') adjacent,
      M.π_smul_of_adjacent τ (sends hg).source (sends hg').source adjacent,
      M.π_smul_of_adjacent τ (sends hg).target (sends hg').target (adjacent.mul_left _)]
    group
  obtain ⟨ψ, hψ⟩ := exists_lift conjugate
  refine ⟨ψ, ?_⟩
  rintro g _ _ ⟨source, target, rfl, rfl⟩
  specialize hψ (τ • g) (M.smul_mem τ source)
  rw [← smul_mul', inv_smul_smul] at hψ
  exact hψ (M.smul_mem τ target)

instance : SMul (Torus F) M.Lift := ⟨fun τ φ => (exists_smul τ φ).choose⟩

theorem Sends.smul (sends : φ.Sends a b σ) (τ : Torus F) :
    (τ • φ).Sends (τ • a) (τ • b) (M.sym τ b * σ * (M.sym τ a)⁻¹) :=
  (exists_smul τ φ).choose_spec sends

/-- The torus acts on `Γ` by automorphisms. -/
instance : MulDistribMulAction (Torus F) M.Lift where
  one_smul φ := by
    obtain ⟨_, _, _, sends⟩ := φ.exists_sends
    exact (sends.smul 1).unique (by simpa [M.sym_one sends.source, M.sym_one sends.target] using sends)
  mul_smul τ τ' φ := by
    obtain ⟨_, _, _, sends⟩ := φ.exists_sends
    refine (sends.smul (τ * τ')).unique ?_
    simpa [mul_smul, M.sym_mul τ τ' sends.source, M.sym_mul τ τ' sends.target, mul_assoc] using (sends.smul τ').smul τ
  smul_one τ := by
    obtain ⟨g, hg⟩ := M.nonempty
    exact ((sends_one hg).smul τ).unique (by simpa using sends_one (M.smul_mem τ hg))
  smul_mul τ φ₂ φ₁ := by
    obtain ⟨_, _, _, _, _, _, _, first, second, -⟩ := exists_path φ₁ φ₂ 1
    exact ((second.mul first).smul τ).unique (by simpa [mul_assoc] using (second.smul τ).mul (first.smul τ))

end Lift

end TestableCodes.Matchings
