import MappingClasses.Curves.Orbits
import MappingClasses.Pieces.Curves
import MappingClasses.Pieces.Restrict

/-!
# Return maps

Some power of a class takes a given piece of an invariant system to itself. The type of the restriction, and which
curves have a finite orbit under it, do not depend on the power or on the lift. So we may use any return map where the
paper uses the first. If the first-return map is reducible, we can cut further (`isCurveSystem_extend`).
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T Y : Triangulation} {R S : Set (Perm Cusp)} {c : Cusp → Cusp} {f g g' γ β φ ψ δ : Perm Cusp}

namespace Triangulation

/-- `φ` is a lift of a positive power of the class `f`. -/
def LiftsPower (T : Triangulation) (f φ : Perm Cusp) : Prop := ∃ n : ℕ, 0 < n ∧ φ * (f ^ n)⁻¹ ∈ T.deck

theorem isReturnMap_iff : T.IsReturnMap f c g ↔ ∃ φ, T.LiftsPower f φ ∧ Induces c c φ g :=
  ⟨fun ⟨n, pos, δ, mem, i⟩ => ⟨_, ⟨n, pos, by simpa using mem⟩, i⟩,
    fun ⟨φ, ⟨n, pos, mem⟩, i⟩ => ⟨n, pos, _, mem, by simpa using i⟩⟩

theorem HasFiniteOrbit.exists_liftsPower (h : T.HasFiniteOrbit f γ) : ∃ φ, T.LiftsPower f φ ∧ φ * γ * φ⁻¹ = γ := by
  obtain ⟨-, n, pos, δ, mem, eq⟩ := h
  refine ⟨δ⁻¹ * f ^ n, ⟨n, pos, by simpa using mem⟩, ?_⟩
  simpa [mul_assoc] using congrArg (δ⁻¹ * · * δ) eq.symm

namespace LiftsPower

theorem isLift (h : T.LiftsPower f φ) (hf : IsLift T T f) : IsLift T T φ :=
  h.elim fun n ⟨_, mem⟩ => by simpa using (hf.pow n).deck_mul mem

theorem preserves (h : T.LiftsPower f φ) (hR : T.IsCurveSystem R) (invariant : Preserves f R) : Preserves φ R :=
  h.elim fun n ⟨_, mem⟩ => by simpa using (hR.preserves mem).mul (invariant.pow n)

theorem deck_mul (h : T.LiftsPower f φ) (hδ : δ ∈ T.deck) : T.LiftsPower f (δ * φ) :=
  h.imp fun _ ⟨pos, mem⟩ => ⟨pos, by simpa only [mul_assoc] using mul_mem hδ mem⟩

theorem pow (h : T.LiftsPower f φ) (hf : IsLift T T f) {k : ℕ} (hk : 0 < k) : T.LiftsPower f (φ ^ k) :=
  h.elim fun n ⟨pos, mem⟩ => ⟨n * k, Nat.mul_pos pos hk, pow_mul f n k ▸ (hf.pow n).pow_mul_inv_mem mem k⟩

/-- Two powers of a class have a common power. -/
theorem exists_common (h : T.LiftsPower f φ) (h' : T.LiftsPower f ψ) (hf : IsLift T T f) :
    ∃ a b : ℕ, 0 < a ∧ φ ^ a * (ψ ^ b)⁻¹ ∈ T.deck := by
  obtain ⟨⟨b, -, mem⟩, a, pos, mem'⟩ := And.intro h h'
  have := mul_mem ((hf.pow b).pow_mul_inv_mem mem a) (inv_mem ((hf.pow a).pow_mul_inv_mem mem' b))
  exact ⟨a, b, pos, by simpa [← pow_mul, mul_comm a b, mul_assoc] using this⟩

theorem hasFiniteOrbit_iff (h : T.LiftsPower f φ) (hf : IsLift T T f) :
    T.HasFiniteOrbit φ γ ↔ T.HasFiniteOrbit f γ := by
  have hφ := h.isLift hf
  obtain ⟨n, pos, mem⟩ := h
  have same : Conjugates T T 1 φ (f ^ n) := ⟨.one T, by simpa using mem⟩
  rw [← hasFiniteOrbit_pow hf pos]
  exact ⟨fun h => by simpa using h.conj hφ same, fun h => by simpa using h.conj (hf.pow n) same.symm⟩

end LiftsPower

namespace IsPiece

/-- A lift that keeps a boundary line of a region acts on the region. -/
theorem exists_induces_of_side {y : Cusp} (h : T.IsPiece R Y c) (hφ : IsLift T T φ) (hR : Preserves φ R)
    (side : c ⁻¹' {y} = leftOf γ) (fixed : φ * γ * φ⁻¹ = γ) : ∃ g, Induces c c φ g ∧ g y = y :=
  h.exists_induces_of_keeps hφ hR side fun x => by
    rw [← apply_mem_leftOf_conj (x := x) hφ.preservesOrder, fixed]

/-- Every piece of an invariant system has a return map, because each of its ends has a finite orbit. -/
theorem exists_isReturnMap (h : T.IsPiece R Y c) (hf : IsLift T T f) (hR : Preserves f R) :
    ∃ g, T.IsReturnMap f c g := by
  obtain ⟨x, cusp⟩ | ⟨γ, mem, side⟩ := h.fibre ⊤
  · obtain ⟨n, pos, -, δ, mem, fixed⟩ := hf.exists_pow_fixes x
    exact (h.exists_induces_of_keeps ((hf.pow n).deck_mul mem) ((h.system.preserves mem).mul (hR.pow n)) cusp
      fun _ => (δ * f ^ n).injective.eq_iff' fixed).imp fun g i => ⟨n, pos, δ, mem, i.1⟩
  · obtain ⟨φ, power, fixed⟩ := (h.system.hasFiniteOrbit hf hR mem).exists_liftsPower
    exact (h.exists_induces_of_side (power.isLift hf) (power.preserves h.system hR) side fixed).imp
      fun g i => isReturnMap_iff.2 ⟨φ, power, i.1⟩

theorem isLift_of_isReturnMap (h : T.IsPiece R Y c) (hf : IsLift T T f) (hg : T.IsReturnMap f c g) : IsLift Y Y g :=
  let ⟨n, _, _, mem, i⟩ := hg
  h.isLift h ((hf.pow n).deck_mul mem) i

/-- Curves of a piece that are the same in the surface are the same in the piece. -/
theorem sameCurve_iff {γ' β' : Perm Cusp} (h : T.IsPiece R Y c) (hγ : γ ∈ T.deck) (hγ' : γ' ∈ T.deck)
    (i : Induces c c γ β) (i' : Induces c c γ' β') (free : ∀ y, β y ≠ y) : Y.SameCurve β β' ↔ T.SameCurve γ γ' := by
  constructor
  · rintro ⟨g, mem, rfl⟩
    obtain ⟨δ, hδ, j⟩ := (h.mem_deck g).1 mem
    exact ⟨δ, hδ, (h.embed_eq ((IsLift.of_mem hδ).conj_mem hγ) (j.conj i)).symm.trans (h.embed_eq hγ' i')⟩
  · rintro ⟨δ, hδ, rfl⟩
    obtain ⟨g, j⟩ := h.exists_induces_of_conj hγ hδ i i' free
    exact ⟨g, h.mem_deck_of_induces hδ j, (j.conj i).unique h.surjective i'⟩

/-- A curve of a piece has a finite orbit under a return map exactly when it has one under the class. -/
theorem hasFiniteOrbit_iff (h : T.IsPiece R Y c) (hf : IsLift T T f) (hg : T.IsReturnMap f c g) (hγ : γ ∈ T.deck)
    (i : Induces c c γ β) (hβ : Y.IsCurve β) : Y.HasFiniteOrbit g β ↔ T.HasFiniteOrbit f γ := by
  obtain ⟨φ, power, j⟩ := isReturnMap_iff.1 hg
  rw [← power.hasFiniteOrbit_iff hf]
  exact (iff_of_true hβ ((h.isCurve_iff hγ i).1 hβ).1).and (exists_congr fun n => and_congr_right fun _ =>
    h.sameCurve_iff hγ (((power.isLift hf).pow n).conj_mem hγ) i ((j.pow n).conj i) hβ.apply_ne)

/-- If one return map of a piece is periodic, then all are. -/
theorem isPeriodic_congr (h : T.IsPiece R Y c) (hf : IsLift T T f) (hg : T.IsReturnMap f c g)
    (hg' : T.IsReturnMap f c g') : Y.IsPeriodic g ↔ Y.IsPeriodic g' := by
  have key {g g'} (hg : T.IsReturnMap f c g) (hg' : T.IsReturnMap f c g') : Y.IsPeriodic g → Y.IsPeriodic g' := by
    obtain ⟨⟨φ, power, i⟩, φ', power', i'⟩ := And.intro (isReturnMap_iff.1 hg) (isReturnMap_iff.1 hg')
    obtain ⟨a, b, pos, mem⟩ := power'.exists_common power hf
    refine fun ⟨n, hn, trivial⟩ => ⟨a * n, Nat.mul_pos pos hn, ?_⟩
    have := ((h.isLift_of_isReturnMap hf hg).pow b).pow_mul_inv_mem
      (h.mem_deck_of_induces mem ((i'.pow a).mul (i.pow b).inv)) n
    simpa [← pow_mul, mul_comm b n] using mul_mem this (pow_mem trivial b)
  exact ⟨key hg hg', key hg' hg⟩

/-- A piece is periodic exactly if some lift of a power of the class is the identity on its region. -/
theorem isPeriodic_iff (h : T.IsPiece R Y c) (hf : IsLift T T f) (hg : T.IsReturnMap f c g) :
    Y.IsPeriodic g ↔ T.IsReturnMap f c 1 := by
  refine ⟨fun ⟨n, pos, mem⟩ => ?_, fun one => (h.isPeriodic_congr hf one hg).1 ⟨1, one_pos, by simp⟩⟩
  obtain ⟨⟨φ, power, i⟩, δ, hδ, j⟩ := And.intro (isReturnMap_iff.1 hg) ((h.mem_deck _).1 mem)
  exact isReturnMap_iff.2 ⟨_, (power.pow hf pos).deck_mul (inv_mem hδ), by simpa using j.inv.mul (i.pow n)⟩

/-- If one return map of a piece is pseudo-Anosov, then all are. -/
theorem isPseudoAnosov_congr (h : T.IsPiece R Y c) (hf : IsLift T T f) (hg : T.IsReturnMap f c g)
    (hg' : T.IsReturnMap f c g') : Y.IsPseudoAnosov g ↔ Y.IsPseudoAnosov g' := by
  refine (h.isPeriodic_congr hf hg hg').not.and (forall_congr' fun β => not_congr ?_)
  by_cases hβ : Y.IsCurve β
  · obtain ⟨γ, hγ, i⟩ := (h.mem_deck β).1 hβ.mem
    rw [h.hasFiniteOrbit_iff hf hg hγ i hβ, h.hasFiniteOrbit_iff hf hg' hγ i hβ]
  · exact iff_of_false (hβ ·.1) (hβ ·.1)

/-- An invariant curve system of the first-return map of a piece can be carried around the orbit and added to `R`. -/
theorem isCurveSystem_extend (h : T.IsPiece R Y c) (hf : IsLift T T f) (hR : Preserves f R) {n : ℕ}
    (period : IsLeast {k | 0 < k ∧ ∃ δ ∈ T.deck, ∃ g, Induces c c (δ * f ^ k) g} n)
    (hg : ∃ δ ∈ T.deck, Induces c c (δ * f ^ n) g) (hS : Y.IsCurveSystem S) (invariant : Preserves g S)
    {R' : Set (Perm Cusp)}
    (hR' : R' = R ∪ {γ | ∃ β ∈ S, ∃ k < n, T.SameCurve (f ^ k * T.embed c β * (f ^ k)⁻¹) γ}) :
    T.IsCurveSystem R' ∧ Preserves f R' := by
  let O := {γ | ∃ β ∈ S, ∃ k < n, T.SameCurve (f ^ k * T.embed c β * (f ^ k)⁻¹) γ}
  obtain ⟨δ₀, hδ₀, hg⟩ := hg
  have mem {β} (hβ : β ∈ S) := h.embed_mem (hS.isCurve β hβ).mem
  have induces {β} (hβ : β ∈ S) := h.induces_embed (hS.isCurve β hβ).mem
  -- After a whole period, the curves are back in the piece.
  have back {β k γ} (hβ : β ∈ S) (same : T.SameCurve (f ^ k * T.embed c β * (f ^ k)⁻¹) γ) (j : ℕ) (sum : j + k = n) :
      T.SameCurve (T.embed c (g * β * g⁻¹)) (f ^ j * γ * (f ^ j)⁻¹) := by
    refine .trans ⟨δ₀⁻¹, inv_mem hδ₀, ?_⟩ (same.conj (hf.pow j))
    rw [h.embed_conj h ((hf.pow n).deck_mul hδ₀) hg (hS.isCurve β hβ).mem, ← sum]
    simp [pow_add, mul_assoc]
  have step : ∀ γ ∈ O, f * γ * f⁻¹ ∈ O := by
    rintro γ ⟨β, hβ, k, hk, same⟩
    by_cases last : 1 + k = n
    · exact ⟨_, (invariant β).2 hβ, 0, period.1.1, by simpa using back hβ same 1 last⟩
    · exact ⟨β, hβ, k + 1, by omega, by simpa [pow_succ', mul_assoc] using same.conj hf⟩
  have steps (j : ℕ) : ∀ γ ∈ O, f ^ j * γ * (f ^ j)⁻¹ ∈ O := fun γ hγ => by
    induction j with
    | zero => simpa using hγ
    | succ j ih => simpa [pow_succ', mul_assoc] using step _ ih
  -- Before that they lie in other pieces, so they cross no curve of this one.
  have apart {β} (hβ : β ∈ S) : ∀ γ ∈ O, ¬ Crosses (T.embed c β) γ := by
    rintro _ ⟨β', hβ', k, hk, δ, hδ, rfl⟩ cross
    obtain ⟨g', i⟩ := h.exists_induces_of_crosses_conj ((hf.pow k).deck_mul hδ) ((h.system.preserves hδ).mul (hR.pow k))
      (mem hβ) (mem hβ') (induces hβ) (induces hβ') (hS.isCurve β hβ).apply_ne (hS.isCurve β' hβ').apply_ne
      (by simpa [mul_assoc] using cross)
    obtain rfl : k = 0 := Nat.eq_zero_of_not_pos fun pos => hk.not_ge (period.2 ⟨pos, δ, hδ, g', i⟩)
    simp only [pow_zero, one_mul, mul_one, inv_one] at i cross
    have moved := hS.conj_mem β' hβ' g' (h.mem_deck_of_induces hδ i)
    exact hS.not_crosses β hβ _ moved ((h.crosses_iff (mem hβ) ((IsLift.of_mem hδ).conj_mem (mem hβ')) (induces hβ)
      (i.conj (induces hβ')) (hS.isCurve β hβ).apply_ne (hS.isCurve _ moved).apply_ne).1 cross)
  have conj : ∀ γ ∈ O, ∀ δ ∈ T.deck, δ * γ * δ⁻¹ ∈ O :=
    fun γ ⟨β, hβ, k, hk, same⟩ δ hδ => ⟨β, hβ, k, hk, same.trans ⟨δ, hδ, rfl⟩⟩
  -- Any crossing on a new curve can be carried into this piece, where we have just seen that there is none.
  have home : ∀ γ ∈ O, ∃ β ∈ S, ∃ j : ℕ, ∃ δ ∈ T.deck,
      ∀ γ', Crosses γ γ' → Crosses (T.embed c β) (δ * (f ^ j * γ' * (f ^ j)⁻¹) * δ⁻¹) := by
    rintro γ ⟨β, hβ, k, hk, same⟩
    obtain ⟨δ, hδ, eq⟩ := (back hβ same (n - k) (by omega)).symm
    exact ⟨_, (invariant β).2 hβ, n - k, δ, hδ, fun γ' cross =>
      eq ▸ (crosses_conj (preservesOrder_of_mem hδ)).2 ((crosses_conj (hf.pow _).preservesOrder).2 cross)⟩
  have system : T.IsCurveSystem (R ∪ O) := by
    refine h.system.union
      ⟨fun γ ⟨β, hβ, k, _, same⟩ => same.isCurve ((h.isCurve_embed (hS.isCurve β hβ)).1.conj (hf.pow k)),
      fun γ ⟨β, hβ, k, hk, same⟩ => ⟨_, hS.inv_mem β hβ, k, hk, ?_⟩, conj, fun γ hγ γ' hγ' cross => ?_⟩
        fun γ' hγ' γ hγ cross => ?_
    · simpa [h.embed_inv (hS.isCurve β hβ).mem, mul_assoc] using same.inv
    · obtain ⟨β, hβ, j, δ, hδ, move⟩ := home γ hγ
      exact apart hβ _ (conj _ (steps j γ' hγ') δ hδ) (move γ' cross)
    · obtain ⟨β, hβ, j, δ, hδ, move⟩ := home γ hγ
      exact h.not_crosses (mem hβ) (induces hβ) (h.system.conj_mem _ ((hR.pow j γ').2 hγ') δ hδ) (move γ' cross.symm)
  subst hR'
  exact ⟨system, system.preserves_of_mapsTo hf fun γ => .imp (hR γ).2 (step γ)⟩

end IsPiece

/-- The return maps of two regions over the same piece correspond. -/
theorem IsReturnMap.conj {c' : Cusp → Cusp} (hg : T.IsReturnMap f c g) (hf : IsLift T T f) (hδ : δ ∈ T.deck)
    (i : Induces c c' δ ψ) : T.IsReturnMap f c' (ψ * g * ψ⁻¹) :=
  let ⟨n, pos, δ', mem, j⟩ := hg
  ⟨n, pos, _, mul_mem (mul_mem hδ mem) ((hf.pow n).conj_mem (inv_mem hδ)), by simpa [mul_assoc] using i.conj j⟩

end Triangulation

/-- It is enough to test one return map of each listed piece. -/
theorem Cut.isReduction (C : Cut T R) (hf : IsLift T T f) (hR : Preserves f R)
    (types : ∀ i, ∃ g, T.IsReturnMap f (C.collapse i) g ∧ ((C.piece i).IsPeriodic g ∨ (C.piece i).IsPseudoAnosov g)) :
    T.IsReduction f R := by
  refine ⟨C.system, hR, fun Y c g h hg => ?_⟩
  obtain ⟨i, ψ, δ, hδ, j⟩ := C.exists_of_isPiece h
  obtain ⟨g', hg', type⟩ := types i
  have moved := hg.conj hf hδ j
  have lift := (C.isPiece i).isLift_of_isReturnMap hf moved
  have back := (Conjugates.of_isLift (h.isLift (C.isPiece i) (.of_mem hδ) j) g).symm
  rw [(C.isPiece i).isPeriodic_congr hf hg' moved, (C.isPiece i).isPseudoAnosov_congr hf hg' moved] at type
  exact type.imp (back.isPeriodic_iff lift).2 (·.conj lift back)

end MappingClasses
