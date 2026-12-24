import AnyHardCode.Codes.RandomCopy
import Shared.Cryptography.Efficient
import Shared.Cryptography.Spaces

/-! # The definitions mean what they should

No theorem of the paper depends on this file. It answers questions that a reader of `Definitions` may have. The folder of the
same name shows that `Hard` and `WeaklyHard` can hold, and tests the definitions for the results with advice. -/

noncomputable section
namespace AnyHardCode.Examples
open Complexity Cryptography LinearCode

/-! ## Codes -/

section
variable {F : Type} [Field F] {n : ℕ} {x x' : Mat F n}

/-- The masked copies of a code are the codes that are monomially equivalent to it in the usual sense. -/
theorem copy_iff_equivalent : (∃ h, Unmasks x x' h) ↔ MonomialEquivalent (ofGenerator x) (ofGenerator x') := by
  rw [exists_unmasks_iff]
  constructor
  · rintro ⟨g, eq⟩
    exact ⟨g.perm.symm, fun j => g.scale (g.perm.symm j), fun _ => Units.ne_zero _,
      fun v => eq ▸ (Mask.onWords_mem_smul (g := g) (v := v)).symm⟩
  · rintro ⟨σ, a, nonzero, mem⟩
    obtain ⟨g, acts⟩ : ∃ g : Mask F n, ∀ v, (fun i => a i * v (σ i)) = g.onWords v :=
      ⟨⟨σ.symm, fun i => .mk0 _ (nonzero (σ.symm i))⟩, fun v => funext fun i => by simp [Mask.onWords_apply]⟩
    exact ⟨g, Submodule.ext fun v => by rw [Mask.mem_smul, mem, acts, ← Mask.onWords_mul, mul_inv_cancel, Mask.onWords_one]⟩

/-- Every outcome of `randomCopy x` is a masked copy of `x`. -/
theorem randomCopy_is_copy [Fintype F] (mem : x' ∈ (randomCopy x).support) : ∃ h, Unmasks x x' h :=
  exists_unmasks_of_mem_randomCopy mem

/-- Hardness is not automatic: a circuit with no gates solves the zero code. -/
theorem zero_not_hard [Bits F] : ¬Hard (0 : Mat F n) 0 := fun hard => by
  have solves : Solves (0 : Mat F n) fun _ => .pure (1 : Mask F n).toMatrix := by
    rintro x' ⟨h, -, eq⟩
    have : Unmasks 0 x' (1 : Mask F n).toMatrix := ⟨isMask_iff.2 ⟨1, rfl⟩, by rwa [zero_mul] at eq ⊢⟩
    exact le_trans (by norm_num : (2 / 3 : ℝ) ≤ 1) (ite_eq_left this).ge
  simpa using hard _ 0 ⟨0, le_rfl, _, (IsProj.const (1 : Mask F n).toMatrix).hasCirc, fun _ => (law_const _).symm⟩ solves

end

/-- There is a procedure for graph isomorphism, so the main theorem is not about an empty set of them. -/
theorem isoFinder_exists : Nonempty IsoFinder :=
  ⟨fun G H => Classical.epsilon (G.IsIso H), fun _ _ => Classical.epsilon_spec⟩

/-- Circuits for it exist too, so all that `Babai` adds is the bound on their size. -/
theorem isoCircuit_exists (v : ℕ) : ∃ size, IsoCircuit v size := by
  classical
  have : Faithful (ColoredGraph v) :=
    ⟨fun G H same => enc_injective (congrArg enc (Faithful.inj (a₁ := G.tables) (a₂ := H.tables) same) :)⟩
  have : Fintype (ColoredGraph v) := @Fintype.ofFinite _ (.of_injective _ Faithful.inj)
  exact isoFinder_exists.elim fun iso => ⟨_, iso, HasCirc.table _⟩

/-! ## A protocol that is not secure -/

/-- Alice tosses a coin and announces it. -/
def announce : BitAgreement where
  secretA := law fun c : F2 => [decide (c = 1)]
  secretB := .pure []
  messages := 1
  sayA a _ := a
  sayB _ _ := []
  keyA a _ := if a = [true] then 1 else 0
  keyB _ t := if t = [[true]] then 1 else 0

theorem announce_transcript (a b : Word) : announce.transcript a b = [a] := rfl

/-- It is a uniform protocol. -/
theorem announce_isUniform : IsUniform fun _ : ℕ => announce where
  secretA := samplable_iff.2 (PSample.law (X := fun _ => F2) (f := fun _ c => [decide (c = 1)]) (.const F2) (by ptime))
  secretB := samplable_iff.2 (PSample.pure (.const []))
  messages := (PTime.const 1).polyTime
  sayA := efficient_iff.2 PTime.var.fst
  sayB := efficient_iff.2 (PTime.const [])
  keyA := efficient_iff.2 (by dsimp only [Function.uncurry, announce]; ptime)
  keyB := efficient_iff.2 (by dsimp only [Function.uncurry, announce]; ptime)
  short := ⟨3, fun n a ha b _ => by
    obtain ⟨c, rfl⟩ := mem_support_law.1 ha
    have short (b : Bool) : codeLength [[b]] ≤ 2 ^ 3 := by
      cases b
      exacts [(by decide : 5 ≤ 2 ^ 3), (by decide : 7 ≤ 2 ^ 3)]
    rw [announce_transcript]
    exact_mod_cast (short _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (codeLength_pos n) 1) 3)⟩

/-- The parties always agree. -/
theorem announce_error : announce.error = 0 := by
  simp only [Protocol.error, announce_transcript]
  simp [announce, Law.pr]

/-- The transcript is not hidden from the eavesdropper: she reads the key from one wire. -/
theorem announce_broken : Broken announce 1 (1 / 2) := by
  refine ⟨le_rfl, by norm_num, fun t => .pure (firstBits 3 (encode t) 2), ⟨3, fun v => .pure (v 2),
    ⟨0, Nat.zero_le 1, fun p => p.1 2, ((IsProj.apply 2).comp IsProj.id.fst).hasCirc, fun v => (law_const (v 2)).symm⟩,
    fun _ => rfl⟩, ?_⟩
  have right (b : Bool) : (Law.pure (firstBits 3 (encode [[b]]) 2)).pr (· = announce.keyB [] [[b]]) = 1 :=
    ite_eq_left (by cases b <;> rfl)
  show 1 / 2 ≤ ((unif F2).ex fun c =>
    (Law.pure (firstBits 3 (encode [[decide (c = 1)]]) 2)).pr (· = announce.keyB [] [[decide (c = 1)]])) - 1 / 2
  simp only [right, Law.ex_const]
  norm_num

end AnyHardCode.Examples
