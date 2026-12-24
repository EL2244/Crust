import EKEM.Efficiency.Ciphertexts
import EKEM.Scheme.Graph

/-! # Finding the candidates

Alice's equations become homogeneous if the numbers that Bob sent are multiplied by one more unknown `c`. -/

noncomputable section
namespace EKEM
open Complexity
set_option synthInstance.maxSize 2048

variable {α V W : Type} [Bits α] [AddCommGroup V] [Module F V] [Bits V] [Coordinates V]
  [AddCommGroup W] [Module F W] [Bits W] [Coordinates W] {s : ℕ}

omit [Bits W] [Coordinates W] in
/-- It is enough to be orthogonal to the generators. -/
theorem ker_generators (B : V →ₗ[F] W →ₗ[F] F) (C : Submodule F V) :
    LinearMap.ker (LinearMap.pi fun i => B (generators C i)) = C.orthogonalBilin B := by
  ext y
  rw [Submodule.mem_orthogonalBilin]
  refine funext_iff.trans ⟨fun (h : ∀ i, B (generators C i) y = 0) v hv => ?_, fun h i => h _ (generators_mem C i)⟩
  rw [← sum_generators hv]
  simp [h]

/-- The solutions `(c, K)` of the equations from the elements of `X` that `a` and `Y` match. -/
def solutions (X Y : Relation) (a : Block →ₗ[F] Block) : Submodule F (F × Message) :=
  Submodule.orthogonalBilin (M₁ := (Block × Block) × F × F) (M₂ := F × Message) (M := F)
    (.mk₂ F (fun u p => p.1 * (u.2.1 - u.2.2) - form u.1.2 (messageVector p.2)) (by intros; simp; ring)
      (by intros; simp; ring) (by intros; simp [isLinear_messageVector.map_add]; ring)
      (by intros; simp [isLinear_messageVector.map_smul]; ring))
    (X.comap (LinearMap.id.prodMap (.fst F F F)) ⊓ Y.comap ((LinearMap.id.prodMap a).prodMap (.snd F F F)))

theorem mem_solutions {X Y : Relation} {a : Block →ₗ[F] Block} {K : Message} : (1, K) ∈ solutions X Y a ↔
    ∀ y y' τ s, ((y, y'), τ) ∈ X → ((y, a y'), s) ∈ Y → τ - s = blockDot y' (messageVector K) := by
  simp only [solutions, Submodule.mem_orthogonalBilin, LinearMap.mk₂_apply, one_mul, sub_eq_zero]
  exact ⟨fun h y y' τ s hX hY => h ((y, y'), τ, s) ⟨hX, hY⟩, fun h u hu => h _ _ _ _ hu.1 hu.2⟩

theorem straight_solutions :
    Straight (fun p : (Relation × Relation) × (Block →ₗ[F] Block) => solutions p.1.1 p.1.2 p.2) (2 ^ 48) := by
  have input := Straight.free fun p : (Relation × Relation) × (Block →ₗ[F] Block) => p
  let u := unit (V := (Block × Block) × F × F)
  have second : Straight (fun a : Block →ₗ[F] Block => ((.id : Block →ₗ[F] Block).prodMap a).prodMap (.snd F F F)) _ :=
    .linearMap (((Straight.free fun a : Block →ₗ[F] Block => a).applyMany (.const fun i => (u i).1.2)).then_free
      fun v i => (((u i).1.1, v i), (u i).2.2))
  have matched := ((input.then_free (·.1.1)).comap (.const (LinearMap.id.prodMap (.fst F F F)))).inf
    ((input.then_free (·.1.2)).comap (second.comp (input.then_free (·.2))))
  suffices ∀ B : (Block × Block) × F × F →ₗ[F] F × Message →ₗ[F] F,
      Straight (Submodule.orthogonalBilin B) (2 ^ 40) from
    ((this _).comp matched).mono (by add_up)
  refine fun B => Straight.congr ?_ (ker_generators B)
  exact ((Straight.const ⊥).comap (.linearMap (f := fun C => LinearMap.pi fun i => B (generators C i))
    (((Straight.const (LinearMap.pi fun j => B.flip (unit j))).applyMany (Straight.free
      fun C : Submodule F ((Block × Block) × F × F) => C).generators).then_free
      fun M j i => M i j))).mono (by add_up)

/-- The pairs of equal blocks, with the number 0. -/
def equalBlocks : Relation := LinearMap.range (((.id : Block →ₗ[F] Block).prod .id).prod 0)

/-- Exchange the two blocks and negate the number. -/
def turnRound : (Block × Block) × F →ₗ[F] (Block × Block) × F :=
  ((LinearMap.snd F _ _).prod (.fst F _ _)).prodMap (-.id)

/-- The solutions of the equations from one quarter. -/
def quarterSolutions (S : Spaces) (a : Block →ₗ[F] Block) (j : Fin 4) : Submodule F (F × Message) :=
  solutions (if j < 2 then S.V else S.Vperp)
    (if j = 1 then S.Γ else if j = 3 then S.Γ.comap turnRound else equalBlocks) a

theorem mem_quarterSolutions {S : Spaces} {a : Block →ₗ[F] Block} {K : Message} (j : Fin 4) :
    (1, K) ∈ quarterSolutions S a j ↔ S.Solves a K j := by
  have same (X : Relation) : (1, K) ∈ solutions X equalBlocks a ↔
      ∀ y τ, ((a y, y), τ) ∈ X → τ = blockDot y (messageVector K) :=
    mem_solutions.trans ⟨fun h y τ hX => (sub_zero τ).symm.trans (h _ y τ 0 hX ⟨_, rfl⟩),
      by rintro h y y' τ s hX ⟨z, eq⟩; cases eq; exact (sub_zero τ).trans (h _ _ hX)⟩
  fin_cases j
  · exact same _
  · exact mem_solutions
  · exact same _
  · exact mem_solutions.trans (forall₃_congr fun y y' τ => neg_surjective.forall.trans (by simp [turnRound]))

theorem unique_solution {C : Submodule F (F × Message)} {K : Message} :
    (∀ K', (1, K') ∈ C ↔ K' = K) ↔ (1, K) ∈ C ∧ C.comap (.inr F _ _) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  refine ⟨fun h => ⟨(h K).2 rfl, fun D hD => ?_⟩, fun h K' => ⟨fun hK' => ?_, fun eq => eq ▸ h.1⟩⟩
  · simpa using (h (K + D)).1 (by simpa using C.add_mem ((h K).2 rfl) hD)
  · exact sub_eq_zero.1 (h.2 _ (by simpa using C.sub_mem hK' h.1))

/-- The candidate from the set of quarters with the bits `X`. -/
def Spaces.candidate (S : Spaces) (a : Block → Block) (X : ℕ) : Option Message :=
  solution fun K => ∀ K', (∀ j : Fin 4, X.testBit j → S.Solves a K' j) ↔ K' = K

theorem Straight.uniqueSolution {C : α → Submodule F (F × Message)} (hC : Straight C s) :
    Straight (fun x => EKEM.solution fun K => ∀ K', (1, K') ∈ C x ↔ K' = K) (s + 2 ^ 40) := hC.stage fun _ hC => by
  have K := hC.asMap.apply (.const 1)
  have test := ((hC.mem ((Straight.const 1).pair K)).and (hC.comap_inr.eq (.const ⊥))).congr
    fun _ => propext unique_solution.symm
  have found := K.solution (P := fun x K => ∀ K', (1, K') ∈ C x ↔ K' = K) test
    fun x K h => ((h _).1 (asMap_mem ((h K).2 rfl))).symm
  exact found.mono (by add_up)

theorem straight_quarterSolutions {S : α → Spaces} {a : α → Block →ₗ[F] Block}
    (input : Straight (fun x => ((((S x).V, (S x).Vperp), (S x).Γ), a x)) 0) (j : Fin 4) :
    Straight (fun x => quarterSolutions (S x) (a x) j) (2 ^ 48 + 2 ^ 46) := by
  have Γ := input.then_free (·.1.2)
  have first := input.then_free fun p => if j < 2 then p.1.1.1 else p.1.1.2
  have second := (Γ.pair (Γ.comap (.const turnRound))).then_free fun p => if j = 1 then p.1 else if j =
      3 then p.2 else equalBlocks
  have both := straight_solutions.comp ((first.pair second).pair (input.then_free (·.2)))
  dsimp only at both
  simp only [quarterSolutions]
  exact both.mono (by add_up)

theorem straight_candidates {S : α → Spaces} {a : α → Block →ₗ[F] Block}
    (h : Straight (fun x => ((((S x).V, (S x).Vperp), (S x).Γ), a x)) s) :
    Straight (fun x (X : Fin 16) => (S x).candidate (a x) X) (s + 2 ^ 55) := h.stage fun _ input => by
  refine (Straight.vector (t := 2 ^ 51) fun X : Fin 16 => ?_).mono (by omega)
  obtain ⟨chosen, each, mem⟩ : ∃ chosen : Fin 4 → α → Submodule F (F × Message),
    (∀ j, Straight (chosen j) (2 ^ 48 + 2 ^ 46)) ∧
      ∀ j x K, (1, K) ∈ chosen j x ↔ (X.val.testBit j → (S x).Solves (a x) K j) := by
    refine ⟨fun j x => if X.val.testBit j then quarterSolutions (S x) (a x) j else ⊤, fun j => ?_, fun j x K => ?_⟩
    · dsimp only
      split_ifs
      exacts [straight_quarterSolutions input j, (Straight.const ⊤).mono (Nat.zero_le _)]
    · by_cases h : X.val.testBit j <;> simp [h, mem_quarterSolutions]
  have found := (((each 0).inf (each 1)).inf ((each 2).inf (each 3))).uniqueSolution
  refine (found.congr fun x => congrArg solution (funext fun K =>
    propext (forall_congr' fun K' => iff_congr ?_ .rfl))).mono
    (by add_up)
  simp only [← mem]
  exact ⟨fun h j => by fin_cases j; exacts [h.1.1, h.1.2, h.2.1, h.2.2], fun h => ⟨⟨h 0, h 1⟩, h 2, h 3⟩⟩

end EKEM
