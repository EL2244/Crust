import SubgroupMembership.OneRelator.DoubleCoset

/-!
# A square root removes the unknown exponent (Section 5.3)

For any subgroup `K` of the group of Burns, Karrass and Solitar, the subgroup of `E` that `K` and `s⁻¹ K s` generate
contains `g s⁻¹ g⁻¹ s` exactly if `g ∈ K⟨t⟩`. The proof is the paper's, with the cosets of `K` in place of the completed
network, so that it needs to know nothing about `K`.
-/

namespace SubgroupMembership.OneRelator

open Complexity
open MulOpposite (op)

/-- The drawing of `K` twice, with one `s`-arrow between the base points. -/
noncomputable def doubled (K : Subgroup BKS) : Subgroup E := K.map toE ⊔ (K.map toE).map (MulAut.conj s⁻¹).toMonoidHom

/-- The way round the ladder: out along `g`, across, back along the copy, and across again. -/
noncomputable def ladder (g : BKS) : E := toE g * s⁻¹ * (toE g)⁻¹ * s

variable {K : Subgroup BKS} {g : BKS} {Ω : Type}

/-- The rung slides along the orbit of `t`. -/
theorem ladder_mem (mem : g ∈ doubleCoset K) : ladder g ∈ doubled K := by
  obtain ⟨h, hK, j, rfl⟩ := mem
  have slides : Commute ((s ^ 2) ^ j) s⁻¹ := (((Commute.refl s).pow_left 2).zpow_left j).inv_right
  have : ladder (h * t ^ j) = toE h * (MulAut.conj s⁻¹) (toE h⁻¹) := by
    simp [ladder, toE_t, mul_assoc, slides.left_comm]
  exact this ▸ Subgroup.mul_mem_sup ⟨h, hK, rfl⟩ ⟨_, ⟨_, inv_mem hK, rfl⟩, rfl⟩

/-- An action, with a colouring `χ` that `t` preserves, gives an action of `E` on two pairs of copies. The element `s`
zigzags within a pair, and at the points of one colour it also jumps to the other pair. -/
theorem exists_zigzag (ρ : RightAction BKS Ω) (χ : Ω → Bool) (invariant : ∀ x, χ (act ρ x t) = χ x) :
    ∃ σ : RightAction E (Ω × Bool × Bool), (∀ x c g, act σ (x, c) (toE g) = (act ρ x g, c)) ∧
      ∀ x pair, act σ (x, pair, false) s = (x, pair ^^ χ x, true) := by
  have invariant' (x) : χ (act ρ x t⁻¹) = χ x := by simpa using (invariant (act ρ x t⁻¹)).symm
  let copies : RightAction BKS (Ω × Bool × Bool) :=
    .mk' (fun g => op ((ρ g).unop.prodCongr (.refl _))) fun g h => by rw [map_mul]; rfl
  let zigzag : Equiv.Perm (Ω × Bool × Bool) :=
    { toFun := fun (x, pair, side) => (bif side then act ρ x t else x, pair ^^ χ x, !side)
      invFun := fun (x, pair, side) => (bif side then x else act ρ x t⁻¹, pair ^^ χ x, !side)
      left_inv := by rintro ⟨x, pair, _ | _⟩ <;> simp [invariant]
      right_inv := by rintro ⟨x, pair, _ | _⟩ <;> simp [invariant'] }
  -- two jumps cancel
  have twice : ∀ u, zigzag (zigzag u) = (act ρ u.1 t, u.2) := by rintro ⟨x, pair, _ | _⟩ <;> simp [zigzag, invariant]
  obtain ⟨σ, extension, root⟩ := exists_extension copies (root := op zigzag)
    ((pow_two _).trans (congrArg op (Equiv.ext twice)))
  exact ⟨σ, fun x c g => by rw [← act_comp, extension]; rfl, fun x pair => by rw [act, root]; rfl⟩

/-- In particular every action extends, so `E` contains the group of Burns, Karrass and Solitar. -/
theorem toE_injective : Function.Injective toE := (injective_iff_map_eq_one _).2 fun g one => by
  obtain ⟨Ω, ρ, ω, free⟩ := exists_stabilizer_eq (⊥ : Subgroup BKS)
  obtain ⟨σ, along, -⟩ := exists_zigzag ρ (fun _ => false) fun _ => rfl
  rw [← Subgroup.mem_bot, ← free]
  simpa [one] using (along ω (false, false) g).symm

/-- Off the orbit, the way round the ladder ends in the wrong pair of copies. -/
theorem mem_of_ladder_mem (mem : ladder g ∈ doubled K) : g ∈ doubleCoset K := by
  classical
  obtain ⟨Ω, ρ, ω, rfl⟩ := exists_stabilizer_eq K
  obtain ⟨χ, orbit⟩ : ∃ χ : Ω → Bool, ∀ x, χ x = false ↔ ∃ j : ℤ, act ρ x (t ^ j) = ω :=
    ⟨fun x => !decide (∃ j : ℤ, act ρ x (t ^ j) = ω), by simp⟩
  have invariant (x) : χ (act ρ x t) = χ x := Bool.eq_iff_iff.2 <| by
    rw [← not_iff_not, Bool.not_eq_true, Bool.not_eq_true, orbit, orbit x, iff_comm, (add_left_surjective 1).exists]
    simp only [zpow_one_add, act_mul]
  have home : χ ω = false := (orbit ω).2 ⟨0, by simp⟩
  obtain ⟨σ, along, up⟩ := exists_zigzag ρ χ invariant
  have down (x pair) : act σ (x, pair, true) s⁻¹ = (x, pair ^^ χ x, false) := by simp [act_inv_eq_iff, up]
  have fixes : doubled (stabilizer ρ ω) ≤ stabilizer σ (ω, false, true) := by
    refine sup_le ?_ ?_
    · rintro _ ⟨k, hk, rfl⟩
      simp [along, mem_stabilizer.1 hk]
    · rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      simp [act_mul, along, up, down, mem_stabilizer.1 hk]
  have ends : act σ (ω, false, true) (ladder g) = (ω, χ (act ρ ω g), true) := by
    simp only [ladder, ← map_inv, act_mul, along, up, down, act_inv_act, home, Bool.false_xor, Bool.xor_false]
  obtain ⟨j, hj⟩ := (orbit (act ρ ω g)).1 (by simpa [ends] using fixes mem)
  exact ⟨g * t ^ j, act_mul.trans hj, -j, by simp⟩

theorem ladder_mem_iff : ladder g ∈ doubled K ↔ g ∈ doubleCoset K := ⟨mem_of_ladder_mem, ladder_mem⟩

/-- For every set that a program lists, starting from 0, there is a finitely generated subgroup of `E` that contains
`g s⁻¹ g⁻¹ s`, for `g = a ^ (2 ^ n - 1)`, exactly if `n` is in the set. -/
theorem exists_subgroup {x : ℕ → ℕ} (hx : Computable x) (inj : x.Injective) (first : x 0 = 0) :
    ∃ H : Subgroup E, H.FG ∧ ∀ n : ℕ, ladder (a ^ (2 ^ n - 1)) ∈ H ↔ n ∈ Set.range x :=
  let ⟨K, fg, mem_iff⟩ := exists_doubleCoset hx inj first
  ⟨doubled K, (fg_map fg _).sup (fg_map (fg_map fg _) _), fun n => ladder_mem_iff.trans (mem_iff n)⟩

open Nat.Partrec (Code) in
/-- The set may be that of the programs that halt. -/
theorem exists_subgroup_halting : ∃ H : Subgroup E, H.FG ∧
    ∀ n : ℕ, ladder (a ^ (2 ^ n - 1)) ∈ H ↔ ((Denumerable.ofNat Code n).eval 0).Dom := by
  have re : REPred fun n => ((Denumerable.ofNat Code n).eval 0).Dom :=
    Partrec.comp (ComputablePred.halting_problem_re 0) (Computable.ofNat Code)
  have hard : ¬ComputablePred fun n => ((Denumerable.ofNat Code n).eval 0).Dom := fun easy =>
    ComputablePred.halting_problem 0 (.computable_of_manyOneReducible ⟨Encodable.encode, .encode, by simp⟩ easy)
  have zero : ((Denumerable.ofNat Code 0).eval 0).Dom := by
    rw [show (0 : ℕ) = Encodable.encode Code.zero from rfl, Denumerable.ofNat_encode]; trivial
  obtain ⟨x, hx, inj, first, all⟩ := (rePred_iff_isEnumerable.1 re).exists_listing
    (fun fin => hard (computablePred_iff_isDecidable.2 (isDecidable_of_finite fin))) zero
  simpa only [all, Set.mem_ofPred_eq] using exists_subgroup hx.computable inj first

/-- **Theorem 1.1.** -/
theorem hasUndecidableSubgroup : HasUndecidableSubgroup E := by
  obtain ⟨x, hx, inj, first, hard⟩ := exists_undecidable_listing
  obtain ⟨H, fg, mem_iff⟩ := exists_subgroup hx.computable inj first
  let word (n : ℕ) : Word 2 :=
    .replicate (2 ^ n - 1) (0, true) ++ [(1, false)] ++ .replicate (2 ^ n - 1) (0, false) ++ [(1, true)]
  refine ⟨H, fg, .of_reduction hard PresentedGroup.of word (by unfold word; computable) fun n => ?_⟩
  rw [← mem_iff]
  simp [word, ladder, toE_a, s, mul_assoc]

end SubgroupMembership.OneRelator
