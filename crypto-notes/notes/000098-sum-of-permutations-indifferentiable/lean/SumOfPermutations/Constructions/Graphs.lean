import SumOfPermutations.Graph
import SumOfPermutations.Definitions

/-! # The two graphs (Section 8.1) -/

noncomputable section
namespace SumOfPermutations

/-- Two copies of `G`. The edge from `(0, a)` to `(1, b)` has the color `a + b`. -/
def bipartite (G : Type) [AddGroup G] [Fintype G] : Graph where
  V := Fin 2 × G
  Z := G
  X := G
  Y := G
  inhabitedV := ⟨0, 0⟩
  inhabitedZ := ⟨0⟩
  inhabitedX := ⟨0⟩
  mate v z := if v.1 = 0 then (1, -v.2 + z) else (0, z + -v.2)
  mate_mate := by
    rintro ⟨i, a⟩ z
    fin_cases i <;> simp [add_assoc]
  mate_injective := by
    rintro ⟨i, a⟩ z z'
    fin_cases i <;> simp
  card_V := by simp
  t := 1
  kind := .inl ⟨rfl, fun v => v.1 = 0, by
    rintro ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> simp
    exacts [⟨a + b, by simp⟩, ⟨b + a, by simp⟩]⟩
  symmetry := law fun (γ : G) v => if v.1 = 0 then (0, v.2 + -γ) else (1, γ + v.2)
  symmetry_mate := by
    rintro _ h ⟨i, a⟩ z
    obtain ⟨γ, rfl⟩ := mem_support_law.1 h
    fin_cases i <;> simp [add_assoc]
  symmetry_edge := by
    have left (a b : G) : ((unif G).pr fun γ => a + -γ = b) = 1 / Fintype.card G :=
      pr_eq_of_unif (law_bijective (Finite.injective_iff_bijective.1 fun _ _ h => by simpa using h)) b
    have right (a b : G) : ((unif G).pr fun γ => γ + a = b) = 1 / Fintype.card G := pr_eq_of_unif (law_add_right a) b
    rintro ⟨i, a⟩ ⟨j, b⟩ z
    fin_cases i <;> fin_cases j <;> simp [left, right]
  value := id
  color := id
  color_value _ := rfl
  card_Y := (one_mul _).symm

/-- The strings of `m + 1` bits. The edge between `a` and `b` has the color `a ⊕ b`. -/
def complete (m : ℕ) : Graph where
  V := ZMod 2 × Bits m
  Z := {z : ZMod 2 × Bits m // z ≠ 0}
  X := Bits m
  Y := ZMod 2 × Bits m
  inhabitedV := ⟨0, 0⟩
  inhabitedZ := ⟨(1, 0), fun h => absurd (congrArg Prod.fst h) (by decide : (1 : ZMod 2) ≠ 0)⟩
  inhabitedX := ⟨0⟩
  mate v z := v + z.1
  mate_mate v z := by rw [add_assoc, ZModModule.add_self, add_zero]
  mate_injective v z z' h := Subtype.ext (add_left_cancel h)
  card_V := by simp
  t := 2
  kind := .inr ⟨rfl, fun u v => ⟨fun ⟨z, h⟩ same => z.2 (by simpa [same] using h),
    fun h => ⟨⟨u - v, sub_ne_zero.2 h⟩, by simp⟩⟩⟩
  symmetry := law fun (γ : ZMod 2 × Bits m) v => v + γ
  symmetry_mate _ h v z := by
    obtain ⟨γ, rfl⟩ := mem_support_law.1 h
    exact add_right_comm _ _ _
  symmetry_edge v u z := by
    rw [pr_law, Law.pr_or_of_disjoint _ fun γ h h' => z.2 (by simpa using (h.symm.trans h').symm),
      pr_eq_of_unif (law_add_left v), pr_eq_of_unif (law_add_left v), Fintype.card_prod, ZMod.card]
    push_cast
    ring
  value := Subtype.val
  color y := if h : y = 0 then ⟨(1, 0), fun h => absurd (congrArg Prod.fst h) (by decide : (1 : ZMod 2) ≠ 0)⟩ else ⟨y, h⟩
  color_value z := dite_eq_right z.2
  card_Y := by simp

end SumOfPermutations
