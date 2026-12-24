import RigidMatrices.Universal.Simulation
import RigidMatrices.Universal.Words

/-!
# A transcript as a solution of a system

Every condition on a transcript is made of sums, products and look-ups of arrays of words, and of one multiplication of
stacks. So the existence of a transcript is expressed by a number of constraints that is polynomial in the word length.
-/

noncomputable section

namespace RigidMatrices

open Finset Words

/-- The top matrix of a stack is cut out by a mask. -/
theorem top_eq_iff {μ ν : ℕ} (X : Stack μ ν) (M : BitMatrix ν) :
    (∀ u v, X (0, u, v) = M u v) ↔ ∀ x, (X x && Stack.single (.of fun _ _ => true) x) = Stack.single M x :=
  ⟨fun h ⟨l, u, v⟩ => by have := h u v; by_cases l = 0 <;> simp_all [Stack.single],
    fun h u v => by simpa [Stack.single] using h (0, u, v)⟩

namespace Expressible

variable {Γ : Type} [Context Γ] {p : Γ → Layout} {w v m a : Γ → ℕ} {I X Y Z : Γ → ℕ → ℕ} (hp : Layout.Known p)
include hp

/-- A multiplication of stacks is one constraint. -/
theorem multiplies {a b : Γ → ℕ} (ha : Accessible a) (hb : Accessible b) (hZ : Addresses Z) :
    Expressible (fun γ => (p γ).language) w v fun γ y =>
      Stack.Multiplies (p γ).q (y (a γ)) (y (b γ)) (Stack.ofDigits fun i => y (Z γ i)) := by
  obtain ⟨_, _, _, _, _, _⟩ := hp
  refine .of_equation (fun γ s names =>
    ∃ i, (s i).left = names (a γ) ∧ (s i).right = names (b γ) ∧ ∀ t, (s i).digit t = names (Z γ t)) ?_ ?_ ?_
  · simp only [Layout.cost_eq]
    checkable
  · exact fun γ s names X ⟨i, same⟩ solves => by simpa only [same] using (solves i).product
  · exact fun γ y holds => ⟨.product _ _ _ holds, rfl, fun _ _ => id⟩

/-- The same for the low digits of three arrays of words. -/
theorem words_multiplies (hX : Addresses X) (hY : Addresses Y) (hZ : Addresses Z) :
    Expressible (fun γ => (p γ).language) w v fun γ y => Stack.Multiplies (p γ).q
      (fun x => (wordsAt (p γ).b y (X γ) x).testBit 0) (fun x => (wordsAt (p γ).b y (Y γ) x).testBit 0)
      fun x => wordsAt (p γ).b y (Z γ) x % 2 ^ ((p γ).ν + 1) := by
  refine (multiplies hp (a := (X · 0)) (b := (Y · 0)) (by checkable) (by checkable) hZ).congr fun γ y => ?_
  have wide : (p γ).ν + 1 ≤ (p γ).b := by have := (p γ).wide; omega
  simp only [words, testBit_binary (p γ).pos, binary_mod wide]
  simp only [binary_eq_sum, sum_range]
  rfl

/-- The segments of the input are read, and they hold correct products and the given matrices. -/
theorem tableLoaded {given : ∀ γ, Fin (a γ) → BitMatrix (p γ).ν} (hI : Addresses I) (hX : Addresses X)
    (hY : Addresses Y) (hm : Accessible m) (ha : Accessible a) (hgiven : Accessible given)
    (few : ∀ γ, a γ + 3 ≤ (p γ).b) (le : ∀ γ, m γ ≤ (p γ).μ) (room : ∀ γ, (a γ + 3) * 2 ^ m γ ≤ 2 ^ (p γ).μ) :
    Expressible (fun γ => (p γ).language) w v fun γ y => TableLoaded (p γ).q (m γ) (p γ).b (given γ)
      (wordsAt (p γ).b y (I γ)) (wordsAt (p γ).b y (X γ)) (wordsAt (p γ).b y (Y γ)) := by
  have ⟨_, _, _, _, μ_small, _⟩ := hp
  have := μ_small.of_le m le
  simp only [TableLoaded, exists_fit, exists_fits]
  refine .exists_array₂ (.and ?segments (.and ?products ?matrices))
  case segments =>
    refine .few_lt (by checkable) (.of_le few) ?_
    bitwise
    intro x
    rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ x.2.2.le).trans (room _))
  case products => apply words_multiplies hp <;> checkable
  case matrices =>
    simp only [words, testBit_binary (p _).pos, top_eq_iff]
    refine .few ha (.of_le fun γ => (Nat.le_add_right ..).trans (few γ)) ?_
    bitwise

/-- Each operation of a verifier is carried out at all positions at once. -/
theorem executes (op : WordOperation) {keys values : Γ → ℕ → ℕ → ℕ} (hI : Addresses I)
    (hkeys : ∀ j, Addresses (keys · j)) (hvalues : ∀ j, Addresses (values · j)) (hX : Addresses X) (hY : Addresses Y)
    (hZ : Addresses Z) :
    Expressible (fun γ => (p γ).language) w v fun γ y => Executes (wordsAt (p γ).b y (I γ))
      (fun j => wordsAt (p γ).b y (keys γ j)) (fun j => wordsAt (p γ).b y (values γ j))
      (wordsAt (p γ).b y (Z γ)) (wordsAt (p γ).b y (X γ)) (wordsAt (p γ).b y (Y γ)) op := by
  have order (γ : Γ) : 2 ^ (p γ).ν ≤ 2 ^ ((p γ).μ + 2 * (p γ).ν) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  cases op with
  | zero => exact words_const hp hZ .const fun _ => Nat.zero_le _
  | one => exact words_const hp hZ .const fun _ => Nat.two_pow_pos _
  | logOrder => exact words_const hp hZ hp.ν fun γ => Nat.lt_two_pow_self.le.trans (order γ)
  | order => exact words_const hp hZ (by checkable [hp.ν, hp.ν_small]) order
  | index => exact words_eq hp hZ hI
  | add => exact words_add hp hX hY hZ
  | mul => exact words_mul hp hX hY hZ
  | input => exact lookUp hp (hkeys 0) (hvalues 0) hX hZ
  | guess => exact lookUp hp (hkeys 1) (hvalues 1) hX hZ

/-- **The existence of a transcript can be expressed.** -/
theorem transcript {M : ∀ γ, BitMatrix (p γ).ν} {given : ∀ γ, Fin (a γ) → BitMatrix (p γ).ν} (hm : Accessible m)
    (ha : Accessible a) (hM : Accessible M) (hgiven : Accessible given) (few : ∀ γ, a γ + 3 ≤ (p γ).b)
    (room : ∀ γ, (a γ + 3) * 2 ^ m γ ≤ 2 ^ (p γ).μ) :
    Expressible (fun γ => (p γ).language) w v fun γ _ =>
      HasTranscript (p γ).q (p γ).μ (m γ) (p γ).b (described (M γ)) (given γ) := by
  have ⟨_, _, _, _, _, _⟩ := hp
  have le (γ : Γ) : m γ ≤ (p γ).μ :=
    (Nat.pow_le_pow_iff_right (by omega)).1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (room γ))
  simp only [HasTranscript, exists_fit, exists_fits]
  refine .exists_array <| .exists_array₂ <| .exists_array₂ <| .exists_array₂ <|
    .and ?index <| .and (by bitwise) <| .and (by bitwise) <| .and ?input ?operations
  case index => exact words_index hp (by checkable) (by checkable) fun γ => Nat.add_le_add_right (le γ) _
  case input => exact tableLoaded hp (by checkable) (by checkable) (by checkable) hm ha hgiven few le room
  case operations =>
    refine .finite fun op => ?_
    bitwise
    apply executes hp.weaken.weaken.weaken <;> checkable

end Expressible

end RigidMatrices
