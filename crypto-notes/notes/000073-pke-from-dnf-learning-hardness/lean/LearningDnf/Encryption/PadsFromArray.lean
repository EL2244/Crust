import LearningDnf.ManyKeys.Defs
import ThreeXors.ExplicitGeneralTheorem

/-! # An array with two parts gives pads

The scheme hands us disjoint windows of coordinates, which move with the point x: a window D j for each block, and two
more, Z 0 and Z 1. We cut x into its part in Z 1, its parts in the D j, and the rest, and use these as the three indices
of the array. The two parts of the array then ignore the windows in just the way that the scheme asks for. -/

noncomputable section
namespace LearningDnf.Encryption
open Pke Finset
open Pke.BiasedNoise.Node (Free IsRule)
open Pke.LocalGenerators (TwoForm twoForm_mk)

/-! ## Cutting a point along moving windows -/

section
variable {n : ℕ} {L : Type} (window : L → V n → Finset (Fin n))

/-- The part of x in the window l. -/
def part (l : L) (x : V n) : V n := fun c => if c ∈ window l x then x c else 0

open Classical in
/-- What is left of x when its parts in all windows but l₀ are taken away. -/
def rest (l₀ : L) (x : V n) : V n := fun c => if ∃ l, l ≠ l₀ ∧ c ∈ window l x then 0 else x c

variable {window} {Γ : Finset (Fin n)} (rule : IsRule Γᶜ Γ window) {l l' : L} {x x' : V n}
include rule

/-- A change inside one window moves no window. -/
theorem window_eq (h : ∀ c ∉ window l x, x c = x' c) (l' : L) : window l' x = window l' x' :=
  rule.reads l' x x' fun c outside => h c fun inside => mem_compl.1 outside (rule.subset l x inside)

theorem free_part (ne : l ≠ l') : Free (window l) (part window l') := fun x x' h => funext fun c => by
  simp only [part, ← window_eq rule h]
  split_ifs with inside
  exacts [h c fun both => disjoint_left.1 (rule.disjoint x l l' ne) both inside, rfl]

theorem free_rest (ne : l ≠ l') : Free (window l) (rest window l') := fun x x' h => funext fun c => by
  classical
  simp only [rest, ← window_eq rule h]
  split_ifs with inside
  exacts [rfl, h c fun mem => inside ⟨l, ne, mem⟩]

/-- A point is determined by its parts. -/
theorem eq_of_parts (rests : rest window l' x = rest window l' x') (parts : ∀ l ≠ l', part window l x = part window l x') :
    x = x' := by
  classical
  have same (l : L) : window l x = window l x' := rule.reads l x x' fun c outside => by
    have no (y : V n) : ¬∃ l, l ≠ l' ∧ c ∈ window l y := fun ⟨l, _, inside⟩ => mem_compl.1 outside (rule.subset l y inside)
    simpa only [rest, ite_eq_right (no _)] using congrFun rests c
  funext c
  by_cases inside : ∃ l, l ≠ l' ∧ c ∈ window l x
  · obtain ⟨l, ne, mem⟩ := inside
    simpa only [part, ← same, ite_eq_left mem] using congrFun (parts l ne) c
  · simpa only [rest, ← same, ite_eq_right inside] using congrFun rests c
end

/-- The two families of windows together are one family. -/
theorem isRule_sum {n : ℕ} {L L' : Type} {G : Fin 4 → Finset (Fin n)} {D : L → V n → Finset (Fin n)}
    {Z : L' → V n → Finset (Fin n)} (apart : Pairwise fun a b => Disjoint (G a) (G b)) (hD : IsRule (G 0) (G 1) D)
    (hZ : IsRule (G 2) (G 3) Z) : IsRule (G 1 ∪ G 3)ᶜ (G 1 ∪ G 3) (Sum.elim D Z) := by
  have outside {a : Fin 4} (one : a ≠ 1) (three : a ≠ 3) {c} (h : c ∈ G a) : c ∈ (G 1 ∪ G 3)ᶜ :=
    mem_compl.2 fun mem => (mem_union.1 mem).elim (disjoint_left.1 (apart one) h) (disjoint_left.1 (apart three) h)
  have across (l l' x) : Disjoint (D l x) (Z l' x) := disjoint_left.2 fun c h h' =>
    disjoint_left.1 (apart (by decide : (1 : Fin 4) ≠ 3)) (hD.subset l x h) (hZ.subset l' x h')
  constructor
  · rintro (l | l) x x' h
    exacts [hD.reads l x x' fun c mem => h c (outside (by decide) (by decide) mem),
      hZ.reads l x x' fun c mem => h c (outside (by decide) (by decide) mem)]
  · rintro (l | l) x
    exacts [(hD.subset l x).trans subset_union_left, (hZ.subset l x).trans subset_union_right]
  · rintro x (l | l) (l' | l') ne
    exacts [hD.disjoint x l l' (by simpa using ne), across l l' x, (across l' l x).symm,
      hZ.disjoint x l l' (by simpa using ne)]

/-! ## The tables of the scheme -/

/-- An array gives a pseudorandom list of tables of the required form, if a block has room for the windows D j. -/
theorem forms_of_array {n T f A Λ L : ℕ} {I : Type} [Fintype I] {Γ G : Finset (Fin n)} {D : Fin T → V n → Finset (Fin n)}
    {Z : Fin 2 → V n → Finset (Fin n)} (rule : IsRule Γᶜ Γ (Sum.elim D Z)) (inside : ∀ j x, D j x ⊆ G) (room : #G ≤ f)
    (pos : 0 < T) (few : Fintype.card I ≤ 2 ^ n) (array : HasArray n T f (2 ^ A) (2 ^ Λ) L) {A' : ℕ} (le : A ≤ A') :
    ∃ (Ω : Coins) (F : Ω → I → V n → F2), Pseudorandom (2 ^ L) (1 / 2 ^ L) F ∧ ∀ ω i, TwoForm D Z Λ A' (F ω i) := by
  have : Nonempty (Fin T) := ⟨⟨0, pos⟩⟩
  obtain ⟨Ω, Θ, random, twoParts⟩ := array
  obtain ⟨name⟩ : Nonempty (I ↪ V n) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  obtain ⟨pack⟩ : Nonempty ((G → F2) ↪ V f) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.pow_le_pow_right two_pos room)
  let r : V n → V n := part (Sum.elim D Z) (.inr 1)
  let y (x : V n) (j : Fin T) : V f := pack fun c => part (Sum.elim D Z) (.inl j) x c
  let m (i : I) (x : V n) : V n × V n := (name i, rest (Sum.elim D Z) (.inr 0) x)
  have free_y {l j} (ne : l ≠ .inl j) : Free (Sum.elim D Z l) (y · j) := (free_part rule ne).comp fun v => pack fun c => v c
  have free_m {l} (i) (ne : l ≠ .inr 0) : Free (Sum.elim D Z l) (m i) := (free_rest rule ne).comp fun v => (name i, v)
  -- Different entries of the tables are different entries of the array.
  have distinct : Function.Injective fun p : I × V n => ((r p.2, y p.2), m p.1 p.2) := by
    rintro ⟨i, x⟩ ⟨i', x'⟩ h
    simp only [m, Prod.mk.injEq] at h
    refine Prod.ext (name.injective h.2.1) (eq_of_parts rule h.2.2 ?_)
    rintro (j | b) ne
    · funext c
      by_cases mem : c ∈ G
      · exact congrFun (pack.injective (congrFun h.1.2 j)) ⟨c, mem⟩
      · exact (ite_eq_right fun h => mem (inside j x h)).trans (ite_eq_right fun h => mem (inside j x' h)).symm
    · obtain rfl : b = 1 := by have : b ≠ 0 := fun h => ne (h ▸ rfl); omega
      exact h.1.1
  refine ⟨Ω, fun ω i x => Θ ω (r x) (y x) (m i x), (random.uncurry.uncurry.restrict distinct).curry, fun ω i => ?_⟩
  obtain ⟨E, W, cylinders⟩ := twoParts ω
  choose h ignores sum using fun r m => (cylinders r m).exists_eq
  refine twoForm_mk (Fintype.card_fin _).le ((Fintype.card_fin _).trans_le (Nat.pow_le_pow_right two_pos le))
    (fun ν j x => h (r x) (m i x) ν j (y x)) (fun ν x => E ν (r x) (y x)) (fun ν x => W ν (y x) (m i x))
    (fun ν j x x' e => ?_) (fun ν x x' e => ?_) (fun ν x x' e => ?_) (funext fun x => ?_)
  · -- A change inside D j changes only block j.
    have row : r x = r x' := free_part rule (l := .inl j) (by simp) x x' e
    beta_reduce
    rw [row, free_m (l := .inl j) i (by simp) x x' e]
    exact ignores _ _ ν j fun j' ne => free_y (l := .inl j) (Sum.inl_injective.ne (Ne.symm ne)) x x' e
  · -- A change inside Z 0 changes only m.
    exact congrArg₂ (E ν) (free_part rule (l := .inr 0) (by simp) x x' e)
      (funext fun j => free_y (l := .inr 0) (by simp) x x' e)
  · -- A change inside Z 1 changes only r.
    exact congrArg₂ (W ν) (funext fun j => free_y (l := .inr 1) (by simp) x x' e) (free_m (l := .inr 1) i (by simp) x x' e)
  · simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Finset.prod_apply, ← sum, add_add_cancel_right]

/-- Arrays for all block lengths give pads, if the numbers of their summands leave room in the scheme. -/
theorem pads_of_arrays {κ j z n T τ Λ L : ℕ} (room : Generic.Room κ j z n T τ Λ) (few : 8 * (2 ^ j * (2 ^ j * z)) ≤ n)
    (arrays : ∀ f, z ≤ f → f ≤ 2 * n → HasArray n T f (2 ^ (τ * f)) (2 ^ Λ) (L + 2 ^ j * z)) :
    Generic.Pads κ (2 ^ j) z n (2 ^ L) (Generic.inv L) := by
  have z_le : z ≤ 2 ^ j * z := Nat.le_mul_of_pos_left _ j.two_pow_pos
  have ωz_le : 2 ^ j * z ≤ 2 ^ j * (2 ^ j * z) := Nat.le_mul_of_pos_left _ j.two_pow_pos
  refine (GeneralProof.padsIff _ _ _ _ _ _ j.two_pow_pos room.2.2.1).2 <|
    (GeneralProof.formsSt GeneralProof.fitSt κ j z n τ Λ (2 ^ (L + 2 ^ j * z)) (1 / 2 ^ (L + 2 ^ j * z)) (Fin T)
      (by rwa [Fintype.card_fin]) fun G D Z apart hD hZ => ?_).mono (Nat.pow_le_pow_right two_pos (by omega)) (le_of_eq ?_)
  · have short : #(G 1) ≤ n := by simpa using card_le_univ (G 1)
    obtain ⟨Ω, F, h⟩ := forms_of_array (I := V (4 * (2 ^ j * (2 ^ j * z))) × V (4 * (2 ^ j * (2 ^ j * z))))
      (isRule_sum apart hD hZ) hD.subset (Nat.le_add_right _ z) room.2.2.2.2.1
      (by simpa [← pow_add] using Nat.pow_le_pow_right two_pos (by omega))
      (arrays (#(G 1) + z) (by omega) (by omega)) (Nat.mul_le_mul_left τ (Nat.add_le_add_left z_le _))
    exact ⟨Ω, inferInstance, inferInstance, F, h⟩
  · rw [GeneralProof.inv_cast, WeakPrfs.Lin.lv, pow_add]
    push_cast
    field_simp

end LearningDnf.Encryption
