import Mathlib
import Foundations.Math.Counting
import Foundations.Math.F2
import Foundations.Extra

/-! There is a coded caching scheme in which each user holds at most a fraction `1/a` of the digits
(`exists_caching`). Its transmissions split the unit vector of a point into shares (`sum_share`). The shares that
depend on few digits of the point span a space of small dimension (`finrank_stored_le`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open Finset

/-- A function depending only on the coordinates in `T` takes at most `card X ^ #T` values. -/
theorem card_image_le_pow_of_congr {Δ X Y : Type} [Fintype Δ] [DecidableEq Δ] [Fintype X]
    [DecidableEq Y] (f : (Δ → X) → Y) (T : Finset Δ) (h : ∀ y y', (∀ d ∈ T, y d = y' d) → f y = f y') :
    #(univ.image f) ≤ Fintype.card X ^ #T := by
  simpa using card_image_le_of_factors univ (fun y (d : T) => y d) fun y _ y' _ e =>
    h y y' fun d hd => congrFun e ⟨d, hd⟩

/-- A coded caching scheme, where `P` are the users, `Δ` the digits and `M` the transmissions. -/
structure Caching (P Δ M : Type) where
  /-- The set of digits that a user holds. -/
  held : P → Finset Δ
  /-- The set of users that a transmission serves. -/
  users : M → Finset P
  /-- The digit delivered to a user by a transmission. -/
  digit : M → P → Δ
  /-- The transmission delivering a given digit to a given user. -/
  carrier : P → Δ → M
  mem_users : ∀ p d, d ∉ held p → p ∈ users (carrier p d)
  digit_carrier : ∀ p d, d ∉ held p → digit (carrier p d) p = d
  digit_mem : ∀ m, ∀ p ∈ users m, ∀ p' ∈ users m, p' ≠ p → digit m p' ∈ held p

namespace Caching

variable {P Δ Δ' M : Type}

/-- The scheme obtained by relabelling the digits along the bijection `e`. -/
def rename (K : Caching P Δ M) (e : Δ ≃ Δ') : Caching P Δ' M where
  held p := (K.held p).map e.toEmbedding
  users := K.users
  digit m p := e (K.digit m p)
  carrier p d := K.carrier p (e.symm d)
  mem_users p d h := K.mem_users p _ (by simpa using h)
  digit_carrier p d h := by rw [K.digit_carrier p _ (by simpa using h), e.apply_symm_apply]
  digit_mem m p hp p' hp' h := by simpa using K.digit_mem m p hp p' hp' h

section Product

variable (P) [Fintype P] [DecidableEq P] {A : Type} [Fintype A] [DecidableEq A] (a₀ : A) (V : Type) [Fintype V]

/-- The product scheme. A digit is a pair of a map `P → A` and a position; it is held by the users that the
map sends to `a₀`. The transmission `(m, t, i)` serves the users sent to `a₀` by `m`, and delivers to `p`
the digit whose map is `m` with the value at `p` replaced by `t`. -/
def product : Caching P ((P → A) × V) ((P → A) × A × V) where
  held p := {d | d.1 p = a₀}
  users m := {p | m.1 p = a₀}
  digit m p := (Function.update m.1 p m.2.1, m.2.2)
  carrier p d := (Function.update d.1 p a₀, d.1 p, d.2)
  mem_users p d _ := by simp
  digit_carrier p d _ := by simp
  digit_mem m p hp p' _ h := by simpa [Function.update_of_ne h.symm] using hp

/-- A user of the product scheme holds at most a fraction `1 / card A` of the digits. -/
theorem card_held_product (p : P) :
    Fintype.card A * #((product P a₀ V).held p) ≤ Fintype.card ((P → A) × V) := by
  rw [← card_univ, ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun x => (Function.update x.2.1 p x.1, x.2.2)) (fun _ _ => by simp) ?_
  rintro ⟨t, d, i⟩ h ⟨t', d', i'⟩ h' heq
  simp only [product, coe_product, coe_univ, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_univ,
    Set.mem_ofPred_eq] at h h'
  obtain ⟨hd, rfl⟩ := Prod.mk.inj heq
  have ht : t = t' := by simpa using congrFun hd p
  have : d = d' := by
    funext r
    by_cases hr : r = p
    · rw [hr, h, h']
    · simpa [Function.update_of_ne hr] using congrFun hd r
  rw [ht, this]

end Product

/-- There is a caching scheme with `a ^ card P * v` digits and `a` times that number of transmissions, in
which at most a fraction `1 / a` of the digits is open for each user. -/
theorem exists_caching (P : Type) [Fintype P] {a : ℕ} (ha : 0 < a) (v : ℕ) :
    ∃ (M : Type) (_ : Fintype M) (K : Caching P (Fin (a ^ Fintype.card P * v)) M),
      Fintype.card M = a * (a ^ Fintype.card P * v) ∧ ∀ p, a * #(K.held p) ≤ a ^ Fintype.card P * v := by
  classical
  have hc : Fintype.card ((P → Fin a) × Fin v) = a ^ Fintype.card P * v := by simp
  refine ⟨_, inferInstance, (product P (⟨0, ha⟩ : Fin a) (Fin v)).rename (Fintype.equivFinOfCardEq hc), ?_, fun p => ?_⟩
  · simp [mul_left_comm]
  · simpa [rename] using card_held_product P (⟨0, ha⟩ : Fin a) (Fin v) p

section Shares

variable (K : Caching P Δ M) {S X : Type} [Fintype S] [DecidableEq S] [DecidableEq X] [DecidableEq Δ]

/-- The matrices that the transmissions carry, given the point `y` and the words `w`. -/
def matrix (y : Δ → X) (w : P → Δ → S) (m : M) (o : S) : X → F2 :=
  ∑ p ∈ K.users m, if w p (K.digit m p) = o then Pi.single (y (K.digit m p)) 1 else 0

/-- For matrices `c`, the summands into which the sharing of `p` splits the unit vector of `y d`. -/
def factor (y : Δ → X) (c : M → S → X → F2) (p : P) (d : Δ) : Option S → X → F2
  | none => if d ∈ K.held p then Pi.single (y d) 1 else Pi.single (y d) 1 + ∑ o, c (K.carrier p d) o
  | some o => if d ∈ K.held p then 0 else c (K.carrier p d) o

omit [DecidableEq S] in
theorem sum_factor (y : Δ → X) (c : M → S → X → F2) (p : P) (d : Δ) :
    ∑ o, K.factor y c p d o = Pi.single (y d) 1 := by
  rw [Fintype.sum_option]
  by_cases h : d ∈ K.held p
  · simp [factor, h]
  · funext x
    simp [factor, h, add_assoc, CharTwo.add_self_eq_zero]

omit [Fintype S] [DecidableEq Δ] in
/-- A row of the matrix delivering `d` to `p` is the summand of `p` plus those of the remaining users. -/
theorem matrix_carrier [DecidableEq P] (y : Δ → X) (w : P → Δ → S) {p : P} {d : Δ} (h : d ∉ K.held p) (o : S) :
    K.matrix y w (K.carrier p d) o = (if w p d = o then Pi.single (y d) 1 else 0) +
      ∑ p' ∈ (K.users (K.carrier p d)).erase p,
        if w p' (K.digit (K.carrier p d) p') = o then Pi.single (y (K.digit (K.carrier p d) p')) 1 else 0 := by
  rw [matrix, ← add_sum_erase _ _ (K.mem_users p d h), K.digit_carrier p d h]

/-- With the true matrices, every summand other than the row of the symbol of `p` depends only on the open
digits of `y`. -/
theorem factor_congr {y y' : Δ → X} (w : P → Δ → S) (p : P) (d : Δ) (o : Option S)
    (hheld : ∀ d' ∈ K.held p, y d' = y' d') (hd : o = some (w p d) → y d = y' d) :
    K.factor y (K.matrix y w) p d o = K.factor y' (K.matrix y' w) p d o := by
  classical
  by_cases h : d ∈ K.held p
  · cases o <;> simp [factor, h, hheld d h]
  have hrest : ∀ o, (∑ p' ∈ (K.users (K.carrier p d)).erase p,
      if w p' (K.digit (K.carrier p d) p') = o then Pi.single (y (K.digit (K.carrier p d) p')) 1 else 0 : X → F2) =
      ∑ p' ∈ (K.users (K.carrier p d)).erase p,
      if w p' (K.digit (K.carrier p d) p') = o then Pi.single (y' (K.digit (K.carrier p d) p')) 1 else 0 :=
    fun o => sum_congr rfl fun p' hp' => by
      rw [hheld _ (K.digit_mem _ p (K.mem_users p d h) p' (mem_of_mem_erase hp') (ne_of_mem_erase hp'))]
  cases o with
  | none =>
    funext x
    simp only [factor, h, ite_false, K.matrix_carrier _ w h, hrest, sum_add_distrib, sum_ite_eq, mem_univ, ite_true,
      Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero]
  | some o =>
    simp only [factor, h, ite_false, K.matrix_carrier _ w h, hrest]
    by_cases ho : w p d = o
    · rw [hd (by rw [ho])]
    · simp [ho]

variable [Fintype Δ]

/-- The shares of the unit vector of `y`: pick one summand per digit and take the tensor product. -/
def share (y : Δ → X) (c : M → S → X → F2) (p : P) (ω : Δ → Option S) (x : Δ → X) : F2 :=
  ∏ d, K.factor y c p d (ω d) (x d)

omit [DecidableEq S] in
theorem sum_share (y : Δ → X) (c : M → S → X → F2) (p : P) : ∑ ω, K.share y c p ω = Pi.single y 1 := by
  funext x
  have h : ∀ d, ∑ o, K.factor y c p d o (x d) = if x d = y d then 1 else 0 := fun d => by
    rw [← Finset.sum_apply, sum_factor, Pi.single_apply]
  simp only [Finset.sum_apply, share]
  rw [← Fintype.prod_sum fun d o => K.factor y c p d o (x d)]
  simp only [h, Fintype.prod_boole, Pi.single_apply, funext_iff]

/-- The digits open for `p`, together with those where `ω` and the word of `p` agree. -/
def reads (w : P → Δ → S) (p : P) (ω : Δ → Option S) : Finset Δ :=
  K.held p ∪ ({d | ω d = some (w p d)} : Finset Δ)

/-- With the true matrices, a share depends on `y` only through the open digits and the digits where `ω`
and the word of `p` agree. -/
theorem share_congr {y y' : Δ → X} (w : P → Δ → S) (p : P) (ω : Δ → Option S)
    (h : ∀ d ∈ K.reads w p ω, y d = y' d) :
    K.share y (K.matrix y w) p ω = K.share y' (K.matrix y' w) p ω := by
  funext x
  refine prod_congr rfl fun d _ => ?_
  rw [K.factor_congr w p d (ω d) (fun d' hd' => h d' (mem_union_left _ hd')) fun hd => h d (by simp [reads, hd])]

/-- The space spanned by the shares for the true matrices, over the indices satisfying `good`. -/
def stored (w : P → Δ → S) (good : P → (Δ → Option S) → Prop) : Submodule F2 ((Δ → X) → F2) :=
  Submodule.span F2 {f | ∃ y p ω, good p ω ∧ f = K.share y (K.matrix y w) p ω}

/-- The stored space has dimension bounded by the number of its distinct generators. -/
theorem finrank_stored_le [Fintype P] [Fintype X] [Nonempty X] (w : P → Δ → S) (good : P → (Δ → Option S) → Prop)
    {B : ℕ} (hB : ∀ p ω, good p ω → Fintype.card X ^ #(K.reads w p ω) ≤ B) :
    Module.finrank F2 (K.stored (X := X) w good) ≤ Fintype.card P * (Fintype.card S + 1) ^ Fintype.card Δ * B := by
  classical
  let G : Finset ((Δ → X) → F2) := ({i | good i.1 i.2} : Finset (P × (Δ → Option S))).biUnion fun i =>
    univ.image fun y => K.share y (K.matrix y w) i.1 i.2
  have hG : K.stored (X := X) w good = Submodule.span F2 (G : Set ((Δ → X) → F2)) := by
    rw [stored]
    congr 1
    ext f
    simp only [G, coe_biUnion, coe_filter, coe_image, coe_univ, Set.image_univ, Set.mem_iUnion, Set.mem_range,
      Set.mem_ofPred_eq, mem_univ, true_and]
    exact ⟨fun ⟨y, p, ω, h, hf⟩ => ⟨(p, ω), h, y, hf.symm⟩, fun ⟨i, h, y, hf⟩ => ⟨y, i.1, i.2, h, hf.symm⟩⟩
  rw [hG]
  refine (finrank_span_finset_le_card G).trans ((card_biUnion_le_card_mul _ _ B fun i hi => ?_).trans ?_)
  · exact (card_image_le_pow_of_congr _ _ fun y y' => K.share_congr w i.1 i.2).trans
      (hB _ _ (mem_filter.1 hi).2)
  · refine Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq ?_)
    simp

end Shares

end Caching

end Pke.NormalForm
