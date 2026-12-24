import ChainMixing
/-! The alternating group on at least 2m points, m ≥ 5, satisfies Quasi with D = m. -/
namespace ShuffleMix
open Finset Equiv
open scoped RealInnerProductSpace

section Translation
variable {G : Type*} [Group G] [Fintype G]

/-- right translation of a function on G -/
noncomputable def rt (a : G) (g : EuclideanSpace ℝ G) : EuclideanSpace ℝ G :=
  WithLp.toLp 2 fun x => g (x * a)

omit [Fintype G] in
lemma rt_mul (a b : G) (g : EuclideanSpace ℝ G) : rt a (rt b g) = rt (a * b) g := by
  ext x; simp [rt, mul_assoc]
omit [Fintype G] in
lemma rt_one (g : EuclideanSpace ℝ G) : rt 1 g = g := by ext x; simp [rt]
omit [Fintype G] in
lemma rt_add (a : G) (g h : EuclideanSpace ℝ G) : rt a (g + h) = rt a g + rt a h := by
  ext x; simp [rt]
omit [Fintype G] in
lemma rt_sub (a : G) (g h : EuclideanSpace ℝ G) : rt a (g - h) = rt a g - rt a h := by
  ext x; simp [rt]
omit [Fintype G] in
lemma rt_smul (a : G) (c : ℝ) (g : EuclideanSpace ℝ G) : rt a (c • g) = c • rt a g := by
  ext x; simp [rt]
omit [Fintype G] in
lemma rt_ne_zero (a : G) {g : EuclideanSpace ℝ G} (h : g ≠ 0) : rt a g ≠ 0 := fun z => h <| by
  rw [← rt_one g, ← inv_mul_cancel a, ← rt_mul, z]; ext x; simp [rt]
lemma rt_inner (a : G) (g h : EuclideanSpace ℝ G) : ⟪rt a g, rt a h⟫ = ⟪g, h⟫ := by
  simp only [PiLp.inner_apply, rt]
  exact Equiv.sum_comp (Equiv.mulRight a) fun x => ⟪g x, h x⟫

/-- eigenvectors of one translation with opposite signs are orthogonal -/
lemma orth (a : G) {g h : EuclideanSpace ℝ G} {c d : ℝ} (hg : rt a g = c • g) (hh : rt a h = d • h)
    (cd : c * d = -1) : ⟪g, h⟫ = 0 := by
  have := rt_inner a g h
  rw [hg, hh, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, cd] at this
  linarith

omit [Fintype G] in
/-- commuting involutions have a common eigenvector in an invariant space, keeping a given sign -/
lemma common_eigen {ι : Type*} [DecidableEq ι] (W : Submodule ℝ (EuclideanSpace ℝ G))
    (hW : ∀ g ∈ W, ∀ a, rt a g ∈ W) (a : ι → G) (ha : ∀ i, a i * a i = 1)
    (hc : ∀ i j, a i * a j = a j * a i) (i1 : ι) (v0 : EuclideanSpace ℝ G) (m0 : v0 ∈ W) (n0 : v0 ≠ 0)
    (e0 : rt (a i1) v0 = (-1 : ℝ) • v0) (s : Finset ι) :
    ∃ v ∈ W, v ≠ 0 ∧ rt (a i1) v = (-1 : ℝ) • v ∧
      ∀ i ∈ s, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ rt (a i) v = c • v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v0, m0, n0, e0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨v, m, n, e, h⟩ := ih
    by_cases z : v + rt (a i) v = 0
    · refine ⟨v, m, n, e, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨-1, Or.inr rfl, by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_right z⟩
      · exact h j hj
    · have keep : ∀ j (c : ℝ), rt (a j) v = c • v →
          rt (a j) (v + rt (a i) v) = c • (v + rt (a i) v) := fun j c hj => by
        rw [rt_add, rt_mul, hc j i, ← rt_mul, hj, rt_smul, smul_add]
      refine ⟨v + rt (a i) v, W.add_mem m (hW v m _), z, keep _ _ e, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨1, Or.inl rfl, by rw [rt_add, rt_mul, ha, rt_one, one_smul, add_comm]⟩
      · obtain ⟨c, hc1, hc2⟩ := h j hj
        exact ⟨c, hc1, keep _ _ hc2⟩

/-- the elements that fix an invariant space pointwise form a normal subgroup -/
def fixer (W : Submodule ℝ (EuclideanSpace ℝ G)) : Subgroup G where
  carrier := {a | ∀ w ∈ W, rt a w = w}
  one_mem' := fun w _ => rt_one w
  mul_mem' := fun {a b} ha hb w hw => by rw [← rt_mul, hb w hw, ha w hw]
  inv_mem' := fun {a} ha w hw => by
    conv_lhs => rw [← ha w hw]
    rw [rt_mul, inv_mul_cancel, rt_one]

omit [Fintype G] in
lemma fixer_normal (W : Submodule ℝ (EuclideanSpace ℝ G)) (hW : ∀ g ∈ W, ∀ a, rt a g ∈ W) :
    (fixer W).Normal := ⟨fun a ha b w hw => by
  rw [← rt_mul, ← rt_mul, ha _ (hW w hw _), rt_mul, mul_inv_cancel, rt_one]⟩

lemma fixer_ne_top (W : Submodule ℝ (EuclideanSpace ℝ G)) (ne : W ≠ ⊥)
    (mean : ∀ g ∈ W, ∑ x, g x = 0) : fixer W ≠ ⊤ := fun top => ne <| by
  refine (Submodule.eq_bot_iff W).2 fun w hw => ?_
  have c : ∀ a, w a = w 1 := fun a => by
    have h : a ∈ fixer W := top ▸ Subgroup.mem_top a
    have := congrArg (fun g : EuclideanSpace ℝ G => g 1) (h w hw)
    simpa [rt] using this
  have s := mean w hw
  simp only [c, sum_const, card_univ, nsmul_eq_mul] at s
  have z : w 1 = 0 := (mul_eq_zero.1 s).resolve_left (cpos (G := G)).ne'
  ext x; rw [c, z]; rfl
end Translation

section Blocks
variable {α ι : Type*} [DecidableEq α] [Fintype α] [DecidableEq ι] [Fintype ι] (e : ι × Bool ↪ α)

/-- the transposition of the two points of block i -/
def flip (i : ι) : Perm α := swap (e (i, false)) (e (i, true))
/-- the even permutation that exchanges blocks a and b -/
def exch (a b : ι) : Perm α := swap (e (a, false)) (e (b, false)) * swap (e (a, true)) (e (b, true))

omit [Fintype α] [Fintype ι] in
lemma exch_apply (a b i : ι) (c : Bool) : exch e a b (e (i, c)) = e (swap a b i, c) := by
  cases c <;> by_cases h1 : i = a <;> by_cases h2 : i = b <;>
    simp_all [exch, swap_apply_def, e.injective.eq_iff]

omit [Fintype α] [Fintype ι] in
lemma exch_flip (a b i : ι) : exch e a b * flip e (swap a b i) = flip e i * exch e a b := by
  rw [flip, mul_swap_eq_swap_mul, exch_apply, exch_apply, swap_apply_self, flip]

omit [Fintype α] [DecidableEq ι] [Fintype ι] in
lemma flip_comm (i j : ι) : flip e i * flip e j = flip e j * flip e i := by
  by_cases h : i = j
  · rw [h]
  · rw [flip.eq_1 e j, mul_swap_eq_swap_mul, flip, swap_apply_of_ne_of_ne, swap_apply_of_ne_of_ne] <;>
      simp [e.injective.eq_iff, Ne.symm h]

omit [Fintype α] [DecidableEq ι] [Fintype ι] in
lemma flip_flip (i : ι) : flip e i * flip e i = 1 := swap_mul_self _ _

/-- the product of two flips, as an even permutation -/
def pair (i j : ι) : alternatingGroup α := ⟨flip e i * flip e j, by
  simp [Perm.mem_alternatingGroup, flip, Perm.sign_swap', e.injective.eq_iff]⟩
/-- the exchange of two blocks, as an even permutation -/
def exchA (a b : ι) : alternatingGroup α := ⟨exch e a b, by
  by_cases h : a = b <;> simp [Perm.mem_alternatingGroup, exch, Perm.sign_swap', e.injective.eq_iff, h]⟩

omit [DecidableEq ι] [Fintype ι] in
lemma pair_mul (z i j : ι) : pair e z i * pair e z j = pair e i j := Subtype.ext <| by
  change flip e z * flip e i * (flip e z * flip e j) = flip e i * flip e j
  rw [flip_comm e z i, mul_assoc, ← mul_assoc (flip e z), flip_flip, one_mul]

omit [Fintype ι] in
lemma pair_exch (a b i j : ι) :
    pair e i j * exchA e a b = exchA e a b * pair e (swap a b i) (swap a b j) := Subtype.ext <| by
  change flip e i * flip e j * exch e a b = exch e a b * (flip e (swap a b i) * flip e (swap a b j))
  rw [← mul_assoc, exch_flip, mul_assoc, mul_assoc, exch_flip]

omit [Fintype ι] in
/-- exchanging k, or l, with a fixed block of the other sign gives two different sign patterns -/
lemma flips_differ (ε : ι → ℝ) (sε : ∀ i, ε i = 1 ∨ ε i = -1) (i0 i1 : ι) (h10 : i1 ≠ i0)
    (ε0 : ε i0 = 1) (ε1 : ε i1 = -1) (p : ι → ι)
    (hp : ∀ k, p k = if k = i0 ∨ ε k = -1 then i0 else i1) {k l : ι} (kl : k ≠ l) :
    ∃ j, ε (swap (p k) k j) * ε (swap (p l) l j) = -1 := by
  have sq : ∀ i, ε i * ε i = 1 := fun i => by rcases sε i with h | h <;> rw [h] <;> norm_num
  have p0 : p i0 = i0 := by simp [hp]
  have p1 : p i1 = i0 := by simp [hp, ε1]
  have opp : ∀ q, q ≠ i0 → ε (p q) = - ε q := fun q hq => by
    rcases sε q with h | h
    · have : ¬ (q = i0 ∨ ε q = -1) := by rw [h]; norm_num [hq]
      rw [hp, if_neg this, ε1, h]
    · rw [hp, if_pos (Or.inr h), ε0, h]; norm_num
  have key : ∀ k l, k ≠ l → k ≠ i0 → k ≠ p l →
      ε (swap (p k) k k) * ε (swap (p l) l k) = -1 := fun k l kl k0 kp => by
    rw [swap_apply_right, swap_apply_of_ne_of_ne kp kl, opp k k0, neg_mul, sq]
  have two : ∀ q, p q = i0 ∨ p q = i1 := fun q => by rw [hp]; split_ifs <;> simp
  by_cases k0 : k = i0
  · subst k0
    exact ⟨l, by rw [mul_comm]; exact key l k kl.symm kl.symm (by rw [p0]; exact kl.symm)⟩
  by_cases kp : k = p l
  · have k1 : k = i1 := kp.trans ((two l).resolve_left fun h => k0 (kp.trans h))
    have l0 : l ≠ i0 := fun h => k0 (by rw [kp, h, p0])
    exact ⟨l, by rw [mul_comm]; exact key l k kl.symm l0 (by rw [k1, p1]; exact l0)⟩
  · exact ⟨k, key k l kl k0 kp⟩

include e in
theorem quasi_blocks (h5 : 5 ≤ Fintype.card ι) : Quasi (alternatingGroup α) (Fintype.card ι) := by
  intro W ne mean inv
  have hW : ∀ g ∈ W, ∀ a, rt a g ∈ W := inv
  have out : ∀ s : Finset ι, s.card ≤ 4 → ∃ i, i ∉ s := fun s hs => by
    by_contra h
    push Not at h
    have := Finset.eq_univ_iff_forall.2 h
    rw [this, card_univ] at hs; omega
  obtain ⟨i0, -⟩ := out ∅ (by simp)
  obtain ⟨i1, h1⟩ := out {i0} (by simp)
  have h10 : i1 ≠ i0 := by simpa using h1
  have cardα : 5 ≤ Nat.card α := by
    have := Fintype.card_le_of_embedding e
    simp only [Fintype.card_prod, Fintype.card_bool] at this
    rw [Nat.card_eq_fintype_card]; omega
  have simple := alternatingGroup.isSimpleGroup cardα
  have bot : fixer W = ⊥ :=
    ((fixer_normal W hW).eq_bot_or_eq_top).resolve_right (fixer_ne_top W ne mean)
  have moves : ∃ w ∈ W, rt (pair e i0 i1) w ≠ w := by
    by_contra h
    push Not at h
    have m : pair e i0 i1 ∈ fixer W := h
    rw [bot, Subgroup.mem_bot] at m
    have := congrArg (fun g : alternatingGroup α => (g : Perm α) (e (i1, false))) m
    simp [pair, flip, swap_apply_def, e.injective.eq_iff, h10] at this
  obtain ⟨w, hw, mv⟩ := moves
  have sq : ∀ i, pair e i0 i * pair e i0 i = 1 := fun i => by
    rw [pair_mul]; exact Subtype.ext (flip_flip e i)
  obtain ⟨v, hv, nv, e1, sg⟩ := common_eigen W hW (pair e i0) sq
    (fun i j => by rw [pair_mul, pair_mul]; exact Subtype.ext (flip_comm e i j)) i1
    (w - rt (pair e i0 i1) w) (W.sub_mem hw (hW w hw _)) (sub_ne_zero.2 mv.symm)
    (by rw [rt_sub, rt_mul, sq, rt_one, neg_one_smul, neg_sub]) univ
  choose! ε sε hε using sg
  have sε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => sε i (mem_univ i)
  have hε : ∀ i, rt (pair e i0 i) v = ε i • v := fun i => hε i (mem_univ i)
  have ε1 : ε i1 = -1 := smul_left_injective ℝ nv ((hε i1).symm.trans e1)
  have ε0 : ε i0 = 1 := smul_left_injective ℝ nv <| by
    have : pair e i0 i0 = 1 := Subtype.ext (flip_flip e i0)
    change ε i0 • v = (1 : ℝ) • v
    rw [← hε, this, rt_one, one_smul]
  have two : ∀ i j, rt (pair e i j) v = (ε i * ε j) • v := fun i j => by
    rw [← pair_mul e i0, ← rt_mul, hε, rt_smul, hε, smul_smul, mul_comm]
  -- exchange block k with a fixed block of the other sign
  let p : ι → ι := fun k => if k = i0 ∨ ε k = -1 then i0 else i1
  let u : ι → EuclideanSpace ℝ (alternatingGroup α) := fun k => rt (exchA e (p k) k) v
  have eig : ∀ k i j, rt (pair e i j) (u k) = (ε (swap (p k) k i) * ε (swap (p k) k j)) • u k :=
    fun k i j => by rw [rt_mul, pair_exch, ← rt_mul, two, rt_smul]
  have ort : Pairwise fun k l => ⟪u k, u l⟫ = 0 := by
    intro k l kl
    obtain ⟨i, hi⟩ := out {i0, i1, k, l} Finset.card_le_four
    simp only [mem_insert, mem_singleton, not_or] at hi
    obtain ⟨a0, a1, ak, al⟩ := hi
    have fix : ∀ q, i ≠ q → swap (p q) q i = i := fun q hq =>
      swap_apply_of_ne_of_ne (by simp only [p]; split_ifs <;> assumption) hq
    have ii : ε i * ε i = 1 := by rcases sε i with h | h <;> rw [h] <;> norm_num
    obtain ⟨j, hj⟩ := flips_differ ε sε i0 i1 h10 ε0 ε1 p (fun _ => rfl) kl
    refine orth (pair e i j) (eig k i j) (eig l i j) ?_
    rw [fix k ak, fix l al]
    linear_combination (ε (swap (p k) k j) * ε (swap (p l) l j)) * ii + hj
  have li : LinearIndependent ℝ u :=
    linearIndependent_of_ne_zero_of_inner_eq_zero (fun k => rt_ne_zero _ nv) ort
  have li' : LinearIndependent ℝ fun k => (⟨u k, hW v hv _⟩ : W) := LinearIndependent.of_comp W.subtype li
  exact_mod_cast li'.fintype_card_le_finrank
end Blocks

/-- For n ≥ 10, every nonzero invariant space of mean-zero real functions on A_n has dimension at least ⌊n/2⌋. -/
theorem quasi_alternating (n : ℕ) (hn : 10 ≤ n) : Quasi (alternatingGroup (Fin n)) ((n / 2 : ℕ) : ℝ) := by
  have e : Nonempty (Fin (n / 2) × Bool ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  simpa using quasi_blocks e.some (by simp; omega)
end ShuffleMix
#print axioms ShuffleMix.quasi_alternating
