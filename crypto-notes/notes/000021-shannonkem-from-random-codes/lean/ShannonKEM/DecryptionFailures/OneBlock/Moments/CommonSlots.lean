import ShannonKEM.DecryptionFailures.OneBlock.Moments.TwoCodewords
import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.OneMoreError
/-! This file bounds the first two moments of the number of pairs of symbols in one inner block that
have a wrong (nonzero) first symbol and a distance below a threshold, by grouping the pairs
according to the components in which they select the same slot as the correct (zero) pair or as each
other. The theorem `first_le` bounds the expected number of such pairs, counted only when the weight
of the noise satisfies a given condition. The theorem `second_le` bounds the corresponding
expectation `m2` for two distinct such pairs and a given weight of the noise, when the block has at
least three components and `h + u ≤ 2 * b`, so that two distinct pairs select the same slot in at
most one component. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon ReedSolomon.Low
variable {Ω C : Type} {l b G h u : ℕ} {ψ : ℕ → ℚ} {w : Ω → ℕ} {σ : Fin G → Num h u → Symbol b}
attribute [local irreducible] avg cn K
/-- Four numbers of components determine all other counts of how two choices of slots agree with 0
and with each other. -/
theorem tally : ∀ {G : ℕ} (α β : Fin G → Symbol b), (fun j e c a => ((cn fun i => α i ≠ 0 ∧ β i ≠ 0) + j + e + a = G ∧ (cn fun i => α i ≠ 0 ∧ β i ≠ α i) + e + c + a = G ∧
    (cn fun i => β i ≠ 0 ∧ β i ≠ α i) + j + e + c = G) ∧ (cn fun i => α i = 0) = e + a ∧ (cn fun i => β i = 0) = e + j ∧ (cn fun i => β i = α i) = e + c ∧ (cn fun i => β i = 0 ∨ β i = α i) = e + j + c)
    (cn fun i => α i ≠ 0 ∧ β i = 0) (cn fun i => α i = 0 ∧ β i = 0) (cn fun i => α i ≠ 0 ∧ β i = α i) (cn fun i => α i = 0 ∧ β i ≠ 0)
  | 0, _, _ => by simp only [cn_nil, and_self]
  | G + 1, α, β => by
    have := tally (fun i : Fin G => α i.succ) fun i => β i.succ
    have k : (α 0 = 0 → (β 0 = 0 ↔ β 0 = α 0)) ∧ (β 0 = 0 → β 0 = α 0 → α 0 = 0) := by grind
    simp only [cn_succ (n := G), ne_eq] at this ⊢
    generalize (α 0 = 0) = p, (β 0 = 0) = q, (β 0 = α 0) = r at k ⊢
    by_cases x : p <;> by_cases y : q <;> by_cases z : r <;> simp [x, y, z] at k ⊢ <;> omega
theorem kinds {x y z : C} {E B X : Prop} (a : x ≠ z ∧ y = x ↔ X) (b : x ≠ z ∧ y = z ↔ B) (c : x = z ∧ y = z ↔ E) : (E ∨ B ∨ X ↔ y = z ∨ y = x) ∧ (E ∨ B ∨ X → y = if X then x else z) := by grind
/-- Grouping a sum by a set of fewer than `k` components, chosen among `N`. -/
theorem grpk [Fintype C] {f : C → ℚ} {S : C → Prop} (k : ℕ) (V : Fin G → Prop) (A : C → Fin G → Prop) (φ : ℕ → ℚ) {N : ℕ} (v : cn V = N) (hk : k ≤ N + 1) (s : ∀ c, S c → cn (A c) < k ∧ ∀ i, A c i → V i)
    (q : ∀ B : Fin G → Prop, cn B < k → (cn fun i => V i ∧ ¬ B i) = N - cn B → (∑ c, ind (S c ∧ ∀ i, A c i ↔ B i) * f c) ≤ φ (cn B)) : (∑ c, ind (S c) * f c) ≤ ∑ j ∈ Finset.range k, (Nat.choose N j : ℕ) * φ j := by
  refine Rat.le_trans (grp (φ := fun j => if j < k then φ j else 0) V A v (fun c x => (s c x).2) fun B e => ?_) (le_of_eq ?_)
  · split
    · exact q B ‹_› e
    · exact le_of_eq (Fintype.sum_eq_zero _ fun c => by rw [ind_neg fun x => ‹¬ _› (cn_congr x.2 ▸ (s c x.1).1), Rat.zero_mul])
  · obtain ⟨r, e⟩ := Nat.le.dest hk
    rw [bs, ← e, Finset.sum_range_add, sum_range_congr (g := fun _ => 0) r fun j _ => by rw [ite_eq_right (by omega), Rat.mul_zero], sum_range_const, Rat.mul_zero, Rat.add_zero]
    exact sum_range_congr _ fun j x => by rw [ite_eq_left x]
theorem rs2 (N : ℕ) (φ : ℕ → ℚ) : ∑ j ∈ Finset.range 2, (Nat.choose N j : ℕ) * φ j = φ 0 + N * φ 1 := by
  have := Nat.choose_succ_right_eq N 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, show Nat.choose N 1 = N by simpa [Nat.choose_zero_right] using this]; grind
variable (m : Mds σ)
include m
/-- A bound on the number of nonzero inner messages that select slot 0 in all the components `Z`. -/
theorem nz (Z : Fin G → Prop) : (cn fun r => r ≠ (0, 0) ∧ ∀ c, Z c → σ c r = 0) ≤ 2 ^ (h + u - b * cn Z) - 1 := by
  have a := m.few Z
  have := NoiseLaw.cn_pos (p := fun r => r = (0, 0) ∧ ∀ c, Z c → σ c r = 0) ⟨rfl, fun c _ => by have := m.add c (0, 0) (0, 0); rwa [ZModModule.add_self, ZModModule.add_self, ZModModule.add_self] at this⟩
  rw [cn_split _ (· = (0, 0))] at a
  exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left this _) (Nat.add_comm .. ▸ a))
/-- A nonzero inner message of at most `k b` bits selects slot 0 in fewer than `k` components. -/
theorem under {k : ℕ} (q : h + u ≤ k * b) {r} (x : r ≠ (0, 0)) : (cn fun c => σ c r = 0) < k := Nat.lt_of_not_le fun e => by
  have := Nat.le_trans (NoiseLaw.cn_pos ⟨x, fun _ y => y⟩) (nz m fun c => σ c r = 0)
  rw [Nat.sub_eq_zero_of_le (Nat.le_trans q (Nat.mul_comm .. ▸ Nat.mul_le_mul_left b e))] at this; omega
/-- A bound on the number of inner messages that select given slots in the components `Z`. -/
theorem fixd (Z : Fin G → Prop) (ρ : Fin G → Symbol b) : (cn fun r => ∀ c, Z c → σ c r = ρ c) ≤ 2 ^ (h + u - b * cn Z) := by
  refine Nat.le_trans ?_ (m.few Z)
  by_cases x : ∃ r, ∀ c, Z c → σ c r = ρ c
  · obtain ⟨r, x⟩ := x
    exact Low.cn_inj (fun s => (r.1 + s.1, r.2 + s.2)) (fun _ _ q => Prod.ext (add_left_cancel (congrArg Prod.fst q)) (add_left_cancel (congrArg Prod.snd q))) fun s y c v => by rw [m.add, x c v, y c v, ZModModule.add_self]
  · exact Low.cn_inj id (fun _ _ w => w) fun c y => absurd ⟨c, y⟩ x
/-- A bound on the number of pairs of inner messages, if the first is nonzero and selects slot 0 in
`a` components, and the first determines the slots of the second in `c` components. -/
theorem prs {S : C → Prop} [Fintype C] (f : C → Num h u × Num h u) (inj : ∀ a b, f a = f b → a = b) (Z Z' X : Fin G → Prop) {a c : ℕ}
    (q : ∀ p, S p → (cn Z = a ∧ cn Z' = c) ∧ ((f p).1 ≠ (0, 0) ∧ ∀ i, Z i → σ i (f p).1 = 0) ∧ ∀ i, Z' i → σ i (f p).2 = if X i then σ i (f p).1 else 0) :
    cn S ≤ (2 ^ (h + u - b * a) - 1) * 2 ^ (h + u - b * c) := by
  by_cases x : ∃ p, S p
  · obtain ⟨p, x⟩ := x
    obtain ⟨rfl, rfl⟩ := (q p x).1
    refine Nat.le_trans (Low.cn_inj (q := fun p => (p.1 ≠ (0, 0) ∧ ∀ i, Z i → σ i p.1 = 0) ∧ ∀ i, Z' i → σ i p.2 = if X i then σ i p.1 else 0) f inj fun p s => (q p s).2) (Rat.natCast_le_natCast.1 ?_)
    rw [cn_eq, Fintype.sum_prod_type, Rat.natCast_mul]
    refine Rat.le_trans (Finset.sum_le_sum (g := fun p => ind (p ≠ (0, 0) ∧ ∀ i, Z i → σ i p = 0) * (2 ^ (h + u - b * cn Z') : ℕ)) fun p _ => ?_) ?_
    · rw [Fintype.sum_congr _ _ fun _ => ind_and ..]; dsimp only; rw [← Finset.mul_sum, ← cn_eq]
      exact mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (fixd m Z' _)) (ind_nonneg _)
    · rw [← Finset.sum_mul, ← cn_eq]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (nz m Z)) Rat.natCast_nonneg
  · exact Rat.natCast_le_natCast.1 (by rw [cn_eq, Fintype.sum_eq_zero _ fun p => ind_neg fun s => x ⟨p, s⟩]; exact Rat.natCast_nonneg)
variable [Fintype Ω] [Nonempty Ω] (P : Point l w ψ)
include P
omit m in
/-- The bound `K` for two choices of slots, in terms of four numbers of components. -/
theorem both (α β : Fin G → Symbol b) {φ : ℕ → ℕ → ℕ → ℚ} (z : ∀ i j k, 0 ≤ φ i j k) {j e c a : ℕ} (q : (cn fun i => α i ≠ 0 ∧ β i = 0) = j ∧ (cn fun i => α i = 0 ∧ β i = 0) = e ∧
    (cn fun i => α i ≠ 0 ∧ β i = α i) = c ∧ (cn fun i => α i = 0 ∧ β i ≠ 0) = a) :
    (avg fun ξ : Cols Ω G b l => φ (wt l w ξ) (∑ i, cw (w (ξ.1 i)) (ξ.2 i) (α i)) (∑ i, cw (w (ξ.1 i)) (ξ.2 i) (β i))) ≤ K l ψ j e c a (G - e - j - a) (G - e - a - c) (G - e - j - c) φ := by
  have t := (tally α β).1
  refine Rat.le_trans (le_of_eq ?_) (gen P α β φ _ _ _ _ _ _ _ z q.1 q.2.1 q.2.2.1 q.2.2.2 (by omega) (by omega) (by omega))
  rw [avg_prod, avg_zip]; rfl
omit m in
/-- The bound for a single choice of slots, which is slot 0 in `e` components. -/
theorem alone (α : Fin G → Symbol b) {χ : ℕ → ℕ → ℚ} (z : ∀ i j, 0 ≤ χ i j) {e : ℕ} (q : (cn fun i => α i = 0) = e) :
    (avg fun ξ : Cols Ω G b l => χ (wt l w ξ) (∑ i, cw (w (ξ.1 i)) (ξ.2 i) (α i))) ≤ K l ψ 0 e (G - e) 0 (G - e) 0 0 fun i j _ => χ i j := by
  have t := tally α α
  have n : (cn fun i => α i = 0 ∧ α i = 0) = e := (cn_congr fun _ => and_self_iff).trans q
  have x : (cn fun i => α i = α i) = G := (cn_congr fun _ => eq_self_iff_true _).trans cn_true
  simpa only [Nat.sub_zero, Nat.sub_self] using both P α α (φ := fun i j _ => χ i j) (fun _ _ _ => z ..) (j := 0) (c := G - e) (a := 0) ⟨by omega, n, by omega, by omega⟩
/-- **The first moment** is at most the paper's E₁: a sum over the number `z` of components in which
an inner message agrees with 0. -/
theorem first_le {k : ℕ} (q : h + u ≤ k * b) (hk : k ≤ G + 1) (χ : ℕ → Prop) (y : ℕ → ℕ) : (avg fun ξ : Cols Ω G b l => ind (χ (wt l w ξ)) * (cn (Near l w σ ξ (y (wt l w ξ))) : ℕ)) ≤
    ∑ z ∈ Finset.range k, (Nat.choose G z : ℕ) * ((2 ^ (h + u - b * z) - 1 : ℕ) * K l ψ 0 z (G - z) 0 (G - z) 0 0 fun i j _ => ind (χ i) * ind (j < y i)) := by
  have z (i j) := Rat.mul_nonneg (ind_nonneg (χ i)) (ind_nonneg (j < y i))
  have o {r : Num h u} (x : r.1 ≠ 0) : r ≠ (0, 0) := fun e => x (congrArg Prod.fst e)
  refine Rat.le_trans (le_of_eq ?_) (grpk (S := fun r => r.1 ≠ 0) (f := fun r => avg fun ξ : Cols Ω G b l => ind (χ (wt l w ξ)) * ind (dis (fun c => w (ξ.1 c)) σ ξ.2 r < y (wt l w ξ))) k (fun _ => True) (fun r c => σ c r = 0) _ cn_true hk
    (fun r x => ⟨under m q (o x), fun _ _ => trivial⟩) fun B _ _ => flat_le (b := true) (K_nn P.nn fun _ _ _ => z ..) (fun r s => ⟨rfl, alone P (σ · r) z (cn_congr s.2)⟩)
      (Nat.le_trans (Low.cn_inj id (fun _ _ x => x) fun r s => ⟨o s.1, fun c x => (s.2 c).2 x⟩) (nz m B)))
  simp only [cn_eq, Finset.mul_sum, avg_sum, ← avg_mul, Near, ind_and]
  exact Fintype.sum_congr _ _ fun r => avg_congr fun ξ => by grind
omit m P in
/-- The bound on the probability of the noise weight `d` and distances below `y` and `y'`, for one
pair of inner messages with a given pattern of agreements. -/
def T (l : ℕ) (ψ : ℕ → ℚ) (G d y y' j e c a : ℕ) : ℚ := K l ψ j e c a (G - e - j - a) (G - e - a - c) (G - e - j - c) fun i j k => ind (i = d) * (ind (j < y) * ind (k < y'))
omit m P in
/-- The four patterns in which the two never select slot 0 together and the second selects it in `j`
components. Each is weighted by its number of pairs. -/
def T4 (l : ℕ) (ψ : ℕ → ℚ) (G d y y' : ℕ) (n : ℕ → ℕ → ℕ) (j : ℕ) : ℚ := n j 0 * T l ψ G d y y' j 0 0 0 + (G - j : ℕ) * (n j 1 * T l ψ G d y y' j 0 1 0) +
  (G - j : ℕ) * (n 1 j * T l ψ G d y y' j 0 0 1 + (G - j - 1 : ℕ) * (n 1 (j + 1) * T l ψ G d y y' j 0 1 1))
/-- **The second moment** is at most the sum over all patterns, as in the paper's E₂. -/
theorem second_le (q : h + u ≤ 2 * b) (hG : 3 ≤ G) (d y y' : ℕ) {n : ℕ → ℕ → ℕ} (hn : ∀ a c, n a c = (2 ^ (h + u - b * a) - 1) * 2 ^ (h + u - b * c)) :
    m2 l w σ d y y' ≤ T4 l ψ G d y y' n 0 + G * T4 l ψ G d y y' n 1 + G * (n 1 1 * T l ψ G d y y' 0 1 0 0) := by
  have z (i j k) := Rat.mul_nonneg (ind_nonneg (i = d)) (Rat.mul_nonneg (ind_nonneg (j < y)) (ind_nonneg (k < y')))
  have o {r : Num h u} (x : r.1 ≠ 0) : r ≠ (0, 0) := fun e => x (congrArg Prod.fst e)
  have t (p : Num h u × Num h u) (s : p.1 ≠ p.2 ∧ p.1.1 ≠ 0 ∧ p.2.1 ≠ 0) := And.intro (tally (σ · p.1) (σ · p.2)).2 (And.intro (under m q (o s.2.1)) (And.intro (under m q (o s.2.2))
    (show (cn fun i => σ i p.2 = σ i p.1) < 2 from Nat.lt_of_le_of_lt (Low.cn_inj id (fun _ _ x => x) fun i x => by rw [id, m.add, x, ZModModule.add_self])
      (under m q (r := (p.1.1 + p.2.1, p.1.2 + p.2.2)) fun e => s.1 (Prod.ext (eq_of (congrArg Prod.fst e)) (eq_of (congrArg Prod.snd e)))))))
  refine Rat.le_trans (le_of_eq ?_) (Rat.le_trans (grpk (S := fun p : Num h u × Num h u => p.1 ≠ p.2 ∧ p.1.1 ≠ 0 ∧ p.2.1 ≠ 0) (f := fun p => avg fun ξ : Cols Ω G b l => ind (wt l w ξ = d) *
    (ind (dis (fun c => w (ξ.1 c)) σ ξ.2 p.1 < y) * ind (dis (fun c => w (ξ.1 c)) σ ξ.2 p.2 < y'))) 2 (fun _ => True) (fun p i => σ i p.1 = 0 ∧ σ i p.2 = 0)
    (fun e => if e = 0 then T4 l ψ G d y y' n 0 + G * T4 l ψ G d y y' n 1 else n 1 1 * T l ψ G d y y' 0 1 0 0) cn_true (by omega) (fun p s => ⟨by have := t p s; omega, fun _ _ => trivial⟩) fun E e _ => ?_) (le_of_eq (rs2 ..)))
  · simp only [m2, cn_eq, Finset.mul_sum, avg_sum, ← avg_mul, Near, ind_and]
    exact Fintype.sum_congr _ _ fun r => avg_congr fun ξ => by grind
  split
  · refine Rat.le_trans (grpk 2 (fun _ => True) (fun p i => σ i p.1 ≠ 0 ∧ σ i p.2 = 0) (T4 l ψ G d y y' n) cn_true (by omega) (fun p s => ⟨by have := t p s.1; omega, fun _ _ => trivial⟩) fun B j v =>
      Rat.le_trans (grpk 2 _ (fun p i => σ i p.1 = 0 ∧ σ i p.2 ≠ 0) (fun a => ∑ c ∈ Finset.range 2, (Nat.choose (G - cn B - a) c : ℕ) * ((if a = 0 then n (cn B) c else n a (cn B + c) : ℕ) * T l ψ G d y y' (cn B) 0 c a)) v (by omega)
        (fun p s => ⟨by have := t p s.1.1; omega, fun i x => ⟨trivial, fun e => ((s.2 i).2 e).1 x.1⟩⟩) fun A a v =>
      grpk 2 _ (fun p i => σ i p.1 ≠ 0 ∧ σ i p.2 = σ i p.1) _ v (by omega) (fun p s => ⟨by have := t p s.1.1.1; omega, fun i x => ⟨⟨trivial, fun e => x.1 (x.2.symm.trans ((s.1.2 i).2 e).2)⟩, fun e => x.1 ((s.2 i).2 e).1⟩⟩) fun X c _ =>
      flat_le (b := true) (N := if cn A = 0 then n (cn B) (cn X) else n (cn A) (cn B + cn X)) (K_nn P.nn z) (fun p s => ⟨rfl, both P (σ · p.1) (σ · p.2) z ⟨cn_congr s.1.1.2, (cn_congr s.1.1.1.2).trans ‹_›, cn_congr s.2, cn_congr s.1.2⟩⟩) ?_) (le_of_eq ?_)) (le_of_eq (rs2 ..))
    · split <;> rw [hn]
      · exact prs m Prod.swap (fun _ _ => Prod.swap_inj.1) B X X fun p s => ⟨⟨rfl, rfl⟩, ⟨o s.1.1.1.1.2.2, fun i x => ((s.1.1.2 i).2 x).2⟩, fun i x => (ite_eq_left x).symm ▸ ((s.2 i).2 x).2.symm⟩
      · refine prs m id (fun _ _ x => x) A (fun i => E i ∨ B i ∨ X i) X fun p s => ⟨⟨rfl, ?_⟩, ⟨o s.1.1.1.1.2.1, fun i x => ((s.1.2 i).2 x).1⟩, fun i x => ?_⟩
        · have k := (t p s.1.1.1.1).1.2.2.2
          rw [cn_congr s.1.1.2, cn_congr s.1.1.1.2, cn_congr s.2, ‹cn E = 0›, Nat.zero_add] at k
          exact (cn_congr fun i => (kinds (s.2 i) (s.1.1.2 i) (s.1.1.1.2 i)).1).trans k
        · exact (kinds (s.2 i) (s.1.1.2 i) (s.1.1.1.2 i)).2 x
    · simp only [rs2, T4, ite_eq_left, Nat.sub_zero, Nat.add_zero, Nat.one_ne_zero, ite_false]
  · refine flat_le (b := true) (K_nn P.nn z) (fun p s => ⟨rfl, both P (σ · p.1) (σ · p.2) z ?_⟩) (hn .. ▸ prs m id (fun _ _ x => x) E E (fun _ => False) fun p s =>
      ⟨by omega, ⟨o s.1.2.1, fun i x => ((s.2 i).2 x).1⟩, fun i x => (ite_eq_right id).symm ▸ ((s.2 i).2 x).2⟩)
    have := t p s.1; have := cn_congr s.2; omega
end ShannonKEM.Slots
