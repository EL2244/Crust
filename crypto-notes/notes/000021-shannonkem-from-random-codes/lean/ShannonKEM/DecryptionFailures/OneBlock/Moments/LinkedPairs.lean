import ShannonKEM.DecryptionFailures.OneBlock.Moments.FirstAndSecond
import ShannonKEM.DecryptionFailures.OneBlock.Moments.Independence
import ShannonKEM.DecryptionFailures.NotNearest.NumberOfSymbols
/-! This file bounds, for one inner block, the expected number of `Near` pairs of symbols that
select the correct slot 0 in some component (`meets`), and the part `mL` of the second moment
`m2` that comes from two pairs related by `Link` (`linked_le`). Both bounds group the pairs by the
components in which their slots coincide with 0 or with each other. The theorem `split2` bounds
`m2` by `mL` plus a multiple of the first moment `m1`. -/
noncomputable section
namespace ShannonKEM.Slots
open Classical Counting ReedSolomon ReedSolomon.Low ShannonKEM.Tables
variable {Ω : Type} {l b G h u d y y' : ℕ} {ψ : ℕ → ℚ} {w : Ω → ℕ}
/-- The inner message never selects slot 0, so the noise does not enter its distance. -/
def Free (σ : Fin G → Num h u → Symbol b) (r : Num h u) : Prop := ∀ c, σ c r ≠ 0
/-- In some component, the pair of symbols `r` selects the slot 0, or the pair `s` selects the
same slot as `r`. -/
def Link (σ : Fin G → Num h u → Symbol b) (r s : Num h u) : Prop := ∃ c, σ c r = 0 ∨ σ c s = σ c r
/-- The part of the second moment that comes from linked pairs. -/
def mL (l : ℕ) (w : Ω → ℕ) (σ : Fin G → Num h u → Symbol b) (d y y' : ℕ) : ℚ :=
  avg fun ξ : Cols Ω G b l => ind (wt l w ξ = d) * (cn fun p : Num h u × Num h u => (p.1 ≠ p.2 ∧ Link σ p.1 p.2) ∧ Near l w σ ξ y p.1 ∧ Near l w σ ξ y' p.2 : ℕ)
variable {σ : Fin G → Num h u → Symbol b}
attribute [local irreducible] avg cn K M
/-- The distance of such an inner message is binomial. -/
theorem coins : ∀ {G : ℕ} (α : Fin G → Symbol b) (f : ℕ → ℚ), (∀ c, α c ≠ 0) → (avg fun X : Fin G → Symbol b → Fin l → Bit => f (∑ c, cn fun x => X c (α c) x = 1)) = I l (bin l) G f
  | 0, _, _, _ => avg_nil _ nofun
  | G + 1, α, f, q => by
    rw [avg_cons, avg_comm]
    simp only [Fin.sum_univ_succ]
    exact (avg_congr fun X : Symbol b → Fin l → Bit => coins (fun c => α c.succ) (fun s => f ((cn fun x => X (α 0) x = 1) + s)) fun _ => q _).trans (slot1 (q 0) fun x => I l (bin l) G fun s => f (x + s))
variable [Fintype Ω] [Nonempty Ω]
/-- If the pair of symbols `r` is `Free`, its distance is independent of the weight of the noise and
of the distances of the pairs `s` for which `Link σ r s` does not hold. -/
theorem free {r} (q : Free σ r) (φ : ℕ → ℕ → ℚ) (A : Num h u → ℕ → Prop) :
    (avg fun ξ : Cols Ω G b l => ind (dis (fun c => w (ξ.1 c)) σ ξ.2 r < y) * φ (wt l w ξ) (cn fun s => ¬ Link σ r s ∧ A s (dis (fun c => w (ξ.1 c)) σ ξ.2 s))) =
    be l G y * avg fun ξ : Cols Ω G b l => φ (wt l w ξ) (cn fun s => ¬ Link σ r s ∧ A s (dis (fun c => w (ξ.1 c)) σ ξ.2 s)) := by
  rw [avg_prod, avg_prod, ← avg_mul, be, ← coins (σ · r) _ q]
  refine avg_congr fun ω => (avg_congr fun X => by rw [show dis _ σ _ r = ∑ c, cn fun x => X c (σ c r) x = 1 from Finset.sum_congr rfl fun c _ => ite_eq_right (q c)]).trans
    (apart (fun c a => a = σ c r) _ _ (fun X X' e => by simp only [e _ _ rfl]) fun X X' e => congrArg (φ _) (cn_congr fun s => and_congr_right fun n => ?_))
  simp only [dis, fun c => e c (σ c s) fun x => n ⟨c, .inr x⟩]
/-- Pairs that are not linked are independent, so their part of the second moment is bounded through
the first moment. -/
theorem split2 : m2 l w σ d y y' ≤ mL l w σ d y y' + (2 ^ (h + u) : ℕ) * be l G y * m1 l w σ d y' := by
  rw [m2, avg_congr fun ξ => by rw [cn_split _ fun p => Link σ p.1 p.2, Rat.natCast_add, Rat.mul_add], avg_add]
  refine add_le_add (le_of_eq (avg_congr fun ξ => congrArg (fun x : ℕ => ind _ * (x : ℚ)) (cn_congr fun p => by rw [and_assoc, and_left_comm]))) ?_
  rw [avg_congr fun ξ => by rw [cn_eq, Fintype.sum_prod_type, Finset.mul_sum], avg_sum, Rat.mul_assoc, Rat.mul_comm, Nat.add_comm, Nat.pow_add, Rat.natCast_mul, ← ReedSolomon.Up.card_sy, ← ReedSolomon.Up.card_sy, ← cast_card_prod, ← sum_const_eq_mul_card]
  refine Finset.sum_le_sum fun r _ => ?_
  have nn (ξ : Cols Ω G b l) (x : ℕ) := Rat.mul_nonneg (ind_nonneg (wt l w ξ = d)) (Rat.natCast_nonneg (a := x))
  by_cases q : Free σ r
  · refine Rat.le_trans (avg_le fun ξ => ?_) (Rat.le_trans (le_of_eq (free (w := w) (y := y) q (fun i x => ind (i = d) * x) fun s x => s.1 ≠ 0 ∧ x < y'))
      (mul_le_mul_of_nonneg_left (avg_le fun ξ => mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (Low.cn_inj id (fun _ _ x => x) fun _ x => x.2)) (ind_nonneg _)) (be_nn _)))
    rw [← Rat.mul_assoc, Rat.mul_comm (ind (_ < y)), Rat.mul_assoc, cn_eq, Finset.mul_sum _ _ (ind (_ < y))]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ind_and .. ▸ ind_le fun x => ⟨x.2.2.1.2, x.1, x.2.2.2⟩) (ind_nonneg _)
  · rw [avg_congr (g := fun _ => 0) fun ξ => by rw [Fintype.sum_eq_zero _ fun s => ind_neg fun x => q fun c e => x.1 ⟨c, .inl e⟩, Rat.mul_zero], avg_const]
    exact Rat.mul_nonneg (be_nn _) (avg_nonneg fun _ => nn ..)
variable (m : Mds σ) (P : Point l w ψ) (q : h + u ≤ 2 * b) (hG : 3 ≤ G)
include m P q hG
/-- The part of the first moment that comes from inner messages which select slot 0 somewhere. -/
theorem meets (χ : ℕ → Prop) : (avg fun ξ : Cols Ω G b l => ind (χ (wt l w ξ)) * (cn fun r => ¬ Free σ r ∧ Near l w σ ξ y r : ℕ)) ≤
    (Nat.choose G 1 : ℕ) * ((2 ^ (h + u - b * 1) - 1 : ℕ) * K l ψ 0 1 (G - 1) 0 (G - 1) 0 0 fun i j _ => ind (χ i) * ind (j < y)) := by
  have z (i j) := Rat.mul_nonneg (ind_nonneg (χ i)) (ind_nonneg (j < y))
  have o {r : Num h u} (x : r.1 ≠ 0) : r ≠ (0, 0) := fun e => x (congrArg Prod.fst e)
  refine Rat.le_trans (le_of_eq ?_) (Rat.le_trans (grpk (S := fun r => ¬ Free σ r ∧ r.1 ≠ 0) (f := fun r => avg fun ξ : Cols Ω G b l => ind (χ (wt l w ξ)) * ind (dis (fun c => w (ξ.1 c)) σ ξ.2 r < y)) 2 (fun _ => True) (fun r c => σ c r = 0)
    (fun z => (cond (z.beq 1) (2 ^ (h + u - b * z) - 1) 0 : ℕ) * K l ψ 0 z (G - z) 0 (G - z) 0 0 fun i j _ => ind (χ i) * ind (j < y)) cn_true (by omega)
    (fun r x => ⟨under m q (o x.2), fun _ _ => trivial⟩) fun B c _ => flat_le (K_nn P.nn fun _ _ _ => z ..) (fun r s => ⟨?_, alone P (σ · r) z (cn_congr s.2)⟩)
      (Nat.le_trans (Low.cn_inj id (fun _ _ x => x) fun r s => ⟨o s.1.2, fun c x => (s.2 c).2 x⟩) (nz m B))) (le_of_eq ?_))
  · simp only [cn_eq, Finset.mul_sum, avg_sum, ← avg_mul, Near, ind_and]
    exact Fintype.sum_congr _ _ fun r => avg_congr fun ξ => by grind
  · obtain ⟨i, x⟩ := Classical.not_forall.1 s.1.1
    have := NoiseLaw.cn_pos ((s.2 i).1 (Classical.not_not.1 x))
    exact Nat.beq_eq.mpr (by omega)
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    exact (congrArg (· + _) ((congrArg _ (Rat.zero_mul _)).trans (Rat.mul_zero _))).trans (Rat.zero_add _)
omit m P q hG in
/-- The bound `np` on a number of pairs, with 0 for the patterns in which the two are not linked. -/
def nq (b H j a c : ℕ) : ℕ := if a = j ∧ c = 0 then 0 else np b H a c
/-- The sum over the linked patterns bounds `mL`, like the paper's E₂′. -/
theorem linked_le : mL l w σ d y y' ≤ T4 l ψ G d y y' (nq b (h + u) 0) 0 + G * T4 l ψ G d y y' (nq b (h + u) 1) 1 + G * (np b (h + u) 1 1 * T l ψ G d y y' 0 1 0 0) := by
  have z (i j k) := Rat.mul_nonneg (ind_nonneg (i = d)) (Rat.mul_nonneg (ind_nonneg (j < y)) (ind_nonneg (k < y')))
  have o {r : Num h u} (x : r.1 ≠ 0) : r ≠ (0, 0) := fun e => x (congrArg Prod.fst e)
  have t (p : Num h u × Num h u) (s : (p.1 ≠ p.2 ∧ Link σ p.1 p.2) ∧ p.1.1 ≠ 0 ∧ p.2.1 ≠ 0) := And.intro (tally (σ · p.1) (σ · p.2)).2 (And.intro (under m q (o s.2.1)) (And.intro (under m q (o s.2.2))
    (show (cn fun i => σ i p.2 = σ i p.1) < 2 from Nat.lt_of_le_of_lt (Low.cn_inj id (fun _ _ x => x) fun i x => by rw [id, m.add, x, ZModModule.add_self])
      (under m q (r := (p.1.1 + p.2.1, p.1.2 + p.2.2)) fun e => s.1.1 (Prod.ext (eq_of (congrArg Prod.fst e)) (eq_of (congrArg Prod.snd e)))))))
  refine Rat.le_trans (le_of_eq ?_) (Rat.le_trans (grpk (S := fun p : Num h u × Num h u => (p.1 ≠ p.2 ∧ Link σ p.1 p.2) ∧ p.1.1 ≠ 0 ∧ p.2.1 ≠ 0) (f := fun p => avg fun ξ : Cols Ω G b l => ind (wt l w ξ = d) *
    (ind (dis (fun c => w (ξ.1 c)) σ ξ.2 p.1 < y) * ind (dis (fun c => w (ξ.1 c)) σ ξ.2 p.2 < y'))) 2 (fun _ => True) (fun p i => σ i p.1 = 0 ∧ σ i p.2 = 0)
    (fun e => if e = 0 then T4 l ψ G d y y' (nq b (h + u) 0) 0 + G * T4 l ψ G d y y' (nq b (h + u) 1) 1 else np b (h + u) 1 1 * T l ψ G d y y' 0 1 0 0) cn_true (by omega)
    (fun p s => ⟨by have := t p s; omega, fun _ _ => trivial⟩) fun E e _ => ?_) (le_of_eq (rs2 ..)))
  · simp only [mL, cn_eq, Finset.mul_sum, avg_sum, ← avg_mul, Near, ind_and]
    exact Fintype.sum_congr _ _ fun r => avg_congr fun ξ => by grind
  split
  · refine Rat.le_trans (grpk 2 (fun _ => True) (fun p i => σ i p.1 ≠ 0 ∧ σ i p.2 = 0) (fun j => T4 l ψ G d y y' (nq b (h + u) j) j) cn_true (by omega) (fun p s => ⟨by have := t p s.1; omega, fun _ _ => trivial⟩) fun B j v =>
      Rat.le_trans (grpk 2 _ (fun p i => σ i p.1 = 0 ∧ σ i p.2 ≠ 0) (fun a => ∑ c ∈ Finset.range 2, (Nat.choose (G - cn B - a) c : ℕ) *
        ((if a = 0 then nq b (h + u) (cn B) (cn B) c else nq b (h + u) (cn B) a (cn B + c) : ℕ) * T l ψ G d y y' (cn B) 0 c a)) v (by omega)
        (fun p s => ⟨by have := t p s.1.1; omega, fun i x => ⟨trivial, fun e => ((s.2 i).2 e).1 x.1⟩⟩) fun A a v =>
      grpk 2 _ (fun p i => σ i p.1 ≠ 0 ∧ σ i p.2 = σ i p.1) _ v (by omega) (fun p s => ⟨by have := t p s.1.1.1; omega, fun i x => ⟨⟨trivial, fun e => x.1 (x.2.symm.trans ((s.1.2 i).2 e).2)⟩, fun e => x.1 ((s.2 i).2 e).1⟩⟩) fun X c _ =>
      flat_le (b := true) (N := if cn A = 0 then nq b (h + u) (cn B) (cn B) (cn X) else nq b (h + u) (cn B) (cn A) (cn B + cn X)) (K_nn P.nn z)
        (fun p s => ⟨rfl, both P (σ · p.1) (σ · p.2) z ⟨cn_congr s.1.1.2, (cn_congr s.1.1.1.2).trans ‹_›, cn_congr s.2, cn_congr s.1.2⟩⟩) ?_) (le_of_eq ?_)) (le_of_eq (rs2 ..))
    · split <;> rw [nq]
      · split
        · refine Nat.le_of_eq (Rat.natCast_inj.1 ((cn_eq _).trans (Fintype.sum_eq_zero _ fun p => ind_neg fun s => ?_)))
          have k := (t p s.1.1.1.1).1
          rw [cn_congr s.1.2, cn_congr s.1.1.1.2, cn_congr s.2] at k
          obtain ⟨i, x | x⟩ := s.1.1.1.1.1.2
          · have := NoiseLaw.cn_pos (p := fun i => σ i p.1 = 0) x; omega
          · have := NoiseLaw.cn_pos (p := fun i => σ i p.2 = σ i p.1) x; omega
        exact prs m Prod.swap (fun _ _ => Prod.swap_inj.1) B X X fun p s => ⟨⟨rfl, rfl⟩, ⟨o s.1.1.1.1.2.2, fun i x => ((s.1.1.2 i).2 x).2⟩, fun i x => (ite_eq_left x).symm ▸ ((s.2 i).2 x).2.symm⟩
      · rw [ite_eq_right (by omega)]
        refine prs m id (fun _ _ x => x) A (fun i => E i ∨ B i ∨ X i) X fun p s => ⟨⟨rfl, ?_⟩, ⟨o s.1.1.1.1.2.1, fun i x => ((s.1.2 i).2 x).1⟩, fun i x => ?_⟩
        · have k := (t p s.1.1.1.1).1.2.2.2
          rw [cn_congr s.1.1.2, cn_congr s.1.1.1.2, cn_congr s.2, ‹cn E = 0›, Nat.zero_add] at k
          exact (cn_congr fun i => (kinds (s.2 i) (s.1.1.2 i) (s.1.1.1.2 i)).1).trans k
        · exact (kinds (s.2 i) (s.1.1.2 i) (s.1.1.1.2 i)).2 x
    · simp only [rs2, T4, ite_eq_left, Nat.sub_zero, Nat.add_zero, Nat.one_ne_zero, ite_false]
  · refine flat_le (b := true) (K_nn P.nn z) (fun p s => ⟨rfl, both P (σ · p.1) (σ · p.2) z ?_⟩) (prs m id (fun _ _ x => x) E E (fun _ => False) fun p s =>
      ⟨by omega, ⟨o s.1.2.1, fun i x => ((s.2 i).2 x).1⟩, fun i x => (ite_eq_right id).symm ▸ ((s.2 i).2 x).2⟩)
    have := t p s.1; have := cn_congr s.2; omega
end ShannonKEM.Slots
