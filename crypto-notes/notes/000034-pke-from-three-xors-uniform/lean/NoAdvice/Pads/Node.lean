import NoAdvice.Pads.PadsAtNode
import NoAdvice.Pads.TwoParts
import NoAdvice.Pads.NewFactors
import NoAdvice.Pads.Errors

/-! # Splitting at one node

A node has seven floors of coordinates at its disposal. Floor 0 takes the errors. Floor 4 holds the blocks of the
players, whose products are rewritten with fewer factors and split on floors 1 to 3. The part of low rank is split on
floors 5 and 6. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.Keys.Node Pke.BiasedNoise.Node Unif Finset

/-- The task at one node: an array with 2^w rows and columns is to be split at the cuts S of the coordinates Y. Floor i
has the coordinates `G i`, in `K i` columns, and a remainder has to be blind to t columns of some floor. -/
structure Floors (n g u : ℕ) : Type where
  (w t : ℕ)
  Y : Finset (Fin n)
  S : (Index g 2 ⊕ Index g 1) ⊕ Unit → Finset (Fin n)
  G : Fin 7 → Finset (Fin n)
  K : Fin 7 → ℕ
  col : ∀ i, Fin n → Fin (K i)
  low : ∀ i, Disjoint Y (G i)
  apart : Pairwise fun i i' => Disjoint (G i) (G i')
  small : ∀ i, K i ≤ n
  wide : ∀ i : Fin 7, 4 * g ^ ((g + 1) * 6 + 2) * (logCard G g (u + 2 * w + #Y) i + g + t + 1) ≤ K i
  grows : #(G 0) ≤ #(G 4)

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {n u : α → ℕ} {g c : ℕ}

/-- The data of the task are computed. -/
structure Floors.Computed (e : α → Unif.Tree) (ν : ∀ a, Floors (n a) g (u a)) : Prop where
  n : LogSize e n
  u : PTime e u
  w : PTime e fun a => (ν a).w
  t : PTime e fun a => (ν a).t
  Y : PTime e fun a => (ν a).Y
  S : PTime e fun a => (ν a).S
  G : PTime e fun a => (ν a).G
  K : PTime e fun a => (ν a).K
  col : PTime e fun a => (ν a).col

namespace Floors
section
variable {n u : ℕ} (ν : Floors n g u)

/-- What floor i has to outweigh. -/
def load (i : Fin 7) : ℕ := logCard ν.G g (u + 2 * ν.w + #ν.Y) i + g + ν.t + 1

theorem le_load (two : 2 ≤ g) {i j : Fin 7} (lt : j < i) : #(ν.G j) + u + ν.t + 1 ≤ ν.load i := by
  have := (single_le_sum (f := fun j => #(ν.G j)) (s := {j : Fin 7 | j.1 < i.1}) (fun _ _ => Nat.zero_le _)
    (mem_filter.2 ⟨mem_univ j, lt⟩)).trans (Nat.le_mul_of_pos_left _ (show 0 < g by omega))
  exact Nat.succ_le_succ
    (Nat.add_le_add_right (le_add_right ((add_comm ..).trans_le (Nat.add_le_add (by omega) this))) _)

theorem short (two : 2 ≤ g) : u + 2 * ν.w ≤ n := by
  have := ((Nat.le_mul_of_pos_left _ (by positivity)).trans (ν.wide 0)).trans (ν.small 0)
  unfold logCard at this
  omega

/-- Floors above floor j are wide enough to split 2^(c (|G j| + 1 + u) + u) products. -/
theorem wide_above (two : 2 ≤ g) (hc : c + 2 ≤ g ^ g) {h : ℕ} (levels : h ≤ 2) {f : Fin (h + 1) → Fin 7}
    (mono : StrictMono f) {j : Fin 7} (above : ∀ i, j < f i) (i : Fin (h + 1)) :
    4 * g ^ ((g + 1) * h + 2) *
        (logCard (fun i => ν.G (f i)) g (c * (#(ν.G j) + 1 + u) + (u + 2 * ν.w + #ν.Y)) i + g + ν.t + 1) ≤
      ν.K (f i) := by
  refine NoisyParity.pd_num (c := #(ν.G j)) (u := u) (M := ν.load (f i)) two levels le_rfl hc
    (by have := ν.le_load two (above i); omega) le_rfl (ν.wide (f i)) ?_
  have below {m : ℕ} (i : Fin m) : (univ.filter fun i' : Fin m => i'.1 < i) = Iio i := by ext; simp
  have more {x y} (le : x ≤ y) (p q : ℕ) : p + q + x + g + ν.t + 1 ≤ p + (q + y + g + ν.t + 1) := by omega
  simp only [load, logCard, below]
  exact more (Nat.mul_le_mul_left g (LocalGenerators.Nd.sum_Iio_le f mono (fun i => #(ν.G i)) i)) _ _

end

variable {ν : ∀ a, Floors (n a) g (u a)}

theorem Computed.pull (h : Computed e ν) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Computed e' fun a => ν (φ a) :=
  ⟨h.n.pull φ hφ, h.u.pull φ hφ, h.w.pull φ hφ, h.t.pull φ hφ, h.Y.pull φ hφ, h.S.pull φ hφ, h.G.pull φ hφ,
    h.K.pull φ hφ, h.col.pull φ hφ⟩

theorem Computed.rows (h : Computed e ν) (two : 2 ≤ g) : Listed e fun a => V (ν a).w :=
  (h.n.of_le h.w fun a => by have := (ν a).short two; omega).cube

theorem Computed.chunk (h : Computed e ν) (two : 2 ≤ g) : LogSize e u :=
  h.n.of_le h.u fun a => by have := (ν a).short two; omega

/-- Splitting on some of the floors. -/
theorem Computed.splits [NeZero g] (hν : Computed e ν) (patterns : HasPatterns e n g) (two : 2 ≤ g) (hc : c + 2 ≤ g ^ g)
    {h : ℕ} (levels : h ≤ 2) {f : Fin (h + 1) → Fin 7} (mono : StrictMono f) {j : Fin 7} (above : ∀ i, j < f i)
    {Z : ∀ a, (Fin h → Fin g) → V (n a) → Finset (Fin (n a))}
    (opens : ∀ a, Opens (fun i => (ν a).G (f i)) ((ν a).col (f (Fin.last h))) (ν a).t (Z a))
    (cut : Index g h → (Index g 2 ⊕ Index g 1) ⊕ Unit) {Pl : Type} [Coded Pl] [Fintype Pl] {player : Pl → Fin h → Fin g}
    {T : ∀ a, (V (ν a).w × V (ν a).w) × V (n a) → F2} (hT : BlindSum e (fun a => Moving fun l => Z a (player l))
      (fun a => 2 ^ (c * (#((ν a).G j) + 1 + u a)) * 2 ^ u a) T) :
    Splits e (fun a => (ν a).Y) (fun a j => (ν a).S (cut j)) (fun a => thin ∅ (ν a).G (ν a).col (ν a).t) T := by
  have ⟨_, _, _, _, _, _, _, _, _⟩ := hν
  exact (hT.splits (G := fun a i => (ν a).G (f i)) (K := fun a i => (ν a).K (f i)) (col := fun a i => (ν a).col (f i))
    (w := fun a => c * (#((ν a).G j) + 1 + u a) + (u a + 2 * (ν a).w + #(ν a).Y)) patterns opens hν.n (hν.rows two) hν.Y
    (by ptime) (by ptime) (by ptime) hν.t (by ptime) (by ptime) (fun a _ => (ν a).low _)
    (fun a _ _ ne => (ν a).apart (mono.injective.ne ne))
    (fun a => le_of_eq (by simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]; ring))
    (fun a _ => (ν a).small _) fun a => (ν a).wide_above two hc levels mono above).mono
    fun a => LocalGenerators.Nd.thin_le ∅ (ν a).G (ν a).col (ν a).t f

/-- **One node** (the first half of Proposition 10.3). A generator in two parts gives the pad of a node. -/
theorem Computed.pad [HasInput α] [NeZero g] {L : Type} [Coded L] [Fintype L] [Nonempty L] {Q : ℕ} {τ : Teams L Q}
    (hν : Computed e ν) (patterns : HasPatterns e n g) (tags : τ.HasTags e n) (two : 2 ≤ g) (hc : c + 2 ≤ g ^ g)
    (windows : 32 * (Q + 1) ^ 3 ≤ g ^ 2) (cost : 2 ^ (256 * (Q + 1) ^ 3) ≤ g ^ g)
    (large : ∀ a, τ.terms + Fintype.card L ≤ u a) (small : Negligible e fun a => 1 / 2 ^ 2 ^ u a)
    (parts : TwoParts e L n (fun a => #((ν a).G 4) + 1) (fun a => c * (#((ν a).G 0) + 1 + u a))
      (fun a => c * (#((ν a).G 4) + 1 + u a)) fun a => #((ν a).G 0) + 1) :
    PadAtNode e (fun a => V (ν a).w) (fun a => (ν a).Y) (fun a => (ν a).S)
      fun a => thin ∅ (ν a).G (ν a).col (ν a).t := by
  have ⟨hn, _, _, _, _, _, _, _, _⟩ := hν
  have := hn.ptime
  have hA := hν.rows two
  have hu := hν.chunk two
  have floor (i) : PTime e fun a => (ν a).G i := by ptime
  have apart (a) (i j : Fin 7) (ne : i ≠ j := by decide) : Disjoint ((ν a).G i) ((ν a).G j) := (ν a).apart ne
  -- The moving windows: H on floor 3, Z on floor 6, and D on floor 4.
  obtain ⟨player⟩ : Nonempty (τ.Window ↪ (Fin 2 → Fin g)) :=
    Function.Embedding.nonempty_of_card_le (τ.card_window.trans_le (by simpa using windows))
  obtain ⟨side⟩ : Nonempty (Fin 2 ↪ (Fin 1 → Fin g)) := Function.Embedding.nonempty_of_card_le (by simpa using two)
  obtain ⟨H, hH, ruleH, opensH⟩ :=
    patterns.exists_opens (h := 2) (G := fun a i => (ν a).G (![1, 2, 3] i)) (col := fun a => (ν a).col 3)
      (R := fun a => (ν a).G 1 ∪ (ν a).G 2) two le_rfl hn (.pi_const fun _ => floor _) hν.t (by ptime) (by ptime)
      (fun a => Fin.forall_fin_two.2 ⟨subset_union_left, subset_union_right⟩) (fun a => (ν a).small _)
      fun a => (ν a).wide_above (f := ![1, 2, 3]) (j := 0) two hc le_rfl (by unfold StrictMono; decide) (by decide) 2
  obtain ⟨Z, hZ, ruleZ, opensZ⟩ := patterns.exists_opens (h := 1) (G := fun a i => (ν a).G (![5, 6] i))
    (col := fun a => (ν a).col 6) (R := fun a => (ν a).G 5) two one_le_two hn (.pi_const fun _ => floor _) hν.t
    (by ptime) (by ptime) (fun a => Fin.forall_fin_one.2 subset_rfl) (fun a => (ν a).small _)
    fun a => (ν a).wide_above (f := ![5, 6]) (j := 4) two hc one_le_two (by unfold StrictMono; decide) (by decide) 1
  have rule (a) : IsRule ((ν a).G 1 ∪ (ν a).G 2) ((ν a).G 3) fun l => H a (player l) :=
    ⟨fun _ => (ruleH a).reads _, fun _ => (ruleH a).subset _,
      fun x _ _ ne => (ruleH a).disjoint x _ _ (player.injective.ne ne)⟩
  obtain ⟨D, hD, ruleD, absorbs⟩ := τ.exists_rule (col := fun a => (ν a).col 4) tags hn (floor 3) (floor 4) (by ptime)
    (by ptime) hν.t (by ptime) rule (fun a => disjoint_union_left.2 ⟨apart a 1 3, apart a 2 3⟩) (fun a => apart a 3 4)
    (fun a => (ν a).small _) fun a => le_trans (Nat.mul_le_mul
      (cost.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_mul_of_pos_left _ four_pos)))
      (le_trans (by have := large a; omega) ((ν a).le_load (j := 3) two (by decide)))) ((ν a).wide 4)
  -- The generator is laid out along these windows. We may assume that its errors are sparse.
  let place (a) (y : Fin (n a)) : Fin (#((ν a).G 4) + 1) :=
    ⟨#{x ∈ (ν a).G 4 | x.val < y.val}, Nat.lt_succ_of_le (card_filter_le ..)⟩
  have fits (a) : Chart.Fits (D a) (fun i => Z a (side i)) (place a) ((ν a).G 4) ((ν a).G 6) ((ν a).G 0) := by
    have free (i : Fin 7) (ne : i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 0 := by decide) :
        (ν a).G i ⊆ ((ν a).G 4 ∪ (ν a).G 6 ∪ (ν a).G 0)ᶜ :=
      fun _ mem => mem_compl.2 (disjoint_left.1 (disjoint_union_right.2
        ⟨disjoint_union_right.2 ⟨apart a i 4 ne.1, apart a i 6 ne.2.1⟩, apart a i 0 ne.2.2⟩) mem)
    have mono {x y} (mem : x ∈ (ν a).G 4) (lt : x.val < y.val) : place a x ≠ place a y :=
      Fin.ne_of_val_ne (card_lt_card ⟨monotone_filter_right _ fun _ _ h => Nat.lt_trans h lt,
        fun sub => (mem_filter.1 (sub (mem_filter.2 ⟨mem, lt⟩))).2.false⟩).ne
    exact ⟨
      ⟨fun l x x' same => (ruleD a).reads l x x' fun y mem =>
        same y (union_subset (union_subset (free 1) (free 2)) (free 3) mem), (ruleD a).subset, (ruleD a).disjoint⟩,
      ⟨fun _ x x' same => (ruleZ a).reads _ x x' fun y mem => same y (free 5 (by decide) mem),
        fun _ => (ruleZ a).subset _, fun x _ _ ne => (ruleZ a).disjoint x _ _ (side.injective.ne ne)⟩,
      apart a 4 6, disjoint_union_left.2 ⟨apart a 4 0, apart a 6 0⟩,
      fun x mem y mem' eq => Fin.ext (le_antisymm (not_lt.1 (mono mem' · eq.symm)) (not_lt.1 (mono mem · eq)))⟩
  obtain ⟨Ω, U, T₁, T₂, hΩ, hU, hT₁, hT₂, secure, rare⟩ := parts.array (G := fun a => (ν a).G 0) hn (by ptime)
    ((((hn.of_le (floor 0).card fun a => by simpa using card_le_univ ((ν a).G 0)).add (.const 1)).add hu).const_mul c)
    (hA.prod hA) hD (by ptime) (by unfold place; ptime) fits
  refine .of_most hn hA hν.Y hν.S
    (good := fun p => Sparse ((ν p.1).G 0) (2 ^ u p.1) fun x => U p.1 p.2 x + (T₁ p.1 p.2 x + T₂ p.1 p.2 x)) hΩ secure
    ((small.mul (PTime.fintypeCard ((hA.prod hA).prod hn.cube)).pbound).mono fun a => rare a (2 ^ u a)) ?_
  -- Given the key, each of the three parts splits. First the blind products, once they have fewer factors.
  have hν' := hν.pull (e' := ext e Ω.T) _ ptree_ext
  have patterns' : HasPatterns (ext e Ω.T) (fun p => n p.1) g := Chooses.pull patterns _ ptree_ext
  obtain ⟨B, hB, near⟩ := τ.exists_fewer (e := ext e Ω.T) (P := fun p => (ν p.1).G 4) hT₁ hν'.n (by ptime) (by ptime)
    (fun p => rule p.1) (fun p => disjoint_union_left.2 ⟨apart _ 1 3, apart _ 2 3⟩)
    (fun p => disjoint_union_left.2 ⟨apart _ 1 4, apart _ 2 4⟩) fun p => absorbs p.1
  have first := (hν'.splits (f := ![1, 2, 3]) (j := 0) patterns' two hc le_rfl (by unfold StrictMono; decide)
    (by decide) (fun p => opensH p.1) (.inl ∘ .inl) (hB.mono fun p =>
      Nat.mul_le_mul_left _ (le_trans (by have := large p.1; omega) Nat.lt_two_pow_self.le))).of_remainder
    fun p r => LocalGenerators.Nd.thin_le ∅ (ν p.1).G (ν p.1).col _ (fun _ : Unit => 4) (near p r)
  -- Then the part of low rank.
  have second := hν'.splits (f := ![5, 6]) (j := 4) patterns' two hc one_le_two (by unfold StrictMono; decide)
    (by decide) (fun p => opensZ p.1) (.inl ∘ .inr) (hT₂.mono fun _ => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have both := Splits.add (e := ext e Ω.T) (S := fun p j => (ν p.1).S (.inl j)) first second
  -- Last, the errors.
  generalize sparse : (fun p : Σ a, Ω.T a => Sparse _ _ _) = good
  have hν'' := hν'.pull (e' := sub _ good) _ ptree_sub
  have := hT₁.ptime
  have := hT₂.ptime
  have := (hA.prod hA).prod hn.cube
  have errors := HasPatterns.splits_sparse (e := sub (ext e Ω.T) good) (G := fun p => (ν p.1.1).G 0)
    (col := fun p => (ν p.1.1).col 0) (S := fun p j => (ν p.1.1).S (.inr j)) (N := fun p => 2 ^ u p.1.1)
    (w := fun p => u p.1.1 + 2 * (ν p.1.1).w + #(ν p.1.1).Y)
    (T := fun p x => U p.1.1 p.1.2 x + (T₁ p.1.1 p.1.2 x + T₂ p.1.1 p.1.2 x)) (Chooses.pull patterns' _ ptree_sub) two
    hν''.n (hν''.rows two) hν''.Y (by ptime) (by ptime) (hν''.chunk two).two_pow (by ptime) hν''.t (by ptime) (by ptime)
    (by ptime) (fun p => (congrFun sparse p.1).mpr p.2) (fun p => (ν _).low 0)
    (fun p => le_of_eq (by simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]; ring))
    (fun p => (ν _).small 0) fun p =>
      le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)))
        (by unfold logCard; omega)) ((ν _).wide 0)
  refine (Splits.add (e := sub (ext e Ω.T) good) (S := fun p => (ν p.1.1).S) (both.pull Subtype.val ptree_sub)
    (errors.mono fun p => LocalGenerators.Nd.thin_le ∅ (ν p.1.1).G (ν p.1.1).col _ fun _ : Unit => 0)).of_remainder
    fun p r => ?_
  simp only [(by decide : ∀ x y : F2, x + (y + (x + y)) = 0)]
  exact zero_mem _

end Floors
end NoAdvice
