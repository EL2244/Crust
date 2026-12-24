import AlgebraicRounds

/-! Monomial look-ups (no coin) and multiset by a suffix. -/
open Finset Polynomial Module
namespace SampledLists.MonomialLookup
open UniformProbability (Pr Pr_mono)
section
variable {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {m : ℕ} (e : Basis (Fin m) (ZMod 2) K) (x : K)
/-- bit view -/
noncomputable def bit (k : Fin m) (z : K) : K := algebraMap _ K (e.repr z k)
/-- table view: bit b ↦ t b -/
noncomputable def view (t : ℕ → K) (u : K) : K := ∑ b, bit e b u * t b
/-- the product rows: u_0 = a, u_(j+1) = u_j (1 + β_j (x^(2^j) + 1)) -/
def mono (a : K) (β : ℕ → K) : ℕ → K
  | 0 => a
  | j + 1 => mono a β j * (1 + β j * (x ^ 2 ^ j + 1))
def IsBit (b : K) : Prop := b = 0 ∨ b = 1
lemma two : (1 : K) + 1 = 0 := by
  rw [← map_one (algebraMap (ZMod 2) K), ← map_add, show (1 + 1 : ZMod 2) = 0 by decide, map_zero]
lemma mono_pow (a : K) {β : ℕ → K} (h : ∀ j, IsBit (β j)) : ∀ s, ∃ i < 2 ^ s, mono x a β s = a * x ^ i
  | 0 => ⟨0, by simp, by simp [mono]⟩
  | s + 1 => by
    obtain ⟨i, h1, h2⟩ := mono_pow a h s
    rcases h s with c | c
    · exact ⟨i, by omega, by simp [mono, h2, c]⟩
    · exact ⟨i + 2 ^ s, by omega, by rw [mono, h2, c, pow_add]; linear_combination a * x ^ i * two (K := K)⟩
lemma mono_testBit (a : K) (i : ℕ) : ∀ s, mono x a (fun j => if i.testBit j then 1 else 0) s = a * x ^ (i % 2 ^ s)
  | 0 => by simp [mono, Nat.mod_one]
  | s + 1 => by
    rw [mono, mono_testBit a i s, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ s) with c | c
    · simp [c]
    · simp only [c, decide_true, ite_true, mul_one, pow_add]; linear_combination a * x ^ (i % 2 ^ s) * two (K := K)
variable {e x} (he : ∀ b, e b = x ^ (b : ℕ))
include he
lemma bit_pow {i : ℕ} (hi : i < m) (k) : bit e k (x ^ i) = if i = k then 1 else 0 := by
  rw [bit, ← he ⟨i, hi⟩, e.repr_self, Finsupp.single_apply]
  simp [Fin.ext_iff]
lemma view_pow {i : ℕ} (hi : i < m) (t) : view e t (x ^ i) = t i := by
  rw [view, sum_eq_single ⟨i, hi⟩] <;> simp +contextual [bit_pow he hi, Fin.ext_iff, eq_comm]
omit he
variable (e x)
/-- a cell: a live flag, sl low and sh high index bits; nk chunks of m entries are read -/
structure Cell (K : Type) where
  live : K
  (lo hi : ℕ → K)
def Cell.Bits (c : Cell K) : Prop := IsBit c.live ∧ (∀ j, IsBit (c.lo j)) ∧ ∀ j, IsBit (c.hi j)
variable (sl sh nk : ℕ)
/-- Σ_k bit_k(z) T_k(u) -/
noncomputable def look (c : Cell K) (t : ℕ → K) : K :=
  ∑ k : Fin m with k.1 < nk, bit e k (mono x c.live c.hi sh) * view e (fun b => t (m * k + b)) (mono x 1 c.lo sl)
variable {e x sl sh nk} (hl : 2 ^ sl ≤ m) (hh : 2 ^ sh ≤ m)
include he hl hh
lemma cell {c : Cell K} (h : c.Bits) : ∃ i < 2 ^ sl, ∃ j < 2 ^ sh, mono x 1 c.lo sl = x ^ i ∧
    (∀ k, bit e k (mono x c.live c.hi sh) = if c.live = 1 ∧ j = k.1 then 1 else 0) ∧
    ∀ t, c.live = 1 → j < nk → look e x sl sh nk c t = t (m * j + i) := by
  obtain ⟨i, i1, i2⟩ := mono_pow x 1 h.2.1 sl
  obtain ⟨j, j1, j2⟩ := mono_pow x c.live h.2.2 sh
  have b : ∀ k, bit e k (mono x c.live c.hi sh) = if c.live = 1 ∧ j = k.1 then 1 else 0 := fun k => by
    rw [j2]
    rcases h.1 with c | c
    · simp [c, bit]
    · simp [c, bit_pow he (j1.trans_le hh)]
  refine ⟨i, i1, j, j1, by simpa using i2, b, fun t a n => ?_⟩
  simp only [look, b, i2, one_mul, view_pow he (i1.trans_le hl)]
  rw [sum_eq_single ⟨j, j1.trans_le hh⟩] <;> simp +contextual [a, n, Fin.ext_iff, eq_comm]

/-- **look-up**: ONE index for all words w of a live cell -/
theorem lookup_one_index {Wd : Type} {c : Cell K} (h : c.Bits) (hk : 2 ^ sh ≤ nk) {A : Wd → K} {T : ℕ → Wd → K}
    (row : ∀ w, c.live * A w = look e x sl sh nk c (T · w)) (lv : c.live = 1) :
    ∃ i < 2 ^ sl, ∃ j < 2 ^ sh, A = T (m * j + i) := by
  obtain ⟨i, i1, j, j1, -, -, r⟩ := cell (nk := nk) he hl hh h
  exact ⟨i, i1, j, j1, funext fun w => by simpa [lv, r _ lv (j1.trans_le hk)] using row w⟩

/-- **listed look-up**: every listed item is the s of a live cell -/
theorem lookup_listed_cover {Wd I : Type} [Fintype I] {c : I → Cell K} (h : ∀ i, (c i).Bits) {s : I → Wd → K} {l : ℕ → Wd → K} {n : ℕ}
    (hk : nk ≤ m) (hn : n ≤ m * nk) (row : ∀ i w, (c i).live * s i w = look e x sl sh nk (c i) (l · w))
    (cov : ∀ k : Fin m, k.1 < nk → ∑ i, bit e k (mono x (c i).live (c i).hi sh) * mono x 1 (c i).lo sl =
      ∑ b : Fin m with m * k.1 + b.1 < n, x ^ (b : ℕ)) {j : ℕ} (hj : j < n) : ∃ i, (c i).live = 1 ∧ s i = l j := by
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) hl
  have k1 : j / m < nk := Nat.div_lt_of_lt_mul (hj.trans_le hn)
  choose a a1 b b1 u z r using fun i => cell (nk := nk) he hl hh (h i)
  have sb : ∀ {A : Type} (S : Finset A) (f : A → K) k, bit e k (∑ y ∈ S, f y) = ∑ y ∈ S, bit e k (f y) :=
    fun S f k => by simp [bit, map_sum]
  have := congrArg (bit e ⟨j % m, Nat.mod_lt _ m0⟩) (cov ⟨j / m, k1.trans_le hk⟩ k1)
  rw [sb, sb, sum_eq_single (⟨j % m, Nat.mod_lt _ m0⟩ : Fin m) (s := filter _ _)
    (fun y _ ne => by rw [bit_pow he y.2, ite_eq_right fun q => ne (Fin.ext q)]) (by simp [Nat.div_add_mod, hj]),
    bit_pow he (Nat.mod_lt _ m0), ite_eq_left rfl] at this
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (this ▸ one_ne_zero)
  rw [z, u] at hi
  split_ifs at hi with q
  · rw [one_mul, bit_pow he ((a1 i).trans_le hl)] at hi
    have e1 : a i = j % m := by simpa using hi
    have e2 : b i = j / m := q.2
    refine ⟨i, q.1, funext fun w => ?_⟩
    have := row i w
    rwa [r i _ q.1 (e2 ▸ k1), q.1, one_mul, e1, e2, Nat.div_add_mod] at this
  · simp [bit] at hi

/-- completeness of the look-ups: S = the live cells, ix numbers them by the list -/
theorem lookup_complete {Wd I : Type} [Fintype I] [DecidableEq I] {s : I → Wd → K} {l : ℕ → Wd → K} {n : ℕ} (hm : m ≤ 2 ^ sl)
    (hk : nk ≤ 2 ^ sh) (hn : n ≤ m * nk) (S : Finset I) (ix : I → ℕ) (bj : Set.BijOn ix S (Set.Iio n)) (hs : ∀ i ∈ S, s i = l (ix i)) :
    ∃ c : I → Cell K, (∀ i, (c i).Bits) ∧ (∀ i w, (c i).live * s i w = look e x sl sh nk (c i) (l · w)) ∧
      ∀ k : Fin m, ∑ i, bit e k (mono x (c i).live (c i).hi sh) * mono x 1 (c i).lo sl =
        ∑ b : Fin m with m * k.1 + b.1 < n, x ^ (b : ℕ) := by
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) hl
  have ib : ∀ (p : Prop) [Decidable p], IsBit (if p then (1 : K) else 0) := fun p _ => by by_cases p <;> simp [IsBit, *]
  have k1 : ∀ i ∈ S, ix i / m < nk := fun i h => Nat.div_lt_of_lt_mul (lt_of_lt_of_le (bj.1 h) hn)
  have z : ∀ i k, bit e k ((if i ∈ S then 1 else 0) * x ^ (ix i / m % 2 ^ sh)) = if i ∈ S ∧ ix i / m = k.1 then 1 else 0 := fun i k => by
    by_cases h : i ∈ S
    · simp [h, Nat.mod_eq_of_lt ((k1 i h).trans_le hk), bit_pow he ((k1 i h).trans_le (hk.trans hh))]
    · simp [h, bit]
  have u : ∀ i, ix i % m % 2 ^ sl = ix i % m := fun i => Nat.mod_eq_of_lt ((Nat.mod_lt _ m0).trans_le hm)
  refine ⟨fun i => ⟨if i ∈ S then 1 else 0, fun j => if (ix i % m).testBit j then 1 else 0,
    fun j => if (ix i / m).testBit j then 1 else 0⟩, fun i => ⟨ib _, fun _ => ib _, fun _ => ib _⟩, fun i w => ?_, fun k => ?_⟩
  · simp only [look, mono_testBit, z, u, one_mul, view_pow he (Nat.mod_lt _ m0)]
    by_cases h : i ∈ S
    · rw [sum_eq_single ⟨_, (k1 i h).trans_le (hk.trans hh)⟩] <;>
        simp +contextual [h, hs i h, k1 i h, Fin.ext_iff, eq_comm, Nat.div_add_mod]
    · simp [h]
  · simp only [mono_testBit, z, u]
    simp only [one_mul, ite_mul, zero_mul, ← sum_filter]
    refine sum_bij (fun i _ => ⟨ix i % m, Nat.mod_lt _ m0⟩) (fun i h => ?_) (fun i h j h' q => ?_) (fun b h => ?_) fun _ _ => rfl
    · simp only [mem_filter, mem_univ, true_and] at h ⊢
      rw [← h.2, Nat.div_add_mod]; exact bj.1 h.1
    · simp only [mem_filter, mem_univ, true_and, Fin.mk.injEq] at h h' q
      exact bj.2.1 h.1 h'.1 (by rw [← Nat.div_add_mod (ix i) m, h.2, q, ← h'.2, Nat.div_add_mod])
    · obtain ⟨i, i1, i2⟩ := bj.2.2 (mem_filter.1 h).2
      exact ⟨i, by simpa [i2, Nat.mul_add_div m0, Nat.div_eq_of_lt b.2] using i1, by simp [i2, Nat.mod_eq_of_lt b.2]⟩
end

section
variable {K : Type} [Field K] [Fintype K]
/-- weighted degree: coefficient k has degree ≤ d (n - k) -/
def WD (d n : ℕ) (p : K[X][X]) : Prop := ∀ k, p.coeff k ≠ 0 → (p.coeff k).natDegree + d * k ≤ d * n
lemma WD.add {d n} {p r : K[X][X]} (a : WD d n p) (b : WD d n r) : WD d n (p + r) := fun k h => by
  rw [coeff_add] at h ⊢
  by_cases c : p.coeff k = 0
  · simp only [c, zero_add] at h ⊢; exact b k h
  by_cases c' : r.coeff k = 0
  · simp only [c', add_zero]; exact a k c
  have := natDegree_add_le (p.coeff k) (r.coeff k)
  have := a k c; have := b k c'; omega
lemma wd_prod {d : ℕ} (S : Multiset K[X]) : (∀ s ∈ S, s.natDegree ≤ d) → ∀ n, S.card ≤ n → WD d n (S.map fun s => X - C s).prod := by
  induction S using Multiset.induction with
  | empty => intro _ n _ k h; cases k <;> simp_all [coeff_one]
  | cons s S ih =>
    intro h n hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    have w := ih (fun t e => h t (by simp [e])) n (by simpa using hn)
    rw [Multiset.map_cons, Multiset.prod_cons, sub_eq_add_neg, add_mul, ← map_neg]
    refine .add (fun k e => ?_) fun k e => ?_
    · cases k with
      | zero => simp at e
      | succ k => rw [coeff_X_mul] at e ⊢; have := w k e; linarith
    · rw [coeff_C_mul] at e ⊢
      have := w k (right_ne_zero_of_mul e)
      have := natDegree_mul_le (p := -s) (q := (S.map fun s => X - C s).prod.coeff k)
      have := h s (by simp)
      rw [natDegree_neg] at *; linarith
lemma Pr_wd {d n} (hd : 1 ≤ d) {p : K[X][X]} (h : WD d n p) (h0 : p ≠ 0) :
    Pr (fun c : K × K => (p.map (evalRingHom c.1)).eval c.2 = 0) ≤ (d * n : ℕ) / (Fintype.card K : ℚ) := by
  have l := leadingCoeff_ne_zero.2 h0
  refine le_trans (Pr_step (fun x : K => p.leadingCoeff.eval x = 0) (fun c : K × K => (p.map (evalRingHom c.1)).eval c.2 = 0)
    (c := p.natDegree / (Fintype.card K : ℚ)) (by positivity) fun x hx => ?_) ?_
  · refine Pr_poly (g := p.map (evalRingHom x)) (fun z => hx ?_) natDegree_map_le
    have := congrArg (coeff · p.natDegree) z
    simp only [coeff_map, coeff_zero] at this
    exact this
  · have a := Pr_poly l le_rfl
    have b : p.leadingCoeff.natDegree + p.natDegree ≤ d * n :=
      le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hd) _) (h _ l)
    have c : ((p.leadingCoeff.natDegree : ℚ) + p.natDegree) / Fintype.card K ≤ (d * n : ℕ) / (Fintype.card K : ℚ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast b) (by positivity)
    rw [add_div] at c; linarith

/-- **multiset by a suffix** (algebraic step): cells and list items are words of d + 1 elements; coins (de, gam) -/
theorem multiset_by_suffix [DecidableEq K] {d N n : ℕ} (hd : 1 ≤ d) (hn : n ≤ N) (s : Fin N → Fin (d + 1) → K) (b : Fin N → K) (hb : ∀ i, IsBit (b i))
    (l : Fin n → Fin (d + 1) → K) (ne : (univ.filter (b · = 1)).val.map s ≠ univ.val.map l) :
    Pr (fun c : K × K => ∏ i, (1 + b i * (c.2 - ∑ t, s i t * c.1 ^ (t : ℕ) - 1)) = ∏ j, (c.2 - ∑ t, l j t * c.1 ^ (t : ℕ))) ≤
      (d * N : ℕ) / (Fintype.card K : ℚ) := by
  let P : (Fin (d + 1) → K) → K[X] := fun w => ∑ t : Fin (d + 1), monomial t (w t)
  have inj : Function.Injective P := fun w w' q => funext fun t => by
    simpa [P, coeff_monomial, Fin.val_inj] using congrArg (coeff · t) q
  let Q : Multiset (Fin (d + 1) → K) → K[X][X] := fun S => ((S.map P).map fun s => X - C s).prod
  have w : ∀ S, S.card ≤ N → WD d N (Q S) := fun S h => wd_prod _ (fun p e => by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 e
    exact natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_monomial_le _).trans (by omega)) N (by simpa)
  have ev : ∀ S (c : K × K), ((Q S).map (evalRingHom c.1)).eval c.2 = (S.map fun y => c.2 - ∑ t : Fin (d + 1), y t * c.1 ^ (t : ℕ)).prod :=
    fun S c => by simp [Q, P, Polynomial.map_multiset_prod, eval_multiset_prod, eval_finsetSum, Polynomial.map_sum]
  refine le_trans (Pr_mono fun c q => ?_) (Pr_wd hd (p := Q ((univ.filter (b · = 1)).val.map s) + -Q (univ.val.map l))
    ((w _ (by rw [Multiset.card_map]; exact (card_le_univ _).trans_eq (Fintype.card_fin N))).add fun k e => by simpa using w _ (by simpa) k (by simpa using e)) fun z => ne ?_)
  · rw [Polynomial.map_add, Polynomial.map_neg, eval_add, eval_neg, ev, ev, add_neg_eq_zero, Multiset.map_map, Multiset.map_map]
    refine Eq.trans ?_ q
    change ∏ i ∈ univ.filter (b · = 1), _ = _
    rw [prod_filter]
    exact prod_congr rfl fun i _ => by rcases hb i with y | y <;> simp [y]
  · have := congrArg roots (add_neg_eq_zero.1 z)
    simp only [Q, roots_multiset_prod_X_sub_C] at this
    exact Multiset.map_injective inj this
end
end SampledLists.MonomialLookup
#print axioms SampledLists.MonomialLookup.lookup_one_index
#print axioms SampledLists.MonomialLookup.lookup_listed_cover
#print axioms SampledLists.MonomialLookup.lookup_complete
#print axioms SampledLists.MonomialLookup.multiset_by_suffix
