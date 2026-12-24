import Mathlib
import Foundations.Prob.Hiding
import Foundations.Extra

/-! # Hybrids in the order of a rank

This is the abstract part of the proof of Theorem 27.8. Suppose that bundles contain disjoint sets of keys, and that the
output of each depends otherwise only on keys of larger rank. If each output looks ideal when the other keys are fixed,
then all of them together look like independent ideal outputs (`Owned.indist`, a form of Lemma 12.21).
`indist_two_phases` joins two such arguments when the second family of outputs is computed from the first. -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Classical

variable {H : Type} [Finite H] {K : H → Type} [∀ h, Finite (K h)] [∀ h, Nonempty (K h)] {s z : ℕ} {ε : ℝ}

/-- The keys `k`, with new values `a` for those in `A`. -/
noncomputable def replace (k : ∀ h, K h) (A : Set H) (a : ∀ h : A, K h) (h : H) : K h :=
  if m : h ∈ A then a ⟨h, m⟩ else k h

omit [Finite H] [∀ h, Finite (K h)] [∀ h, Nonempty (K h)] in
theorem replace_of_mem (k : ∀ h, K h) {A : Set H} (a : ∀ h : A, K h) {h : H} (m : h ∈ A) :
    replace k A a h = a ⟨h, m⟩ := dite_eq_left m

omit [Finite H] [∀ h, Finite (K h)] [∀ h, Nonempty (K h)] in
theorem replace_of_notMem (k : ∀ h, K h) {A : Set H} (a : ∀ h : A, K h) {h : H} (m : h ∉ A) :
    replace k A a h = k h := dite_eq_right m

omit [Finite H] [∀ h, Finite (K h)] [∀ h, Nonempty (K h)] in
/-- The keys in `A` are a part of the coins that can be drawn afresh without changing the distribution. -/
theorem isPart_replace (A : Set H) : IsPart (fun (k : ∀ h, K h) (h : A) => k h) fun k => replace k A :=
  ⟨fun k a => funext fun h => replace_of_mem k a h.2, fun k => funext fun h => by simp [replace],
    fun k a a' => funext fun h => by by_cases m : h ∈ A <;> simp [replace, m]⟩

/-- The conditions for replacing bundles one at a time. Bundle `b` contains the keys `own b`, all of rank `rkB b`, and
no key is in two bundles. Its output `out b` depends only on its own keys and on keys of larger rank. When all other
keys are fixed, it is indistinguishable from the ideal output `I b`. -/
structure Owned (rk : H → ℕ) {B : Type} (own : B → Set H) (rkB : B → ℕ) {Out J : B → Type} [∀ b, Bits (Out b)]
    [∀ b, Finite (J b)] [∀ b, Nonempty (J b)] (out : ∀ b, (∀ h, K h) → Out b) (I : ∀ b, J b → Out b) (s : ℕ) (ε : ℝ) :
    Prop where
  disjoint : Pairwise fun b b' => Disjoint (own b) (own b')
  rank : ∀ b, ∀ h ∈ own b, rk h = rkB b
  dep : ∀ b k k', (∀ h, h ∈ own b ∨ rkB b < rk h → k h = k' h) → out b k = out b k'
  hide : ∀ b k, (law fun a => out b (replace k (own b) a)) ≈[s, ε] law (I b)

variable {rk : H → ℕ} {B B' : Type} [Fintype B] [Fintype B'] {own : B → Set H} {own' : B' → Set H} {rkB : B → ℕ}
  {rkB' : B' → ℕ} {Out J : B → Type} {Out' J' : B' → Type} [∀ b, Bits (Out b)] [∀ b, Finite (J b)]
  [∀ b, Nonempty (J b)] [∀ b, Bits (Out' b)] [∀ b, Finite (J' b)] [∀ b, Nonempty (J' b)]
  {out : ∀ b, (∀ h, K h) → Out b} {I : ∀ b, J b → Out b}

omit [Fintype B] in
theorem Owned.mono {s' : ℕ} {δ : ℝ} (h : Owned rk own rkB out I s ε) (hs : s' ≤ s) (he : ε ≤ δ) :
    Owned rk own rkB out I s' δ := { h with hide b k := (h.hide b k).mono hs he }

/-- Triangular replacement, a form of Lemma 12.21. The bundles are replaced in the order of increasing rank, so when a
bundle's turn comes, no other real output reads its keys. -/
theorem Owned.indist (h : Owned rk own rkB out I s ε) :
    (law fun k b => out b k) ≈[s, Fintype.card B * ε] law fun (j : ∀ b, J b) b => I b (j b) := by
  -- The hybrid `W U` has real outputs for the bundles in `U` and ideal outputs for the others.
  let W (U : Finset B) (p : (∀ h, K h) × ∀ b, J b) (b : B) : Out b := if b ∈ U then out b p.1 else I b (p.2 b)
  have bound (b) : rkB b ≤ Finset.univ.sup rkB := Finset.le_sup (Finset.mem_univ b)
  -- One step: replace a bundle `a` that has the least rank among the real ones.
  have step (a U) (ha : a ∉ U) (first : ∀ b ∈ U, Finset.univ.sup rkB - rkB b ≤ Finset.univ.sup rkB - rkB a) :
      law (W (insert a U)) ≈[s, ε] law (W U) := by
    -- Fix everything but the keys of `a` and its ideal output.
    rw [← law_comp (isPart_replace (own a)).fst.law_set, ← law_comp (isPart_update a).snd.law_set (W U)]
    refine .law_prod fun p => ?_
    have := (h.hide a p.1).map_proj (f := Function.update (W U p) a) (by fun_prop)
    convert this using 1 <;> refine law_congr fun c => funext fun b => ?_ <;> obtain rfl | ne := eq_or_ne b a
    · simp [W]
    · simp only [W, Finset.mem_insert, ne, false_or, Function.update_of_ne ne]
      split_ifs with hb
      -- Another real bundle does not read the keys of `a`: they are not its own, and their rank is not larger.
      · refine h.dep b _ _ fun o ho => replace_of_notMem _ _ fun mem => ?_
        have := first b hb
        have := bound a
        have := h.rank a o mem
        exact ho.elim (fun mem' => (h.disjoint ne).notMem_of_mem_left mem' mem) (by omega)
      · rfl
    · simp [W, ha]
    · simp [W, ne]
  -- Add up the steps.
  have := Indist.chain_insert (H := fun U => law (W U)) _ step Finset.univ
  simp only [W, Finset.mem_univ, ite_true, Finset.notMem_empty, ite_false, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at this
  rwa [law_fst fun k b => out b k, law_snd fun (j : ∀ b, J b) b => I b (j b)] at this

omit [Fintype B] in
/-- If all bundles rank below `n`, the conditions still hold after the keys of rank at least `n` are fixed to `k₀`. -/
theorem Owned.fix {n : ℕ} (h : Owned rk own rkB out I s ε) (lt : ∀ b, rkB b < n) (k₀ : ∀ h, K h) :
    Owned rk own rkB (fun b k => out b fun o => if rk o < n then k o else k₀ o) I s ε where
  disjoint := h.disjoint
  rank := h.rank
  dep b k k' e := h.dep b _ _ fun o ho => by rw [e o ho]
  hide b k := by
    convert h.hide b fun o => if rk o < n then k o else k₀ o using 4 with a
    funext o
    by_cases mem : o ∈ own b
    · simp [replace, mem, h.rank b o mem, lt]
    · simp [replace, mem]

/-- `Owned.indist` for two families of bundles with no keys in common. -/
theorem Owned.indist_pair {out' : ∀ b, (∀ h, K h) → Out' b} {I' : ∀ b, J' b → Out' b} (h : Owned rk own rkB out I s ε)
    (h' : Owned rk own' rkB' out' I' s ε) (apart : ∀ b b', Disjoint (own b) (own' b')) :
    (law fun k => (fun b => out b k, fun b => out' b k)) ≈[s, (Fintype.card B + Fintype.card B') * ε]
      law fun j : (∀ b, J b) × ∀ b, J' b => (fun b => I b (j.1 b), fun b => I' b (j.2 b)) := by
  let : ∀ b, Bits (Sum.elim Out Out' b) := Sum.rec ‹_› ‹_›
  have : ∀ b, Finite (Sum.elim J J' b) := Sum.rec ‹_› ‹_›
  have : ∀ b, Nonempty (Sum.elim J J' b) := Sum.rec ‹_› ‹_›
  have both : Owned rk (Sum.elim own own') (Sum.elim rkB rkB') (Out := Sum.elim Out Out') (J := Sum.elim J J')
      (Sum.rec out out') (Sum.rec I I') s ε := by
    refine ⟨?_, Sum.rec h.rank h'.rank, Sum.rec h.dep h'.dep, Sum.rec h.hide h'.hide⟩
    rintro (b | b) (b' | b') ne
    exacts [h.disjoint fun e => ne (congrArg _ e), apart b b', (apart b' b).symm,
      h'.disjoint fun e => ne (congrArg _ e)]
  have := both.indist.map_proj (f := fun w => (fun b => (w (.inl b) : Out b), fun b => (w (.inr b) : Out' b)))
    (.prodMk (.pi fun b => .apply (δ := Sum.elim Out Out') (.inl b))
      (.pi fun b => .apply (δ := Sum.elim Out Out') (.inr b)))
  rw [Fintype.card_sum, Nat.cast_add] at this
  exact law_equiv (Equiv.sumPiEquivProdPi (Sum.elim J J'))
    (fun j : (∀ b, J b) × ∀ b, J' b => (fun b => I b (j.1 b), fun b => I' b (j.2 b))) ▸ this

/-- Two strings are replaced in turn. The first, `E`, looks like `I` however the keys of rank at least `n` are fixed.
The second, `L`, is computed from the first and from those keys alone, by a circuit of size `z` when they are fixed. It
looks like `I'` whenever the first string is a value of `I`. Then the pair looks like independent samples of `I` and
`I'`. -/
theorem indist_two_phases {α β Ω Ω' : Type} [Bits α] [Bits β] [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
    (rk : H → ℕ) (n : ℕ) {δ : ℝ} {E : (∀ h, K h) → α} {I : Ω → α} {L : α → (∀ h, K h) → β} {I' : Ω' → β}
    (early : ∀ k₀ : ∀ h, K h, (law fun k : ∀ h, K h => E fun o => if rk o < n then k o else k₀ o) ≈[s + z, ε] law I)
    (late : ∀ j, law (L (I j)) ≈[s, δ] law I') (reads : ∀ x k k', (∀ o, n ≤ rk o → k o = k' o) → L x k = L x k')
    (circ : ∀ k, HasCirc (L · k) z) :
    (law fun k => (E k, L (E k) k)) ≈[s, ε + δ] law fun j : Ω × Ω' => (I j.1, I' j.2) := by
  -- First phase: fix the keys of rank at least `n` and replace `E`. The circuit computes `L` from it.
  have first : (law fun k => (E k, L (E k) k)) ≈[s, ε] law fun p : (∀ h, K h) × Ω => (I p.2, L (I p.2) p.1) := by
    rw [← law_comp (law_piecewise fun o => rk o < n)]
    refine .law_prod fun k₀ => ?_
    have same (x) (k : ∀ h, K h) : L x (fun o => if rk o < n then k o else k₀ o) = L x k₀ :=
      reads x _ _ fun o ho => ite_eq_right ho.not_gt
    simp only [same]
    exact (early k₀).map ((IsProj.id.hasCirc (s := 0)).prodMk (circ k₀)) (by omega)
  -- Second phase: fix the ideal first string and replace `L`.
  refine first.trans ?_
  rw [law_prod', law_prod]
  exact .bind _ fun j => (late j).map_proj (f := fun y => (I j, y)) (by fun_prop)

end Pke.IndependentFactors.Shift
