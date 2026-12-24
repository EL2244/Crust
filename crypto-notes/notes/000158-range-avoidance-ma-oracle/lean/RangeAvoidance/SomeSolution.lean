import RangeAvoidance.Statements
import RangeAvoidance.Tree
import RangeAvoidance.Oracles.Machines

/-!
# Some solution, from spot checks (Proposition 7.1)

Take the tree with one leaf for each string of `2 N` bits. The error of a node is the fraction of the leaves below it that
its best label gets wrong. It is large at the root, by counting. We move to a child as long as one has nearly as large an
error. If we reach a leaf, its string has no preimage. Otherwise we find good labels for both children. This pair has
no preimage, since a preimage would be a good label for the parent.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

namespace SpotChecks

variable {N : ℕ} (G : Str N → Str (2 * N))

/-- The cost of the label `τ`, for the node at the depth `d` above `a`, at the leaf that `r` picks. A wrong leaf costs `32 N ^ 2`,
so that the `ϑ = 1 / (4 N)` of the paper is `8 N`. -/
def cost (d : ℕ) (a : Str (2 * N)) (τ : Str N) (r : Str (2 * N)) : ℕ :=
  if G (expand G τ ((List.ofFn r).drop d)) ≠ splice d a r then 32 * N ^ 2 else 0

/-- The cost of the pair `y` of labels for the two children. -/
def pairCost (d : ℕ) (a y r : Str (2 * N)) : ℕ := cost G (d + 1) (setBit a d (orZero r d)) (slot N N y (orZero r d).val) r

/-- The expectation of a cost over a random leaf. -/
abbrev mean (f : Str (2 * N) → ℕ) : ℝ := (unif (Str (2 * N))).ex fun r => (f r : ℝ)

/-- The error of the node is above its height times `ϑ`. -/
def High (d : ℕ) (a : Str (2 * N)) : Prop := ∀ τ, (8 * N * (2 * N - d) : ℕ) < mean (cost G d a τ)

/-- The error of the node is at most a little more than that. -/
def Low (d : ℕ) (a : Str (2 * N)) : Prop := ∃ τ, mean (cost G d a τ) < (8 * N * (2 * N - d) : ℕ) + 1

variable {G} {d : ℕ} {a : Str (2 * N)}

theorem cost_le {τ r} : cost G d a τ r ≤ 32 * N ^ 2 := by unfold cost; split <;> omega

theorem high_root (two : 2 ≤ N) : High G 0 a := fun τ => by
  have few : (unif (Str (2 * N))).pr (fun r => G (expand G τ (List.ofFn r)) = r) ≤ 1 / 4 := by
    refine (Law.pr_mono _ fun r eq => ⟨_, eq.symm⟩).trans ((Law.pr_exists_le_card_mul_const _
      (E := fun x r => r = G x) fun x => (pr_unif_eq (G x)).le).trans ?_)
    have : (2 : ℝ) ^ 2 ≤ 2 ^ N := pow_le_pow_right₀ one_le_two two
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [two_mul, pow_add, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have pos : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (by omega)) 2
  simp only [mean, cost, Nat.cast_ite, Law.ex_ite, splice_zero, List.drop_zero, Law.pr_not, Nat.sub_zero, ne_eq]
  push_cast
  nlinarith

theorem High.leaf (high : High G (2 * N) a) (τ : Str N) : G τ ≠ a := fun eq => by
  simpa [mean, cost, splice_all, List.drop_of_length_le, expand, eq] using high τ

/-- A label costs as much as the pair to which it expands. -/
theorem pairCost_apply (lt : d < 2 * N) (τ : Str N) : pairCost G d a (G τ) = cost G d a τ := funext fun r => by
  rw [pairCost, cost, cost, orZero, dite_eq_left lt, splice_succ, List.drop_eq_getElem_cons (i := d) (by simpa using lt),
    List.getElem_ofFn]
  rfl

/-- A pair costs the average of its two labels. -/
theorem mean_pairCost (lt : d < 2 * N) (σ : F2 → Str N) : mean (pairCost G d a (join (2 * N) σ)) =
    (mean (cost G (d + 1) (setBit a d 0) (σ 0)) + mean (cost G (d + 1) (setBit a d 1) (σ 1))) / 2 := by
  have parts (b : F2) : slot N N (join (2 * N) σ) b.val = σ b :=
    congrFun (child_eq (G := fun _ => join (2 * N) σ) (τ := σ 0) (Nat.mul_comm N 2).le rfl) b
  have set (r : Str (2 * N)) (b : F2) :
      pairCost G d a (join (2 * N) σ) (Function.update r ⟨d, lt⟩ b) = cost G (d + 1) (setBit a d b) (σ b) r := by
    have later (i : Fin (2 * N)) (h : d < i.val) : Function.update r ⟨d, lt⟩ b i = r i :=
      Function.update_of_ne (fun eq => h.ne' (congrArg Fin.val eq)) _ _
    have path : (List.ofFn (Function.update r ⟨d, lt⟩ b)).drop (d + 1) = (List.ofFn r).drop (d + 1) :=
      List.ext_getElem (by simp) fun i _ _ => by
        simp only [List.getElem_drop, List.getElem_ofFn]
        exact later _ (by dsimp only; omega)
    have leaf (x) : splice (d + 1) x (Function.update r ⟨d, lt⟩ b) = splice (d + 1) x r := funext fun i => by
      unfold splice
      split
      exacts [rfl, later i (by omega)]
    rw [pairCost, orZero, dite_eq_left lt, Function.update_self, parts, cost, path, leaf, cost]
  unfold mean
  rw [unif_pi, Law.ex_pi_update _ ⟨d, lt⟩]
  simp only [set, ex_unif_F2, Law.ex_div_const, Law.ex_add]

section
variable {α Ω : Type} {e : α → Tree} {K : Questions Ω} {N d : α → ℕ} {G : ∀ p, Ω → Str (N p) → Str (2 * N p)}
  {a r : ∀ p, Str (2 * N p)} {τ : ∀ p, Str (N p)}

theorem computes_cost (hG : Evaluates e G K) (hd : PTime e d) (ha : PTime e a) (hτ : PTime e τ) (hr : PTime e r) :
    Computes e K fun p ω => cost (G p ω) (d p) (a p) (τ p) (r p) := by
  have := hG.inputs
  exact (hG.after (hG.expand (path := fun p => (List.ofFn (r p)).drop (d p)) hτ (by ptime))).apply
    (fun p y => if y ≠ splice (d p) (a p) (r p) then 32 * N p ^ 2 else 0) (by ptime)

/-- One question about a node. -/
theorem low_or_high (hG : Evaluates e G K) (hd : PTime e d) (ha : PTime e a) :
    FindsIn e K.merlin (fun _ => 1) fun p ω (b : Bool) => if b then Low (G p ω) (d p) (a p) else High (G p ω) (d p) (a p) := by
  have := hG.inputs
  exact .ask (askable_threshold (cost := fun p ω => cost (G p ω) (d p) (a p)) (M := fun p => 32 * N p ^ 2)
    (t := fun p => 8 * N p * (2 * N p - d p)) (computes_cost hG.weaken hd.weaken ha.weaken PTime.var.fst PTime.var.snd)
    hG.inputs hG.outputs (by ptime) (fun _ _ _ _ => cost_le) (by ptime))

/-- After `t` rounds of the descent we are at a node of high error: at the depth `t`, or earlier with two low children. -/
def Descended {N : ℕ} (G : Str N → Str (2 * N)) (t d : ℕ) (a : Str (2 * N)) : Prop :=
  High G d a ∧ (d = t ∨ d < t ∧ Low G (d + 1) (setBit a d 0) ∧ Low G (d + 1) (setBit a d 1))

/-- The descent takes two questions for each level. -/
theorem descend (hG : Evaluates e G K) : FindsIn e K.merlin (fun p => (1 + 1) * (2 * N p))
    fun p ω (s : Fin (2 * N p + 1) × Str (2 * N p)) => 2 ≤ N p → Descended (G p ω) (2 * N p) s.1.val s.2 := by
  have := hG.inputs
  refine (FindsIn.loop (x := fun p => ((⟨0, Nat.succ_pos _⟩ : Fin (2 * N p + 1)), fun _ : Fin (2 * N p) => (0 : F2)))
    (fun p ω t s => Descended (G p ω) t s.1.val s.2) (by ptime) hG.outputs (.const (1 + 1)) (by ptime) ?_).mono
    fun _ _ _ h two => h ⟨high_root two, .inl rfl⟩
  have hG' := (hG.weaken (ι := fun _ => ℕ)).weaken (ι := fun q => Fin (2 * N q.1 + 1) × Str (2 * N q.1))
  refine (low_or_high (d := fun q => q.1.2 + 1) (a := fun q => setBit q.2.2 q.1.2 0) hG' (by ptime) (by ptime)).bind
    (b := fun _ => 1) (.const 1) <|
    (low_or_high (d := fun q => q.1.1.2 + 1) (a := fun q => setBit q.1.2.2 q.1.1.2 1) (hG'.weaken (ι := fun _ => Bool))
      (by ptime) (by ptime)).map (fun q b => if q.1.2.1.val ≠ q.1.1.2 ∨ q.2 = true ∧ b = true then q.1.2 else
        (⟨min (q.1.1.2 + 1) (2 * N q.1.1.1), Nat.lt_succ_of_le (min_le_right _ _)⟩,
          setBit q.1.2.2 q.1.1.2 (if q.2 = true then 1 else 0))) (by ptime) ?_
  rintro ⟨⟨⟨p, t⟩, d, a⟩, b⟩ ω b' right left lt ⟨high, eq | ⟨early, low⟩⟩
  · dsimp only at eq lt left right high ⊢
    have next : min (t + 1) (2 * N p) = t + 1 := min_eq_left lt
    cases b
    · simpa [Descended, next, eq] using left
    cases b'
    · simpa [Descended, next, eq] using right
    · rw [ite_eq_left (.inr ⟨rfl, rfl⟩)]
      exact ⟨high, .inr (eq.symm ▸ ⟨t.lt_succ_self, left, right⟩)⟩
  · dsimp only at early ⊢
    rw [ite_eq_left (.inl early.ne)]
    exact ⟨high, .inr ⟨Nat.lt_succ_of_lt early, low⟩⟩

/-- The descent, and then a prefix search for the pair. -/
theorem finds_missing (hG : Evaluates e G K) : FindsIn e K.merlin (fun p => (1 + 1) * (2 * N p) + 2 * N p)
    fun p ω y => 2 ≤ N p → Misses (G p ω) y := by
  have := hG.inputs
  have hG' := hG.weaken (ι := fun p => Fin (2 * N p + 1) × Str (2 * N p))
  refine (descend hG).bind hG.outputs <|
    (FindsIn.prefix_search (e := ext e fun p => Fin (2 * N p + 1) × Str (2 * N p)) (K := K)
      (cost := fun q ω => pairCost (G q.1 ω) q.2.1.val q.2.2) (M := fun q => 32 * N q.1 ^ 2)
      (t := fun q => 8 * N q.1 * (2 * N q.1 - (q.2.1.val + 1)) + 1)
      (by unfold pairCost; exact computes_cost hG'.weaken (by ptime) (by ptime) (by ptime) PTime.var.snd)
      hG'.outputs hG'.outputs (by ptime) (fun _ _ _ _ => cost_le) (by ptime)).map
      (fun q y => List.ofFn (if q.2.1.val = 2 * N q.1 then q.2.2 else y)) (by ptime) ?_
  rintro ⟨p, d, a⟩ ω y cheap descended two
  dsimp only at cheap descended two ⊢
  refine ⟨List.length_ofFn, fun τ eq => ?_⟩
  replace eq := List.ofFn_injective eq
  obtain ⟨high, leaf | ⟨lt, ⟨τ₀, low₀⟩, τ₁, low₁⟩⟩ := descended two
  · exact (leaf ▸ high : High _ (2 * N p) a).leaf τ (eq.trans (ite_eq_left leaf))
  · have low := cheap ⟨join _ fun b => if b = 0 then τ₀ else τ₁, (mean_pairCost lt _).trans_lt (by
      rw [ite_eq_left rfl, ite_eq_right one_ne_zero, Nat.cast_succ]; linarith)⟩
    rw [← eq.trans (ite_eq_right lt.ne), pairCost_apply lt, ← Nat.cast_add] at low
    have := Nat.cast_lt.1 ((high τ).trans low)
    rw [show 2 * N p - d.val = 2 * N p - (d.val + 1) + 1 by omega, Nat.mul_succ] at this
    omega

end

end SpotChecks

/-- **Proposition 7.1.** -/
theorem some_solution : SomeSolution := by
  have circuits : Evaluates (enc : (Σ N, Netlist (Fin N) (Fin (2 * N))) → Tree) (fun G _ => G.2.run) (.to ∅) :=
    ⟨by ptime, by ptime, .of_ptime (by polytime)⟩
  obtain ⟨ok, out, rounds, askable, hout, right⟩ := SpotChecks.finds_missing circuits
  obtain ⟨Q, inMA, M, fast, count, runs⟩ := exists_machine rounds askable hout
  refine ⟨Q, prMAWith_empty ▸ inMA, M, fast, fun N G two => ⟨by rw [count]; dsimp only; omega, fun O consistent => ?_⟩⟩
  obtain ⟨l, len, dialogue, eq⟩ := runs O consistent ⟨N, G⟩
  exact eq ▸ right ⟨N, G⟩ () l len.ge dialogue two

end RangeAvoidance
