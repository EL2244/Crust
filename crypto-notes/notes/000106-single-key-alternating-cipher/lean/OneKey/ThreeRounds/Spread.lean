import OneKey.ThreeRounds.Predictions

/-!
# Chains that are spread out

Suppose that no inner entry lies on many of the chosen chains. Sample the ends so thinly that an inner entry is left with
about half a chain. Each chain is assigned to the later of the queries that reveal its inner entries, and three quarters
of the surviving chains give hits of their own. The supply of predictions is fixed, so compression shows that there are
few chains.
-/

noncomputable section
namespace OneKey.ThreeRounds.Middle
open Cryptography Equiv Finset Real

variable {ι K X A : Type} [DecidableEq ι] [Fintype K] [DecidableEq X] (w : Middle ι K X)

/-- One chain for each key `k ∈ F`, with at most `d` of them on any inner entry. These keys have at most `m` halves. -/
structure IsSpread (h : History ι X) (V U : Finset X) (d m : ℝ) (F : Finset K) (e e' : K → X × X) : Prop where
  chain : ∀ k ∈ F, w.IsChain h V U k (e k) (e' k)
  left : ∀ k ∈ F, degree F e k ≤ d
  right : ∀ k ∈ F, degree F e' k ≤ d
  narrow : ∀ k ∈ F, w.halves h V k + w.flip.halves h U k ≤ m

variable {w} [Fintype X] {n q : ℕ}

section
variable {h past : History ι X} {V U : Finset X} {d m p : ℝ} {F : Finset K} {e e' : K → X × X} {ω : World ι X}

omit [Fintype X] in
theorem IsSpread.flip (s : w.IsSpread h V U d m F e e') : w.flip.IsSpread h U V d m F e' e :=
  ⟨fun k hk => (s.chain k hk).flip, s.right, s.left, fun k hk => (add_comm _ _).trans_le (s.narrow k hk)⟩

/-- The rate `p` leaves an entry about half a chain, rarely keeps two chains through one end, and leaves a key many
halves. -/
structure GoodRate (n : ℕ) (d m p : ℝ) : Prop where
  pos : 0 < p
  le_one : p ≤ 1
  nonneg : 0 ≤ d
  thin : d * p ^ 2 + n * p ≤ 64 / 125
  thick : 10 ^ 5 ≤ p * m

/-- A step that completes the chains `k ∈ G` on the left is a hit with probability nearly `¾ |G| p²`. -/
theorem IsSpread.pr_completesLeft (spread : w.IsSpread h V U d m F e e') (rate : GoodRate n d m p) (c : Consistent ω h)
    (apart : w.Apart n ω) (earlier : past ⊆ h) {s : Step ι X} {G : Finset K} (sub : G ⊆ F)
    (new : ∀ k ∈ G, e k ∈ table [s] w.σ ∧ e' k ∈ table past w.τ) :
    37 / 50 * p ^ 2 * #G ≤ ((sample p V).prod (sample p U)).pr fun z => w.CompletesLeft (11 / 10 * (p * m)) z past s := by
  have h0 := rate.pos.le
  have chain (k : K) (hk : k ∈ G) := spread.chain k (sub hk)
  have same {k k' : K} (hk : k ∈ G) (hk' : k' ∈ G) : e k = e k' := eq_of_mem_table_single (new k hk).1 (new k' hk').1
  have survives := pr_some_survives h0 rate.le_one h0 rate.le_one (c := n) (fun k hk => (chain k hk).first)
    (fun k hk => (chain k hk).last) (fun k hk k' hk' eq => key_eq w.hα.symm (eq.trans (by rw [same hk hk'])))
    fun k hk => le_trans (card_le_card fun k' hk' => by
      obtain ⟨hk', eq⟩ := mem_filter.1 hk'
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← eq, apply_symm_apply, c.contains _ _ (chain k' hk').right, same hk hk', (chain k' hk').join])
      ((apart ((w.β k).symm (e' k).1) (e k).2).trans n.le_succ)
  have dropped := Law.pr_exists_mem_le_card_mul _ G fun k hk =>
    pr_survives_and_exceeds h0 rate.le_one (chain k hk).first (chain k hk).last (w.α k · ∈ inputs (table past w.σ))
      (w.β k · ∈ inputs (table past w.τ)) (mul_le_mul_of_nonneg_left (le_trans (add_le_add
        (Nat.cast_le.2 (w.halves_mono earlier V k)) (Nat.cast_le.2 (w.flip.halves_mono earlier U k)))
        (spread.narrow k (sub hk))) h0) rate.thick
  have either := survives.trans ((Law.pr_le_add _ (F := fun z => w.CompletesLeft (11 / 10 * (p * m)) z past s)
    fun z ⟨k, hk, ends⟩ => (le_or_gt _ _).imp
      (fun room => ⟨k, _, (new k hk).1, _, (new k hk).2, ends.1, ends.2, (chain k hk).join, room⟩)
      fun full => ⟨k, hk, ends, full⟩).trans (add_le_add le_rfl dropped))
  have few := mul_le_mul_of_nonneg_right (card_revealed_le rate.nonneg spread.left sub fun k hk => (new k hk).1)
    (sq_nonneg p)
  have := mul_le_mul_of_nonneg_left (by linarith [rate.thin] : #G * p ^ 2 + n * p ≤ 64 / 125)
    (by positivity : 0 ≤ #G * p ^ 2)
  linarith

variable [DecidableEq K]

theorem IsSpread.le_ex_hits (spread : w.IsSpread h V U d m F e e') (rate : GoodRate n d m p) (c : Consistent ω h)
    (apart : F.Nonempty → w.Apart n ω ∧ w.flip.Apart n ω) :
    37 / 50 * p ^ 2 * #F ≤ ((sample p V).prod (sample p U)).ex fun z => hits (w.Completes (11 / 10 * (p * m)) z) h := by
  let complete (h : History ι X) := {k ∈ F | e k ∈ table h w.σ ∧ e' k ∈ table h w.τ}
  rw [← show complete h = F from filter_true_of_mem fun k hk => ⟨(spread.chain k hk).left, (spread.chain k hk).right⟩]
  refine ThreeRounds.le_ex_hits _ _ (by positivity) complete (by simp [complete]) h fun s past within => ?_
  have earlier := List.subset_of_cons_subset within
  have sub : complete (s :: past) \ complete past ⊆ F := sdiff_subset.trans (filter_subset _ _)
  obtain none | some := (complete (s :: past) \ complete past).eq_empty_or_nonempty
  · simpa [none] using Law.pr_nonneg _ _
  replace apart := apart (some.mono sub)
  by_cases side : s.letter.1 = w.τ.1
  · rw [← Law.prod_map_swap, Law.pr_map]
    refine (spread.flip.pr_completesLeft rate c apart.2 earlier (s := s) sub fun k hk => ?_).trans
      (Law.pr_mono _ fun _ => .inr)
    have : e k ∉ table [s] w.σ := fun he => w.distinct ((fst_eq_of_mem_table_single he).symm.trans side)
    simp only [complete, mem_sdiff, mem_filter, mem_table_cons (past := past), flip] at hk ⊢
    tauto
  · refine (spread.pr_completesLeft rate c apart.1 earlier (s := s) sub fun k hk => ?_).trans (Law.pr_mono _ fun _ => .inl)
    have : e' k ∉ table [s] w.τ := fun he => side (fst_eq_of_mem_table_single he)
    simp only [complete, mem_sdiff, mem_filter, mem_table_cons (past := past)] at hk
    tauto

end

theorem goodRate (R : Regime n q) : GoodRate n (crowd n q ^ 2) (√(2 ^ n) / 4) (7 / 10 / crowd n q) := by
  have lower := le_crowd n q
  have hn := R.le_n
  have pos : 0 < crowd n q := by linarith
  refine ⟨by positivity, div_le_one_of_le₀ (by linarith) pos.le, sq_nonneg _, ?_, ?_⟩
  · have : n * (7 / 10 / crowd n q) ≤ 7 / 320 := by rw [← mul_div_assoc, div_le_iff₀ pos]; linarith
    rw [← mul_pow, mul_div_cancel₀ _ pos.ne']
    linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ pos]
    linarith [R.crowd_le]

/-- **Few chains are spread out** (Lemma 11.5). -/
theorem few_spread [Fintype ι] [DecidableEq K] {D : QueryAlg (ι × Bool × X) X A} (S : Setting n q D)
    (hK : Fintype.card K ≤ 2 ^ n) {V U : World ι X → Finset X} (hV : ∀ ω, #(V ω) ≤ q) (hU : ∀ ω, #(U ω) ≤ q)
    {F : World ι X → Finset K} {e e' : World ι X → K → X × X}
    (spread : ∀ ω, w.IsSpread (history D ω) (V ω) (U ω) (crowd n q ^ 2) (√(2 ^ n) / 4) (F ω) (e ω) (e' ω))
    (apart : ∀ ω, (F ω).Nonempty → w.Apart n ω ∧ w.flip.Apart n ω) :
    ((unif (World ι X)).ex fun ω => #(F ω)) ≤ (31 / 20 * entryCost n q + 7) * peak n q + 25 * (n * q * entryCost n q) := by
  have rate := goodRate S.toRegime
  have inverse : 7 / 10 / crowd n q * crowd n q = 7 / 10 := div_mul_cancel₀ _ (by linarith [le_crowd n q, S.le_n])
  generalize 7 / 10 / crowd n q = p at rate inverse
  have p0 := rate.pos
  have hN : (Fintype.card X : ℝ) = 2 ^ n := by exact_mod_cast S.card
  have main := compression S.within (N' := 2 ^ n / (1001 / 1000)) (t := 5) (by positivity) (by linarith [S.ratio, S.le_q])
    (by norm_num) p0.le rate.le_one p0.le rate.le_one (log (2 ^ n / q)) (log (2 ^ n / q)) _ V U
    (fun ω => (spread ω).le_ex_hits rate (consistent_history D ω) (apart ω))
    fun ω => w.ex_predictions_le S (by positivity) p0.le rate.le_one (hV ω) (hU ω) ω
  simp only [Law.ex_add, Law.ex_const, Law.ex_const_mul, hN] at main
  have left := S.cost_le p0.le ((unif (World ι X)).ex_le_const fun ω => Nat.cast_le.2 (hV ω))
  have right := S.cost_le p0.le ((unif (World ι X)).ex_le_const fun ω => Nat.cast_le.2 (hU ω))
  have samples : p * (q * entryCost n q) = p ^ 2 * (10 / 7 * (2001 / 1000 * peak n q + 32 * n * q) * entryCost n q) := by
    rw [crowd] at inverse
    rw [peak]
    linear_combination -10 / 7 * p * q * entryCost n q * inverse
  have growth : exp 5 - 1 ≤ 148 := by numerical
  have triples := add_le_add (w.flip.ex_triples_le S hK hU) (w.ex_triples_le S hK hV)
  have supply := add_le_add (le_of_eq (b := p ^ 2 * (11 / 80 * (peak n q * 2 ^ n)))
    (a := 11 / 10 * (p * (√(2 ^ n) / 4)) * p * q ^ 2 / 2) (by rw [peak_mul_two_pow]; ring))
    (mul_le_mul_of_nonneg_left triples (sq_nonneg p))
  have peak0 := peak_nonneg n q
  have cost0 : 0 ≤ entryCost n q := by linarith [S.le_entryCost]
  have luck := (mul_le_mul_of_nonneg_left supply (div_nonneg (sub_nonneg.2 (one_le_exp (by norm_num : (0 : ℝ) ≤ 5)))
    (by positivity : (0 : ℝ) ≤ 2 ^ n / (1001 / 1000)))).trans_eq
    (show _ = (exp 5 - 1) * (1001 / 1000 * (347 / 2000) * p ^ 2 * peak n q) by field_simp; ring)
  replace luck := luck.trans (mul_le_mul_of_nonneg_right growth (by positivity))
  refine le_of_mul_le_mul_left ?_ (pow_pos p0 2)
  linarith [(by positivity : 0 ≤ p ^ 2 * peak n q), (by positivity : 0 ≤ p ^ 2 * peak n q * entryCost n q),
    (by positivity : 0 ≤ p ^ 2 * (n * q * entryCost n q))]

end OneKey.ThreeRounds.Middle
