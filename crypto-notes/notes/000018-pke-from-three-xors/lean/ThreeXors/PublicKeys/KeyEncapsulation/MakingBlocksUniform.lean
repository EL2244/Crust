import ThreeXors.PublicKeys.KeyEncapsulation.WordsBlocksAndTags
import Foundations.Prob.Beside

/-! # Making the capsule and the session key uniform

The blocks of the capsule are made uniform one after another (`hybrid_succ`), and then the last tag (`hybrid_last`).
Each step punctures one key at the sender's name, which the simulations allow, and makes the co-path and the value there
uniform. The tag in that value is then a one-time pad, which hides the block. This fails only if the previous Step also
uses the value (`Leads`), and that is rare, because the previous block is already uniform. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Path.Parts

variable {n ρ s : ℕ} {Ks R₀ E₀ R₁ E₁ : Type} [AddCommGroup Ks] {S : Parts n ρ s Ks R₀ E₀ R₁ E₁} {σ σ' c : ℕ} {ε : ℝ}

/-! ## Puncturing of keys -/

section Puncture
variable {x : V (ρ + 1)} {ω : Rest n ρ s Ks R₀ R₁} {y a : Blocks (ρ + 1) s} {K : Fin (ρ + 2) → V n} {J : Fin (ρ + 2)}
  {L : Fin ((ρ + 1) * s) → V n} {o o' : Tag ρ s Ks × V s}

/-- The simulated view uses the keys only through the nodes that branch off the sender's names, and through the two
masked strings of each Step. -/
private theorem view_congr {k k' : Fin (ρ + 2) → CutKey n ρ s Ks} (t : Tag ρ s Ks)
    (inner : ∀ i p, Leaves p (flat (name (start s x) y i)) → S.tree.inner (k i) p = S.tree.inner (k' i) p)
    (posts : ∀ (i : Fin (ρ + 1)) β, post (S.cutPrf (k i.castSucc)) (S.cutPrf (k i.succ))
        (Fin.cons (block s β) (Fin.tail (name (start s x) y i.castSucc))) =
      post (S.cutPrf (k' i.castSucc)) (S.cutPrf (k' i.succ))
        (Fin.cons (block s β) (Fin.tail (name (start s x) y i.castSucc)))) :
    S.view x ω k y t = S.view x ω k' y t := by
  have head (l) := inner 0 (leave (flat (start s x)) l) (by rw [name_zero]; exact leaves_leave _ l)
  have last (l) := inner (Fin.last _) (leave (flat y) l) (by rw [name_last]; exact leaves_leave _ l)
  have own (i : Fin (ρ + 1)) (β l) := inner i.castSucc _
    (cons_tail_name (start s x) y i ▸ leaves_cons _ (block s β) (Fin.tail (name (start s x) y i.castSucc)) l)
  have next (i : Fin (ρ + 1)) (l) := inner i.succ (leave (flat (Fin.tail (name (start s x) y i.castSucc))) l)
    (by rw [name_succ]; exact leaves_snoc _ _ l)
  simp only [view, head, last, own, next, posts]

/-- What describes a key that is punctured at a name: the co-path, and the value at the name. -/
private abbrev Opening (n ρ s : ℕ) (Ks : Type) : Type := (Fin ((ρ + 1) * s) → V n) × Tag ρ s Ks × V s

/-- The keys `K`, with key number `J` replaced by the key that is punctured at `a` and described by `w`. -/
private def puncture (K : Fin (ρ + 2) → V n) (J : Fin (ρ + 2)) (a : Blocks (ρ + 1) s) (w : Opening n ρ s Ks) :
    Fin (ρ + 2) → CutKey n ρ s Ks :=
  Function.update (fun i => whole (K i)) J (cut (flat a) w.1 w.2)

private theorem puncture_self (w : Opening n ρ s Ks) : puncture K J a w J = cut (flat a) w.1 w.2 :=
  Function.update_self ..

private theorem puncture_of_ne (w : Opening n ρ s Ks) {i : Fin (ρ + 2)} (ne : i ≠ J) :
    puncture K J a w i = whole (K i) :=
  Function.update_of_ne ne ..

/-- After it has been replaced, key number `J` plays no part. -/
private theorem puncture_update (k : V n) (w : Opening n ρ s Ks) :
    puncture (Function.update K J k) J a w = puncture K J a w := by
  rw [puncture, ← Function.comp_def whole, Function.comp_update, Function.update_idem]
  rfl

private theorem isProj_puncture [Bits Ks] : IsProj (puncture K J a : Opening n ρ s Ks → _) := by
  unfold puncture cut
  fun_prop

variable (S) in
/-- The true co-path and value of the key `k` at the name `a`. -/
private def opening (a : Blocks (ρ + 1) s) (k : V n) : Opening n ρ s Ks :=
  (S.tree.leaving k (flat a), S.tree.value k (flat a))

/-- Puncturing a key and storing its true value does not change its function. -/
private theorem cutPrf_puncture_opening (i : Fin (ρ + 2)) :
    S.cutPrf (puncture K J a (S.opening a (K J)) i) = S.cutPrf (whole (K i)) := by
  rcases eq_or_ne i J with rfl | ne
  · rw [puncture_self, cutPrf_whole]
    funext ν
    rcases eq_or_ne ν a with rfl | ne
    exacts [cutPrf_cut_self _, cutPrf_cut_leaving _ _ ne]
  · rw [puncture_of_ne _ ne]

/-- Puncturing a key at the sender's name, and storing its true value, does not change the view. -/
private theorem view_opening (ha : name (start s x) y J = a) (t : Tag ρ s Ks) :
    S.view x ω (puncture K J a (S.opening a (K J))) y t = S.view x ω (fun i => whole (K i)) y t := by
  refine view_congr t (fun i p hp => ?_) fun i β => by simp only [cutPrf_puncture_opening]
  rcases eq_or_ne i J with rfl | ne
  · rw [puncture_self, Program.inner_whole]
    exact S.tree.inner_cut_leaving _ _ (ha ▸ hp)
  · rw [puncture_of_ne _ ne]

/-- The same for hybrid `j` and a key number `J ≤ j`, whose name consists of given blocks. -/
private theorem hybrid_opening {j : ℕ} (hj : J.1 ≤ j) (ha : name (start s x) y J = a) :
    S.hybrid j x ω y (puncture K J a (S.opening a (K J))) = S.hybrid j x ω y fun i => whole (K i) := by
  simp only [hybrid, cutPrf_puncture_opening]
  exact view_opening ((name_complete hj).trans ha) _

variable (S) in
/-- The bad event: one of the two masked strings of the previous Step leads to the sender's name number `J`, and so
contains its tag. -/
private def Leads (x : V (ρ + 1)) (y : Blocks (ρ + 1) s) (K : Fin (ρ + 2) → V n) (J : Fin (ρ + 2)) : Prop :=
  ∃ i : Fin (ρ + 1), i.succ = J ∧
    ∃ β, y i = (S.prf (K i.castSucc) (Fin.cons (block s β) (Fin.tail (name (start s x) y i.castSucc)))).2

omit [AddCommGroup Ks] in
/-- The bad event depends only on the first `J` blocks. -/
private theorem Leads.congr {y' : Blocks (ρ + 1) s} (h : S.Leads x y K J) (e : ∀ l, l.1 < J.1 → y l = y' l) :
    S.Leads x y' K J := by
  obtain ⟨i, rfl, β, hβ⟩ := h
  refine ⟨i, rfl, β, ?_⟩
  rwa [← e i i.1.lt_succ_self, ← name_congr _ fun l hl => e l (Nat.lt_succ_of_lt hl)]

variable (S) in
/-- What the tag of the name `a` hides, if its block is `w`: this block, and the tag of the next name under the next key
`k`. -/
private def mask (k : V n) (a : Blocks (ρ + 1) s) (w : V s) : Tag ρ s Ks :=
  pack w (S.prf k (Fin.snoc (Fin.tail a) w)).1

/-- Outside the bad event, the view depends on the value at the punctured name only through the masked string of that
name. -/
private theorem view_puncture_congr (ha : name (start s x) y J = a) (good : ¬S.Leads x y K J)
    (own : ∀ i : Fin (ρ + 1), i.castSucc = J → o.1 + S.mask (K i.succ) a o.2 = o'.1 + S.mask (K i.succ) a o'.2)
    (t : Tag ρ s Ks) : S.view x ω (puncture K J a (L, o)) y t = S.view x ω (puncture K J a (L, o')) y t := by
  refine view_congr t (fun i p hp => ?_) fun i β => ?_
  · -- The nodes that branch off the name do not depend on the stored value.
    rcases eq_or_ne i J with rfl | ne
    · simp only [puncture_self, Program.inner, S.tree.node_cut_congr L o o' (ha ▸ hp)]
    · simp only [puncture_of_ne _ ne]
  generalize hν : (Fin.cons (block s β) (Fin.tail (name (start s x) y i.castSucc)) : Blocks (ρ + 1) s) = ν
  -- The Step that starts from key `J` uses the value only in the masked string of `a`.
  rcases eq_or_ne i.castSucc J with rfl | ne
  · simp only [puncture_self, puncture_of_ne _ i.castSucc_lt_succ.ne', cutPrf_whole, post]
    rcases eq_or_ne ν a with rfl | ne
    · simpa only [cutPrf_cut_self] using! own i rfl
    · rw [cutPrf_cut_congr o o' ne]
  -- The Step that leads to key `J` does not use it, outside the bad event.
  rcases eq_or_ne i.succ J with rfl | ne'
  · simp only [puncture_self, puncture_of_ne _ ne, cutPrf_whole, post]
    rw [cutPrf_cut_congr o o' fun e => good ⟨i, rfl, β, ?_⟩]
    rw [← ha, name_succ] at e
    simpa only [Fin.snoc_last, hν] using (congrFun e (Fin.last _)).symm
  · simp only [puncture_of_ne _ ne, puncture_of_ne _ ne']

/-- The same for hybrid `j + 1` and key number `j`, whose block the sender no longer uses. -/
private theorem hybrid_puncture_congr {j : Fin (ρ + 1)} (ha : name (start s x) y j.castSucc = a)
    (good : ¬S.Leads x y K j.castSucc) (own : o.1 + S.mask (K j.succ) a o.2 = o'.1 + S.mask (K j.succ) a o'.2) :
    S.hybrid (j + 1) x ω y (puncture K j.castSucc a (L, o)) =
      S.hybrid (j + 1) x ω y (puncture K j.castSucc a (L, o')) := by
  have later (i : Fin (ρ + 2)) (hi : j.1 + 1 ≤ i.1) :
      S.cutPrf (puncture K j.castSucc a (L, o) i) = S.cutPrf (puncture K j.castSucc a (L, o') i) := by
    simp only [puncture_of_ne _ (Fin.ne_of_gt (a := j.castSucc) hi)]
  simp only [hybrid, complete_congr later, later (Fin.last _) j.2]
  refine view_puncture_congr ((name_complete (Nat.le_succ _)).trans ha)
    (fun h => good (h.congr fun _ hl => complete_of_lt (Nat.lt_succ_of_lt hl))) (fun i hi => ?_) _
  rwa [Fin.castSucc_injective _ hi]

end Puncture

/-! ## From one hybrid to the next -/

variable [Finite Ks] [Finite R₀] [Nonempty R₀] [Finite R₁] [Nonempty R₁]

/-- The bad event is rare: a uniform block has to hit one of two values. -/
private theorem pr_leads (J : Fin (ρ + 2)) :
    ((unif (Advice n ρ s Ks R₀ R₁ × (Fin (ρ + 2) → V n))).pr fun p => S.Leads p.1.1 p.1.2.2 p.2 J) ≤ 2 / 2 ^ s := by
  rcases J.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
  · simp only [Leads, Fin.succ_ne_zero, false_and, exists_false, Law.pr_eq, ite_false, Law.ex_const]
    positivity
  refine (isPart_update i).snd.snd.fst.pr_le fun p => le_trans (Law.pr_mono (unif _) ?_)
    (pr_mem_range_le (by simp) fun β : F2 =>
      (S.prf (p.2 i.castSucc) (Fin.cons (block s β) (Fin.tail (name (start s p.1.1) p.1.2.2 i.castSucc)))).2)
  rintro w ⟨i', hi, β, hβ⟩
  obtain rfl := Fin.succ_injective _ hi
  exact ⟨β, by simpa only [Function.update_self, name_update _ _ w (i := i'.castSucc) le_rfl] using hβ⟩

variable [Bits Ks] [Bits E₀] [Bits E₁]

/-- The step that is common to all hybrids. The experiments `Φ` and `Φ'`, the second with extra coins in `Z`, do not
change when key `J` is punctured at its name. Outside the bad event they have the same distribution once the punctured
key is uniform. Then they are indistinguishable. -/
private theorem indist_of_puncture (secure : S.Secure σ ε) (hσ : σ' + c ≤ σ) (J : Fin (ρ + 2)) {Z : Type} [Finite Z]
    [Nonempty Z] {Φ : Advice n ρ s Ks R₀ R₁ → (Fin (ρ + 2) → CutKey n ρ s Ks) → View n ρ s Ks E₀ E₁}
    {Φ' : Advice n ρ s Ks R₀ R₁ → Z → (Fin (ρ + 2) → CutKey n ρ s Ks) → View n ρ s Ks E₀ E₁}
    (hΦ : ∀ ξ, HasCirc (Φ ξ) c) (hΦ' : ∀ ξ z, HasCirc (Φ' ξ z) c)
    (real : ∀ ξ K a, name (start s ξ.1) ξ.2.2 J = a → Φ ξ (puncture K J a (S.opening a (K J))) =
      Φ ξ fun i => whole (K i))
    (real' : ∀ ξ z K a, name (start s ξ.1) ξ.2.2 J = a → Φ' ξ z (puncture K J a (S.opening a (K J))) =
      Φ' ξ z fun i => whole (K i))
    (ideal : ∀ ξ K a, name (start s ξ.1) ξ.2.2 J = a → ¬S.Leads ξ.1 ξ.2.2 K J →
      (law fun w => Φ ξ (puncture K J a w)) = law fun p : Opening n ρ s Ks × Z => Φ' ξ p.2 (puncture K J a p.1)) :
    (law fun p : Advice n ρ s Ks R₀ R₁ × (Fin (ρ + 2) → V n) => Φ p.1 fun i => whole (p.2 i)) ≈[σ', 2 * ε + 2 / 2 ^ s]
      law fun p : (Advice n ρ s Ks R₀ R₁ × (Fin (ρ + 2) → V n)) × Z => Φ' p.1.1 p.2 fun i => whole (p.1.2 i) := by
  have nonneg : 0 ≤ 2 * ε := mul_nonneg zero_le_two secure.long.nonneg
  -- Draw key `J` last, and fix all other coins outside the bad event.
  rw [← law_comp (isPart_update J).snd.law_set,
    ← law_comp (law_pair_unif (isPart_update J).snd.law_set fun _ => law_id (Ω := Z)),
    ← law_equiv (Equiv.prodAssoc _ _ Z).symm]
  refine Indist.law_prod_bad nonneg (S.pr_leads J) fun ⟨ξ, K⟩ good => ?_
  -- Both experiments are now small circuits in the punctured key, which is pseudorandom.
  have := (secure.tree (flat (name (start s ξ.1) ξ.2.2 J))).indist_of_law_eq ((hΦ ξ).comp_proj isProj_puncture)
    (fun z => (hΦ' ξ z).comp_proj isProj_puncture) hσ (ideal ξ K _ rfl good)
  simpa only [Equiv.prodAssoc_symm_apply, ← real _ _ _ rfl, ← real' _ _ _ _ rfl, puncture_update,
    Function.update_self] using! this

/-- Block number `j` can be replaced by a uniform one. In the view, the true block is hidden by a uniform tag. -/
theorem hybrid_succ (secure : S.Secure σ ε) (small : S.Small c) (hσ : σ' + c ≤ σ) (j : Fin (ρ + 1)) :
    (law fun p : Advice n ρ s Ks R₀ R₁ × (Fin (ρ + 2) → V n) =>
      S.hybrid j p.1.1 p.1.2.1 p.1.2.2 fun i => whole (p.2 i)) ≈[σ', 2 * ε + 2 / 2 ^ s]
    law fun p : Advice n ρ s Ks R₀ R₁ × (Fin (ρ + 2) → V n) =>
      S.hybrid (j + 1) p.1.1 p.1.2.1 p.1.2.2 fun i => whole (p.2 i) := by
  -- On the right side, draw block `j` last.
  conv_rhs => rw [← law_comp (isPart_update j).snd.snd.fst.law_set]
  refine indist_of_puncture secure hσ j.castSucc (Φ := fun ξ => S.hybrid j ξ.1 ξ.2.1 ξ.2.2)
    (Φ' := fun ξ w => S.hybrid (j + 1) ξ.1 ξ.2.1 (Function.update ξ.2.2 j w)) (fun _ => small.hybrid j.castSucc ..)
    (fun _ _ => small.hybrid j.succ ..) (fun _ _ _ => hybrid_opening le_rfl)
    (fun _ w _ _ ha => hybrid_opening (Nat.le_succ _) ((name_update _ _ w le_rfl).trans ha))
    fun ⟨x, ω, y⟩ K a ha good => ?_
  -- Exchange the new block with the block in the stored value. The uniform tag in that value absorbs the change in the
  -- masked string.
  let g := S.mask (K j.succ) a
  rw [← law_comp (law_fst_of_bijective (e := fun p : Opening n ρ s Ks × V s =>
    ((p.1.1, p.1.2.1 + g p.1.2.2 - g p.2, p.2), p.1.2.2)) (Function.Involutive.bijective fun p => by simp))]
  refine law_congr fun ⟨⟨L, o⟩, w⟩ => Eq.trans ?_ (hybrid_puncture_congr (o := (o.1 + g o.2 - g w, w))
    ((name_update _ _ w le_rfl).trans ha)
    (fun h => good (h.congr fun l hl => Function.update_of_ne (Fin.ne_of_lt hl) ..)) (sub_add_cancel _ _))
  simp only [hybrid, complete_eq_succ j, puncture_self, ha, cutPrf_cut_self]

/-- When all blocks are uniform, the last tag can be replaced by a uniform one. It contains the session key. -/
theorem hybrid_last (secure : S.Secure σ ε) (small : S.Small c) (hσ : σ' + c ≤ σ) :
    (law fun p : Advice n ρ s Ks R₀ R₁ × (Fin (ρ + 2) → V n) =>
      S.hybrid (ρ + 1) p.1.1 p.1.2.1 p.1.2.2 fun i => whole (p.2 i)) ≈[σ', 2 * ε + 2 / 2 ^ s]
    law fun p : (Advice n ρ s Ks R₀ R₁ × (Fin (ρ + 2) → V n)) × Tag ρ s Ks =>
      S.view p.1.1.1 p.1.1.2.1 (fun i => whole (p.1.2 i)) p.1.1.2.2 p.2 := by
  refine indist_of_puncture secure hσ (Fin.last _) (Φ := fun ξ => S.hybrid (ρ + 1) ξ.1 ξ.2.1 ξ.2.2)
    (Φ' := fun ξ t k => S.view ξ.1 ξ.2.1 k ξ.2.2 t) (fun _ => small.hybrid (Fin.last _) ..)
    (fun _ _ => small.view ..) (fun _ _ _ => hybrid_opening le_rfl) (fun _ t _ _ ha => view_opening ha t)
    fun ⟨x, ω, y⟩ K a ha good => ?_
  -- Exchange the new tag with the tag in the stored value.
  rw [← law_comp (law_fst_of_bijective (e := fun p : Opening n ρ s Ks × Tag ρ s Ks =>
    ((p.1.1, p.2, p.1.2.2), p.1.2.1)) (Function.Involutive.bijective fun _ => rfl))]
  refine law_congr fun ⟨⟨L, o⟩, t⟩ =>
    Eq.trans ?_ (view_puncture_congr (o := (t, o.2)) ha good (fun i hi => absurd hi i.castSucc_ne_last) t)
  obtain rfl : y = a := (name_last _ y).symm.trans ha
  have all (φ) : complete (Ks := Ks) φ (ρ + 1) (start s x) y = y := funext fun i => complete_of_lt i.2
  simp only [hybrid, all, puncture_self, cutPrf_cut_self]

end Pke.Path.Parts
