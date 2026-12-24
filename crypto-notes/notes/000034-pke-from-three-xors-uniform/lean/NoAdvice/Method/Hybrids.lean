import NoAdvice.Method.Secure

/-! # The standard hybrid arguments

The proofs for circuits share a stock of hybrid arguments. Each of them works for algorithms if its keys can be drawn
and its maps computed. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif Function

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {β γ ι : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)]
  [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)]

/-- A hybrid argument over a set that grows in the order of rank. -/
theorem Secure.chain_insert [∀ a, DecidableEq (ι a)] (rk : ∀ a, ι a → ℕ) (H : ∀ a, Finset (ι a) → Law (β a))
    (step : Secure
      (sub (ext e fun a => ι a × Finset (ι a)) fun p => p.2.1 ∉ p.2.2 ∧ ∀ j ∈ p.2.2, rk p.1 j ≤ rk p.1 p.2.1)
      (fun p => H p.1.1 (insert p.1.2.1 p.1.2.2)) fun p => H p.1.1 p.1.2.2)
    (hι : Listed e ι := by ptime)
    (hrk : PDec (ext (ext e ι) fun p => ι p.1) fun q => rk q.1.1 q.2 < rk q.1.1 q.1.2 := by ptime) :
    Secure e (fun a => H a .univ) fun a => H a ∅ := by
  obtain ⟨φ, hφ, hψ, mono⟩ := hι.exists_equivFin_rank
    (rk := fun a i => (Finset.univ.filter fun j => rk a j < rk a i).card) (by ptime)
  have := hφ.unlam
  let U (a) (n : ℕ) : Finset (ι a) := Finset.univ.filter fun j => (φ a j).val < n
  have next (a) (n : Fin (Fintype.card (ι a))) : U a (n + 1) = insert ((φ a).symm n) (U a n) := by
    ext j
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Equiv.eq_symm_apply, Fin.ext_iff]
    omega
  have legal (a) (n : Fin (Fintype.card (ι a))) : (φ a).symm n ∉ U a n ∧ ∀ j ∈ U a n, rk a j ≤ rk a ((φ a).symm n) := by
    refine ⟨by simp [U], fun j mem => not_lt.1 fun lt => ?_⟩
    have := mono a ((φ a).symm n) j (Finset.card_lt_card ⟨fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega, fun sub => by simpa using @sub ((φ a).symm n) (by simpa using lt)⟩)
    simp only [U, Finset.mem_filter, Equiv.apply_symm_apply, Fin.lt_def] at mem this
    omega
  refine (Secure.chain (fun a n => H a (U a n)) (PTime.fintypeCard hι) ?_).symm.congr (fun a => by simp [U])
    fun a => by simp [U]
  exact (step.pull (fun p : Σ a, Fin (Fintype.card (ι a)) => ⟨⟨p.1, (φ p.1).symm p.2, U p.1 p.2⟩, legal ..⟩)
    (ptree_ext.node (hψ.unlam.pair (by unfold U; ptime)))).symm.congr (fun _ => rfl) fun p => congrArg _ (next ..)

section Family
variable {K K' A : ∀ a, ι a → Type} [∀ a i, Coded (K a i)] [∀ a i, Finite (K a i)] [∀ a i, Nonempty (K a i)]
  [∀ a i, Coded (K' a i)] [∀ a i, Finite (K' a i)] [∀ a i, Nonempty (K' a i)] [∀ a i, Coded (A a i)]

/-- Triangular replacement. Entry i of P depends on key i and the keys of smaller rank, and given the other keys it
looks like `Y i`. Then all the entries together look like independent samples of the `Y i`. -/
theorem Secure.triangular [∀ a, DecidableEq (ι a)] (rk : ∀ a, ι a → ℕ) (P : ∀ a, (∀ i, K a i) → ∀ i, A a i)
    (Y : ∀ a i, K' a i → A a i)
    (dep : ∀ a i k k', k i = k' i → (∀ j, rk a j < rk a i → k j = k' j) → P a k i = P a k' i)
    (h : Secure (ext (ext e ι) fun p => ∀ i, K p.1 i) (fun q => law fun c => P q.1.1 (update q.2 q.1.2 c) q.1.2)
      fun q => law (Y q.1.1 q.1.2))
    (hι : Listed e ι := by ptime)
    (hrk : PDec (ext (ext e ι) fun p => ι p.1) fun q => rk q.1.1 q.2 < rk q.1.1 q.1.2 := by ptime)
    (hK : Coins (ext e ι) fun p => K p.1 p.2 := by ptime) (hK' : Coins (ext e ι) fun p => K' p.1 p.2 := by ptime)
    (hP : PTime (ext (ext e fun a => ∀ i, K a i) fun p => ι p.1) fun q => P q.1.1 q.1.2 q.2 := by ptime)
    (hY : PTime (ext (ext e ι) fun p => K' p.1 p.2) fun q => Y q.1.1 q.1.2 q.2 := by ptime) :
    Secure e (fun a => law (P a)) fun a => law fun (k : ∀ i, K' a i) i => Y a i (k i) := by
  let T (a) (U : Finset (ι a)) (k : (∀ i, K a i) × ∀ i, K' a i) (i) : A a i :=
    if i ∈ U then P a k.1 i else Y a i (k.2 i)
  refine (Secure.chain_insert rk (fun a U => law (T a U)) ?_ hι hrk).congr
    (fun a => by simpa [T] using (law_fst (P a)).symm)
    fun a => by simpa [T] using (law_snd fun (k : ∀ i, K' a i) i => Y a i (k i)).symm
  refine Secure.congr (Secure.bind (Ξ := fun p => (∀ i, K p.1.1 i) × ∀ i, K' p.1.1 i)
    (μ := fun p k => law fun c => update (T p.1.1 p.1.2.2 k) p.1.2.1 (P p.1.1 (update k.1 p.1.2.1 c) p.1.2.1))
    (ν := fun p k => law fun c => update (T p.1.1 p.1.2.2 k) p.1.2.1 (Y p.1.1 p.1.2.1 c)) ?_) ?_ ?_
  · exact (h.pull (e' := ext (sub (ext e fun a => ι a × Finset (ι a)) _) fun p => (∀ i, K p.1.1 i) × ∀ i, K' p.1.1 i)
      fun q => ⟨⟨q.1.1.1, q.1.1.2.1⟩, q.2.1⟩).map (fun q => update (T q.1.1.1 q.1.1.2.2 q.2) q.1.1.2.1)
      (by unfold T; ptime)
  · rintro ⟨⟨a, i, U⟩, new, last⟩
    refine ((isPart_update i).fst.law_eq _).trans (Law.bind_congr _ fun k => law_congr fun c => funext fun j => ?_)
    dsimp only at k c j new last ⊢
    by_cases same : j = i
    · subst same
      simp [T]
    · simp only [T, Finset.mem_insert, same, false_or, update_of_ne same]
      split_ifs with mem
      · exact dep _ _ _ _ (update_of_ne same ..) fun l lt =>
          update_of_ne (by rintro rfl; exact (lt.trans_le (last j mem)).false) ..
      · rfl
  · rintro ⟨⟨a, i, U⟩, new, -⟩
    refine ((isPart_update i).snd.law_eq _).trans (Law.bind_congr _ fun k => law_congr fun c => funext fun j => ?_)
    dsimp only at k c j new ⊢
    by_cases same : j = i
    · subst same
      simp [T, show j ∉ U from new]
    · simp [T, same]

/-- Independent samples are replaced one at a time. -/
theorem Secure.pi (X : ∀ a i, K a i → A a i) (Y : ∀ a i, K' a i → A a i)
    (h : Secure (ext e ι) (fun p => law (X p.1 p.2)) fun p => law (Y p.1 p.2))
    (hι : Listed e ι := by ptime)
    (hK : Coins (ext e ι) fun p => K p.1 p.2 := by ptime) (hK' : Coins (ext e ι) fun p => K' p.1 p.2 := by ptime)
    (hX : PTime (ext (ext e ι) fun p => K p.1 p.2) fun q => X q.1.1 q.1.2 q.2 := by ptime)
    (hY : PTime (ext (ext e ι) fun p => K' p.1 p.2) fun q => Y q.1.1 q.1.2 q.2 := by ptime) :
    Secure e (fun a => law fun (k : ∀ i, K a i) i => X a i (k i))
      fun a => law fun (k : ∀ i, K' a i) i => Y a i (k i) := by
  classical
  exact Secure.triangular (fun _ _ => 0) (fun a k i => X a i (k i)) Y (fun _ _ _ _ eq _ => congrArg _ eq)
    (h.weaken.congr (fun _ => by simp) fun _ => rfl) hι (by ptime) hK hK' (by ptime) hY

variable [∀ a i, Finite (A a i)] [∀ a i, Nonempty (A a i)]

/-- Independent pseudorandom strings are pseudorandom together. -/
theorem LooksUniform.pi (G : ∀ a i, K a i → A a i) (h : LooksUniform (ext e ι) fun p => G p.1 p.2)
    (hι : Listed e ι := by ptime)
    (hK : Coins (ext e ι) fun p => K p.1 p.2 := by ptime) (hA : Coins (ext e ι) fun p => A p.1 p.2 := by ptime)
    (hG : PTime (ext (ext e ι) fun p => K p.1 p.2) fun q => G q.1.1 q.1.2 q.2 := by ptime) :
    LooksUniform e fun a (k : ∀ i, K a i) i => G a i (k i) :=
  Secure.pi G (fun a i (x : A a i) => x) h hι hK hA hG .var

end Family
end NoAdvice
