import NoAdvice.Method.Hybrids

/-! # One step of a reduction

Nearly every step in this part has the same form. The reduction draws some coins, computes from them the parameter at
which it asks for a challenge, and applies a computed map to the challenge. -/

open scoped Classical

noncomputable section
namespace NoAdvice.Secure
open Pke Unif

variable {α α' : Type} [HasInput α] [HasInput α'] {e : α → Unif.Tree} {e' : α' → Unif.Tree} {β : α → Type}
  {γ : α' → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)] {μ ν : ∀ a, Law (β a)} {μ' ν' : ∀ a, Law (γ a)}

/-- A step without coins. -/
theorem through (h : Secure e μ ν) (φ : α' → α) (f : ∀ a, β (φ a) → γ a) (left : ∀ a, μ' a = (μ (φ a)).map (f a))
    (right : ∀ a, ν' a = (ν (φ a)).map (f a)) (hφ : PTree e' fun a => e (φ a) := by ptree)
    (hf : PTime (ext e' fun a => β (φ a)) fun q => f q.1 q.2 := by ptime)
    (same : ∀ a, input (φ a) = input a := by intro; rfl) : Secure e' μ' ν' :=
  ((h.pull φ hφ same).map f hf).congr left right

/-- A step with the coins Ξ. -/
theorem reduction (h : Secure e μ ν) (Ξ : α' → Type) [∀ a, Coded (Ξ a)] [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)]
    (φ : ∀ a, Ξ a → α) (f : ∀ a ξ, β (φ a ξ) → γ a)
    (left : ∀ a, μ' a = (unif (Ξ a)).bind fun ξ => (μ (φ a ξ)).map (f a ξ))
    (right : ∀ a, ν' a = (unif (Ξ a)).bind fun ξ => (ν (φ a ξ)).map (f a ξ))
    (hφ : PTree (ext e' Ξ) fun p => e (φ p.1 p.2) := by ptree)
    (hf : PTime (ext (ext e' Ξ) fun p => β (φ p.1 p.2)) fun q => f q.1.1 q.1.2 q.2 := by ptime)
    (hΞ : Coins e' Ξ := by ptime) (same : ∀ a ξ, input (φ a ξ) = input a := by intros; rfl) : Secure e' μ' ν' :=
  (Secure.bind (μ := fun a ξ => (μ (φ a ξ)).map (f a ξ)) (ν := fun a ξ => (ν (φ a ξ)).map (f a ξ))
    ((h.pull (fun p : Σ a, Ξ a => φ p.1 p.2) hφ fun _ => same ..).map (fun p => f p.1 p.2) hf) hΞ).congr left right

/-- A step that also draws the coins Ω after it has the challenge. -/
theorem reduction_random (h : Secure e μ ν) (Ξ : α' → Type) [∀ a, Coded (Ξ a)] [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)]
    {Ω : α' → Type} [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
    (φ : ∀ a, Ξ a → α) (f : ∀ a ξ, β (φ a ξ) → Ω a → γ a)
    (left : ∀ a, μ' a = (unif (Ξ a)).bind fun ξ => (μ (φ a ξ)).bind fun x => law (f a ξ x))
    (right : ∀ a, ν' a = (unif (Ξ a)).bind fun ξ => (ν (φ a ξ)).bind fun x => law (f a ξ x))
    (hφ : PTree (ext e' Ξ) fun p => e (φ p.1 p.2) := by ptree)
    (hf : PTime (ext (ext (ext e' Ξ) fun p => Ω p.1) fun q => β (φ q.1.1 q.1.2))
      fun r => f r.1.1.1 r.1.1.2 r.2 r.1.2 := by ptime)
    (hΞ : Coins e' Ξ := by ptime) (hΩ : Coins e' Ω := by ptime)
    (same : ∀ a ξ, input (φ a ξ) = input a := by intros; rfl) : Secure e' μ' ν' :=
  (Secure.bind (μ := fun a ξ => (μ (φ a ξ)).bind fun x => law (f a ξ x))
    (ν := fun a ξ => (ν (φ a ξ)).bind fun x => law (f a ξ x))
    ((h.pull (fun p : Σ a, Ξ a => φ p.1 p.2) hφ fun _ => same ..).random_map (fun p => f p.1 p.2) hΩ.weaken hf)
    hΞ).congr left right

/-- Coins that are rarely bad may be assumed to be good. Nobody has to check that they are. -/
theorem bind_unless {Ξ : α → Type} [∀ a, Coded (Ξ a)] [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)]
    {μ ν : ∀ a, Ξ a → Law (β a)} (good : (Σ a, Ξ a) → Prop)
    (rare : Negligible e fun a => (unif (Ξ a)).pr fun ξ => ¬good ⟨a, ξ⟩)
    (h : Secure (sub (ext e Ξ) good) (fun p => μ p.1.1 p.1.2) fun p => ν p.1.1 p.1.2) (hΞ : Coins e Ξ := by ptime) :
    Secure e (fun a => (unif (Ξ a)).bind (μ a)) fun a => (unif (Ξ a)).bind (ν a) := by
  classical
  exact (Secure.bind (μ := μ) (ν := fun a ξ => if good ⟨a, ξ⟩ then ν a ξ else μ a ξ)
    (.of_sub good (h.congr (fun _ => rfl) fun p => ite_eq_left p.2) fun _ bad => (ite_eq_right bad).symm) hΞ).trans
    (.of_close (fun a => Close.of_bad _ fun ξ (ok : ¬¬good ⟨a, ξ⟩) => ite_eq_left (not_not.1 ok)) rare)

/-- The same for an experiment whose first coins are rarely bad. -/
theorem law_unless {Ξ Ω Ω' : α → Type} [∀ a, Coded (Ξ a)] [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)]
    [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] [∀ a, Finite (Ω' a)] [∀ a, Nonempty (Ω' a)]
    {X : ∀ a, Ξ a × Ω a → β a} {Y : ∀ a, Ξ a × Ω' a → β a}
    (good : (Σ a, Ξ a) → Prop) (rare : Negligible e fun a => (unif (Ξ a)).pr fun ξ => ¬good ⟨a, ξ⟩)
    (h : Secure (sub (ext e Ξ) good) (fun p => law fun ω => X p.1.1 (p.1.2, ω))
      fun p => law fun ω => Y p.1.1 (p.1.2, ω))
    (hΞ : Coins e Ξ := by ptime) : Secure e (fun a => law (X a)) fun a => law (Y a) :=
  (bind_unless (μ := fun a ξ => law fun ω => X a (ξ, ω)) (ν := fun a ξ => law fun ω => Y a (ξ, ω)) good rare h hΞ).congr
    (fun _ => Pke.law_prod _) fun _ => Pke.law_prod _

/-- Many samples that share one public string are replaced one at a time (Lemma 7.5(e)). -/
theorem samples {ι Pub K K' : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)]
    [∀ a, Coded (Pub a)] [∀ a, Finite (Pub a)] [∀ a, Nonempty (Pub a)]
    [∀ a, Coded (K a)] [∀ a, Finite (K a)] [∀ a, Nonempty (K a)]
    [∀ a, Coded (K' a)] [∀ a, Finite (K' a)] [∀ a, Nonempty (K' a)]
    (X : ∀ a, ι a → Pub a → K a → β a) (Y : ∀ a, ι a → Pub a → K' a → β a)
    (h : Secure (ext e ι) (fun p => law fun ω : Pub p.1 × K p.1 => (ω.1, X p.1 p.2 ω.1 ω.2))
      fun p => law fun ω : Pub p.1 × K' p.1 => (ω.1, Y p.1 p.2 ω.1 ω.2))
    (hι : Listed e ι := by ptime) (hK : Coins e K := by ptime) (hK' : Coins e K' := by ptime)
    (hX : PTime (ext e fun a => ι a × Pub a × K a) fun p => X p.1 p.2.1 p.2.2.1 p.2.2.2 := by ptime)
    (hY : PTime (ext e fun a => ι a × Pub a × K' a) fun p => Y p.1 p.2.1 p.2.2.1 p.2.2.2 := by ptime) :
    Secure e (fun a => law fun ω : Pub a × (ι a → K a) => (ω.1, fun i => X a i ω.1 (ω.2 i)))
      fun a => law fun ω : Pub a × (ι a → K' a) => (ω.1, fun i => Y a i ω.1 (ω.2 i)) := by
  classical
  let T (a) (U : Finset (ι a)) (ω : ((ι a → K a) × (ι a → K' a)) × Pub a) (i) : β a :=
    if i ∈ U then X a i ω.2 (ω.1.1 i) else Y a i ω.2 (ω.1.2 i)
  refine (Secure.chain_insert (fun _ _ => 0) (fun a U => law fun ω => (ω.2, T a U ω)) ?_).congr
    (fun a => ?_) fun a => ?_
  · refine h.reduction (fun p => (ι p.1.1 → K p.1.1) × (ι p.1.1 → K' p.1.1)) (fun p _ => ⟨p.1.1, p.1.2.1⟩)
      (fun p k y => (y.1, Function.update (T p.1.1 p.1.2.2 (k, y.1)) p.1.2.1 y.2)) ?_ ?_ (hf := by unfold T; ptime)
    all_goals rintro ⟨⟨a, i, U⟩, new, -⟩
    · refine ((isPart_update i).fst.law_prod_eq _).trans (Law.bind_congr _ fun k =>
        (law_equiv (Equiv.prodComm ..) _).symm.trans (law_congr fun ω => Prod.ext rfl (funext fun j => ?_)))
      by_cases same : j = i <;> simp [T, same]
    · refine ((isPart_update i).snd.law_prod_eq _).trans (Law.bind_congr _ fun k =>
        (law_equiv (Equiv.prodComm ..) _).symm.trans (law_congr fun ω => Prod.ext rfl (funext fun j => ?_)))
      by_cases same : j = i <;> simp [T, same, show i ∉ U from new]
  · rw [← law_equiv (Equiv.prodComm ..), ← law_comp_fst fun _ => law_fst (Ξ := ι a → K' a) fun k => k]
    simp [T]
  · rw [← law_equiv (Equiv.prodComm ..), ← law_comp_fst fun _ => law_snd (Ξ := ι a → K a) fun k => k]
    simp [T]

end NoAdvice.Secure

namespace NoAdvice.Negligible
open Pke Unif
variable {α : Type} [HasInput α] {e : α → Unif.Tree}

/-- A quantity that is negligible under a condition may be extended by zero. -/
theorem or_zero {c : α → Prop} [DecidablePred c] {f : α → ℝ}
    (h : Negligible (sub e c) fun p => f p.1) : Negligible e fun a => if c a then f a else 0 := by
  refine eventually_findable.2 fun F => (eventually_findable.1 h F).mono fun _ =>
    Law.pr_mono _ fun _ ⟨q, hi, he, bad⟩ => ?_
  by_cases ok : c q.1
  exacts [⟨⟨⟨q.1, ok⟩, q.2⟩, hi, he, by simpa only [ite_eq_left ok] using bad⟩, (bad (by simp [ok])).elim]

/-- If the first coins are rarely bad, and after good ones the event E is rare, then rarely does either happen. -/
theorem pr_unless {Ξ Ω : α → Type} [∀ a, Coded (Ξ a)]
    [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] {E : ∀ a, Ξ a × Ω a → Prop}
    (good : (Σ a, Ξ a) → Prop) (rare : Negligible e fun a => (unif (Ξ a)).pr fun ξ => ¬good ⟨a, ξ⟩)
    (h : Negligible (sub (ext e Ξ) good) fun p => (unif (Ω p.1.1)).pr fun ω => E p.1.1 (p.1.2, ω))
    (hΞ : Coins e Ξ := by ptime) : Negligible e fun a => (unif (Ξ a × Ω a)).pr fun p => good ⟨a, p.1⟩ → E a p := by
  classical
  have total := h.or_zero (f := fun p : Σ a, Ξ a => (unif (Ω p.1)).pr fun ω => E p.1 (p.2, ω))
  refine (rare.add (total.ex hΞ fun _ => by split_ifs; exacts [Law.pr_le_one .., zero_le_one])).mono fun a => ?_
  rw [pr_unif_prod, Law.pr_eq (unif (Ξ a)), ← Law.ex_add]
  refine Law.ex_mono _ fun ξ => ?_
  by_cases ok : good ⟨a, ξ⟩
  · simp [ok]
  · simpa [ok] using Law.pr_le_one ..

end NoAdvice.Negligible
