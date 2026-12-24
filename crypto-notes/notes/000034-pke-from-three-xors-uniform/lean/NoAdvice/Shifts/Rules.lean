import NoAdvice.Shifts.Notions

/-! # A few more rules

Changes of coins, case distinctions, and a way to get rid of an ideal distribution that cannot be sampled. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NoAdvice.Shifts
open Pke Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif Classical

section Laws
variable {Ω Ω' β : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

theorem law_eq_of_unif {X : Ω → β} {Y : Ω' → β} (f : Ω → Ω') (h : law f = unif Ω') (eq : ∀ ω, X ω = Y (f ω)) :
    law X = law Y := (law_congr eq).trans (law_comp h Y)

/-- Two experiments have the same law if a bijection of the coins turns one into the other. -/
theorem law_eq_of_inverse {X : Ω → β} {Y : Ω' → β} (f : Ω → Ω') (g : Ω' → Ω) (left : ∀ ω, g (f ω) = ω := by intro; rfl)
    (right : ∀ ω, f (g ω) = ω := by intro; rfl) (eq : ∀ ω, X ω = Y (f ω) := by intro; rfl) : law X = law Y :=
  law_eq_of_unif f (law_bijective (Function.bijective_iff_has_inverse.2 ⟨g, left, right⟩)) eq

theorem law_eq_of_swap {X : Ω × Ω' → β} {Y : Ω' × Ω → β} (eq : ∀ ω, X ω = Y (ω.2, ω.1)) : law X = law Y :=
  law_eq_of_inverse Prod.swap Prod.swap (eq := eq)

end Laws

variable {α : Type} {e : α → Unif.Tree} {β γ Ω Ω' Ξ Ξ' W : α → Type} [∀ a, Coded (β a)] [∀ a, Coded (γ a)]
  [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] [∀ a, Finite (Ω' a)] [∀ a, Nonempty (Ω' a)] [∀ a, Finite (Ξ a)]
  [∀ a, Nonempty (Ξ a)] [∀ a, Finite (Ξ' a)] [∀ a, Nonempty (Ξ' a)]

@[ptime] theorem ptime_elim {ι κ : α → Type} [∀ a, Coded (ι a)] [∀ a, Finite (ι a)] [∀ a, Coded (κ a)]
    [∀ a, Finite (κ a)] {f : ∀ a, ι a → β a} {g : ∀ a, κ a → β a} (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => Sum.elim (f a) (g a) :=
  .lam (hf.listed.sum hg.listed) (by ptime)

@[ptime] theorem ptime_vec₂ {x y : ∀ a, β a} (hx : PTime e x) (hy : PTime e y) : PTime e fun a => ![x a, y a] :=
  .pi_const fun | 0 => hx | 1 => hy

/-- Among coins that can be drawn, some value is computed. -/
theorem exists_computed_coins [∀ a, Coded (Ω a)] (h : Coins e Ω) : ∃ x : ∀ a, Ω a, PTime e x :=
  let ⟨_, d, hr, hd, _⟩ := h.exists_bits (.const 1)
  ⟨fun a => d a 0, hd.pull (fun a => ⟨a, 0⟩) (PTime.ptree_ext (.lam (.fin hr) (.const 0)))⟩

section Cases
variable {X ι κ : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]

/-- A map on a disjoint union is computed on each part. -/
theorem ptree_sumCases {f : (Σ a, ι a ⊕ κ a) → Unif.Tree} (left : PTree (ext e ι) fun p => f ⟨p.1, .inl p.2⟩)
    (right : PTree (ext e κ) fun p => f ⟨p.1, .inr p.2⟩) : PTree (ext e fun a => ι a ⊕ κ a) f :=
  PTime.sumCases (f := fun (p : Σ a, ι a ⊕ κ a) x => f ⟨p.1, x⟩) .var (left.pull _ (PTree.ext_map ptree_ext ι))
    (right.pull _ (PTree.ext_map ptree_ext κ))

theorem uSpan_sumCases {V : ∀ p : Σ a, ι a ⊕ κ a, Keys.Sub (X p.1)} (left : USpan (ext e ι) fun p => V ⟨p.1, .inl p.2⟩)
    (right : USpan (ext e κ) fun p => V ⟨p.1, .inr p.2⟩) : USpan (ext e fun a => ι a ⊕ κ a) V := by
  obtain ⟨l, hl, eq⟩ := left
  obtain ⟨l', hl', eq'⟩ := right
  exact ⟨fun p => p.2.elim (fun i => l ⟨p.1, i⟩) fun i => l' ⟨p.1, i⟩, ptree_sumCases hl hl',
    fun | ⟨a, .inl i⟩ => eq ⟨a, i⟩ | ⟨a, .inr i⟩ => eq' ⟨a, i⟩⟩

theorem uSpan_fibers [∀ a, Finite (ι a)] {g : ∀ a, ι a → κ a} {V : ∀ p : Σ a, ι a, Keys.Sub (X p.1)} (hg : PTime e g)
    (hV : USpan (ext e ι) V) :
    USpan (ext e κ) (W := fun p => Table (X p.1)) fun p => ⨆ (i) (_ : g p.1 i = p.2), V ⟨p.1, i⟩ := by
  obtain ⟨l, hl, eq⟩ := hV
  refine .iSup (hg.listed.pull _ ptree_ext) ⟨fun q => if g q.1.1 q.2 = q.1.2 then l ⟨q.1.1, q.2⟩ else [],
    .ite (by ptime) (hl.pull _ (PTree.ext_map ptree_ext ι)) .nil, fun q => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(eq ⟨q.1.1, q.2⟩).trans (iSup_pos (f := fun _ => V ⟨q.1.1, q.2⟩) h).symm, by simp [h]]

theorem ptime_fiberSum [∀ a, Fintype (ι a)] {g : ∀ a, ι a → κ a} {f : ∀ a, ι a → Table (X a)} {o : ∀ a, κ a}
    {dec : ∀ a i, Decidable (g a i = o a)} (hZ : Unif.Listed e fun a => X a → F2) (hg : PTime e g) (hf : PTime e f)
    (ho : PTime e o) : PTime e fun a => ∑ i with g a i = o a, f a i := by have := hg.listed; ptime

theorem ptime_sup {s : ∀ a, Finset (ι a)} {f : ∀ a, ι a → ℕ} (hs : PTime e s)
    (hf : PTime (ext e ι) fun p => f p.1 p.2) : PTime e fun a => (s a).sup (f a) := by
  refine PTime.congr (f := fun a => ((Finset.range (∑ i ∈ s a, f a i)).filter fun n => ∃ i ∈ s a, n < f a i).card)
    (by ptime) fun a => (Finset.card_range _).symm.trans (congrArg _ (Finset.ext fun n => ?_))
  have lt : n < (s a).sup (f a) ↔ ∃ i ∈ s a, n < f a i := by rw [← not_le, Finset.sup_le_iff]; simp
  simp only [Finset.mem_filter, Finset.mem_range, lt]
  exact ⟨fun ⟨i, mem, lt⟩ => ⟨lt.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) mem), i, mem, lt⟩, And.right⟩

end Cases

variable [HasInput α]

theorem secure_image {X : ∀ a, Ω a → β a} {Y : ∀ a, Ω' a → β a} (h : Secure e (fun a => law (X a)) fun a => law (Y a))
    (f : ∀ a, β a → γ a) (hf : PTime (ext e β) fun p => f p.1 p.2 := by ptime) :
    Secure e (fun a => law fun ω => f a (X a ω)) fun a => law fun ω => f a (Y a ω) := h.map f hf

/-- A change of coins on both sides. -/
theorem secure_equiv {X : ∀ a, Ω a → β a} {Y : ∀ a, Ω' a → β a} (f : ∀ a, Ξ a ≃ Ω a) (g : ∀ a, Ξ' a ≃ Ω' a)
    (h : Secure e (fun a => law fun ξ => X a (f a ξ)) fun a => law fun ξ => Y a (g a ξ)) :
    Secure e (fun a => law (X a)) fun a => law (Y a) :=
  h.congr (fun a => (law_comp (law_bijective (f a).bijective) _).symm)
    fun a => (law_comp (law_bijective (g a).bijective) _).symm

theorem _root_.NoAdvice.Extends.ext_map {α' : Type} [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α} {ι : α → Type}
    [∀ a, Coded (ι a)] (hφ : Extends e' e φ) : Extends (ext e' fun a => ι (φ a)) (ext e ι) fun p => ⟨φ p.1, p.2⟩ :=
  ⟨hφ.code.ext_map ι, fun p => hφ.same p.1⟩

/-- A statement with a further variable passes to an extension of the parameter. -/
theorem secure_along {α' : Type} [HasInput α'] {e' : α' → Unif.Tree} {φ : α' → α} {ι : α → Type} [∀ a, Coded (ι a)]
    {β : (Σ a, ι a) → Type} [∀ p, Coded (β p)] {μ ν : ∀ p, Law (β p)} (h : Secure (ext e ι) μ ν) (hφ : Extends e' e φ) :
    Secure (ext e' fun a => ι (φ a)) (fun p => μ ⟨φ p.1, p.2⟩) fun p => ν ⟨φ p.1, p.2⟩ :=
  h.pull _ (hφ.code.ext_map ι) fun p => hφ.same p.1

/-- If every branch of an experiment looks like ν, then so does the experiment. -/
theorem secure_each [∀ a, Coded (Ξ a)] {X : ∀ p : Σ a, Ξ a, Ω p.1 → β p.1} {ν : ∀ a, Law (β a)}
    (h : Secure (ext e Ξ) (fun p => law (X p)) fun p => ν p.1) (hΞ : Coins e Ξ := by ptime) :
    Secure e (fun a => law fun q : Ξ a × Ω a => (X ⟨a, q.1⟩ q.2 : β a)) ν :=
  (Secure.bind (μ := fun a ξ => law (X ⟨a, ξ⟩)) (ν := fun a _ => ν a) h hΞ).congr
    (fun a => Pke.law_prod (α := β a) fun q : Ξ a × Ω a => X ⟨a, q.1⟩ q.2) fun _ => (Law.bind_const ..).symm

/-- One table is a block of tables. -/
theorem secure_unit {X : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] {T : ∀ a, Ω a → Table (X a)}
    {V : ∀ a, Keys.Sub (X a)} (h : Secure e (fun a => law (T a)) fun a => unifOn (V a)) :
    Secure e (fun a => law fun ω (_ : Unit) => T a ω) fun a => law fun (u : Unit → V a) i => (u i : Table (X a)) :=
  (h.map (fun _ t (_ : Unit) => t) (.pi_const fun _ => .var)).congr (fun _ => rfl) fun a =>
    law_equiv (Equiv.funUnique Unit (V a)) fun (t : V a) (_ : Unit) => (t : Table (X a))

/-- What is secure for both values of a bit is secure for every choice of it, computed or not. -/
theorem secure_bitCases {μ ν : ∀ a, F2 → Law (β a)} (h : ∀ t, Secure e (μ · t) (ν · t)) (t : α → F2) :
    Secure e (fun a => μ a (t a)) fun a => ν a (t a) :=
  .by_cases (t · = 1) ((h 1).restrict.congr (fun p => congrArg _ p.2) fun p => congrArg _ p.2)
    ((h 0).restrict.congr (fun p => congrArg _ (F2.ne_one_iff.1 p.2)) fun p => congrArg _ (F2.ne_one_iff.1 p.2))

/-- Let two experiments both look like a fresh sample of φ beside an unknown distribution U. Then the second half of the
second experiment can stand in for U. -/
theorem secure_resample [∀ a, Coded (W a)] [∀ a, Finite (W a)] [∀ a, Nonempty (W a)] {μ : ∀ a, Law (β a × γ a)}
    {φ : ∀ a, W a → β a} {U : ∀ a, Ξ a → γ a} {f : ∀ a, Ω a → β a} {g : ∀ a, Ω a → γ a}
    (h : Secure e μ fun a => law fun q : W a × Ξ a => (φ a q.1, U a q.2))
    (h' : Secure e (fun a => law fun ω => (f a ω, g a ω)) fun a => law fun q : W a × Ξ a => (φ a q.1, U a q.2))
    (hW : Coins e W) (hφ : PTime (ext e W) fun p => φ p.1 p.2) :
    Secure e μ fun a => law fun q : W a × Ω a => (φ a q.1, g a q.2) :=
  have second : Secure e (fun a => law (U a)) fun a => law (g a) :=
    (h'.map (fun _ => Prod.snd) PTime.var.snd).symm.congr (fun a => (law_snd (U a)).symm) fun _ => rfl
  h.trans (second.step (fun a w y => (φ a w, y)) hW (hφ.weaken.pair .var))

end NoAdvice.Shifts
