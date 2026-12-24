import Mathlib
open Finset
set_option linter.unusedSectionVars false
namespace LeafProofGame
open Classical

section Lazy
variable {In Out : Type*} [Fintype In] [Fintype Out]

/-- History (newest first) of an adaptive deterministic algorithm after i queries to H. -/
def run (nx : List (In × Out) → In) (H : In → Out) : ℕ → List (In × Out)
  | 0 => []
  | i + 1 => (nx (run nx H i), H (nx (run nx H i))) :: run nx H i

theorem run_len (nx : List (In × Out) → In) (H) (i) : (run nx H i).length = i := by
  induction i <;> simp [run, *]

theorem run_graph (nx : List (In × Out) → In) (H) (i) : ∀ e ∈ run nx H i, e.2 = H e.1 := by
  induction i with
  | zero => simp [run]
  | succ i ih => intro e he; rcases List.mem_cons.mp he with rfl | h; exacts [rfl, ih e h]

theorem run_update (nx : List (In × Out) → In) (H) (x y) (i) (h : ∀ e ∈ run nx H i, e.1 ≠ x) :
    run nx (Function.update H x y) i = run nx H i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [run, this]
    rw [Function.update_of_ne (h _ List.mem_cons_self)]

/-- Lazy sampling: if one fresh uniform answer moves a database of size <= i into R for at most
b i answers, a q-query algorithm ends in R for at most a sum b i / |Out| fraction of all oracles. -/
theorem lazy_bound (R : Finset (In × Out) → Prop) (h0 : ¬ R ∅) (b : ℕ → ℕ)
    (hb : ∀ i (D : Finset (In × Out)) x, #D ≤ i → ¬ R D → (∀ e ∈ D, e.1 ≠ x) →
      #{y | R (insert (x, y) D)} ≤ b i)
    (nx : List (In × Out) → In) (q : ℕ) :
    #{H : In → Out | R (run nx H q).toFinset} * Fintype.card Out
      ≤ Fintype.card (In → Out) * ∑ i ∈ range q, b i := by
  induction q with
  | zero => simp [run, h0]
  | succ i ih =>
    let N : (In → Out) → Prop := fun H =>
      ¬ R (run nx H i).toFinset ∧ ∀ e ∈ run nx H i, e.1 ≠ nx (run nx H i)
    let E : Finset (In → Out) := {H | N H ∧ R (run nx H (i + 1)).toFinset}
    have hsub : ({H | R (run nx H (i + 1)).toFinset} : Finset (In → Out))
        ⊆ ({H | R (run nx H i).toFinset} : Finset (In → Out)) ∪ E := by
      intro H hH
      simp only [mem_filter, mem_univ, true_and, mem_union, E] at hH ⊢
      by_cases h1 : R (run nx H i).toFinset
      · exact Or.inl h1
      refine Or.inr ⟨⟨h1, fun e he hx => h1 ?_⟩, hH⟩
      have : (nx (run nx H i), H (nx (run nx H i))) = e := by
        rw [← hx, ← run_graph nx H i e he]
      rw [run, List.toFinset_cons, this, insert_eq_of_mem (by simpa using he)] at hH
      exact hH
    have hE : #E * Fintype.card Out ≤ Fintype.card (In → Out) * b i := by
      let E' : Finset ((In → Out) × Out) :=
        {p | N p.1 ∧ R (insert (nx (run nx p.1 i), p.2) (run nx p.1 i).toFinset)}
      have h1 : #(E ×ˢ (univ : Finset Out)) ≤ #E' := by
        apply card_le_card_of_injOn
          (fun p => (Function.update p.1 (nx (run nx p.1 i)) p.2, p.1 (nx (run nx p.1 i))))
        · rintro ⟨H, y⟩ hp
          simp only [E, coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and,
            and_true] at hp
          simp only [E', N, mem_coe, mem_filter, mem_univ, true_and, run_update nx H _ y i hp.1.2]
          refine ⟨hp.1, ?_⟩
          have := hp.2
          rwa [run, List.toFinset_cons] at this
        · rintro ⟨H, y⟩ hp ⟨H', y'⟩ hp' e
          simp only [E, coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, true_and,
            and_true] at hp hp'
          simp only [Prod.mk.injEq] at e ⊢
          have hr : run nx H i = run nx H' i := by
            rw [← run_update nx H _ y i hp.1.2, e.1, run_update nx H' _ y' i hp'.1.2]
          rw [← hr] at e
          constructor
          · funext z
            by_cases hz : z = nx (run nx H i)
            · rw [hz]; exact e.2
            · have := congrFun e.1 z
              rwa [Function.update_of_ne hz, Function.update_of_ne hz] at this
          · simpa using congrFun e.1 (nx (run nx H i))
      rw [card_product, card_univ] at h1
      refine h1.trans ?_
      rw [card_filter, Fintype.sum_prod_type, ← card_univ, ← smul_eq_mul]
      apply sum_le_card_nsmul
      intro H _
      by_cases hN : N H
      · simp only [hN, true_and]
        rw [← card_filter]
        exact hb i _ _ ((List.toFinset_card_le _).trans (run_len nx H i).le) hN.1
          (fun e he => hN.2 e (by simpa using he))
      · simp [hN]
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [sum_range_succ, mul_add]
    calc _ ≤ _ := Nat.mul_le_mul_right _ this
      _ ≤ _ := by rw [add_mul]; exact add_le_add ih hE
end Lazy

section DB
variable {Tw Sl Dg Ext : Type*} [Fintype Tw] [Fintype Sl] [Fintype Dg] [Fintype Ext]

/-- input = (tweak, slots); output = (digest = block 0, further squeeze blocks). -/
abbrev Ent (Tw Sl Dg Ext : Type*) := (Tw × (Sl → Dg)) × (Dg × Ext)

variable (par : Tw → Option (Tw × Sl))

/-- e feeds the input z: z has e's parent tweak and holds e's digest in the parent slot. -/
def Child (z : Tw × (Sl → Dg)) (e : Ent Tw Sl Dg Ext) : Prop :=
  ∃ s, par e.1.1 = some (z.1, s) ∧ z.2 s = e.2.1

/-- Entries of D read backwards from input z. -/
inductive Reach (D : Finset (Ent Tw Sl Dg Ext)) (z : Tw × (Sl → Dg)) : Ent Tw Sl Dg Ext → Prop
  | base {e} : e ∈ D → Child par z e → Reach D z e
  | step {e' e} : Reach D z e' → e ∈ D → Child par e'.1 e → Reach D z e

def Col (D : Finset (Ent Tw Sl Dg Ext)) : Prop :=
  ∃ e ∈ D, ∃ e' ∈ D, e ≠ e' ∧ e.1.1 = e'.1.1 ∧ e.2.1 = e'.2.1

/-- t lies strictly below t' in the tweak forest. -/
inductive Anc : Tw → Tw → Prop
  | one {t t' s} : par t = some (t', s) → Anc t t'
  | more {t u t' s} : par t = some (u, s) → Anc u t' → Anc t t'

variable (Bad : (Tw × (Sl → Dg)) → (Ent Tw Sl Dg Ext → Prop) → Dg × Ext → Prop)

def Rb (D : Finset (Ent Tw Sl Dg Ext)) : Prop := Col D ∨ ∃ e ∈ D, Bad e.1 (Reach par D e.1) e.2

theorem Reach.mem {D : Finset (Ent Tw Sl Dg Ext)} {z e} (h : Reach par D z e) : e ∈ D := by
  cases h <;> assumption

theorem Reach.mono {D D' : Finset (Ent Tw Sl Dg Ext)} (hs : D ⊆ D') {z e} (h : Reach par D z e) :
    Reach par D' z e := by
  induction h with
  | base h c => exact .base (hs h) c
  | step _ h c ih => exact .step ih (hs h) c

/-- Prefixes extend one another. -/
theorem Reach.trans {D : Finset (Ent Tw Sl Dg Ext)} {z e e'} (h : Reach par D z e)
    (h' : Reach par D e.1 e') : Reach par D z e' := by
  induction h' with
  | base m c => exact .step h m c
  | step _ m c ih => exact .step ih m c

variable (rk : Tw → ℕ) (hrk : ∀ t t' s, par t = some (t', s) → rk t < rk t')
include hrk

theorem Reach.rank {D : Finset (Ent Tw Sl Dg Ext)} {z e} (h : Reach par D z e) :
    rk e.1.1 < rk z.1 := by
  induction h with
  | base _ c => exact hrk _ _ _ c.choose_spec.1
  | step _ _ c ih => exact (hrk _ _ _ c.choose_spec.1).trans ih

/-- Binding: without collisions, below any input there is at most one entry per tweak. -/
theorem Reach.unique {D : Finset (Ent Tw Sl Dg Ext)} (hc : ¬ Col D) {z e1 e2}
    (h1 : Reach par D z e1) (h2 : Reach par D z e2) (ht : e1.1.1 = e2.1.1) : e1 = e2 := by
  have same : ∀ {u} {a b : Ent Tw Sl Dg Ext}, a ∈ D → b ∈ D → a.1.1 = b.1.1 →
      Child par u a → Child par u b → a = b := by
    rintro u a b ha hb t ⟨s, p, v⟩ ⟨s', p', v'⟩
    by_contra hne
    rw [t, p'] at p
    have : s' = s := by simpa using p
    exact hc ⟨a, ha, b, hb, hne, t, by rw [← v, ← v', this]⟩
  have tw : ∀ {u u'} {a b : Ent Tw Sl Dg Ext}, a.1.1 = b.1.1 →
      Child par u a → Child par u' b → u.1 = u'.1 := by
    rintro u u' a b t ⟨s, p, _⟩ ⟨s', p', _⟩
    rw [t, p'] at p
    exact (Prod.mk.inj (Option.some.inj p)).1.symm
  induction h1 generalizing e2 with
  | base m c =>
    cases h2 with
    | base m' c' => exact same m m' ht c c'
    | step r _ c' => have := r.rank par rk hrk; rw [tw ht c c'] at this; omega
  | step r m c ih =>
    cases h2 with
    | base _ c' => have := r.rank par rk hrk; rw [tw ht c c'] at this; omega
    | step r' m' c' => exact same m m' ht c (ih r' (tw ht c c') ▸ c')

/-- Consistency of prefixes: below z, the part under e's tweak is exactly what is read below e. -/
theorem Reach.restrict {D : Finset (Ent Tw Sl Dg Ext)} (hc : ¬ Col D) {z e e'}
    (h : Reach par D z e) (h' : Reach par D z e') (ha : Anc par e'.1.1 e.1.1) :
    Reach par D e.1 e' := by
  have ar : ∀ {t t'}, Anc par t t' → rk t < rk t' := by
    intro t t' a
    induction a with
    | one p => exact hrk _ _ _ p
    | more p _ ih => exact (hrk _ _ _ p).trans ih
  have inv : ∀ {t t' u s}, Anc par t t' → par t = some (u, s) → u = t' ∨ Anc par u t' := by
    intro t t' u s a p
    cases a with
    | one q => rw [p] at q; exact Or.inl (Prod.mk.inj (Option.some.inj q)).1
    | more q a => rw [p] at q; exact Or.inr ((Prod.mk.inj (Option.some.inj q)).1 ▸ a)
  have hr := h.rank par rk hrk
  induction h' with
  | base m c =>
    rcases inv ha c.choose_spec.1 with q | q
    · rw [q] at hr; omega
    · have := ar q; omega
  | step r m c ih =>
    rcases inv ha c.choose_spec.1 with q | q
    · exact .base m (r.unique par rk hrk hc h q ▸ c)
    · exact .step (ih q) m c

/-- One forbidden digest per old entry. -/
noncomputable def forb (t : Tw) (e : Ent Tw Sl Dg Ext) : Dg :=
  if e.1.1 = t then e.2.1 else match par t with
    | some p => e.1.2 p.2
    | none => e.2.1

theorem reach_insert (D : Finset (Ent Tw Sl Dg Ext)) (n : Ent Tw Sl Dg Ext)
    (hy : n.2.1 ∉ D.image (forb par n.1.1)) (e0) (h0 : e0 ∈ insert n D) :
    Reach par (insert n D) e0.1 = Reach par D e0.1 := by
  have no : ∀ u ∈ insert n D, ¬ Child par u.1 n := by
    rintro u hu ⟨s, p, v⟩
    have hlt := hrk _ _ _ p
    rcases mem_insert.mp hu with rfl | hu
    · omega
    · refine hy (mem_image.mpr ⟨u, hu, ?_⟩)
      have : u.1.1 ≠ n.1.1 := fun h => by rw [h] at hlt; omega
      simp [forb, this, p, v]
  funext e
  refine propext ⟨fun h => ?_, fun h => h.mono par (subset_insert _ _)⟩
  induction h with
  | base m c =>
    rcases mem_insert.mp m with rfl | m
    exacts [absurd c (no _ h0), .base m c]
  | step r m c ih =>
    rcases mem_insert.mp m with rfl | m
    exacts [absurd c (no _ (r.mem par)), .step ih m c]

omit hrk in
theorem forb_card (D : Finset (Ent Tw Sl Dg Ext)) (t : Tw) :
    #{y : Dg × Ext | y.1 ∈ D.image (forb par t)} ≤ #D * Fintype.card Ext := by
  have : ({y | y.1 ∈ D.image (forb par t)} : Finset (Dg × Ext))
      = D.image (forb par t) ×ˢ univ := by ext y; simp
  rw [this, card_product, card_univ]
  exact Nat.mul_le_mul_right _ card_image_le

/-- Flip into Rb. -/
theorem flip_in (nb : ℕ) (hB : ∀ z t, #{y | Bad z t y} ≤ nb) (D : Finset (Ent Tw Sl Dg Ext)) (x)
    (hD : ¬ Rb par Bad D) :
    #{y | Rb par Bad (insert (x, y) D)} ≤ nb + #D * Fintype.card Ext := by
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (add_le_add (hB x (Reach par D x)) (forb_card par D x.1)))
  intro y hy
  simp only [mem_filter, mem_univ, true_and, mem_union] at hy ⊢
  by_cases hf : y.1 ∈ D.image (forb par x.1)
  · exact Or.inr hf
  left
  have nc : ∀ u ∈ D, u.1.1 = x.1 → u.2.1 ≠ y.1 := fun u hu t v =>
    hf (mem_image.mpr ⟨u, hu, by simp [forb, t, v]⟩)
  rcases hy with ⟨e, he, e', he', ne, t, v⟩ | ⟨e, he, hb⟩
  · rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp he' with rfl | he'
    · exact absurd rfl ne
    · exact absurd v.symm (nc _ he' t.symm)
    · exact absurd v (nc _ he t)
    · exact absurd (Or.inl ⟨e, he, e', he', ne, t, v⟩) hD
  · rw [reach_insert par rk hrk D (x, y) hf e he] at hb
    rcases mem_insert.mp he with rfl | he
    · exact hb
    · exact absurd (Or.inr ⟨e, he, hb⟩) hD

/-- Flip out of Rb: at most #D * |Ext| answers take a database in Rb out of Rb. -/
theorem flip_out (D : Finset (Ent Tw Sl Dg Ext)) (x) (hD : Rb par Bad D) :
    #{y | ¬ Rb par Bad (insert (x, y) D)} ≤ #D * Fintype.card Ext := by
  refine le_trans (card_le_card ?_) (forb_card par D x.1)
  intro y hy
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  by_contra hf
  apply hy
  rcases hD with ⟨e, he, e', he', r⟩ | ⟨e, he, hb⟩
  · exact Or.inl ⟨e, mem_insert_of_mem he, e', mem_insert_of_mem he', r⟩
  · refine Or.inr ⟨e, mem_insert_of_mem he, ?_⟩
    rwa [reach_insert par rk hrk D (x, y) hf e (mem_insert_of_mem he)]

/-- Compilation theorem, classical probability bound: Pr_H[final database in Rb] <= Q eps + Q^2/(2|Dg|). -/
theorem compile_bound_classical [Nonempty Dg] [Nonempty Ext] (ε : ℝ)
    (hB : ∀ z t, (#{y | Bad z t y} : ℝ) ≤ ε * Fintype.card (Dg × Ext))
    (nx : List (Ent Tw Sl Dg Ext) → Tw × (Sl → Dg)) (Q : ℕ) :
    (#{H : Tw × (Sl → Dg) → Dg × Ext | Rb par Bad (run nx H Q).toFinset} : ℝ)
        / Fintype.card (Tw × (Sl → Dg) → Dg × Ext)
      ≤ Q * ε + Q ^ 2 / (2 * Fintype.card Dg) := by
  have hD : (0 : ℝ) < Fintype.card Dg := by exact_mod_cast Fintype.card_pos
  have hE : (0 : ℝ) < Fintype.card Ext := by exact_mod_cast Fintype.card_pos
  have hH : (0 : ℝ) < Fintype.card (Tw × (Sl → Dg) → Dg × Ext) := by exact_mod_cast Fintype.card_pos
  set nb := ⌊ε * Fintype.card (Dg × Ext)⌋₊
  have hnb : (nb : ℝ) ≤ ε * Fintype.card (Dg × Ext) :=
    Nat.floor_le (le_trans (by positivity) (hB (nx []) (fun _ => True)))
  have h := lazy_bound (Rb par Bad) (by simp [Rb, Col]) (fun i => nb + i * Fintype.card Ext)
    (fun i D x hi hR _ => by
      have := (flip_in par Bad rk hrk nb (fun z t => Nat.le_floor (hB z t)) D x hR).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
      convert this) nx Q
  have hs : ∀ n : ℕ, (∑ i ∈ range n, ((nb : ℝ) + i * Fintype.card Ext))
      ≤ n * nb + n ^ 2 / 2 * Fintype.card Ext := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; push_cast; nlinarith
  have h' : (#{H : Tw × (Sl → Dg) → Dg × Ext | Rb par Bad (run nx H Q).toFinset} : ℝ)
      * (Fintype.card Dg * Fintype.card Ext) ≤ Fintype.card (Tw × (Sl → Dg) → Dg × Ext)
        * ∑ i ∈ range Q, ((nb : ℝ) + i * Fintype.card Ext) := by
    rw [Fintype.card_prod] at h
    have := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at this
    convert this
  rw [Fintype.card_prod, Nat.cast_mul] at hnb
  rw [div_le_iff₀ hH]
  refine le_of_mul_le_mul_right (h'.trans ?_) (mul_pos hD hE)
  rw [mul_right_comm, mul_comm]
  refine mul_le_mul_of_nonneg_right ((hs Q).trans ?_) hH.le
  have := mul_le_mul_of_nonneg_left hnb (Nat.cast_nonneg (α := ℝ) Q)
  have e : ((Q : ℝ) * ε + Q ^ 2 / (2 * Fintype.card Dg)) * (Fintype.card Dg * Fintype.card Ext)
      = Q * (ε * (Fintype.card Dg * Fintype.card Ext)) + Q ^ 2 / 2 * Fintype.card Ext := by
    field_simp
  rw [e]; linarith

/-- Compilation theorem, deterministic part: outside Rb, for verifier calls Dv inside D, no call has a bad
challenge and whatever the verifier opens below a call is the unique extracted entry. -/
theorem compile_bound_det {D Dv : Finset (Ent Tw Sl Dg Ext)} (hs : Dv ⊆ D) (hD : ¬ Rb par Bad D)
    (z) (hz : z ∈ Dv) :
    ¬ Bad z.1 (Reach par D z.1) z.2 ∧ ∀ e, Reach par Dv z.1 e →
      Reach par D z.1 e ∧ ∀ e', Reach par D z.1 e' → e'.1.1 = e.1.1 → e' = e :=
  ⟨fun h => hD (Or.inr ⟨z, hs hz, h⟩), fun _ he => ⟨he.mono par hs, fun _ h t =>
    h.unique par rk hrk (fun c => hD (Or.inl c)) (he.mono par hs) t⟩⟩
end DB

section Instance
variable {Dg : Type*} [Fintype Dg] (T : Finset Dg)

/-- Two tweaks: a call with tweak 0 feeds slot 0 of a call with tweak 1. -/
def par2 (t : Fin 2) : Option (Fin 2 × Fin 3) := if t = 0 then some (1, 0) else none
/-- An answer is bad if the call has something to read and its digest lies in T. -/
def bad2 (_ : Fin 2 × (Fin 3 → Dg)) (t : Ent (Fin 2) (Fin 3) Dg Unit → Prop) (y : Dg × Unit) : Prop := (∃ e, t e) ∧ y.1 ∈ T

/-- An instance with 256-bit digests and error 2^-128. The bound applies. A parent call over a child in the database is
bad exactly when its digest is in T, the same call alone is never bad, and two inputs with one digest are bad. -/
theorem two_call_instance (hD : Fintype.card Dg = 2 ^ 256) (hT : #T = 2 ^ 128) :
    (∀ nx (Q : ℕ), (#{H : Fin 2 × (Fin 3 → Dg) → Dg × Unit | Rb par2 (bad2 T) (run nx H Q).toFinset} : ℝ)
      / Fintype.card (Fin 2 × (Fin 3 → Dg) → Dg × Unit) ≤ Q / 2 ^ 128 + Q ^ 2 / 2 ^ 257) ∧
    (∀ a d y, (Rb par2 (bad2 T) {((1, fun _ => d), (y, ())), ((0, a), (d, ()))} ↔ y ∈ T) ∧
      ¬ Rb par2 (bad2 T) {((1, fun _ => d), (y, ()))}) ∧
    ∀ a a' d, a ≠ a' → Rb par2 (bad2 T) {((0, a), (d, ())), ((0, a'), (d, ()))} := by
  have rk : ∀ t t' s, par2 t = some (t', s) → t.1 < t'.1 := by decide
  have : Nonempty Dg := Fintype.card_pos_iff.mp (by rw [hD]; positivity)
  refine ⟨fun nx Q => ?_, fun a d y => ⟨⟨?_, fun h => ?_⟩, ?_⟩, fun a a' d h => ?_⟩
  · refine le_trans (le_of_eq ?_) ((compile_bound_classical par2 (bad2 T) _ rk (1 / 2 ^ 128) (fun z t => ?_) nx Q).trans
      (le_of_eq ?_))
    · congr!
    · have : #{y | bad2 T z t y} ≤ #(T ×ˢ (univ : Finset Unit)) :=
        card_le_card fun y hy => mem_product.2 ⟨(mem_filter.1 hy).2.2, mem_univ _⟩
      rw [card_product, hT] at this
      rw [Fintype.card_prod, hD]
      refine (Nat.cast_le.2 this).trans (le_of_eq ?_)
      norm_num
    · rw [hD, mul_one_div, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ']
  · rintro (⟨e, he, e', he', ne, t, -⟩ | ⟨e, he, ⟨e', r⟩, h⟩)
    · simp only [mem_insert, mem_singleton] at he he'
      rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> simp_all
    · have := r.rank par2 _ rk
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      exacts [h, absurd this (Nat.not_lt_zero _)]
  · exact .inr ⟨_, mem_insert_self _ _, ⟨((0, a), (d, ())), .base (by simp) ⟨0, rfl, rfl⟩⟩, h⟩
  · rintro (⟨e, he, e', he', ne, -⟩ | ⟨e, he, ⟨e', r⟩, -⟩)
    · exact ne ((mem_singleton.1 he).trans (mem_singleton.1 he').symm)
    · have := r.rank par2 _ rk
      rw [mem_singleton.1 he, mem_singleton.1 r.mem] at this
      exact lt_irrefl _ this
  · exact .inl ⟨_, mem_insert_self _ _, _, mem_insert_of_mem (mem_singleton_self _), by simpa using h, rfl, rfl⟩

example : Anc par2 0 1 := .one (s := 0) rfl
end Instance

#print axioms lazy_bound
#print axioms flip_in
#print axioms flip_out
#print axioms compile_bound_classical
#print axioms compile_bound_det
#print axioms Reach.restrict
#print axioms two_call_instance
end LeafProofGame
