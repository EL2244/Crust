import NoAdvice.Inverter.Votes
import ThreeXors.AnyPredicate.ToParities.RejectionSampling
import ThreeXors.AnyPredicate.ToParities.BalancedSetsOfPositions

/-! # Every predicate hides a noisy parity

Every noisy predicate is a noisy parity of some of its inputs, if the others are fair bits (`Proj`, from the proof for
circuits). Cut the key into blocks. Keep only the outputs that read each input from a block of its own, and that read
the other inputs from *windows* in which the key has as many zeros as ones. These outputs are noisy parities. Their
positions are distinct, so it does not matter whether the hypergraph allows repetitions.

Almost every key has such a window in every block, and the windows come from a short list. -/

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Finset NoisyPredicate Classical

/-- The tuples from which a hypergraph is drawn. They include all those with distinct positions. -/
structure IsEdges {k : ℕ} {Edge Pos : Type} (edge : Edge → Fin k → Pos) : Prop where
  injective : Function.Injective edge
  distinct : ∀ S, Function.Injective S → ∃ a, edge a = S

theorem pr_true {Ω : Type} (μ : Law Ω) : (μ.pr fun _ => True) = 1 := by simp [Law.pr_eq]

theorem pr_and_of_range {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {ι : Ω' → Ω}
    (inj : Function.Injective ι) {A : Ω → Prop} (range : ∀ ω, A ω ↔ ∃ ω', ι ω' = ω) (E : Ω → Prop) :
    ((unif Ω).pr fun ω => A ω ∧ E ω) = Nat.card Ω' / Nat.card Ω * (unif Ω').pr fun ω => E (ι ω) := by
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite Ω'
  have same : (univ.filter fun ω => A ω ∧ E ω) = (univ.filter fun ω => E (ι ω)).image ι := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, mem_image, range]
    exact ⟨fun ⟨⟨ω', eq⟩, h⟩ => ⟨ω', eq ▸ h, eq⟩, fun ⟨ω', h, eq⟩ => ⟨⟨ω', eq⟩, eq ▸ h⟩⟩
  have : (Fintype.card Ω' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [pr_unif, pr_unif, same, card_image_of_injective _ inj, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  field_simp

/-- An event that forces distinct positions is at least as likely as it is when repetitions are allowed. -/
theorem IsEdges.le_pr {k : ℕ} {Edge Pos : Type} [Finite Edge] [Nonempty Edge] [Finite Pos] [Nonempty Pos]
    {edge : Edge → Fin k → Pos} (h : IsEdges edge) {E : (Fin k → Pos) → Prop} (inj : ∀ S, E S → Function.Injective S) :
    (unif (Fin k → Pos)).pr E ≤ (unif Edge).pr fun a => E (edge a) :=
  ((Law.pr_mono _ fun S hS => ⟨h.distinct S (inj S hS), hS⟩).trans_eq
    (pr_and_of_range h.injective (fun _ => Iff.rfl) E)).trans (mul_le_of_le_one_left (Law.pr_nonneg ..)
      (div_le_one_of_le₀ (Nat.cast_le.2 (Nat.card_le_card_of_injective _ h.injective)) (Nat.cast_nonneg _)))

variable {k r : ℕ} {T T' N Edge Block Z : Type} [Finite T] [Nonempty T] [Finite T'] [Nonempty T'] [Finite N]
  [Nonempty N] [Finite Edge] [Nonempty Edge] [Finite Block] [Nonempty Block] [Finite Z] [Nonempty Z]

/-- The window H has density at least 1/q, and the key has as many zeros as ones in it. -/
structure IsWindow (q : ℕ) (H : Z → Prop) (x : Z → F2) : Prop where
  dense : 1 ≤ q * (unif Z).pr H
  fair : ∀ c, ((unif Z).pr fun v => H v ∧ x v = c) = (unif Z).pr H / 2

/-- Cut a block into q pieces. A window is one piece together with a prefix of another. -/
theorem pr_no_window {q W : ℕ} [NeZero q] [NeZero W] (cut : Z ≃ Fin q × Fin W) : ((unif (Z → F2)).pr
    fun x => ¬∃ w : Fin q × Fin q × Fin (W + 1), IsWindow q (fun v => baH w.1 w.2.1 w.2.2 (cut v)) x) ≤
    1 / 2 ^ q + 1 / 2 ^ q := by
  have moved (E) : ((unif Z).pr fun v => E (cut v)) = (unif _).pr E := congrArg (·.pr E) (law_bijective cut.bijective)
  have key : (law fun (y : Fin q → Fin W → F2) v => y (cut v).1 (cut v).2) = unif (Z → F2) :=
    (law_comp (law_bijective (Equiv.curry ..).symm.bijective) fun y v => y (cut v)).trans (law_restrict cut.injective)
  have all {E : (Fin W → F2) → Prop} (half : (unif _).pr E ≤ 1 / 2) :
      ((unif (Fin q → Fin W → F2)).pr fun y => ∀ p, E (y p)) ≤ 1 / 2 ^ q := by
    rw [pr_unif_forall, Fintype.card_fin, ← one_div_pow]
    exact pow_le_pow_left₀ (Law.pr_nonneg ..) half q
  rw [← key, pr_law]
  refine le_trans (Law.pr_mono _ fun y none => ?_)
    ((Law.pr_or_le ..).trans (add_le_add (all (ba_half W).1) (all (ba_half W).2)))
  by_contra both
  obtain ⟨p, hp⟩ := not_forall.1 fun h => both (.inl h)
  obtain ⟨p', hp'⟩ := not_forall.1 fun h => both (.inr h)
  obtain ⟨p, p', t, le, equal⟩ := ba_find y p p' hp hp'
  refine none ⟨(p, p', ⟨t, by omega⟩), ?_, fun c => ?_⟩
  · have piece := (pr_unif_fst (Ξ := Fin W) (· = p)).ge.trans (Law.pr_mono _ (E' := baH p p' t) fun _ => .inl)
    rw [pr_unif_eq, Fintype.card_fin, div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos q))] at piece
    rwa [moved (baH p p' t), mul_comm]
  · have same :
        ((unif _).pr fun v => baH p p' t v ∧ y v.1 v.2 = 0) = (unif _).pr fun v => baH p p' t v ∧ y v.1 v.2 = 1 := by
      rw [pr_unif, pr_unif]
      exact congrArg (fun n : ℕ => (n : ℝ) / _) equal
    have total : ((unif _).pr fun v => baH p p' t v ∧ y v.1 v.2 = 0) +
        ((unif _).pr fun v => baH p p' t v ∧ y v.1 v.2 = 1) = (unif (Fin q × Fin W)).pr (baH p p' t) := by
      simp only [Law.pr_eq, ← Law.ex_add]
      exact congrArg _ (funext fun v => by rcases F2.eq_zero_or_one (y v.1 v.2) with h | h <;> simp [h])
    rw [moved (baH p p' t), moved fun v => baH p p' t v ∧ y v.1 v.2 = c]
    rcases F2.eq_zero_or_one c with rfl | rfl <;> linarith

/-- One output of the noisy predicate, with its positions. -/
def output {Pos : Type} (P : V k → T → F2) (edge : Edge → Fin k → Pos) (x : Pos → F2) (a : Edge × T) :
    (Fin k → Pos) × F2 := (edge a.1, P (fun i => x (edge a.1 i)) a.2)

/-- Input i is read from the block `π i`, and from its window unless i is one of the inputs of the parity. -/
def Usable (kept : Fin (r + 1) ↪ Fin k) (π : Fin k → Block) (H : Block → Z → Prop) (S : Fin k → Block × Z) : Prop :=
  ∀ i, (S i).1 = π i ∧ ((∃ j, kept j = i) ∨ H (π i) (S i).2)

/-- The noisy parity made from an output, with a mark that says whether it is usable. -/
def project (kept : Fin (r + 1) ↪ Fin k) (g : F2 → T' → F2) (π : Fin k → Block) (H : Block → Z → Prop)
    (y : (Fin k → Block × Z) × F2) (t : T') : F2 × (Fin (r + 1) → Z) × F2 :=
  (if Usable kept π H y.1 then 1 else 0, fun j => (y.1 (kept j)).2, g y.2 t)

variable {P : V k → T → F2} {kept : Fin (r + 1) ↪ Fin k} {g : F2 → T' → F2} {ν : N → F2} {π : Fin k → Block}
  {H : Block → Z → Prop} {x : Block × Z → F2} {edge : Edge → Fin k → Block × Z} {q : ℕ}

theorem Usable.injective (inj : Function.Injective π) {S} (h : Usable kept π H S) : Function.Injective S :=
  fun i j eq => inj (by rw [← (h i).1, eq, (h j).1])

/-- A noticeable share of the outputs is usable. -/
theorem pr_usable (edges : IsEdges edge) (inj : Function.Injective π)
    (windows : ∀ b, IsWindow q (H b) fun v => x (b, v)) :
    1 ≤ ((Nat.card Block * q) ^ k : ℕ) * (unif Edge).pr fun a => Usable kept π H (edge a) := by
  have := Fintype.ofFinite Block
  have qpos : 0 < q := Nat.pos_of_ne_zero fun zero => by
    have := (windows (Classical.arbitrary _)).dense
    norm_num [zero] at this
  have pos : 0 < Nat.card Block * q := Nat.mul_pos Nat.card_pos qpos
  have all := pow_le_pr_forall_mem (Ω := fun _ : Fin k => Block × Z)
    (W := univ) (k := k) (E := fun i p => p.1 = π i ∧ H (π i) p.2) (δ := 1 / (Nat.card Block * q : ℕ)) (by simp)
    (by positivity) (div_le_one_of_le₀ (Nat.one_le_cast.2 pos) (Nat.cast_nonneg _)) fun i _ => by
      rw [Nat.cast_mul, ← one_div_mul_one_div, Nat.card_eq_fintype_card]
      exact mul_le_pr_unif_and (pr_unif_eq _).ge
        ((div_le_iff₀ (Nat.cast_pos.2 qpos)).2 ((windows _).dense.trans_eq (mul_comm ..))) (by positivity)
  rw [one_div_pow, ← Nat.cast_pow, div_le_iff₀ (Nat.cast_pos.2 (Nat.pow_pos pos)), mul_comm] at all
  exact all.trans (mul_le_mul_of_nonneg_left ((Law.pr_mono _ fun S h i => (h i (mem_univ i)).imp id .inr).trans
    (edges.le_pr fun _ => Usable.injective inj)) (Nat.cast_nonneg _))

/-- **The first usable output among many is a noisy parity.** -/
theorem close_first_usable (proj : Proj P kept g ν) (edges : IsEdges edge) (inj : Function.Injective π)
    (windows : ∀ b, IsWindow q (H b) fun v => x (b, v)) (y₀) (G : ℕ) :
    Close ((1 - (unif Edge).pr fun a => Usable kept π H (edge a)) ^ G)
    (law fun ω : Fin G → (Edge × T) × T' => pj_first y₀ G fun l => project kept g π H (output P edge x (ω l).1) (ω l).2)
    (law (noisyParity ν fun j v => x (π (kept j), v))) := by
  have pos (b) : 0 < (unif Z).pr (H b) := pos_of_mul_pos_right (one_pos.trans_le (windows b).dense) (Nat.cast_nonneg _)
  have inhabited (b) : Nonempty {v // H b v} :=
    Classical.byContradiction fun none => (pos b).ne' (pr_eq_zero _ fun v h => none ⟨v, h⟩)
  have bit (b) : (law fun v : {v // H b v} => x (b, v)) = unif F2 := by
    have inside := pr_and_of_range (Subtype.val_injective (p := H b)) (A := H b) (by simp)
    have half := (inside fun v => x (b, v) = 1).symm.trans ((windows b).fair 1)
    have all := inside fun _ => True
    simp only [and_true, show ((unif {v // H b v}).pr fun _ => True) = 1 by simp [Law.pr_eq], mul_one] at all
    rw [← all, div_eq_mul_one_div] at half
    exact pj_bit ((mul_left_cancel₀ (pos b).ne' half).trans (by simp [pr_unif_eq]))
  -- A usable tuple is made of any positions for the parity, and positions in the windows for the other inputs.
  let Other := ∀ i : {i // ¬∃ j, kept j = i}, {v // H (π i) v}
  let tuple (w : (Fin (r + 1) → Z) × Other) (i : Fin k) : Block × Z :=
    (π i, if h : ∃ j, kept j = i then w.1 h.choose else w.2 ⟨i, h⟩)
  have at_kept (w j) : tuple w (kept j) = (π (kept j), w.1 j) := Prod.ext rfl
    ((dite_eq_left ⟨j, rfl⟩).trans (congrArg w.1 (kept.injective (Exists.choose_spec (⟨j, rfl⟩ : ∃ j', kept j' = kept j)))))
  have at_other (w) (i : {i // ¬∃ j, kept j = i}) : tuple w i = (π i, (w.2 i).1) := Prod.ext rfl (dite_eq_right i.2)
  have usable (w) : Usable kept π H (tuple w) :=
    fun i => ⟨rfl, or_iff_not_imp_left.2 fun h => by rw [at_other w ⟨i, h⟩]; exact (w.2 ⟨i, h⟩).2⟩
  choose ι eq using fun w => edges.distinct _ ((usable w).injective inj)
  have one : Function.Injective ι := fun w w' same => by
    have same : tuple w = tuple w' := by rw [← eq, same, eq]
    exact Prod.ext (funext fun j => by simpa [at_kept] using congrFun same (kept j))
      (funext fun i => Subtype.ext (by simpa only [at_other, Prod.mk.injEq, true_and] using congrFun same i))
  have onto (a) (h : Usable kept π H (edge a)) : ∃ w, ι w = a := by
    refine ⟨(fun j => (edge a (kept j)).2, fun i => ⟨(edge a i).2, (h i).2.resolve_left i.2⟩), edges.injective ?_⟩
    refine (eq _).trans (funext fun i => ?_)
    by_cases is : ∃ j, kept j = i
    · obtain ⟨j, rfl⟩ := is
      exact (at_kept ..).trans (Prod.ext (h _).1.symm rfl)
    · exact (at_other _ ⟨i, is⟩).trans (Prod.ext (h _).1.symm rfl)
  have conditional : (law fun ω : (((Fin (r + 1) → Z) × Other) × T) × T' =>
      (project kept g π H (output P edge x (ι ω.1.1, ω.1.2)) ω.2).2) =
      law (noisyParity ν fun j v => x (π (kept j), v)) := by
    let σ : (Fin (r + 1) → Z) × Other × T × T' ≃ (((Fin (r + 1) → Z) × Other) × T) × T' :=
      ⟨fun ω => (((ω.1, ω.2.1), ω.2.2.1), ω.2.2.2), fun ω => (ω.1.1.1, ω.1.1.2, ω.1.2, ω.2), fun _ => rfl, fun _ => rfl⟩
    refine (law_equiv σ _).symm.trans (law_prod_congr fun S => ?_)
    let z : V k := fun i => x (tuple (S, Classical.arbitrary _) i)
    let F (w : ({i // ¬∃ j, kept j = i} → F2) × T × T') : F2 :=
      g (P (fun i => if h : ∃ j, kept j = i then z i else w.1 ⟨i, h⟩) w.2.1) w.2.2
    have parities : law F = law (par (r + 1) ν fun j => z (kept j)) :=
      (law_comp (law_pair_unif (law_restrict (Ω := F2) Subtype.val_injective) fun _ => law_id) F).symm.trans
        (pj_bit (proj z))
    have fair := law_comp (law_pair_unif (law_pi_unif fun i : {i // ¬∃ j, kept j = i} => bit (π i)) fun _ => law_id) F
    refine Eq.trans (law_congr fun ω => ?_)
      ((law_comp_congr (fair.trans parities) (Prod.mk S)).trans (law_congr fun n => ?_))
    · refine Prod.ext (funext fun j => congrArg Prod.snd ((congrFun (eq _) _).trans (at_kept ..)))
        (congrArg (fun z => g (P z ω.2.1) ω.2.2) (funext fun i => (congrArg x (congrFun (eq (S, ω.1)) i)).trans ?_))
      by_cases is : ∃ j, kept j = i <;> simp only [z, tuple, is, dite_true, dite_false]
    · simp only [noisyParity, par, parity, z, at_kept]
  have marked (ω : (Edge × T) × T') :
      (project kept g π H (output P edge x ω.1) ω.2).1 = 1 ↔ Usable kept π H (edge ω.1.1) :=
    ⟨fun h => Classical.byContradiction fun no => zero_ne_one ((ite_eq_right no).symm.trans h), fun h => ite_eq_left h⟩
  have inside := pr_and_of_range (ι := fun ω : (((Fin (r + 1) → Z) × Other) × T) × T' => ((ι ω.1.1, ω.1.2), ω.2))
    (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by simpa only [Prod.mk.injEq, one.eq_iff] using h)
    (A := fun ω => Usable kept π H (edge ω.1.1)) fun ω =>
      ⟨fun h => let ⟨w, same⟩ := onto _ h; ⟨((w, ω.1.2), ω.2), by simp only [same]⟩,
        by rintro ⟨w, rfl⟩; simp only [eq, usable]⟩
  have all := inside fun _ => True
  rw [pr_true, mul_one] at all
  simp only [and_true] at all
  have first := (pr_unif_fst (Ξ := T') fun a : Edge × T => Usable kept π H (edge a.1)).trans
    (pr_unif_fst fun a => Usable kept π H (edge a))
  refine pj_close y₀ (fun ω : (Edge × T) × T' => project kept g π H (output P edge x ω.1) ω.2) _ _
    (by simpa only [marked] using first) (fun E => ?_) G
  simp only [marked]
  rw [inside, ← all, first, ← conditional, pr_law]

end NoAdvice
