import ShiftConjugacy.Invariants
import ShiftConjugacy.Obstruction
import ShiftConjugacy.Obstruction.Polynomial
import ShiftConjugacy.Obstruction.ModTwo
import ShiftConjugacy.Williams
import ShiftConjugacy.Williams.NumberedSteps
/-!
# The numbers of a step, in the definitions and in the proofs

`Invariants` counts the orbits of X_RS, and `Obstruction` those of a graph whose edges are pairs. The two counts differ
by renamings of parallel edges, which have number 0, and by the direction in which gyration is counted.
-/
namespace ShiftConjugacy
open SymbolicDynamics.FullShift SignGyration Finset
variable {n m k : ℕ}

/-! ## Base points -/

/-- The letters of a path. -/
def spell (x : ℤ → Edge (Fin n)) : ℤ → List ℕ := fun s => [(x s).src, (x s).tgt, (x s).num]

theorem spell_injective : Function.Injective (spell (n := n)) := fun x y h => funext fun s => by
  have := congrFun h s
  simp only [spell, List.cons.injEq, Fin.val_inj] at this
  exact Edge.ext this.1 this.2.1 this.2.2.1

variable {x y : ℤ → Edge (Fin n)}

theorem period_spell (h : Period x k) : Period (spell x) k :=
  (period_congr (x := x) (y := spell x) fun i => spell_injective.eq_iff (a := shift i x)).2 h

theorem isBasePoint_iff (p : Period x k) : IsBasePoint k x ↔ start k (spell x) = 0 := by
  have q := period_spell p
  refine (and_iff_right p.least).trans ⟨fun h => ?_, fun h i => ?_⟩
  · have e : word k (spell x) = necklace k (spell x) :=
      le_antisymm (not_lt.1 (h _)) (not_lt.1 (by simpa using q.not_lt_necklace 0))
    have := (q.fixed _).1 (q.eq_of_word_eq (q.shift _) e).symm
    exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 this) (start_spec p.pos _).1
  · have := q.not_lt_necklace i
    rwa [necklace, h, Nat.cast_zero, shift_zero] at this

theorem precedes_iff (p : Period x k) (p' : Period y k) :
    Precedes k x y ↔ necklace k (spell x) < necklace k (spell y) :=
  ⟨fun ⟨i, h⟩ => (not_lt.1 ((period_spell p).not_lt_necklace i)).trans_lt (h _),
    fun h => ⟨_, fun j => h.trans_le (not_lt.1 ((period_spell p').not_lt_necklace j))⟩⟩

/-- The point is σ^j of its base point, where j is minus the distance to it. -/
theorem finsum_turn (p : Period y k) :
    ∑ᶠ (j : Fin k) (_ : IsBasePoint k (shift (-(j : ℕ)) y)), ((j : ℕ) : ZMod k) = -start k (spell y) := by
  have : NeZero k := ⟨p.pos.ne'⟩
  have base (j : Fin k) : IsBasePoint k (shift (-(j : ℕ)) y) ↔ ((j : ℕ) : ZMod k) = -start k (spell y) := by
    rw [isBasePoint_iff (p.shift _)]
    refine ((period_spell p).start_shift_eq_zero (i := -(j : ℕ))).trans ?_
    push_cast
    exact ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
  classical
  rw [finsum_eq_single _ ⟨(-start k (spell y) : ZMod k).val, ZMod.val_lt _⟩]
  · rw [finsum_eq_if, ite_eq_left ((base _).2 (ZMod.natCast_zmod_val _))]
    exact ZMod.natCast_zmod_val _
  · intro j ne
    rw [finsum_eq_if, ite_eq_right]
    rw [base]
    intro e
    exact ne (Fin.ext ((ZMod.val_cast_of_lt j.2).symm.trans (congrArg ZMod.val e)))

/-! ## The number of a conjugacy, between two readings -/

section
variable {A : Mat n} {B : Mat m} {E : Type}

/-- The definitions count gyration in the opposite direction to the proofs. -/
theorem sgc_eq_neg_signGyration (h : edgeShift A → edgeShift B) (ψ : edgeShift A → ℤ → E) (inj : Function.Injective ψ)
    (P : ℕ → Finset (ℤ → E)) (f g : (ℤ → E) → ℤ → List ℕ)
    (mem : ∀ j z, z ∈ P j ↔ ∃ x, ψ x = z ∧ Period x.1 j) (period : ∀ j x, Period x.1 j → Period (h x).1 j)
    (hf : ∀ x, f (ψ x) = spell x.1) (hg : ∀ x, g (ψ x) = spell (h x).1) : sgc k h = -signGyration k P f g := by
  classical
  let T j := (bases j (P j) f).preimage ψ inj.injOn
  have memT {j x} : x ∈ T j ↔ Period x.1 j ∧ start j (spell x.1) = 0 := by
    simp only [T, mem_preimage, mem_bases, mem, inj.eq_iff, exists_eq_left, hf]
  have base {j} (hj : 0 < j) {x} : x ∈ T j ↔ IsBasePoint j x.1 :=
    memT.trans ⟨fun h => (isBasePoint_iff h.1).2 h.2, fun h => ⟨⟨hj, h.1⟩, (isBasePoint_iff ⟨hj, h.1⟩).1 h⟩⟩
  have sumT {M : Type} [AddCommMonoid M] (j) (t : (ℤ → E) → M) : ∑ z ∈ bases j (P j) f, t z = ∑ x ∈ T j, t (ψ x) :=
    (sum_preimage ψ _ _ t fun z hz out => (out (by
      obtain ⟨x, e, -⟩ := (mem j z).1 (mem_of_mem_bases hz); exact ⟨x, e⟩)).elim).symm
  rw [sgc, signGyration, neg_add]
  congr 1
  · rw [gyration, sumT, gyrationNumber, ← sum_neg_distrib]
    rcases k.eq_zero_or_pos with rfl | hk
    · rw [sum_eq_zero fun x hx => absurd (memT.1 hx).1.pos (lt_irrefl _)]
      simp [finsum_of_isEmpty]
    simp only [← base hk]
    rw [finsum_mem_finset_eq_sum]
    exact sum_congr rfl fun x hx => by rw [finsum_turn (period _ _ (memT.1 hx).1), hg]
  · have term (j) : reversals j h • halfTurns j k = -sign j (P j) f g (halfTurns j k) := by
      have count : sign j (P j) f g (halfTurns j k) = reversals j h • halfTurns j k := by
        rw [sign_eq, sumT]
        simp only [sumT, hf, hg]
        rw [← sum_product', ← sum_filter, sum_const, reversals, ← Nat.card_eq_finsetCard]
        congr 1
        refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
        rw [mem_filter, mem_product]
        rcases j.eq_zero_or_pos with rfl | hj
        · exact iff_of_false (fun h => lt_irrefl _ (memT.1 h.1.1).1.pos) fun ⟨_, _, ⟨i, h⟩, _⟩ => lt_irrefl _ (h 0)
        rw [and_assoc, ← base hj, ← base hj]
        refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
        have p1 := (memT.1 h1).1
        have p2 := (memT.1 h2).1
        rw [precedes_iff p1 p2, precedes_iff (period _ _ p2) (period _ _ p1)]
      rw [count, eq_neg_iff_add_eq_zero, ← smul_add, halfTurns_add_self, smul_zero]
    rw [← sum_neg_distrib]
    simp only [← term]
    have zero (j) (hj : k < 2 * j) : reversals j h • halfTurns j k = 0 := by rw [halfTurns_eq_zero hj, smul_zero]
    rcases k.eq_zero_or_pos with rfl | hk
    · simp [halfTurns]
    rw [← sum_subset (s₁ := range k ∩ range (k / 2 + 1)) inter_subset_left,
      ← sum_subset (s₁ := range k ∩ range (k / 2 + 1)) inter_subset_right]
    all_goals
      intro j hj out
      simp only [mem_inter, mem_range] at hj out
      exact zero j (by omega)

end

/-! ## The number of a step -/

namespace Regrouping
variable {R : Matrix (Fin n) (Fin m) ℕ} {S : Matrix (Fin m) (Fin n) ℕ}

def arcEdge (a : Arc R) : Edge ℕ := ⟨a.1, a.2.1, a.2.2⟩

theorem arcEdge_injective : Function.Injective (arcEdge (R := R)) := by
  rintro ⟨i, j, n, hn⟩ ⟨i', j', n', hn'⟩ h
  obtain ⟨h1, h2, rfl⟩ := Edge.mk.inj h
  obtain rfl := Fin.ext h1
  obtain rfl := Fin.ext h2
  rfl

theorem mem_graph_iff {e : Edge ℕ} : e ∈ graph (number _) (number _) R ↔ ∃ a : Arc R, arcEdge a = e := by
  simp only [mem_graph, number_fin]
  exact ⟨fun ⟨i, j, hi, hj, h⟩ => ⟨⟨i, j, _, h⟩, Edge.ext hi.symm hj.symm rfl⟩,
    fun ⟨a, h⟩ => h ▸ ⟨_, _, rfl, rfl, a.2.2.2⟩⟩

def Halves.edge (p : Halves R S) : Edge ℕ × Edge ℕ := (arcEdge p.fst, arcEdge p.snd)

theorem Halves.edge_injective : Function.Injective (Halves.edge (R := R) (S := S)) := fun _ _ h =>
  Halves.ext (arcEdge_injective (congrArg Prod.fst h)) (arcEdge_injective (congrArg Prod.snd h))

/-- The graph RS, as the proofs see it. -/
noncomputable abbrev pairs (R : Matrix (Fin n) (Fin m) ℕ) (S : Matrix (Fin m) (Fin n) ℕ) : Finset (Edge ℕ × Edge ℕ) :=
  concat (graph (number _) (number _) R) (graph (number _) (number _) S)

theorem mem_pairs {e : Edge ℕ × Edge ℕ} : e ∈ pairs R S ↔ ∃ p : Halves R S, p.edge = e := by
  simp only [mem_concat, mem_graph_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨e, e'⟩ := e
    rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩, meet⟩
    exact ⟨⟨a, b, Fin.ext meet⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, congrArg Fin.val p.meet⟩

variable (f : Cut R S) (g : Cut S R)

/-- A point of X_RS, with each edge cut in two. -/
def Cut.path (x : edgeShift (R * S)) : ℤ → Edge ℕ × Edge ℕ := fun i => (f.join.symm (arcAt x i)).edge

/-- The number that the edge has in RS. -/
noncomputable def Cut.naming : Edge ℕ × Edge ℕ → ℕ := Function.extend Halves.edge (fun p => (f.join p).2.2) 0

theorem Cut.label_edge (p : Halves R S) :
    label f.naming p.edge = [((f.join p).1 : ℕ), (f.join p).2.1, (f.join p).2.2] := by
  rw [label, Cut.naming, Halves.edge_injective.extend_apply]
  exact congrArg₂ (fun u v : Fin n => [(u : ℕ), v, (f.join p).2.2]) (f.src p).symm (f.tgt p).symm

theorem Cut.injOn_label : Set.InjOn (label f.naming) (pairs R S) := fun e he e' he' h => by
  obtain ⟨p, rfl⟩ := mem_pairs.1 he
  obtain ⟨p', rfl⟩ := mem_pairs.1 he'
  simp only [f.label_edge, List.cons.injEq] at h
  exact congrArg _ (f.join.injective (arcEdge_injective (Edge.ext h.1 h.2.1 h.2.2.1)))

theorem Cut.reading_path (x : edgeShift (R * S)) : reading f.naming (f.path x) = spell x.1 := funext fun i => by
  rw [reading, Cut.path, f.label_edge, Equiv.apply_symm_apply]; rfl

theorem Cut.path_injective : Function.Injective f.path := fun x y h =>
  Subtype.ext (spell_injective (by rw [← f.reading_path, h, f.reading_path]))

theorem Cut.period_path {x : edgeShift (R * S)} {j : ℕ} : Period (f.path x) j ↔ Period x.1 j :=
  period_congr fun i => (f.path_injective.eq_iff (a := shiftBy _ i x)).trans Subtype.ext_iff

theorem Cut.mem_cycles (j : ℕ) (z) : z ∈ cycles (pairs R S) j ↔ ∃ x, f.path x = z ∧ Period x.1 j := by
  rw [SignGyration.mem_cycles]
  refine ⟨fun ⟨path, period⟩ => ?_, ?_⟩
  · choose p hp using fun s => mem_pairs.1 (path s).1
    have meet (i) : (f.join (p i)).2.1 = (f.join (p (i + 1))).1 := by
      have := (path i).2
      rw [← hp, ← hp] at this
      rw [f.tgt, f.src]
      exact Fin.ext this
    have e : f.path (ofArcs _ meet) = z := funext fun i => by simp [Cut.path, hp]
    exact ⟨_, e, f.period_path.1 (e ▸ period)⟩
  · rintro ⟨x, rfl, period⟩
    refine ⟨fun s => ⟨mem_pairs.2 ⟨_, rfl⟩, ?_⟩, f.period_path.2 period⟩
    exact congrArg Fin.val ((f.second_tgt x s).trans ((x.2 s).2.trans (f.first_src x (s + 1)).symm))

theorem path_regroup (x : edgeShift (R * S)) : g.path (regroup f g 0 x) = SignGyration.regroup (f.path x) :=
  funext fun i => Prod.ext (congrArg arcEdge ((first_regroup f g 0 x i).trans (by rw [add_zero]; rfl)))
    (congrArg arcEdge ((second_regroup f g 0 x i).trans (by rw [add_zero]; rfl)))

/-- **The number of the conjugacy of a step**, however its edges are cut. -/
theorem sgc_regroup : sgc k (regroup f g 0) = -natClass k (number _) (number _) R S := by
  have recodes := recodes_regroup (graph (number _) (number _) R) (graph (number _) (number _) S)
  have reads (j) : Reads j (cycles (pairs R S) j) (reading g.naming ∘ SignGyration.regroup) :=
    reads_cycles (f := reading g.naming ∘ SignGyration.regroup)
      (fun i x => congrArg (reading g.naming) (recodes.map_shift i x))
      (fun _ hx _ hy e => recodes.bij.injOn hx hy (funext fun s =>
        g.injOn_label (recodes.bij.mapsTo hx s).1 (recodes.bij.mapsTo hy s).1 (congrFun e s))) j
  rw [sgc_eq_neg_signGyration _ f.path f.path_injective (cycles (pairs R S)) (reading f.naming)
      (reading g.naming ∘ SignGyration.regroup) f.mem_cycles ?_ f.reading_path
      (fun x => by rw [Function.comp, ← path_regroup f g, g.reading_path]),
    ← signGyration_add (reads_reading f.injOn_label) (reads_reading label_injective.injOn) reads,
    signGyration_renaming f.injOn_label label_injective.injOn,
    ← signGyration_add (reads_reading label_injective.injOn) recodes.reads reads,
    signGyration_bijOn (f := reading name ∘ SignGyration.regroup) (g := reading g.naming ∘ SignGyration.regroup)
      (f' := reading name) (g' := reading g.naming) SignGyration.regroup (fun j _ => recodes.bijOn_cycles j)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl),
    signGyration_renaming label_injective.injOn g.injOn_label, zero_add, add_zero]
  · rfl
  · intro j x period
    have := (recodes.bijOn_cycles j).mapsTo ((f.mem_cycles j _).2 ⟨x, rfl, period⟩)
    rw [← path_regroup f g] at this
    exact g.period_path.1 (SignGyration.mem_cycles.1 this).2

/-! ## Numberings and cuts -/

/-- The cut `f` numbers the edges by the rule `ν`. -/
def Cut.Follows (ν : Fin n → Fin n → Fin m × ℕ × ℕ → ℕ) : Prop :=
  ∀ p, ((f.join p).2.2 : ℕ) = ν p.fst.1 p.snd.2.1 (p.fst.2.1, p.fst.2.2, p.snd.2.2)

theorem exists_cut_follows {ν} (h : Numbers R S ν) : ∃ f : Cut R S, f.Follows ν := by
  have mem (p : Halves R S) : (p.fst.2.2 : ℕ) < R p.fst.1 p.fst.2.1 ∧ (p.snd.2.2 : ℕ) < S p.fst.2.1 p.snd.2.1 :=
    ⟨p.fst.2.2.2, p.snd.2.2.2.trans_eq (congrArg (S · p.snd.2.1) p.meet.symm)⟩
  refine ⟨⟨.ofBijective (fun p => ⟨p.fst.1, p.snd.2.1, _,
    (h _ _).mapsTo (x := (p.fst.2.1, p.fst.2.2, p.snd.2.2)) (mem p)⟩) ⟨?_, ?_⟩, fun _ => rfl, fun _ => rfl⟩,
    fun _ => rfl⟩
  · rintro ⟨⟨u, v, r, hr⟩, ⟨_, w, s, hs⟩, meet⟩ ⟨⟨u', v', r', hr'⟩, ⟨_, w', s', hs'⟩, meet'⟩ e
    cases meet
    cases meet'
    obtain ⟨rfl, rfl, e⟩ := Edge.mk.inj (congrArg Arc.toEdge e)
    cases (h u w).injOn (x₁ := (v, r, s)) ⟨hr, hs⟩ (x₂ := (v', r', s')) ⟨hr', hs'⟩ e
    rfl
  · rintro ⟨u, w, a, ha⟩
    obtain ⟨⟨v, r, s⟩, ⟨hr, hs⟩, rfl⟩ := (h u w).surjOn ha
    exact ⟨⟨⟨u, v, r, hr⟩, ⟨v, w, s, hs⟩, rfl⟩, rfl⟩

theorem exists_numbers (R : Matrix (Fin n) (Fin m) ℕ) (S : Matrix (Fin m) (Fin n) ℕ) : ∃ ν, Numbers R S ν := by
  suffices ∀ u w, ∃ ν : Fin m × ℕ × ℕ → ℕ,
      Set.BijOn ν {e | e.2.1 < R u e.1 ∧ e.2.2 < S e.1 w} (Set.Iio ((R * S) u w)) from
    let ⟨ν, h⟩ := Classical.skolem.1 fun u => Classical.skolem.1 (this u); ⟨ν, h⟩
  intro u w
  let e : (Σ v, Fin (R u v) × Fin (S v w)) ≃ Fin ((R * S) u w) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [Matrix.mul_apply])
  refine ⟨fun x => if h : x.2.1 < R u x.1 ∧ x.2.2 < S x.1 w then e ⟨x.1, ⟨_, h.1⟩, ⟨_, h.2⟩⟩ else 0, ?_, ?_, ?_⟩
  · intro x hx
    simp only [dite_eq_left (show _ ∧ _ from hx)]
    exact (e _).2
  · rintro ⟨v, r, s⟩ hx ⟨v', r', s'⟩ hy same
    simp only [dite_eq_left (show _ ∧ _ from hx), dite_eq_left (show _ ∧ _ from hy)] at same
    exact congrArg (fun z : Σ v, Fin (R u v) × Fin (S v w) => (z.1, z.2.1.1, z.2.2.1)) (e.injective (Fin.ext same))
  · intro a ha
    obtain ⟨⟨v, r, s⟩, he⟩ := e.surjective ⟨a, ha⟩
    exact ⟨(v, r, s), ⟨r.2, s.2⟩, (dite_eq_left ⟨r.2, s.2⟩).trans (congrArg Fin.val he)⟩

variable {f g} {ν : Fin n → Fin n → Fin m × ℕ × ℕ → ℕ} {ν' : Fin m → Fin m → Fin n × ℕ × ℕ → ℕ}

/-- The halves of the edges of a point are the data in the definition of a step conjugacy. -/
theorem Cut.Follows.halves (hf : f.Follows ν) (x : edgeShift (R * S)) (i : ℤ) :
    ((f.first x i).2.2 : ℕ) < R (x.1 i).src (f.first x i).2.1 ∧
      ((f.second x i).2.2 : ℕ) < S (f.first x i).2.1 (x.1 i).tgt ∧
      (x.1 i).num = ν (x.1 i).src (x.1 i).tgt ((f.first x i).2.1, (f.first x i).2.2, (f.second x i).2.2) := by
  rw [← f.first_src, ← f.second_tgt]
  refine ⟨(f.first x i).2.2.2, ?_, ?_⟩
  · rw [show (f.first x i).2.1 = (f.second x i).1 from Halves.meet _]
    exact (f.second x i).2.2.2
  · have := hf (f.join.symm (arcAt x i))
    rwa [Equiv.apply_symm_apply] at this

theorem Cut.Follows.regroup_apply (hg : g.Follows ν') (x : edgeShift (R * S)) (i : ℤ) : (regroup f g 0 x).1 i =
    ⟨(f.first x i).2.1, (f.first x (i + 1)).2.1, ν' (f.first x i).2.1 (f.first x (i + 1)).2.1
      ((x.1 i).tgt, (f.second x i).2.2, (f.first x (i + 1)).2.2)⟩ := by
  have meet : (f.first x i).2.1 = (f.second x i).1 := Halves.meet _
  have joined : arcAt (regroup f g 0 x) i = g.join ⟨f.second x i, f.first x (i + 1),
      by rw [f.second_tgt, f.first_src, (x.2 _).2]⟩ := g.arcAt_eq.2 (by simp)
  rw [meet, ← f.second_tgt]
  exact (congrArg Arc.toEdge joined).trans (Edge.ext (g.src _) (g.tgt _) (hg _))

end Regrouping
open Regrouping
variable {R : Matrix (Fin n) (Fin m) ℕ} {S : Matrix (Fin m) (Fin n) ℕ} {h : edgeShift (R * S) → edgeShift (S * R)}

theorem IsStepConjugacy.eq_regroup : IsStepConjugacy R S h → ∃ f g, h = regroup f g 0 := by
  rintro ⟨ν, ν', hν, hν', rule⟩
  obtain ⟨f, hf⟩ := exists_cut_follows hν
  obtain ⟨g, hg⟩ := exists_cut_follows hν'
  exact ⟨f, g, funext fun x => Subtype.ext (funext fun i =>
    (rule x _ _ _ (hf.halves x) i).trans (hg.regroup_apply x i).symm)⟩

theorem exists_isStepConjugacy (R : Matrix (Fin n) (Fin m) ℕ) (S : Matrix (Fin m) (Fin n) ℕ) :
    ∃ h, IsStepConjugacy R S h := by
  obtain ⟨ν, hν⟩ := exists_numbers R S
  obtain ⟨ν', hν'⟩ := exists_numbers S R
  obtain ⟨f, hf⟩ := exists_cut_follows hν
  obtain ⟨g, hg⟩ := exists_cut_follows hν'
  refine ⟨regroup f g 0, ν, ν', hν, hν', fun x v r s data i => ?_⟩
  have same (i) : ((f.first x i).2.1, ((f.first x i).2.2 : ℕ), ((f.second x i).2.2 : ℕ)) = (v i, r i, s i) :=
    (hν _ _).injOn ⟨(hf.halves x i).1, (hf.halves x i).2.1⟩ ⟨(data i).1, (data i).2.1⟩
      ((hf.halves x i).2.2.symm.trans (data i).2.2)
  simp only [Prod.mk.injEq] at same
  rw [hg.regroup_apply, (same i).2.2, (same (i + 1)).2.1, (same i).1, (same (i + 1)).1]

/-- A step conjugacy is a conjugacy, and it induces v ↦ vR. -/
theorem IsStepConjugacy.induces (step : IsStepConjugacy R S h) {φ : ModuleIso (R * S) (S * R)}
    (hφ : ∀ i, φ (generator _ 0 i) = ∑ j, R i j • generator _ 0 j) :
    ∃ e : edgeShift (R * S) ≃ edgeShift (S * R), ⇑e = h ∧ IsConjugacy e ∧ Induces h φ := by
  obtain ⟨f, g, rfl⟩ := step.eq_regroup
  have matrix : HasMatrix φ (toInt R) 0 :=
    hasMatrix_of_generators φ.toLinearMap fun i => (hφ i).trans (by simp [atLevel_eq_sum])
  refine ⟨conjugacy f g, rfl, isConjugacy f g, (induces_iff (h := conjugacy f g)).2 fun x s => ⟨s, ?_⟩⟩
  simpa only [rayClass, matrix.generator, atLevel_eq_sum, toInt_apply, natCast_zsmul, add_zero]
    using isBeamAt_image f g x s

theorem IsStepNumber.eq {R : IntMat n m} {S : IntMat m n} {c : ZMod k} :
    IsStepNumber k R S c → c = -residue (R * S) (S * R) R k := by
  rintro ⟨R', S', _, hR, hS, step, rfl⟩
  obtain ⟨f, g, rfl⟩ := step.eq_regroup
  rw [sgc_regroup, residue_step, stepClass_congr_factorial _ _ (R' := toInt R') (S' := toInt S') hR hS, stepClass_toInt]

/-- **Formula (11.2).** -/
theorem IsStepNumber.eq_two {R : IntMat n m} {S : IntMat m n} {c : ZMod 2} (h : IsStepNumber 2 R S c) :
    c = ((∑ i, ∑ j, ∑ k, ∑ l, (if i < j ∧ l < k then R i k * S k i * R j l * S l j else 0) +
      ∑ i, ∑ j, ∑ k, ∑ l, (if i < j ∧ l ≤ k then R i k * S k j * R j l * S l i else 0) +
      ∑ i, ∑ k, R i k * (R i k - 1) / 2 * S k i ^ 2 : ℤ) : ZMod 2) := by
  rw [h.eq, residue_step, stepClass_two, ZMod.neg_eq_self_mod_two]

theorem exists_isStepNumber (hk : 0 < k) (R : IntMat n m) (S : IntMat m n) : ∃ c, IsStepNumber k R S c := by
  have reduce (a : ℤ) : a ≡ (a % (k * k.factorial : ℕ)).toNat [ZMOD (k * k.factorial : ℕ)] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 (Nat.mul_pos hk k.factorial_pos).ne'))]
    exact (Int.mod_modEq ..).symm
  obtain ⟨h, step⟩ := exists_isStepConjugacy (R.map fun a => (a % (k * k.factorial : ℕ)).toNat)
    (S.map fun a => (a % (k * k.factorial : ℕ)).toNat)
  exact ⟨_, _, _, h, fun _ _ => reduce _, fun _ _ => reduce _, step, rfl⟩

end ShiftConjugacy
