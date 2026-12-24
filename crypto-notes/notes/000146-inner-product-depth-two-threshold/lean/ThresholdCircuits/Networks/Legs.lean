import ThresholdCircuits.Networks.Wires

/-!
# Moving legs, dropping loops, and tensors of low rank

These are the remaining ways in which the proof redraws a network.
-/

namespace ThresholdCircuits

open Finset

variable {ι α V : Type} {c : Cost} {S : Finset V} {loc : ι → V} {y y' : Load V} {T : (ι → Bool) → ℤ}

theorem Within.add (h : Within y S) (h' : Within y' S) : Within (y + y') S :=
  fun e he => (Multiset.mem_add.1 he).elim (h e) (h' e)

theorem Within.sum (I : Finset α) {y : α → Load V} (h : ∀ a, Within (y a) S) : Within (∑ a ∈ I, y a) S :=
  fun e he => let ⟨a, _, ha⟩ := Multiset.mem_sum.1 he; h a e ha

theorem Within.nsmul (h : Within y S) (N : ℕ) : Within (N • y) S := fun e he => h e (Multiset.mem_of_mem_nsmul he)

theorem Within.of_le (h : Within y S) (le : y' ≤ y) : Within y' S := fun e he => h e (Multiset.mem_of_le le he)

theorem Within.endLoc_mem {W : Type} [Fintype W] {ends : W → V × V} (h : Within (loadOf ends) S) :
    ∀ e, endLoc ends e ∈ S
  | .inl w => (h _ (mem_loadOf.2 ⟨w, rfl⟩)).1
  | .inr w => (h _ (mem_loadOf.2 ⟨w, rfl⟩)).2

theorem exists_within (S : Finset V) (y : Load V) : ∃ S', S ⊆ S' ∧ Within y S' := by
  classical
  refine ⟨S ∪ ((y.map Prod.fst).toFinset ∪ (y.map Prod.snd).toFinset), subset_union_left, fun e he => ?_⟩
  simp only [mem_union, Multiset.mem_toFinset, Multiset.mem_map_of_mem _ he, true_or, or_true, and_self]

/-- Finitely many costs have a common bound. -/
theorem Cost.exists_bound [Fintype α] (c : α → Cost) : ∃ c', ∀ a, c a ≤ c' :=
  ⟨⟨univ.sup fun a => (c a).height, univ.sup fun a => (c a).size, univ.sup fun a => (c a).degree⟩, fun a =>
    ⟨le_sup (f := fun a => (c a).height) (mem_univ a), le_sup (f := fun a => (c a).size) (mem_univ a),
      le_sup (f := fun a => (c a).degree) (mem_univ a)⟩⟩

namespace Net

theorem zero (hS : S.Nonempty) (hs : 1 ≤ c.size) (hm : 1 ≤ c.degree) : Net S loc y c fun _ => 0 :=
  let ⟨_, hp⟩ := hS
  (single hp ⟨fun _ => by rw [abs_zero]; positivity, .const 0⟩ fun _ _ _ => rfl).mono subset_rfl
    (Multiset.zero_le _) le_rfl

/-- A product of networks of different heights. -/
theorem prod_heights (I : Finset α) {y : α → Load V} {T : α → (ι → Bool) → ℤ} {H : α → ℕ} {s m : ℕ}
    (h : ∀ a, Net S loc (y a) ⟨H a, s, m⟩ (T a)) :
    Net S loc (∑ a ∈ I, y a) ⟨∑ a ∈ I, H a, #I * s + 1, #I * m + 1⟩ fun x => ∏ a ∈ I, T a x := by
  induction I using Finset.cons_induction with
  | empty => simpa using one
  | cons a I ha ih =>
    refine (((h a).mul ih).mono subset_rfl (sum_cons _).ge ?_).congr fun _ => prod_cons _
    simp only [Cost.le_def, Cost.add_height, Cost.add_size, Cost.add_degree, card_cons, sum_cons, add_one_mul]
    omega

/-- The legs can be led to other points along new wires. -/
theorem move_legs [Fintype ι] {loc' : ι → V} (h : Net S loc' y c T) (hS : ∀ i, loc i ∈ S) (hS' : ∀ i, loc' i ∈ S) :
    Net S loc (loadOf (fun i => (loc i, loc' i)) + y) (c + .bits (7 * Fintype.card ι + 1)) T := by
  classical
  refine (((wires (S := S) (loc := Sum.elim loc loc') .inl .inr hS hS').contract h hS').mono subset_rfl le_rfl ?_).congr
    fun x => ?_
  · simp only [Cost.le_def, Cost.add_height, Cost.add_size, Cost.add_degree, Cost.times, Cost.bits]
    omega
  · rw [Fintype.sum_eq_single x fun z hz => by rw [ite_eq_right <| by exact fun h => hz (funext h).symm, zero_mul],
      ite_eq_left <| by exact fun _ => rfl, one_mul]

/-- A wire from a node to itself can be summed inside the node. -/
theorem drop_loops [DecidableEq V] (h : Net S loc y c T) (hS : Within y S) :
    Net S loc (y.filter fun e => e.1 ≠ e.2) (c + .bits (6 * y.card + 2)) T := by
  classical
  obtain ⟨W, _, ends, e⟩ := exists_loadOf (y.filter fun e => e.1 = e.2)
  have split : loadOf ends + y.filter (fun e => e.1 ≠ e.2) = y := e ▸ Multiset.filter_add_not _ y
  have loop (w : W) := Multiset.mem_filter.1 (e ▸ mem_loadOf.2 ⟨w, rfl⟩ : ends w ∈ y.filter fun e => e.1 = e.2)
  obtain ⟨F, hF, eT⟩ := (h.mono subset_rfl split.ge le_rfl).cut (split.symm ▸ hS)
  have inside : Net S (endLoc ends) 0 _ (wireTensor W) :=
    (of_factors (.prod univ fun w => .single (hS _ (loop w).1).1 (.eq (.inl w) (.inr w)) fun x x' h => by
      simp only [h (.inl w) rfl, h (.inr w) (loop w).2.symm])).congr fun x => by
        rw [wireTensor, Fintype.prod_boole]
  refine ((hF.contract inside (Sum.rec (fun w => (hS _ (loop w).1).1) fun w => (hS _ (loop w).1).2)).mono subset_rfl
    (add_zero _).le ?_).congr eT
  have := congrArg Multiset.card split
  rw [Multiset.card_add, card_loadOf] at this
  simp only [Cost.le_def, Cost.add_height, Cost.add_size, Cost.add_degree, Cost.times, Cost.bits, card_univ,
    Fintype.card_sum]
  omega

/-- A tensor of rank at most `2 ^ r` between two points needs only `r` wires. -/
theorem of_rank [Fintype ι] [DecidableEq V] {p q : V} {r : ℕ} (f g : Fin (2 ^ r) → (ι → Bool) → ℤ)
    (hf : ∀ i, DependsOn (f i) {j | loc j = p}) (hg : ∀ i, DependsOn (g i) {j | loc j = q}) :
    ∃ c, Net {p, q} loc (r • {(p, q)}) c fun x => ∑ i, f i x * g i x := by
  choose cf af using fun i => Affordable.exists_cost (f i)
  choose cg ag using fun i => Affordable.exists_cost (g i)
  obtain ⟨c, hc⟩ := Cost.exists_bound fun i => cf i + cg i
  have term (i) : Net {p, q} loc 0 c fun x => f i x * g i x :=
    ((single (by simp) (af i) (hf i)).mul (single (by simp) (ag i) (hg i))).mono subset_rfl le_rfl (hc i)
  exact ⟨_, (sum_index (ℓ := r) (τ := {(p, q)}) term (by simp) (by simp [Within]) (by simp [Within])
    (by simp +contextual [Connects]) (by simp) le_rfl).mono subset_rfl (zero_add _).le le_rfl⟩

end Net

end ThresholdCircuits
