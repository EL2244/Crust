import Vrf.Vole.Proof.Quantum.CipherTris
import Vrf.Vole.Proof.Quantum.Law
/-! # All slots, and the chance that a pair of the cipher is touched -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Function Plant Fintype
open scoped ENNReal
attribute [-instance] instDecidableEqSum instDecidableEqProd
namespace CipherTree
/-- The chain of challenges and its ending. -/
class Way (F : CipherTree) where
  (ζ : Ending F.X) (C : F.X.Chain F.R) (d : C.D → F.z.D) (n : C.counters = F.z.counters)
  (I : F.z.Salt → C.D → Prop) (J : F.z.Salt → F.Pts → Prop) (chain : ChainOk (S := F.S) C d n I J ζ) (plain : C.Plain)
  (wide : Injective F.G.lift → ∀ c, ζ.takes c → F.S.Wide c)
@[reducible] def kit (F : CipherTree) [w : F.Way] : Kit (S := F.S) F.R F.X w.ζ :=
  ⟨F.trees, .refl _, w.C, F.sa, F.co, w.d, w.n, F.paths, fun _ _ _ _ => [], ⟨fun _ _ => none, fun _ _ _ => none⟩, w.I, w.J, w.chain, w.plain, w.wide⟩
variable (F : CipherTree) (μ : ℕ)
abbrev Adr := F.P ⊕ F.Leaf
abbrev Shown := F.Adr ⊕ Fin F.G.τ × Fin F.nb
abbrev Coord := F.Adr ⊕ F.Shown
abbrev Seat := (F.A × F.B) × Fin μ
abbrev Place := F.Seat μ × F.Coord
abbrev Plan := Kit.Plan (S := F.S) F.X
variable [F.Way]
/-- The challenge that a plan gives. -/
def chal (P : F.Plan) : Option F.G.Chal := (F.kit.F.found P).map (·.2)
omit [F.Way] in
/-- The hidden nodes and leaves, each with a counter and the place of the output. -/
def arcs (c : F.G.Chal) : List (F.Adr × F.Slot × F.Coord) :=
  ((F.tree.1.arcs (Whole.hid c) ++ F.tree.2.arcs (Whole.hid c)).map fun x : F.P × Bool × F.Coord => (.inl x.1, .inl (x.1, x.2.1), x.2.2)) ++
  (Finset.univ.toList.map fun x : Fin F.G.τ × Fin F.nb => (.inr ⟨x.1, part c x.1⟩, .inr (⟨x.1, part c x.1⟩, x.2), .inr (.inr x)))
variable {μ}
omit [F.Way] in
def tri (k : F.Seat μ) (x : F.Adr × F.Slot × F.Coord) : Tri (F.Place μ) F.Seed F.A :=
  ⟨(k, .inl x.1), k.1.1, F.blk (k.1.2, F.ctr x.2.1), (k, x.2.2)⟩
def arcs' (P : F.Plan) := (F.chal P).elim [] F.arcs
def tris (pl : F.Seat μ → F.Plan) : List (Tri (F.Place μ) F.Seed F.A) :=
  Finset.univ.toList.flatMap fun k => (F.arcs' (pl k)).map (F.tri k)
variable {F}
omit [F.Way] in
theorem nodup_adrs : (F.tree.1.adrs ++ F.tree.2.adrs).Nodup := by
  have p : (F.tree.1.adrs ++ F.tree.2.adrs).Perm ((F.tree.1.nodes ++ F.tree.2.nodes).map .inl ++ (F.tree.1.leaves ++ F.tree.2.leaves).map .inr) := by
    refine ((Tr.adrs_perm _).append (Tr.adrs_perm _)).trans ?_
    simp only [List.map_append, List.append_assoc]
    exact .append_left _ (List.perm_append_comm_assoc ..)
  exact p.nodup_iff.2 (List.nodup_append.2 ⟨F.formed.2.2.map Sum.inl_injective, F.formed.1.map Sum.inr_injective, by simp⟩)
theorem arcs_pair (P : F.Plan) : (F.arcs' P).Pairwise (fun x y => y.2.2 ≠ x.2.2 ∧ y.2.2 ≠ .inl x.1 ∧ x.2.1 ≠ y.2.1) ∧
    ∀ x ∈ F.arcs' P, x.2.2 ≠ .inl x.1 ∧ Tr.spot x.2.2 ≠ some F.tree.1.addr ∧ Tr.spot x.2.2 ≠ some F.tree.2.addr := by
  unfold arcs'
  rcases F.chal P with _ | c
  · simp
  have n := nodup_adrs (F := F)
  have a := Tr.arcs_later (Y := Fin F.G.τ × Fin F.nb) (Whole.hid c) _ n.of_append_left
  have b := Tr.arcs_later (Y := Fin F.G.τ × Fin F.nb) (Whole.hid c) _ n.of_append_right
  have sp {x : F.P × Bool × F.Coord} (h : x ∈ F.tree.1.arcs (Whole.hid c) ++ F.tree.2.arcs (Whole.hid c)) : ∃ a, Tr.spot x.2.2 = some a :=
    (List.mem_append.1 h).elim (fun h => (Tr.mem_arcs _ h).2.2.imp fun _ h => h.2) fun h => (Tr.mem_arcs _ h).2.2.imp fun _ h => h.2
  simp only [Option.elim_some, arcs]
  refine ⟨List.pairwise_append.2 ⟨List.pairwise_map.2 ((List.pairwise_append.2 ⟨a.1, b.1, fun x hx y hy => Tr.later_apart _ n hx hy⟩).imp
    fun h => ⟨fun e => h.1 (congrArg _ e), fun e => h.2.1 (congrArg Tr.spot e), fun e => h.2.2 (Sum.inl.inj e)⟩),
    List.pairwise_map.2 ((Finset.nodup_toList _).imp fun h => ⟨fun e => h (by cases e; rfl), nofun, fun e => h (by
      simp only [Sum.inr.injEq, Prod.mk.injEq, Sigma.mk.injEq] at e; exact Prod.ext e.1.1 e.2)⟩), fun x hx y hy => ?_⟩,
    fun x hx => ?_⟩
  · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx; obtain ⟨y, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨_, e⟩ := sp hx'
    exact ⟨fun c => (by rw [← show _ = x.2.2 from c] at e; cases e), nofun, nofun⟩
  · rcases List.mem_append.1 hx with h' | h' <;> obtain ⟨x, h, rfl⟩ := List.mem_map.1 h'
    · exact ⟨fun e => (List.mem_append.1 h).elim (a.2 x) (b.2 x) (congrArg Tr.spot e), Tr.root_new _ n h⟩
    · exact ⟨nofun, nofun, nofun⟩
theorem chal_short {P : F.Plan} {c} (h : F.chal P = some c) : Whole.size (F := F.toWhole) c ≤ F.cap := by
  obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 h
  exact (Kit.found_ok (κ := F.kit) (i := y.1) e).2
theorem length_arcs (P : F.Plan) : (F.arcs' P).length ≤ F.h := by
  unfold arcs'
  rcases e : F.chal P with _ | c
  · simp
  · have := F.few c (chal_short e)
    simp only [Option.elim_some, arcs, List.length_append, List.length_map, Tr.length_arcs, Finset.length_toList, Finset.card_univ,
      card_prod, card_fin]
    nlinarith
theorem mem_tris {pl : F.Seat μ → F.Plan} {t} : t ∈ F.tris pl ↔ ∃ k, ∃ x ∈ F.arcs' (pl k), F.tri k x = t := by simp [tris]
theorem tris_ord (pl : F.Seat μ → F.Plan) : (F.tris pl).Pairwise (fun s t => t.oi ≠ s.oi ∧ t.oi ≠ s.ki) ∧ ∀ t ∈ F.tris pl, t.oi ≠ t.ki := by
  refine ⟨List.pairwise_flatMap.2 ⟨fun k _ => List.pairwise_map.2 ((arcs_pair _).1.imp fun h =>
    ⟨fun e => h.1 (Prod.mk.inj e).2, fun e => h.2.1 (Prod.mk.inj e).2⟩), (Finset.nodup_toList _).imp fun h s hs t ht => ?_⟩, fun t h => ?_⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hs; obtain ⟨_, -, rfl⟩ := List.mem_map.1 ht
    exact ⟨fun e => h (Prod.mk.inj e).1.symm, fun e => h (Prod.mk.inj e).1.symm⟩
  · obtain ⟨k, x, hx, rfl⟩ := mem_tris.1 h
    exact fun e => ((arcs_pair _).2 x hx).1 (Prod.mk.inj e).2

/-! ## Hits on a table of which some places are fixed -/
section Hits
variable {I M : Type} [Fintype I] [Fintype M] [Nonempty M] (f : I → Option M)
def atop' (ω : I → M) : I → M := fun i => (f i).getD (ω i)
theorem hit_one {i} (h : f i = none) (g : (I → M) → M) (hg : ∀ ω y, g (update ω i y) = g ω) :
    mean (unif (I → M)) (fun ω => ind (atop' f ω i = g (atop' f ω))) ≤ (card M : ℝ≥0∞)⁻¹ := by
  rw [mean_unif_update i]
  refine mean_le _ fun ω _ => ?_
  have this (y) : atop' f (update ω i y) = update (atop' f ω) i y := funext fun j => by
    by_cases e : j = i
    · subst e; simp [atop', h]
    · simp [atop', update_of_ne e]
  simp only [this, hg, update_self, mean_ind_eq, unif_apply, le_refl]
theorem hit_two {i j} (hi : f i = none) (hj : f j = none) (n : i ≠ j) (g g' : (I → M) → M) (hg : ∀ ω y, g (update ω i y) = g ω)
    (hg' : ∀ ω y, g' (update ω i y) = g' ω) (hg'' : ∀ ω y, g' (update ω j y) = g' ω) :
    mean (unif (I → M)) (fun ω => ind (atop' f ω i = g (atop' f ω) ∧ atop' f ω j = g' (atop' f ω))) ≤ (card M : ℝ≥0∞)⁻¹ * (card M : ℝ≥0∞)⁻¹ := by
  refine le_trans ?_ (mul_le_mul_left (hit_one f hj g' hg'') _)
  rw [mean_unif_update i, ← mean_mul_const]
  refine mean_mono _ fun ω _ => ?_
  have this (y) : atop' f (update ω i y) = update (atop' f ω) i y := funext fun j => by
    by_cases e : j = i
    · subst e; simp [atop', hi]
    · simp [atop', update_of_ne e]
  simp only [this, hg, hg', update_self, update_of_ne n.symm, ind_and, mean_mul_const, mean_ind_eq, unif_apply, mul_comm, le_refl]
theorem mean_list_le {α β : Type} (p : PMF α) (l : List β) (E : β → α → Prop) (b : β → ℝ≥0∞) (h : ∀ x ∈ l, mean p (fun a => ind (E x a)) ≤ b x) :
    mean p (fun a => ind (∃ x ∈ l, E x a)) ≤ (l.map b).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
    exact (mean_ind_or_le ..).trans (add_le_add (h x List.mem_cons_self) (ih fun y m => h y (List.mem_cons_of_mem _ m)))
theorem sum_ind_le {β : Type} (l : List β) (p : β → Prop) [DecidablePred p] (c : ℝ≥0∞) : (l.map fun x => ind (p x) * c).sum = l.countP (p ·) * c := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases e : p x <;> simp [e, ih, List.countP_cons, add_mul, add_comm]
theorem count_one {β γ : Type} (g : β → γ) {l : List β} (h : l.Pairwise fun x y => g x ≠ g y) (y) [DecidablePred (g · = y)] :
    l.countP (g · = y) ≤ 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a, b⟩ := List.pairwise_cons.1 h
    by_cases e : g x = y
    · rw [List.countP_cons_of_pos (by simpa using e), List.countP_eq_zero.2 fun z m c => a z m (e.trans (of_decide_eq_true c).symm)]
    · rw [List.countP_cons_of_neg (by simpa using e)]; exact ih b
end Hits
theorem count_tris (pl : F.Seat μ → F.Plan) (p : Tri (F.Place μ) F.Seed F.A → Bool) :
    (F.tris pl).countP p = ∑ k, (F.arcs' (pl k)).countP fun x => p (F.tri k x) := by
  simp only [tris, List.countP_flatMap, List.countP_map, comp_def, Finset.sum_map_toList]
theorem count_block (pl : F.Seat μ → F.Plan) (a z) : (F.tris pl).countP (fun t => t.a = a ∧ t.z = z) ≤ μ := by
  rw [count_tris]
  by_cases e : ∃ b y, F.blk (b, F.ctr y) = z
  · obtain ⟨b, y, rfl⟩ := e
    refine (Finset.sum_le_sum (g := fun k => if k.1 = (a, b) then 1 else 0) fun k _ => ?_).trans
      (by rw [sum_prod_type, Finset.sum_eq_single (a, b) (fun _ _ n => by simp [n]) (by simp)]; simp)
    split
    · refine le_trans (List.countP_mono_left (q := fun x => x.2.1 = y) fun x _ h => ?_) ?_
      · exact decide_eq_true (F.ctr.injective (Prod.mk.inj (F.blk.injective (of_decide_eq_true h).2)).2)
      · exact count_one (·.2.1) ((arcs_pair _).1.imp fun h => h.2.2) y
    · next n =>
      refine (List.countP_eq_zero.2 fun x _ h => n ?_).le
      have := of_decide_eq_true h
      exact Prod.ext this.1 (Prod.mk.inj (F.blk.injective this.2)).1
  · exact (Finset.sum_eq_zero fun k _ => List.countP_eq_zero.2 fun x _ h => e ⟨_, _, (of_decide_eq_true h).2⟩).trans_le zero_le
theorem count_key (pl : F.Seat μ → F.Plan) (a) : (F.tris pl).countP (fun t => t.a = a) ≤ F.h * μ * card F.B := by
  rw [count_tris]
  refine (Finset.sum_le_sum (g := fun k => if k.1.1 = a then F.h else 0) fun k _ => ?_).trans (by
    rw [sum_prod_type, sum_prod_type, Finset.sum_eq_single a (fun _ _ n => by simp [n]) (by simp)]; simp; ring_nf; rfl)
  split
  · exact List.countP_le_length.trans (length_arcs _)
  · next n => exact (List.countP_eq_zero.2 fun x _ h => n (of_decide_eq_true h)).le
variable [Fintype F.P] (f : F.Place μ → Option F.Seed) (hf : ∀ k a, f (k, .inl a) = none)
/-- Some triple has this key, and this block or this output. -/
def Touched (pl : F.Seat μ → F.Plan) (ω : F.Place μ → F.Seed) (k : F.Seed × F.A) (z y : F.Seed) : Prop :=
  ∃ t ∈ F.tris pl, k = (t.at ω).1 ∧ (z = t.z ∨ y = ω t.oi)
omit [F.Way] in
theorem load_eq : ENNReal.ofReal (F.load μ) = μ * (card F.Seed : ℝ≥0∞)⁻¹ + μ * (card F.Seed : ℝ≥0∞)⁻¹ +
    (F.h * μ * card F.B : ℕ) * ((card F.Seed : ℝ≥0∞)⁻¹ * (card F.Seed : ℝ≥0∞)⁻¹) := by
  have : (0 : ℝ) < card F.Seed := by exact_mod_cast card_pos
  rw [← ENNReal.ofReal_natCast (card F.Seed), ← ENNReal.ofReal_inv_of_pos this, ← ENNReal.ofReal_natCast μ, ← ENNReal.ofReal_natCast (_ * _ * _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; rw [load]; push_cast; field_simp; ring
include hf
theorem touched_le (pl : F.Seat μ → F.Plan) (k z y) (few : (F.tris pl).countP (fun t => f t.oi = some y) ≤ μ) :
    mean (unif _) (fun ω => ind (Touched pl (atop' f ω) k z y)) ≤ .ofReal (F.load μ) := by
  set N := (card F.Seed : ℝ≥0∞)⁻¹
  refine (mean_list_le _ _ _ (fun t => ind (t.a = k.2 ∧ t.z = z) * N + ind (f t.oi = some y) * N + ind (t.a = k.2) * (N * N))
    fun t ht => ?_).trans ?_
  · have ki : f t.ki = none := by obtain ⟨_, _, -, rfl⟩ := mem_tris.1 ht; exact hf ..
    have one := hit_one f ki (fun _ => k.1) fun _ _ => rfl
    by_cases a : t.a = k.2
    swap
    · exact mean_le _ fun ω _ => (ind_neg fun h => a (congrArg Prod.snd h.1).symm).trans_le zero_le
    by_cases b : t.z = z
    · refine le_add_right (le_add_right ?_)
      rw [ind_pos ⟨a, b⟩, one_mul]
      exact (mean_ind_mono _ fun ω _ h => (congrArg Prod.fst h.1).symm).trans one
    rcases e : f t.oi with _ | v
    · refine le_add_left ?_
      rw [ind_pos a, one_mul]
      have two := hit_two f ki e ((tris_ord pl).2 t ht).symm (fun _ => k.1) (fun _ => y) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
      refine le_trans (mean_ind_mono _ fun ω _ h => ?_) two
      exact ⟨(congrArg Prod.fst h.1).symm, (h.2.resolve_left (Ne.symm b)).symm⟩
    · by_cases c : v = y
      · refine le_add_right (le_add_left ?_)
        rw [ind_pos (congrArg some c), one_mul]
        exact (mean_ind_mono _ fun ω _ h => (congrArg Prod.fst h.1).symm).trans one
      · exact mean_le _ fun ω _ => (ind_neg fun h => c (by simpa [atop', e, Ne.symm b, eq_comm] using h.2)).trans_le zero_le
  · simp only [List.sum_map_add, sum_ind_le, load_eq]
    gcongr
    exacts [count_block pl _ _, count_key pl _]
end CipherTree
end Vrf.Vole
