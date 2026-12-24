import Vrf.Hash.Graph.Proof.Binding
import Vrf.Hash.Graph.Witness.Follow
import Vrf.Hash.Graph.Witness.Shapes
/-! # These controls hold -/
noncomputable section
namespace Vrf.Hash.Graph.Witness
open Classical Common Vrf.Core Finset HashGraph

theorem wide_valid (n) : (wide n).Valid := fun i => by
  have l (a) (h : a ∈ (wide n).redo i) (h' : a = 1 ∨ a = 2) : (wide n).Leads i 0 a :=
    .single ⟨by simp only [wide]; split_ifs <;> simp, h, by simp [wide]; omega, by simp [wide, wideDag]; omega⟩
  have c (a v) (h : a ∈ (wide n).redo i) (h' : a = 1 ∨ a = 2) (m : v ∈ (wide n).proof i) (k : v ∈ wideDag.inputs a) :
      (wide n).Checked i v := ⟨m, 0, by simp only [wide]; split_ifs <;> simp, a, l a h h', k⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [Dag.Derives, wide]; split_ifs <;> simp [wideDag]
  · simp only [wide]; split_ifs <;> simp
  · by_cases a : i.1 = 0; swap; by_cases b : i.1 = 1
    all_goals simp only [wide, a, if_true, if_false, forall_mem_insert, mem_singleton, forall_eq]
    · simp only [b, if_true, forall_mem_insert, mem_singleton, forall_eq]
      exact ⟨c 2 5 (by simp [wide, b]) (by simp) (by simp [wide, b]) (by simp [wideDag]),
        c 2 6 (by simp [wide, b]) (by simp) (by simp [wide, b]) (by simp [wideDag])⟩
    · simp only [b, if_false, forall_mem_insert, mem_singleton, forall_eq]
      exact ⟨c 1 4 (by simp [wide, a, b]) (by simp) (by simp [wide, a, b]) (by simp [wideDag]),
        c 2 6 (by simp [wide, a, b]) (by simp) (by simp [wide, a, b]) (by simp [wideDag])⟩
    · exact ⟨c 1 4 (by simp [wide, a]) (by simp) (by simp [wide, a]) (by simp [wideDag]),
        c 1 5 (by simp [wide, a]) (by simp) (by simp [wide, a]) (by simp [wideDag])⟩
theorem wide_sized (n) : (wide n).Sized 1 4 3 :=
  ⟨(card_le_card fun _ => roots_pub).trans (by simp [wide]), fun i => by simp only [wide]; split_ifs <;> simp⟩
def widePlays (n may) : Opens (wide n) (wideSystem n may) may :=
  systemPlays (out := fun _ w => pure w) (c := 0) (fun _ _ => ⟨trivial, trivial⟩) id (fun _ => rfl) _ _ _ _
theorem wide_holds : Wide := by
  refine ⟨fun n => ⟨wide_valid n, wide_sized n, fun _ _ _ _ _ q => (Prod.mk.inj q).2⟩, ⟨widePlays .., fun ⟨i, w⟩ => ?_⟩,
    { refl := fun _ => .inl rfl, trans := by unfold top; decide, antisymm := by unfold top; decide }, widePlays .., ?_, ?_, ?_⟩
  · have r : 4 + 2 * i.1 ∈ (wide 2).reads i := by fin_cases i <;> simp [wide]
    refine Plays.misses _ _ _ i (timely_true _) (4 + 2 * i.1) (fun m => ?_) (fun _ => true) (fun s w y n e m => ?_) w
    · simp only [mem_union, mem_unionL, or_assoc] at m
      rcases m with m | ⟨j, hj, m⟩ | ⟨j, hj, m⟩; · simp [wide] at m
      all_goals have := helpers_mem (J := fun j => ¬ i = j) hj
                fin_cases i <;> fin_cases j <;> simp [wide] at m this
    · obtain rfl : y = w := by simpa [widePlays, systemPlays, fixed_pure] using m
      simpa [view, View.only, r] using (congrFun (pure_inj e) _).trans n
  · refine spy_wins (wide_valid 3) _ fun v m => .inr ?_
    rcases (by simpa [wide] using m : v = 4 ∨ v = 6) with rfl | rfl
    exacts [⟨0, by unfold top; decide, by simp [wide]⟩, ⟨1, by unfold top; decide, by simp [wide]⟩]
  · exact (spyCost _ _ _ _ _ _ _ _ _ _ (wide_valid 3) (wide_sized 3) _ _ 2).1.mono (by simp [wide, widePlays, systemPlays])
      (by simp [wide])
  · intro q c
    have : ((wide 3).helpers (fun j => ¬ top 2 j) 2).length = 2 := by
      rw [HashGraph.helpers, List.filterMap_length_eq_length.2 fun v m => ?_]; · simp [wide]
      rw [dif_pos]; · rfl
      rcases (by simpa [wide] using m : v = 4 ∨ v = 6) with rfl | rfl
      exacts [⟨0, by unfold top; decide, by simp [wide]⟩, ⟨1, by unfold top; decide, by simp [wide]⟩]
    obtain ⟨a, b, e⟩ := List.length_eq_two.1 this
    have := (c fun _ => none).2
    simp only [Opens.spy, e, Plays.predictor, List.foldlM_cons] at this
    exact absurd (this.2 fun _ => none).1 (by simp)

theorem held_valid : held.Valid := fun i => by
  have c (i a v) (h : a ∈ held.redo i) (h' : a = 1 ∨ a = 2) (m : v ∈ held.proof i) (k : v ∈ held.inputs a) : held.Checked i v :=
    have z : 0 ∈ held.redo i := by simp only [held, wide]; split_ifs <;> simp
    ⟨m, 0, by simpa [held] using z, a, .single ⟨z, h, by simp [held]; omega, by rcases h' with rfl | rfl <;> simp [held]⟩, k⟩
  refine ⟨?_, ?_, fun v m => ?_⟩ <;> fin_cases i
  iterate 6 simp [Dag.Derives, held, wide, disjoint_left]
  all_goals simp [held, wide] at m; rcases m with rfl | rfl
  exacts [c _ 1 4 (by decide) (by simp) (by decide) (by decide), c _ 1 5 (by decide) (by simp) (by decide) (by decide),
    c _ 2 5 (by decide) (by simp) (by decide) (by decide), c _ 2 6 (by decide) (by simp) (by decide) (by decide),
    c _ 1 4 (by decide) (by simp) (by decide) (by decide), c _ 2 6 (by decide) (by simp) (by decide) (by decide)]
theorem held_holds : Held := by
  unfold Held; intro seen S
  have z : held.Sized 1 3 3 := ⟨(card_le_card (t := {0}) fun r m => ?_).trans (by simp), by decide⟩
  swap
  · simp only [roots, mem_filter] at m
    obtain ⟨a, i, b⟩ := m
    fin_cases i <;> simp [held, wide] at a b ⊢ <;> omega
  have r : ∀ i, (held.reads i).card ≤ 2 := by decide
  have d : held.Derives ({0} ∪ union [()] seen) {3} := by simp [Dag.Derives, held, union, seen]
  have p : held.pub ⊆ {0} ∪ union [()] seen ∪ {3} := by simp [held, insert_subset_iff]
  let F : Follows held S {0} [()] seen 2 :=
    systemPlays (out := fun _ w => pure w) (c := 0) (fun _ _ => ⟨trivial, trivial⟩) id (fun _ => rfl) _ _ _ _
  have miss (js : List (Fin 3)) W i v (l : js.length ≤ 2) (a : v ∈ held.pub ∨ v ∈ held.reads i) (b : v ≠ 0 ∧ v ≠ 7)
      (c : ∀ j ∈ js, v ∉ held.proof j) (w : v ∉ W) : ¬ Wins (F.predictor ([()].map .inl ++ js.map .inr) W i) := by
    refine Plays.misses _ _ _ i (timely_turns _ _ l) v (fun m => ?_) (fun _ => true) fun s w y n e m => ?_
    · simp only [mem_union, mem_unionL, or_assoc, List.mem_append, List.mem_map] at m
      rcases m with m | ⟨_, ⟨_, -, rfl⟩ | ⟨j, hj, rfl⟩, m⟩ | m
      exacts [b.1 (mem_singleton.1 m), b.2 (mem_singleton.1 m), c j hj m, w m]
    · obtain rfl : y = w := by simpa [F, systemPlays, fixed_pure] using m
      have := (congrFun (pure_inj e) _).trans n
      simp [view, View.only] at this; tauto
  have spy kept i v a b (k : v ∉ kept) (c : ∀ j < i, v ∉ held.proof j ∧ v ∉ held.redo j) : ¬ Wins (F.spy kept i) :=
    miss _ _ i v ((helpers_length ..).trans (r i)) a b (fun j m => (c j (helpers_mem (J := (· < i)) m)).1) fun m => by
      simp only [mem_union, mem_unionL] at m
      exact m.elim k fun ⟨j, m, q⟩ => (c j (helpers_mem (J := (· < i)) m)).2 q
  refine ⟨held_valid, z, r, d, p, ⟨F, fun i => ⟨fun w => ?_, ?_⟩, ?_, spy _ _ 3 (by decide) (by decide) (by decide) (by decide),
    fun j l => miss [j] _ 2 (6 - 2 * j.1) (by simp) ?_ ?_ ?_ ?_⟩, ⟨limit F fun _ _ => turns_length⟩⟩
  · fin_cases i
    exacts [(spy _ 0 4 (by decide) (by decide) (by decide) (by decide) w).elim,
      (spy _ 1 6 (by decide) (by decide) (by decide) (by decide) w).elim, rfl]
  · rintro rfl
    refine follow_wins held_valid F r (by convert d) (by convert p) fun v m => .inr ?_
    rcases (by simpa [held, wide] using m : v = 4 ∨ v = 6) with rfl | rfl
    exacts [⟨0, by decide, by simp [held]⟩, ⟨1, by decide, by simp [held]⟩]
  · exact ((follower _ _ _ _ _ _ _ _ _ _ held_valid z _ _ _ _ _ F _ r (by convert d) (by convert p)).2 2).mono
      (by simp [held, wide, F, systemPlays]) (by simp [held, wide])
  all_goals revert j; decide

theorem near : Near := fun P L => by
  intro G
  have t := (forests _ _ P 0 L).1 e
  have inp {c j u} : u ∈ G.inputs (.link c j) ↔ u = if j < L then .link c (j + 1) else .seed := by
    simp only [G, chains, forest, dag]; split_ifs <;> simp_all
  have hs {c j} : G.hashed (.link c j) := by simp [G, chains, forest, dag]
  have pub : G.pub = (range P).image (.link · 0) := by simp [G, chains, forest]; rfl
  refine ⟨by simp, t.1, by simpa using t.2.1, ⟨⟨insert .seed G.pub, fun p => (Icc 1 L).image (.link p.1), ?_, subset_insert ..,
    fun p => ⟨fun v m => ?_, ?_, card_image_le.trans (by simp)⟩⟩⟩,
    ⟨insert .seed ((range P ×ˢ range (L + 1)).image fun x => .link x.1 x.2), ⟨?_, fun v m hv u hu => ?_⟩, ?_⟩,
    canon .., fun ⟨i, w⟩ => canon_misses (timely_true _) (mem_singleton_self _) (val_one P 0 L · _ _) (fun m => ?_) w⟩
  · exact (card_insert_le ..).trans (by rw [pub]; simpa using card_image_le.trans (by simp))
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 m
    refine ⟨hs, fun u hu => ?_⟩
    rw [inp.1 hu]; rw [mem_Icc] at hj; split_ifs <;> simp <;> omega
  · simp [G, chains, forest]
  · rw [pub]; intro v m; obtain ⟨c, hc, rfl⟩ := mem_image.1 m; simpa using hc
  · rcases mem_insert.1 m with rfl | m; · simp [G, chains, forest, dag] at hv
    obtain ⟨⟨c, j⟩, hj, rfl⟩ := mem_image.1 m
    rw [inp.1 hu]; split_ifs <;> simp_all
  · rw [filter_insert, if_neg (by simp [G, chains, forest, dag]), filter_true_of_mem fun v m => by
      obtain ⟨_, -, rfl⟩ := mem_image.1 m; exact hs, card_image_of_injective _ fun _ _ q => by simpa [Prod.ext_iff] using q]
    simp [mul_add]
  · refine t.2.2.2 i _ (mem_singleton_self _) ?_
    have pr j (hj : j ∈ G.helpers (fun j => ¬ chained i j) i) u (m : u ∈ G.pub ∪ G.proof j) :
        G.Known {u | u ∈ G.pub ∨ ∃ p', ¬ chained i p' ∧ u ∈ G.proof p'} u :=
      .held ((mem_union.1 m).imp_right fun m => ⟨j, helpers_mem (J := fun j => ¬ chained i j) hj, m⟩)
    simp only [mem_union, mem_unionL, or_assoc] at m
    rcases m with m | ⟨j, hj, m⟩ | ⟨j, hj, m⟩
    exacts [.held (.inl m), pr j hj _ (mem_union_right _ m), known_of (t.1 j).1 (pr j hj) m]
theorem seedOnly : SeedOnly := fun P p => by
  refine ⟨fun v m => ?_, by simp [chains, forest], by simp [chains, forest]⟩
  rw [mem_singleton.1 m]; simp [chains, forest, dag]
theorem deaf_holds : Deaf := fun P => by
  refine ⟨forest_valid (by simp) (by simp), fun b => ?_, fun g s v m => ?_⟩
  · exact absurd (congrFun (List.singleton_inj.1 (b (.link 0 0) [0] [1] rfl rfl rfl)) 0) (by decide)
  · simp only [deaf, forest, union_empty, mem_image, level] at m
    obtain ⟨c, -, rfl⟩ := m
    rw [Dag.val_eq, if_pos (by simp [deaf, forest, dag])]; rfl
theorem unchecked : Unchecked := by
  have run g (y : Node) : fixed g ((loose 1).verify id (raw (.link · 1)) (fun _ => none) 0 fun _ => some y) = .pure (some y) := by
    rw [HashGraph.verify, fixed_seq (Dag.fixed_compute ..), if_pos (by simp [loose])]
    refine fixed_map (a := y) ?_ _
    simp [raw, fixed_pure, View.only, View.merge, loose, Dag.filled_out]
  refine ⟨fun _ => some 0, fun _ => some 1, fun g => ⟨⟨0, 1, fun q => absurd (congrFun q 0) (by decide), run g 0, run g 1⟩, ?_⟩⟩
  refine (fixed_seq (Dag.fixed_compute ..) _).trans ((fixed_seq (Dag.fixed_compute ..) _).trans ?_)
  simp [loose, fixed_pure]
theorem unkeyed : Unkeyed := by
  unfold Unkeyed; intro G
  have run g (y : Node) : fixed g (G.verify id (raw (.link · 1)) (fun _ => none) 0 fun _ => some y) = .pure (some y) := by
    rw [HashGraph.verify, fixed_seq (Dag.fixed_compute ..), if_pos (by simp [G, loose])]
    refine fixed_map (a := y) ?_ _
    simp [raw, fixed_pure, View.only, View.merge, G, loose, Dag.filled_out]
  refine ⟨fun _ => ⟨nofun, by simp [G, loose], nofun⟩, fun _ => some 0, fun _ => some 1,
    fun g => ⟨⟨0, 1, fun q => absurd (congrFun q 0) (by decide), run g 0, run g 1⟩, ?_⟩⟩
  refine (fixed_seq (Dag.fixed_compute ..) _).trans ((fixed_seq (Dag.fixed_compute ..) _).trans ?_)
  simp [G, loose, fixed_pure]
theorem knows : Knows := by
  refine ⟨fun _ _ _ _ D A W d v m => (mem_union.1 m).elim .held (known_of d fun _ => .held), fun P h L c l => ⟨?_, fun k => ?_⟩⟩
  · exact .hash (by simp [chains, forest, dag]) fun u hu => .held (by simpa [chains, forest, dag, l] using hu)
  · exact (unknown (c := c) (j := 0) (by simp) (by simp; omega) k).2 1 one_pos rfl
end Vrf.Hash.Graph.Witness
