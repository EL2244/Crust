import Vrf.Hash.Graph.Witness.Controls
/-! # The controls hold -/
noncomputable section
namespace Vrf.Hash.Graph.Witness
open Classical Common Vrf.Core Finset HashGraph

/-- The chain tree under another layout and another rule for what a proof opens. -/
def relaid {X Msg ι : Type} (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (m : Msg) (f : ι → Fin (1 * 2 ^ s.h) × Fin s.L)
    (r) (may : ι → ι → Prop) (h : ∀ i j, (pos (f j), m) = (pos (f i), m) ∨ r (pos (f j), m) (pos (f i), m) → may i j) :
    Opens ((chains e 1 s.h s.L).comap f) ((ChainTree.scheme e s).system { n := 1, shows := r, corrupt := false }) may where
  act t := .prove 0 (pos (f t), m) ()
  entry t := (0, pos (f t), m)
  readKey := (chainPlays e s m).readKey
  read t := (chainPlays e s m).read (f t)
  out t := chainOut e s m (f t)
  cost := 1
  holds g u _ := (chainPlays e s m).holds g u []
  calls _ := (chainPlays e s m).calls _
  start := (chainPlays e s m).start
  step g u _ k σ t := (chainPlays e s m).step g u [] k σ (f t)
  output g u _ k σ t := (chainPlays e s m).output g u [] k σ (f t)
  closed l i _ := not_opens (S := ChainTree.scheme e s) (x := fun t => (pos (f t), m)) h () l i
theorem hides_of {S : System Bytes fun _ => Node} {δ ε : ℝ} (u : Unpredictable S δ ε) {q r : ℕ}
    (h : 2 * ((q + (1 : ℕ)) * δ + ε) + (1 : ℕ) / 2 ^ 256 < 1) : Hides S (rom Bytes) q r :=
  fun B c => ((u 1).1 B q fun k => (c k).1.law).trans_lt h
theorem unbroken {V ι} [Fintype ι] {G : HashGraph V Node ι Answers} {S may P k T} (v : G.Valid) (z : G.Sized P k T)
    (O : Opens G S may) : O.Broken → ¬ Hides S (rom Bytes) (k * T + O.cost) k := fun ⟨i, w⟩ h =>
  let ⟨c, l⟩ := spyCost _ _ _ _ _ G S P k T v z may O i
  (h _ (c.mono (add_le_add_left (Nat.mul_le_mul_right T l) _) l)).ne (w.2 (fun _ => inferInstance) _)
theorem pos_inj {h L} : Function.Injective (pos (h := h) (L := L)) := fun a b e => by
  simp only [pos, Prod.mk.injEq, Fin.cast_inj] at e; exact Prod.ext e.1 e.2
set_option exponentiation.threshold 300 in
theorem secure (hs : Serves) : Secure := by
  obtain ⟨f, -, l⟩ := (rows (2 ^ 20) 1 (1 * 2 ^ 10) 1024 one_pos).2.1.2 (by norm_num)
  have t := (forests _ _ 1 10 1024).1 e
  obtain ⟨v, z⟩ := laidOut.1 _ _ _ _ _ _ _ f _ _ _ t.1 t.2.1
  have l' : Lays (· ≤ ·) fun t => pos (f t) :=
    ⟨pos_inj.comp l.1, fun a b c => l.2 a b ⟨Fin.ext (by simpa [pos] using congrArg Fin.val c.1), c.2⟩⟩
  refine ⟨⟨f, v, z, relaid e page [] f _ _ fun i j q => ?_, ?_⟩, { tablePlays (asBytes 48 16) 20 [] with closed := ?_ }, ?_⟩
  · exact q.elim (fun q => (l'.1 (Prod.mk.inj q).1).ge) fun q => q i j rfl rfl
  · refine (and_iff_left_of_imp fun h b => unbroken v z _ b h).2 (hides_of ((hs _ _ 1).1 _ e page _ _ l') ?_)
    norm_num [page, relaid]
  · exact fun l i _ => not_opens (S := Table.scheme (asBytes 48 16) 20) (x := fun p => ((pos p).1, [])) (fun i j q =>
      Prod.ext (table_may 20 [] i j q).1 (Subsingleton.elim ..)) () l i
  · have t := (forests _ _ 1 20 1).2 (asBytes 48 16)
    refine (and_iff_left_of_imp fun h b => unbroken t.1 t.2.1 _ b h).2
      (hides_of ((hs _ _ 1).2 _ 20 (by norm_num) (by norm_num)) ?_)
    norm_num [tablePlays]

def canon {ι A : Type} (G : Sited ι) (v key shown) (exposes : A → ι → Prop) (due := fun _ _ => True) :
    Plays G (played G v key shown exposes) key shown exposes due :=
  systemPlays (out := raw v) (c := 0) (fun _ _ => ⟨trivial, trivial⟩) id (fun _ => rfl) key shown exposes due
/-- Under the constant hash 1, a view without the node gives 0. -/
theorem canon_misses {ι A : Type} {G : Sited ι} {v : ι → Site} {key shown} {exposes : A → ι → Prop} {due as W i}
    (t : Timely due as.reverse) (hr : v i ∈ G.reads i) (hh : ∀ s, G.val (fun _ => 1) s (v i) = 1) (hv : v i ∉ key ∪ union as shown ∪ W) :
    ¬ Wins ((canon G v key shown exposes due).predictor as W i) :=
  Plays.misses _ as W i t _ hv (fun _ => 1) fun s w y n e m => by
    have a : y = 0 := by simpa [canon, systemPlays, raw, fixed_pure, n] using m
    have b : 1 = y := by
      simpa [canon, systemPlays, raw, fixed_pure, has_view _ _ _ (mem_union_right G.pub hr), hh] using congrArg PMF.support e
    exact absurd (congrFun (b.trans a) 0) (show (1 : Fin 256) ≠ 0 by decide)
theorem val_one (P h L s c j) : (chains e P h L).val (fun _ => 1) s (.link c j) = 1 := by
  rw [Dag.val_eq, if_pos (by simp [chains, forest, dag])]; rfl
theorem known_of {V Val Q R} {D : Dag V Val (Q := Q) R} {A W : Finset V} {K} (d : D.Derives A W) (h : ∀ u ∈ A, D.Known K u)
    {v} (m : v ∈ W) : D.Known K v := by
  induction e : D.rank v using Nat.strong_induction_on generalizing v with
  | _ n ih => exact .hash (d v m).1 fun u hu => (mem_union.1 ((d v m).2 u hu)).elim (h u) fun m => ih _ (e ▸ D.below v u hu) m rfl
def under {V Val Q R} (D : Dag V Val (Q := Q) R) (v : V) : Finset V :=
  insert v ((D.inputs v).attach.toFinset.biUnion fun u => under D u.1)
termination_by D.rank v
decreasing_by exact D.below v u.1 u.2
theorem under_closed {V Val Q R} (D : Dag V Val (Q := Q) R) (r : V) : ∀ v ∈ under D r, ∀ u ∈ D.inputs v, u ∈ under D r := by
  induction e : D.rank r using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    intro v hv u hu
    rw [under, mem_insert, mem_biUnion] at hv ⊢
    rcases hv with rfl | ⟨a, m, hv⟩
    · exact .inr ⟨⟨u, hu⟩, by simp, by rw [under]; simp⟩
    · exact .inr ⟨a, m, ih _ (e ▸ D.below r a.1 a.2) _ rfl v hv u hu⟩
theorem provers : Provers := by
  refine ⟨fun _ _ _ _ _ G => ⟨G.pub.biUnion (under G.toDag), fun v m => mem_biUnion.2 ⟨v, m, by rw [under]; simp⟩,
    fun v m _ u hu => let ⟨r, hr, m⟩ := mem_biUnion.1 m; mem_biUnion.2 ⟨r, hr, under_closed _ r v m u hu⟩⟩, fun P h w f hf => ?_⟩
  intro G
  obtain ⟨⟨K, hK⟩, no⟩ := erasing _ _ e P h w _ f hf
  have t := (forests _ _ P h w).1 e
  obtain ⟨hv, hz⟩ := laidOut.1 _ _ _ _ _ _ _ f _ _ _ t.1 t.2.1
  refine ⟨hv, hz, ?_, K, fun clock => ⟨canon _ _ _ _ _ _, fun i => ?_⟩⟩
  · rcases isEmpty_or_nonempty (Fin (P * w * 2 ^ (h + 1 - 1))) with n | ⟨⟨t⟩⟩
    · exact ⟨⟨G.pub, fun _ => ∅, (by simpa [G, comap, chains, forest] using card_image_le.trans (by simp)), Subset.rfl, n.elim⟩⟩
    refine ⟨⟨G.pub ∪ K.state ⟨0, t.pos⟩, K.work _, (card_union_le ..).trans ?_, subset_union_left,
      fun j => K.makes _ j (Nat.zero_le _)⟩⟩
    rw [hK, add_comm, add_mul, one_mul, add_comm (h * _)]
    refine add_le_add ((card_union_le ..).trans (add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_))) ?_
    · exact (card_filter_le ..).trans (by simp)
    · simp
    · simpa [G, comap, chains, forest] using card_image_le.trans (by simp)
  · set A := {u | u ∈ G.pub ∨ (∃ j < i, u ∈ G.proof j) ∨ ∃ t, i.1 + w ≤ t ∧ u ∈ erased P h w t}
    have n := no i _ (mem_singleton_self _)
    have pub : ∀ u ∈ G.pub, G.Known A u := fun u m => .held (.inl m)
    have st (t : Fin _) (l : i.1 + w ≤ t.1) : ∀ u ∈ G.pub ∪ K.state t, G.Known A u := fun u m =>
      (mem_union.1 m).elim (pub u) fun m => .held (.inr (.inr ⟨t, l, hK t ▸ m⟩))
    have wk t j l (l' : t ≤ j) u : u ∈ K.work t j → G.Known A u := known_of (K.makes t j l').1 (st t l)
    have pr (j) (l : j < i ∨ i.1 + w ≤ j.1) : ∀ u ∈ G.proof j, G.Known A u := fun u m => l.elim (fun l => .held (.inr (.inl ⟨j, l, m⟩)))
      fun l => (mem_union.1 ((K.makes j j le_rfl).2.1 m)).elim (st j l u) (wk j j l le_rfl u)
    have rd u (m : u ∈ union (G.helpers (fun j => j < i ∨ i.1 + w ≤ j.1) i) G.redo) : G.Known A u :=
      let ⟨j, hj, m⟩ := mem_unionL.1 m
      known_of (hv j).1 (fun u m => (mem_union.1 m).elim (pub u) (pr j (helpers_mem (J := fun j => j < i ∨ i.1 + w ≤ j.1) hj) u)) m
    unfold Thefts.thief; dsimp only; split_ifs with c <;>
      refine canon_misses (by first | exact (timely_schedule _).1 | exact List.reverse_append ▸ (timely_schedule _).symm)
        (mem_singleton_self _) (val_one P h w · _ _) fun m => n ?_ <;>
      simp only [mem_union, mem_unionL, List.mem_append, mem_schedule, List.mem_singleton, or_assoc] at m
    · rcases m with m | ⟨_, ⟨j, hj, -, rfl⟩ | ⟨_, -, rfl⟩ | rfl, m⟩ | m | ⟨j, hj, m⟩
      · exact pub _ m
      · exact pr j (helpers_mem (List.mem_filter.1 hj).1 :) _ m
      · exact (notMem_empty _ m).elim
      · exact st _ le_rfl _ (mem_union_right _ m)
      · exact rd _ (mem_unionL.2 m)
      · exact wk _ j le_rfl ((helpers_mem (List.mem_filter.1 hj).1).resolve_left (by simpa using (List.mem_filter.1 hj).2)) _ m
    · rcases m with m | ⟨_, ⟨j, hj, -, rfl⟩ | ⟨_, -, rfl⟩, m⟩ | m
      exacts [pub _ m, pr j (helpers_mem hj :) _ m, (notMem_empty _ m).elim, rd _ (mem_unionL.2 m)]

theorem broken : Broken := by
  have t := (forests _ _ 1 0 2).1 e
  refine ⟨⟨relaid e pair [] id _ Eq fun i j q => pos_inj (q.elim (fun q => (Prod.mk.inj q).1.symm) id), ?_⟩,
    fun f K clock => ⟨fun S O => ?_, fun _ => ⟨canon _ _ _ _ _ _⟩⟩, ?_, fun s N U G K w clock O i t l c q => ?_⟩
  · refine (and_iff_left_of_imp (unbroken t.1 t.2.1 _)).2 ((anyOrder _ _ _ _ _ _ _ _ _ _ t.1 t.2.1 _).resolve_right ?_)
    simp
  · obtain ⟨v, z⟩ := laidOut.1 _ _ _ _ _ _ _ f _ _ _ t.1 t.2.1
    exact (forward _ _ _ _ _ _ S _ _ _ _ _ K _ O v z one_pos).1.resolve_right (by norm_num)
  · obtain ⟨f, hf, -⟩ := blocks (N := 2) (C := 1 * 2 ^ 0) (L := 2) le_rfl
    exact ⟨f, ⟨(erasing _ _ e 1 0 2 2 f hf).1.choose⟩⟩
  · refine O.closed [.steal t] i ⟨c.symm, trivial⟩ (by simpa [Move.exposes] using l) ?_
    rw [List.map_singleton, q]; exact ⟨Subsingleton.elim .., Nat.zero_le _⟩
theorem pins : Pins := by
  have t := (forests _ _ 1 10 1024).1 e
  refine ⟨fun ι A G v key shown ex O a W i h1 h2 x => ⟨?_, fun q c => ?_, fun u r c => ?_⟩,
    ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩, fun v => ?_, ⟨by simp [roots, loose], fun _ => by simp [loose]⟩,
    fun l => by simpa using l.2.1, canon ..,
    fun ⟨i, w⟩ => canon_misses (timely_true _) (mem_singleton_self _) (val_one 1 0 _ · _ _) (fun m => ?_) w⟩
  · refine ((const_both 0 fun g => Sure.zero (O.sure_run _ (timely_true _) W i fun _ l _ _ c _ _ w => ?_)).2 (fun _ => inferInstance) _ :)
    refine (w.resolve_right id).1.1 ⟨_, List.suffix_refl _, O.act a, c.1 ▸ List.mem_cons_self .., ?_⟩
    rw [h1, h2]; exact x
  · exact absurd (c fun _ => none).2.1 (by simp)
  · have := (c fun _ => none).1
    simp only [Plays.predictor, Dag.compute, toList_singleton, List.mergeSort_singleton, List.foldlM_cons] at this
    exact absurd this.1 (by simp)
  · exact absurd ((t.2.2.1 (0, 0)).1 ▸ (z.2 (0, 0)).1) (by norm_num)
  · exact absurd ((t.2.2.1 (0, 1023)).2 ▸ (z.2 (0, 1023)).2) (by decide)
  · obtain ⟨-, r, m, -⟩ := (t.1 (0, 0)).2.2 _ (mem_singleton_self _)
    have : r ∈ (chains e 1 10 1024).roots := by
      simp only [roots, mem_filter]; exact ⟨(mem_inter.1 m).1, _, (mem_inter.1 m).2⟩
    simp [card_eq_zero.1 (Nat.le_zero.1 z.1)] at this
  · obtain ⟨-, r, m, -⟩ := (v 0).2.2 _ (mem_singleton_self _)
    simp [loose] at m
  · simp only [mem_union, mem_unionL, or_assoc] at m
    rcases m with m | ⟨j, hj, m⟩ | ⟨j, -, m⟩ <;> simp [loose] at m
    exact helpers_mem (J := fun j => ¬ i = j) hj (Fin.ext m)
end Vrf.Hash.Graph.Witness
