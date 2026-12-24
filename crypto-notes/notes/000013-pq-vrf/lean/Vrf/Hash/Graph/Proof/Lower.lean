import Vrf.Hash.Graph.Proof.Fresh
import Vrf.Hash.Graph.Proof.Turns
/-! # The lower bounds -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core Finset HashGraph
variable {V Val Q ι : Type} {R : Q → Type} {G : HashGraph V Val ι R} {S : System Q R}

theorem derives_redo (h : G.Valid) {js : List ι} {A W : Finset V} (hp : G.pub ⊆ A ∪ W) (hj : ∀ j ∈ js, G.proof j ⊆ A ∪ W)
    (hW : union js G.redo ⊆ W) {v} (hv : v ∈ union js G.redo) : G.hashed v ∧ ∀ u ∈ G.inputs v, u ∈ A ∪ W := by
  obtain ⟨j, m, hv⟩ := mem_unionL.1 hv
  refine ⟨((h j).1 v hv).1, fun u hu => ?_⟩
  rcases mem_union.1 (((h j).1 v hv).2 u hu) with a | a
  · exact (mem_union.1 a).elim (@hp u) (@hj j m u)
  · exact mem_union_right _ (hW (mem_unionL.2 ⟨j, m, a⟩))
theorem reads_covered {J i} (e : G.Exposed J i) {A W : Finset V} (hp : G.pub ⊆ A ∪ W)
    (hj : ∀ j ∈ G.helpers J i, G.proof j ⊆ A ∪ W) (hW : union (G.helpers J i) G.redo ⊆ W) : G.pub ∪ G.reads i ⊆ A ∪ W :=
  union_subset hp fun v hv => by
    rcases e.covered hv with a | ⟨j, m, a | a⟩
    exacts [hp a, hj j m a, mem_union_right _ (hW (mem_unionL.2 ⟨j, m, a⟩))]
theorem sub_union {A : Type} {l : List A} {f : A → Finset V} {a} (m : a ∈ l) (K W : Finset V) : f a ⊆ K ∪ union l f ∪ W :=
  fun _ hv => mem_union_left _ (mem_union_right _ (mem_unionL.2 ⟨a, m, hv⟩))

theorem spy_wins (h : G.Valid) {may} (O : Opens G S may) {i} (e : G.Exposed (fun j => ¬ may i j) i) : Wins (O.spy i) :=
  have hp {A B} : G.pub ⊆ G.pub ∪ A ∪ B := fun _ m => by simp [m]
  O.wins _ _ i (timely_true _) (fun _ m => helpers_mem (J := fun j => ¬ may i j) m)
    (fun _ => derives_redo h hp (fun _ m => sub_union m ..) Subset.rfl)
    (reads_covered e hp (fun _ m => sub_union m ..) Subset.rfl)
theorem broken_or_new (h : G.Valid) {may} (O : Opens G S may) : O.Broken ∨ Nonempty (New G fun i j => ¬ may i j) := by
  by_cases e : ∃ i, G.Exposed (fun j => ¬ may i j) i
  · exact .inl (e.imp fun _ => spy_wins h O)
  · exact .inr (h.new (not_exists.1 e))

theorem tradeOff : TradeOff := fun _ _ _ _ _ _ _ _ _ _ _ h z _ _ O => (broken_or_new h O).imp_right fun ⟨n⟩ => n.law h z
theorem anyOrder : AnyOrder := fun _ _ _ _ _ _ _ _ _ _ _ h z O => (broken_or_new h O).imp_right fun ⟨n⟩ =>
  n.free h z univ fun _ _ _ _ e => e
theorem inOrder : InOrder := fun _ _ _ _ _ _ _ _ _ _ _ h z _ O => (broken_or_new h O).imp_right fun ⟨n⟩ => (n.law h z).2.1
theorem proverBound : ProverBound := fun _ _ _ _ _ _ _ _ _ _ _ h z _ _ O =>
  (broken_or_new h O).imp_right fun ⟨n⟩ _ _ K => n.prover h z K
theorem keyGeneration : KeyGeneration := fun _ _ _ _ _ _ _ _ _ _ _ h _ _ _ O =>
  (broken_or_new h O).imp_right fun ⟨n⟩ _ m => n.generated h m
theorem redo_card {P k T} (z : G.Sized P k T) (J i) : (union (G.helpers J i) G.redo).card ≤ (G.reads i).card * T :=
  (union_card fun j _ => (z.2 j).2).trans (Nat.mul_le_mul_right _ (helpers_length ..))
theorem reads_card (h : G.Valid) {P k T} (z : G.Sized P k T) (i) : (G.reads i).card ≤ k :=
  (card_le_card (h.reads i)).trans (z.2 i).1
theorem spyCost : SpyCost := fun _ _ _ _ _ _ _ _ _ _ _ h z _ O i =>
  ⟨O.costs _ _ i (add_le_add_left (redo_card z ..) _) (helpers_length ..), reads_card h z i⟩
theorem Costs.mono {B : Guesser S} {q r q' r'} (h : Costs B q r) (hq : q ≤ q') (hr : r ≤ r') : Costs B q' r' :=
  fun p => ⟨(h p).1.mono hq, (h p).2.mono hr⟩
theorem fromSecurity : FromSecurity := fun _ _ _ _ _ _ G S P k T h z may _ O f ν s => by
  have c i := (spyCost _ _ _ _ _ G S P k T h z may O i).1.mono
    (add_le_add_left (Nat.mul_le_mul_right T (reads_card h z i)) _) (reads_card h z i)
  rcases tradeOff _ _ _ _ _ G S P k T h z may O with ⟨i, w⟩ | l
  exacts [absurd (w.2 f ν) (s _ (c i)).ne, l]

theorem follow_wins [LinearOrder ι] (h : G.Valid) {E key earlier} {seen : E → Finset V} {ρ} (F : Follows G S key earlier seen ρ) {kept}
    (hρ : ∀ i, (G.reads i).card ≤ ρ) (hk : G.Derives (key ∪ union earlier seen) kept) (hp : G.pub ⊆ key ∪ union earlier seen ∪ kept)
    {i} (e : G.Exposed (· < i) i) : Wins (F.spy kept i) := by
  have s {l W} : key ∪ union earlier seen ∪ kept ⊆ key ∪ union (earlier.map .inl ++ l) (Sum.elim seen G.proof) ∪ (kept ∪ W) :=
    union_subset_union (union_subset_union_right fun v m => let ⟨a, m, q⟩ := mem_unionL.1 m
      mem_unionL.2 ⟨.inl a, by simp [m], q⟩) subset_union_left
  have hj {W} : ∀ j ∈ G.helpers (· < i) i, G.proof j ⊆ key ∪ union (earlier.map .inl ++ (G.helpers (· < i) i).map .inr)
      (Sum.elim seen G.proof) ∪ W := fun j m => sub_union (f := Sum.elim seen G.proof) (a := .inr j) (by simp [m]) ..
  refine F.wins _ _ i (timely_turns _ _ ((helpers_length ..).trans (hρ i))) (fun a m => ?_) (fun v hv => ?_)
    (reads_covered e (hp.trans s) hj subset_union_right)
  · rcases List.mem_append.1 m with m | m <;> obtain ⟨j, m', rfl⟩ := List.mem_map.1 m
    exacts [id, not_le.2 (helpers_mem (J := (· < i)) m')]
  · rcases mem_union.1 hv with m | m
    · exact ⟨(hk v m).1, fun u hu => s ((hk v m).2 u hu)⟩
    · exact derives_redo h (hp.trans s) hj subset_union_right m
theorem follower : Follower := fun _ _ ι _ _ _ G S P k T h z _ E key earlier seen ρ F kept hρ hk hp => by
  refine ⟨?_, fun i => F.costs _ _ i ?_ (by simpa using helpers_length _ i)⟩; swap
  · exact add_le_add_left ((card_union_le ..).trans (add_le_add_right (redo_card z ..) _)) _
  by_cases e : ∃ i, G.Exposed (fun j => ¬ i ≤ j) i; swap
  · exact (h.new (not_exists.1 e)).elim fun n => .inr (n.law h z).2.1
  exact .inl (e.imp fun i e => follow_wins h F hρ hk hp (by simpa only [not_le] using e))

theorem thief_wins {N U w} {G : HashGraph V Val (Fin N) R} (h : G.Valid) {K : G.States U} {clock} (O : Thefts K S w clock) {i}
    (e : G.Exposed (fun j => j < i ∨ i.1 + w ≤ j.1) i) : Wins (O.thief i) := by
  have hp {A B} : G.pub ⊆ G.pub ∪ A ∪ B := fun _ m => by simp [m]
  unfold Thefts.thief; dsimp only; split_ifs with c
  · set js := G.helpers (fun j => j < i ∨ i.1 + w ≤ j.1) i
    set t : Fin N := ⟨_, c⟩
    have late {j} (m : j ∈ js.filter (¬ · < i)) : t ≤ j :=
      (helpers_mem (List.mem_filter.1 m).1).resolve_left (by simpa using (List.mem_filter.1 m).2)
    set as := schedule clock (js.filter (· < i)) (clock t) ++ [.steal t]
    have s {j W} (m : j ∈ js.filter (¬ · < i)) : G.pub ∪ K.state t ∪ K.work t j ⊆ G.pub ∪
        union as (Move.shown K) ∪ (W ∪ union (js.filter (¬ · < i)) (K.work t)) :=
      union_subset (union_subset hp (sub_union (f := Move.shown K) (a := .steal t) (by simp [as]) ..))
        fun v hv => mem_union_right _ (mem_union_right _ (mem_unionL.2 ⟨j, m, hv⟩))
    have hj {W} : ∀ j ∈ js, G.proof j ⊆ G.pub ∪ union as (Move.shown K) ∪
        (W ∪ union (js.filter (¬ · < i)) (K.work t)) := fun j m => by
      by_cases l : j < i
      · exact sub_union (f := Move.shown K) (a := .prove j) (List.mem_append_left _ (mem_schedule.2 (.inl ⟨j, by simp [m, l],
          clock.mono (show j.1 ≤ i.1 + w from le_add_right l.le), rfl⟩))) ..
      · have m' : j ∈ js.filter (¬ · < i) := List.mem_filter.2 ⟨m, by simpa using l⟩
        exact (K.makes t j (late m')).2.1.trans (s m')
    refine O.wins _ _ i ?_ (fun a m => ?_) (fun v hv => ?_) (reads_covered e hp hj subset_union_left)
    · rw [List.reverse_append]; exact ⟨(timely_schedule _).2, (timely_schedule _).1⟩
    · rcases List.mem_append.1 m with m | m
      · obtain ⟨j, m', -, rfl⟩ | ⟨_, -, rfl⟩ := mem_schedule.1 m
        exacts [not_le.2 (by simpa using (List.mem_filter.1 m').2), id]
      · obtain rfl := List.mem_singleton.1 m
        exact lt_irrefl _
    · rcases mem_union.1 hv with m | m; · exact derives_redo h hp hj subset_union_left m
      obtain ⟨j, m, hv⟩ := mem_unionL.1 m
      exact ⟨((K.makes t j (late m)).1 v hv).1, fun u hu => s m (((K.makes t j (late m)).1 v hv).2 u hu)⟩
  · have early {j} (m : j ∈ G.helpers (fun j => j < i ∨ i.1 + w ≤ j.1) i) : j < i :=
      (helpers_mem m).resolve_right fun l => c (l.trans_lt j.2)
    have hj {W} : ∀ j ∈ G.helpers (fun j => j < i ∨ i.1 + w ≤ j.1) i, G.proof j ⊆ G.pub ∪
        union (schedule clock (G.helpers (fun j => j < i ∨ i.1 + w ≤ j.1) i) (clock i)) (Move.shown K) ∪ W := fun j m =>
      sub_union (f := Move.shown K) (a := .prove j) (mem_schedule.2 (.inl ⟨j, m, clock.mono (early m).le, rfl⟩)) ..
    refine O.wins _ _ i (timely_schedule _).1 (fun a m => ?_) (fun v => derives_redo h hp hj Subset.rfl)
      (reads_covered e hp hj Subset.rfl)
    obtain ⟨j, m', -, rfl⟩ | ⟨_, -, rfl⟩ := mem_schedule.1 m
    exacts [not_le.2 (early m'), id]
theorem forward : Forward := fun _ _ _ _ N G S P k T U w K clock O h z hw => by
  refine ⟨?_, fun i C hC => ?_⟩
  · by_cases e : ∃ i, G.Exposed (fun j => j < i ∨ i.1 + w ≤ j.1) i
    · exact .inl (e.imp fun _ => thief_wins h O)
    obtain ⟨n⟩ := h.new (J := fun i j => j < i ∨ i.1 + w ≤ j.1) (not_exists.1 e)
    have := card_le_mul_card_image_of_maps_to (s := (univ : Finset (Fin N))) (t := range w) (f := fun i => i.1 % w)
      (fun i _ => mem_range.2 (Nat.mod_lt _ hw)) (P * 2 ^ (k - 1)) fun c _ => n.free h z _ fun i hi j hj ne => by
        refine (lt_or_gt_of_ne ne).symm.imp_right fun l => ?_
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) ((Nat.modEq_iff_dvd' (le_of_lt l)).1
          ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm))
        have : i.1 < j.1 := l
        omega
    exact .inr (by rw [mul_right_comm]; simpa using this)
  · have l := (helpers_length (G := G) (fun j => j < i ∨ i.1 + w ≤ j.1) i).trans (reads_card h z i)
    have r := (redo_card z (fun j => j < i ∨ i.1 + w ≤ j.1) i).trans (Nat.mul_le_mul_right T (reads_card h z i))
    unfold Thefts.thief; dsimp only; split_ifs with c
    · refine O.costs _ _ i (add_le_add_left ((card_union_le ..).trans ?_) _) ?_
      · rw [mul_add]
        refine add_le_add r ((union_card fun j m => (K.makes _ j ?_).2.2).trans
          (Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans l)))
        exact (helpers_mem (List.mem_filter.1 m).1).resolve_left (by simpa using (List.mem_filter.1 m).2)
      · rw [List.length_append]
        exact add_le_add_left ((schedule_length _).trans (add_le_add ((List.length_filter_le ..).trans l) (hC _))) _
    · exact O.costs _ _ i (add_le_add_left (r.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))) _)
        ((schedule_length _).trans ((add_le_add l (hC _)).trans (Nat.le_succ _)))

/-- Fewer than 2L hashes cannot save a node. -/
theorem nodes_ge {N P k T h L : ℕ} (law : N ≤ P * T * 2 ^ (k - 1)) (k0 : 0 < k) (hP : 0 < P) (hT : T < 2 * L)
    (hN : P * 2 ^ h * L ≤ N ∨ h = 0) : h + 1 ≤ k := by
  rcases hN with hN | rfl; swap; · omega
  by_contra c
  obtain ⟨d, rfl⟩ : ∃ d, h = (k - 1) + 1 + d := ⟨h - k, by omega⟩
  have : P * T * 2 ^ (k - 1) < P * (2 * L) * 2 ^ (k - 1) := by gcongr
  have : P * (2 * L) * 2 ^ (k - 1) * 1 ≤ P * (2 * L) * 2 ^ (k - 1) * 2 ^ d := by gcongr; exact Nat.one_le_two_pow
  have : P * 2 ^ (k - 1 + 1 + d) * L = P * (2 * L) * 2 ^ (k - 1) * 2 ^ d := by ring
  omega
theorem fewest : Fewest := fun _ _ _ _ _ _ G S P k T hv z _ O h L hL hP hT hN =>
  (tradeOff _ _ _ _ _ G S P k T hv z _ O).imp_right fun l =>
    have : 0 < P * 2 ^ h * L := Nat.mul_pos (by positivity) (by omega)
    nodes_ge l.2.1 (l.2.2 (Fintype.card_pos_iff.1 (this.trans_le hN))) hP (L := L) (by omega) (.inl hN)
theorem withinTwo : WithinTwo := fun _ _ ι _ _ _ G S P k T hv z may _ O =>
  (tradeOff _ _ _ _ _ G S P k T hv z may O).imp_right fun l W h L ⟨_, A, hA, e⟩ ne hL hT least => by
    by_contra c
    have k0 := l.2.2 ne
    have w := e ▸ l.1 A hA
    have n : Fintype.card ι / L ≤ P * 2 ^ (k - 1) * 2 := Nat.div_le_of_le_mul (l.2.1.trans (by
      calc P * T * 2 ^ (k - 1) ≤ P * (L * 2) * 2 ^ (k - 1) := by gcongr; omega
        _ = _ := by ring))
    have : h ≤ k - 1 + 2 := least.2 (show _ ≤ P * 2 ^ (k - 1 + 2) by rw [pow_add, ← mul_assoc]; omega)
    omega
end Vrf.Hash.Graph
