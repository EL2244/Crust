import Vrf.Vole.Proof.Quantum.CipherClass
/-! # The triples of a slot -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Function Plant
open scoped ENNReal
namespace Tr
variable {P ι Seed K M A Y : Type} (hd : ι → Prop)
def Free (t : Tr P ι) : Prop := ∀ x ∈ t.leaves, ¬ hd x
def adrs : Tr P ι → List (P ⊕ ι) | leaf x => [.inr x] | node p l r => .inl p :: (l.adrs ++ r.adrs)
theorem adrs_perm (t : Tr P ι) : t.adrs.Perm (t.nodes.map .inl ++ t.leaves.map .inr) := by
  induction t with
  | leaf x => rfl
  | node p l r hl hr =>
    simp only [adrs, nodes, leaves, List.map_cons, List.map_append, List.cons_append]
    refine .cons _ ((hl.append hr).trans ?_)
    simp only [List.append_assoc]
    exact .append_left _ (List.perm_append_comm_assoc ..)
theorem adrs_eq (t : Tr P ι) : t.adrs = t.addr :: t.adrs.tail := by cases t <;> rfl
/-- The place of the seed of a subtree: a hidden place, or a shown one. -/
def place (t : Tr P ι) : (P ⊕ ι) ⊕ (P ⊕ ι) ⊕ Y := if t.Free hd then .inr (.inl t.addr) else .inl t.addr
/-- The hidden inner nodes, each with a side and the place of the child. -/
def arcs : Tr P ι → List (P × Bool × ((P ⊕ ι) ⊕ (P ⊕ ι) ⊕ Y))
  | leaf _ => []
  | node p l r => if (node p l r).Free hd then [] else (p, false, l.place hd) :: (p, true, r.place hd) :: (l.arcs ++ r.arcs)
def spot : (P ⊕ ι) ⊕ (P ⊕ ι) ⊕ Y → Option (P ⊕ ι) | .inl a | .inr (.inl a) => some a | _ => none
theorem spot_place (t : Tr P ι) : spot (t.place (Y := Y) hd) = some t.addr := by unfold place; split <;> rfl
theorem addr_mem (t : Tr P ι) : t.addr ∈ t.adrs := t.adrs_eq ▸ List.mem_cons_self
theorem mem_arcs {t : Tr P ι} {x} (h : x ∈ t.arcs (Y := Y) hd) : x.1 ∈ t.nodes ∧ .inl x.1 ∈ t.adrs ∧ ∃ a ∈ t.adrs.tail, spot x.2.2 = some a := by
  induction t with
  | leaf => cases h
  | node p l r hl hr =>
    rw [arcs] at h; split at h
    · cases h
    · simp only [List.mem_cons, List.mem_append] at h
      simp only [adrs, nodes, List.tail_cons, List.mem_cons, List.mem_append, List.cons_append]
      rcases h with rfl | rfl | h | h
      · exact ⟨.inl rfl, .inl rfl, _, .inl l.addr_mem, spot_place ..⟩
      · exact ⟨.inl rfl, .inl rfl, _, .inr r.addr_mem, spot_place ..⟩
      · obtain ⟨a, b, c, d, e⟩ := hl h; exact ⟨.inr (.inl a), .inr (.inl b), c, .inl (List.mem_of_mem_tail d), e⟩
      · obtain ⟨a, b, c, d, e⟩ := hr h; exact ⟨.inr (.inr a), .inr (.inr b), c, .inr (List.mem_of_mem_tail d), e⟩
/-- A child's place is new, and each node and side comes once. -/
def Later (x y : P × Bool × ((P ⊕ ι) ⊕ (P ⊕ ι) ⊕ Y)) : Prop :=
  spot y.2.2 ≠ spot x.2.2 ∧ spot y.2.2 ≠ some (.inl x.1) ∧ (x.1, x.2.1) ≠ (y.1, y.2.1)
theorem later_apart {l r : Tr P ι} (n : (l.adrs ++ r.adrs).Nodup) {x y} (hx : x ∈ l.arcs (Y := Y) hd) (hy : y ∈ r.arcs hd) : Later x y := by
  obtain ⟨-, b, c, d, e⟩ := mem_arcs hd hx
  obtain ⟨-, b', c', d', e'⟩ := mem_arcs hd hy
  have dj := List.disjoint_of_nodup_append n
  refine ⟨?_, ?_, fun h => dj b ((Prod.mk.inj h).1 ▸ b')⟩ <;> rw [e']
  · rw [e]; exact fun h => dj (List.mem_of_mem_tail d) (Option.some.inj h ▸ List.mem_of_mem_tail d')
  · exact fun h => dj b (Option.some.inj h ▸ List.mem_of_mem_tail d')
theorem root_new {l r : Tr P ι} (n : (l.adrs ++ r.adrs).Nodup) {x} (hx : x ∈ l.arcs (Y := Y) hd ++ r.arcs hd) :
    spot x.2.2 ≠ some l.addr ∧ spot x.2.2 ≠ some r.addr := by
  rw [l.adrs_eq, r.adrs_eq] at n
  have dj := List.disjoint_of_nodup_append n
  rcases List.mem_append.1 hx with h | h <;> obtain ⟨-, -, c, d, e⟩ := mem_arcs hd h <;> rw [e] <;> constructor <;> rintro ⟨rfl⟩
  exacts [(List.nodup_cons.1 n.of_append_left).1 d, dj (List.mem_cons_of_mem _ d) List.mem_cons_self,
    dj List.mem_cons_self (List.mem_cons_of_mem _ d), (List.nodup_cons.1 n.of_append_right).1 d]
theorem arcs_later (t : Tr P ι) (n : t.adrs.Nodup) : (t.arcs (Y := Y) hd).Pairwise Later ∧ ∀ x ∈ t.arcs (Y := Y) hd, spot x.2.2 ≠ some (.inl x.1) := by
  induction t with
  | leaf => simp [arcs]
  | node p l r hl hr =>
    rw [arcs]; split
    · simp
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
    have hl := hl n2.of_append_left; have hr := hr n2.of_append_right
    have low {x : P × Bool × ((P ⊕ ι) ⊕ (P ⊕ ι) ⊕ Y)} (h : x ∈ l.arcs (Y := Y) hd ++ r.arcs hd) : spot x.2.2 ≠ some (.inl p) ∧ p ≠ x.1 := by
      rcases List.mem_append.1 h with h | h <;> obtain ⟨-, b, c, d, e⟩ := mem_arcs hd h <;> rw [e] <;>
        refine ⟨?_, ?_⟩ <;> rintro ⟨rfl⟩ <;> refine n1 (List.mem_append.2 ?_)
      exacts [.inl (List.mem_of_mem_tail d), .inl b, .inr (List.mem_of_mem_tail d), .inr b]
    have pl : some l.addr ≠ some (.inl p) := fun e => n1 (List.mem_append_left _ (Option.some.inj e ▸ l.addr_mem))
    have pr : some r.addr ≠ some (.inl p) := fun e => n1 (List.mem_append_right _ (Option.some.inj e ▸ r.addr_mem))
    refine ⟨List.pairwise_cons.2 ⟨List.forall_mem_cons.2 ⟨⟨?_, ?_, by simp⟩, fun x h => ⟨?_, (low h).1, fun e => (low h).2 (Prod.mk.inj e).1⟩⟩,
      List.pairwise_cons.2 ⟨fun x h => ⟨?_, (low h).1, fun e => (low h).2 (Prod.mk.inj e).1⟩,
        List.pairwise_append.2 ⟨hl.1, hr.1, fun x hx y hy => later_apart hd n2 hx hy⟩⟩⟩,
      List.forall_mem_cons.2 ⟨spot_place hd l ▸ pl, List.forall_mem_cons.2 ⟨spot_place hd r ▸ pr, fun x h =>
        (List.mem_append.1 h).elim (hl.2 x) (hr.2 x)⟩⟩⟩ <;> simp only [spot_place]
    exacts [fun e => List.disjoint_of_nodup_append n2 l.addr_mem (Option.some.inj e ▸ r.addr_mem), pr, (root_new hd n2 h).1,
      (root_new hd n2 h).2]
theorem length_arcs (t : Tr P ι) : (t.arcs (Y := Y) hd).length = 2 * t.above hd := by
  induction t with
  | leaf => rfl
  | node p l r hl hr => rw [arcs, above]; unfold Free; split <;> simp [hl, hr]; ring
/-- The addresses of the opened seeds. -/
def open' : Tr P ι → List (P ⊕ ι)
  | leaf x => if hd x then [] else [.inr x]
  | node p l r => if (node p l r).Free hd then [.inl p] else l.open' ++ r.open'
theorem open_sub (t : Tr P ι) : (t.open' hd).Sublist t.adrs := by
  induction t with
  | leaf x => rw [open']; split <;> simp [adrs]
  | node p l r hl hr => rw [open']; split; exacts [by simp [adrs], (hl.append hr).cons _]
theorem length_open (t : Tr P ι) : (t.open' hd).length = t.count hd := by
  induction t with
  | leaf x => rw [open', count]; split <;> rfl
  | node p l r hl hr => rw [open', count]; unfold Free; split <;> simp [hl, hr]
variable [Inhabited Seed] (ω : (P ⊕ ι) ⊕ (P ⊕ ι) ⊕ Y → Seed) (u : P ⊕ ι → Seed)
theorem explain_open (t : Tr P ι) (hu : ∀ a ∈ t.adrs, u a = ω (.inl a)) (o) : let v := (t.open' hd).map fun a => ω (.inr (.inl a))
    t.seedAt hd u (v ++ o) = ω (t.place hd) ∧ (t.explain hd u (v ++ o)).2 = o ∧ ∀ p a b, (p, a, b) ∈ (t.explain hd u (v ++ o)).1 →
      ∃ x y, (p, false, x) ∈ t.arcs hd ∧ (p, true, y) ∈ t.arcs hd ∧ a = ω x ∧ b = ω y := by
  have top (t : Tr P ι) (hu : ∀ a ∈ t.adrs, u a = ω (.inl a)) (o) :
      t.seedAt hd u (((t.open' hd).map fun a => ω (.inr (.inl a))) ++ o) = ω (t.place hd) := by
    by_cases f : t.Free hd
    · rw [place, if_pos f]; refine (if_pos f).trans ?_
      cases t with
      | leaf x => rw [open', if_neg (f _ (by simp [leaves]))]; rfl
      | node => rw [open', if_pos f]; rfl
    · rw [place, if_neg f]; exact (if_neg f).trans (hu _ t.addr_mem)
  refine ⟨top t hu o, ?_⟩
  induction t generalizing o with
  | leaf x => simp only [explain, open']; split <;> simp
  | node p l r hl hr =>
    rw [explain, open', arcs]; unfold Free
    split
    · simp
    · have ul := fun a (m : a ∈ l.adrs) => hu a (by simp [adrs, m])
      have ur := fun a (m : a ∈ r.adrs) => hu a (by simp [adrs, m])
      simp only [List.map_append, List.append_assoc, (hl ul _).1, (hr ur _).1, top l ul, top r ur, List.mem_cons, List.mem_append,
        List.cons_append, true_and]
      rintro q a b (e | h | h)
      · cases e; exact ⟨_, _, .inl rfl, .inr (.inl rfl), rfl, rfl⟩
      · obtain ⟨x, y, c, d, e⟩ := (hl ul _).2 q a b h; exact ⟨x, y, .inr (.inr (.inl c)), .inr (.inr (.inl d)), e⟩
      · obtain ⟨x, y, c, d, e⟩ := (hr ur _).2 q a b h; exact ⟨x, y, .inr (.inr (.inr c)), .inr (.inr (.inr d)), e⟩
end Tr
/-- Distinct places of a uniform table give a uniform list. -/
theorem law_list {I M : Type} [Fintype I] [Fintype M] [Nonempty M] {l : List I} (n : l.Nodup) {k} (hk : l.length = k) :
    (unif (I → M)).map (l.map ·) = (unif (Fin k → M)).map List.ofFn := by
  subst hk
  induction l with
  | nil => simp [PMF.map_const]; exact (PMF.map_const _ _).trans (PMF.map_const _ _).symm
  | cons a l ih =>
    refine ext_mean fun φ => ?_
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
    have := fun y => congrArg (mean · fun v => φ (y :: v)) (ih n2)
    simp only [mean_map] at this ⊢
    rw [mean_unif_update a, mean_comm]
    erw [← mean_unif_congr (Fin.consEquiv fun _ : Fin (l.length + 1) => M), mean_unif_prod]
    refine congrArg _ (funext fun y => ?_)
    simp only [List.map_cons, update_self, Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, ← this]
    exact congrArg _ (funext fun ω => congrArg (fun v => φ (y :: v)) (List.map_congr_left fun b m => update_of_ne (fun e : b = a => n1 (e ▸ m)) ..))
end Vrf.Vole
