import Vrf.Transparency.Proof.Correct.Desk
/-! # A rotation passes the carry check -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Alternating Function
variable {X Key S F Sh C Sd P : Type} [Field F] [Fintype F] [AddCommGroup Sh] [Inhabited C] {N : ℕ} {c : Cipher Key F Sh} {H : Hash X S F C Sd}
  {γ : Closing S F C (Option P × Option P) → (Fin 4 → F) × Sd} {k : Fin N → Key × Pub S F} {le : F → F → Bool}
  {v : View X S F Sh C P} {sh sh' : List (Says S F Sh)} {κ κ' : Key × Pub S F} {b : Bool} {t : Desk X Key S F C N}
theorem sum_places (l : List Sh) : ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm, ← ih]; rfl
theorem sum_numbered {α : Type} (f : α → Sh) (g : ℕ → Sh) (l : List α) : ∀ o,
    ((l.zipIdx o).map fun a => f a.1 + g a.2).sum = (l.map f).sum + ∑ i ∈ Finset.range l.length, g (o + i) := by
  induction l with
  | nil => simp
  | cons a l ih => intro o; simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ',
      add_assoc o, add_comm 1, add_zero]; abel
variable (c H) in
/-- The masks of a rotation. -/
def pads (κ : Key) (s : Sd) (n : ℕ) (i : Fin n) : F × F := (H.pad s i, c.E κ (H.pad s i))
theorem carried_closing {new : List (Item F C)} {e} {p : Pub S F} {known x πs} (nd : (new.map (·.y)).Nodup) : ∀ a ∈ new,
    (begins (P := P) (Sh := Sh) e (p, new.map fun a => (a.y, a.entry, a.takes.1), known, x, πs)).closing a.y = a.takes.1 := fun a i => by
  simp only [begins, List.find?_map]
  rcases f : new.find? _ with _ | a'
  · simpa using List.find?_eq_none.1 f a i
  · rw [List.inj_on_of_nodup_map nd (List.mem_of_find?_eq_some f) i (by simpa using List.find?_some f)]; rfl
theorem carried (set : Setting F Sh) {g : Gen S F Sh C (Option P × Option P)} {old new : List (Item F C)} {e known πs n o} {z : (Fin 4 → F) × Sd}
    (ho : o = old.length) (hn : n = old.length + new.length) (e₁ : g.pk = pk κ.2) (e₂ : g.entries = old.map (·.ent)) (gd : Good c H κ) (gd' : Good c H κ')
    (so : ∀ a ∈ old, Shut c H κ a) (sn : ∀ a ∈ new, Shut c H κ' a ∧ a.entry.kind = .carried) (nd : (new.map (·.y)).Nodup)
    (count : new.length = (old.filter (·.entry.kind ≠ .update)).length) (dis : (new.map (·.takes.1)).Nodup)
    (vac : ∀ a ∈ new, a.takes.1 ∉ old.map (·.y))
    (sum : (old.map fun a => c.G z.1 a.gives + if a.entry.kind = .update then c.G z.1 a.takes else 0).sum + (new.map fun a => c.G z.1 a.takes).sum = 0) :
    let l := old.zipIdx.map (carryRow c H.digest κ.2 z.1 (pads c H κ'.1 z.2 n) true)
    let l' := (new.zipIdx o).map (carryRow c H.digest κ'.2 z.1 (pads c H κ'.1 z.2 n) false)
    (∀ a ∈ l, ∃ s, .carry κ.2 κ'.2 z.1 s ∈ sh ∧ a ∈ s) → (∀ a ∈ l', ∃ s, .carry κ'.2 κ'.2 z.1 s ∈ sh ∧ a ∈ s) →
    H.Carried sh g (begins e (κ'.2, new.map fun a => (a.y, a.entry, a.takes.1), known, (l ++ l').map (·.share), πs)) z := by
  intro l l' p p'
  subst ho
  set g' := begins e (κ'.2, new.map fun a => (a.y, a.entry, a.takes.1), known, (l ++ l').map (·.share), πs) with hg
  have ca : g'.carried = new.map (·.ent) := by
    simp only [hg, begins, Gen.carried, List.map_map]
    exact List.filter_eq_self.2 fun a i => by replace i := List.mem_map.1 i; obtain ⟨a, i, rfl⟩ := i; exact decide_eq_true (sn a i).2
  have cl : ∀ a ∈ new, g'.closing a.y = a.takes.1 := carried_closing nd
  have len : g.entries.length + g'.carried.length = n := by simp [e₂, ca, hn]
  have pos {i} (h : i < n) : (i + 1) % n < n := Nat.mod_lt _ (by omega)
  refine ⟨by simp [ca, count, Gen.anchors, e₂, List.filter_map, comp_def, Item.ent], ?_, fun a i => ?_, ?_, fun a i => ?_, fun a i => ?_⟩
  · rwa [ca, List.map_map, List.map_congr_left (g := (·.takes.1)) cl]
  · replace i := List.mem_map.1 (ca ▸ i); obtain ⟨a, i, rfl⟩ := i
    rw [e₂, List.map_map]; exact (cl a i).symm ▸ vac a i
  · let m (i : ℕ) := c.short (if h : i < n then pads c H κ'.1 z.2 n ⟨i, h⟩ else 0).2
    have := sum_places ((l ++ l').map (·.share))
    rw [show ((l ++ l').map (·.share)).length = n by simp [l, l', hn]] at this
    rw [len]; refine this.trans ?_
    have a := sum_numbered (fun a : Item F C => c.G z.1 a.gives + if a.entry.kind = .update then c.G z.1 a.takes else 0)
      (fun i => m i + m ((i + 1) % n)) old 0
    have a' := sum_numbered (fun a : Item F C => c.G z.1 a.takes) (fun i => m i + m ((i + 1) % n)) new old.length
    have cy := cycle_sum set.2 n m
    conv_lhs at cy => rw [show Finset.range n = Finset.range (old.length + new.length) by rw [hn], Finset.sum_range_add]
    simp only [zero_add] at a
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    refine (congrArg₂ (· + ·) (Eq.trans ?_ a) (Eq.trans ?_ a')).trans (by rw [add_add_add_comm, sum, cy, add_zero]) <;>
      congr 2 <;> funext x <;> simp [carryRow, m]
  · rw [e₂, List.zipIdx_map] at i
    replace i := List.mem_map.1 i; obtain ⟨⟨a, j⟩, i, rfl⟩ := i
    obtain ⟨lt, e⟩ := List.mem_zipIdx' i
    obtain ⟨s, u, w⟩ := p _ (List.mem_map_of_mem i)
    refine ⟨s, by rwa [e₁, gd.1, show H.pub g'.pk = _ from gd'.1], ?_⟩
    have lt' : j < n := by omega
    have sh : g'.share j = (carryRow c H.digest κ.2 z.1 (pads c H κ'.1 z.2 n) true (a, j)).share := by
      simp [hg, begins, l, List.getElem?_append_left, lt, e]
    convert w using 1
    simp only [Hash.carryRow, len, sh, e₁, if_true, ← (so a (List.fst_mem_of_mem_zipIdx i)).h, Prod.map, Item.ent, id]
    simp [carryRow, lt', pos lt', pads]
    by_cases h : a.entry.kind = .carried <;> simp [h]
    congr
  · rw [ca, e₂, List.length_map, List.zipIdx_map] at i
    replace i := List.mem_map.1 i; obtain ⟨⟨a, j⟩, i, rfl⟩ := i
    obtain ⟨ge, lt, e⟩ := List.mem_zipIdx i
    obtain ⟨s, u, w⟩ := p' _ (List.mem_map_of_mem i)
    refine ⟨s, by rwa [show H.pub g'.pk = _ from gd'.1], ?_⟩
    have lt' : j < n := by omega
    have sh : g'.share j = (carryRow c H.digest κ'.2 z.1 (pads c H κ'.1 z.2 n) false (a, j)).share := by
      simp [hg, begins, l, l', List.getElem?_append_right, ge, show j - old.length < new.length by omega, e]
    have m := List.fst_mem_of_mem_zipIdx i
    convert w using 1
    simp only [Hash.carryRow, len, sh, show g'.pk = pk κ'.2 from rfl, Bool.false_eq_true, if_false, ← (sn a m).1.h, Prod.map, Item.ent, id, cl a m]
    simp [carryRow, lt', pos lt', pads]
    by_cases h : a.entry.kind = .carried <;> simp [h]
variable (c H) in
/-- The new anchors. -/
def renewed (κ : Key × Pub S F) (e : ℕ) (l : List (Slot X Key S F C)) : List (Slot X Key S F C × Item F C × Opening Key C) :=
  l.map fun s => (s, minted c H κ (spot c H κ s.x) s.last .carried default e)
variable (tr : ∀ x y z, le x y → le y z → le x z) (tot : ∀ x y, le x y || le y x)
include tr tot
theorem Grown.step_turn {j items} (h : Grown c H γ k le v j items sh) (e u) : Step v (v.turn le e u) := by
  have now : (v.turn le e u).g v.n = { v.g v.n with entries := (v.g v.n).entries.mergeSort fun a a' => le a.1 a'.1 } := by simp [View.turn]
  have pm := List.mergeSort_perm (v.g v.n).entries fun a a' => le a.1 a'.1
  have nd : ((v.g v.n).entries.map (·.1)).Nodup := by rw [h.entries, List.map_map]; exact h.nodup
  refine ⟨Nat.le_succ _, .inr ⟨_, rfl⟩, fun i l => by simp [View.turn, l.ne, (l.trans_le (Nat.le_succ _)).ne], ?_, fun x _ => ?_,
    fun i a a' => by rw [le_antisymm a' a]; simp [View.turn, begins], fun _ i _ => i⟩ <;> rw [now]
  · refine ⟨rfl, rfl, rfl, rfl, rfl, (List.Sublist.eq_of_length ?_ (pm.filter _).length_eq.symm).symm⟩
    have := (List.sublist_mergeSort (le := fun a a' : F × Entry F C => le a.1 a'.1) (fun _ _ _ => tr _ _ _) (fun _ _ => tot _ _)
      h.order List.filter_sublist).filter (·.2.kind = .carried)
    rwa [Gen.carried, List.filter_filter, show (fun a : F × Entry F C => (decide (a.2.kind = .carried) && decide (a.2.kind = .carried))) =
      fun a => decide (a.2.kind = .carried) by simp] at this
  · funext y; refine Option.ext fun a => ?_
    rw [at_mem ((pm.map _).nodup_iff.2 nd), at_mem nd, pm.mem_iff]
theorem Grown.turn (set : Setting F Sh) (h : Grown c H γ k le v t.gen t.items sh) (n : Names c H b v t) (e₁ : t.pub = (k t.gen).2) {j : Fin N}
    (hj : j.val = t.gen + 1) (gd : Good c H (k j)) (e known πs) (cl : ¬ Clash t (t.slots.map fun s => spot c H (k j) s.x)) (m : sh ⊆ sh') :
    let r := renewed c H (k j) e t.slots
    let old := sorted le t.items; let new := sorted le (r.map (·.2.1))
    let an := new.map fun a => (a.y, a.entry, a.takes.1)
    let z := γ (Anchored.pk t.pub, Anchored.pk (k j).2, old.map fun a => (a.y, a.entry), an, known)
    let w := pads c H (k j).1 z.2 (t.items.length + r.length)
    let l := old.zipIdx.map (carryRow c H.digest t.pub z.1 w true)
    let l' := (new.zipIdx t.items.length).map (carryRow c H.digest (k j).2 z.1 w false)
    let v' := v.turn le e ((k j).2, an, known, (l ++ l').map (·.share), πs)
    (∀ a ∈ l, ∃ s, .carry t.pub (k j).2 z.1 s ∈ sh' ∧ a ∈ s) → (∀ a ∈ l', ∃ s, .carry (k j).2 (k j).2 z.1 s ∈ sh' ∧ a ∈ s) →
    (∀ a ∈ new.map (·.anchorRow), ∃ s, .anchors (k j).2 s ∈ sh' ∧ a ∈ s) →
    Grown c H γ k le v' j new sh' ∧ Names c H b v' (turned le t j (k j).2 r) := by
  intro r old new an z w l l' v' p₁ p₂ p₃
  have st : Step v v' := h.step_turn tr tot ..
  simp only [Clash, not_or, not_not, not_exists, not_and] at cl
  have po : old.Perm t.items := List.mergeSort_perm ..
  have pn : new.Perm (r.map (·.2.1)) := List.mergeSort_perm ..
  have mem {a} (i : a ∈ new) : ∃ s ∈ t.slots, (minted c H (k j) (spot c H (k j) s.x) s.last .carried default e).1 = a := by
    simpa [r, renewed] using pn.subset i
  have sn a (i : a ∈ new) : Shut c H (k j) a ∧ a.entry.kind = .carried := by
    obtain ⟨s, hs, rfl⟩ := mem i; exact ⟨⟨rfl, _, (n.kept s hs).name, rfl⟩, rfl⟩
  have nd : (new.map (·.y)).Nodup := (pn.map _).nodup_iff.2 (by simpa [r, renewed, comp_def, minted] using cl.1)
  have g₁ : v'.g (v.n + 1) = begins e ((k j).2, an, known, (l ++ l').map (·.share), πs) := update_self ..
  have g₀ : (v'.g v.n).entries = old.map (·.ent) := by
    simp only [v', View.turn, update_of_ne (Nat.succ_ne_self _).symm, update_self, h.entries]
    exact (List.map_mergeSort (f := Item.ent) fun _ _ _ _ => rfl).symm
  have en : (v'.g v'.n).entries = new.map (·.ent) := (congrArg Gen.entries g₁).trans List.map_map
  have ca : (v'.g v'.n).carried = new.map (·.ent) := by
    rw [Gen.carried, en]
    exact List.filter_eq_self.2 fun a i => by replace i := List.mem_map.1 i; obtain ⟨a, i, rfl⟩ := i; exact decide_eq_true (sn a i).2
  have sta : (v'.g v'.n).start = e := congrArg Gen.start g₁
  refine ⟨⟨hj ▸ congrArg (· + 1) h.gen, gd, congrArg Gen.pk g₁, en, nd, fun a i => (sn a i).1, fun a i _ => .inr (p₃ _ (List.mem_map_of_mem i)),
    (st.alike (Nat.zero_le _)).carried.trans h.first, sta ▸ List.mem_cons_self, fun a i => ?_, ?_, fun i lt => ?_,
    fun r i => (h.records r i).imp_right (List.mem_cons_of_mem _), fun t => h.rising (st.timely t)⟩,
    n.neat.turned le (by simp [r, renewed, comp_def]) fun a i => ?_, ?_, fun s i => ?_, fun x i => n.free x (by simpa [turned, r, renewed] using i)⟩
  · obtain ⟨s, -, rfl⟩ := mem i; rw [sta]; exact ⟨⟨_, List.mem_cons_self⟩, fun _ => rfl, fun _ => le_rfl⟩
  · rw [ca, List.pairwise_map]; exact List.pairwise_mergeSort (le := fun a a' : Item F C => le a.y a'.y) (fun _ _ _ => tr _ _ _) (fun _ _ => tot _ _) _
  · rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
    · exact h.step st m i lt
    have pk₀ := st.now.pk.trans h.pk
    have late (t : v'.Timely) d (i : d ∈ v.clock) : d.1 < (v'.g (v.n + 1)).start := sta ▸ (List.rel_of_pairwise_cons t i).2 (.inl rfl)
    refine ⟨?_, fun t => ⟨st.now.start ▸ late t _ h.start, fun d => (h.mono m).audited (st.timely t) d (late t) st.now
      (by rw [g₀, h.entries]; exact po.map _)⟩⟩
    rw [show γ (closing (v'.g v.n) (v'.g (v.n + 1))) = z from ?_, g₁]
    · simp only [l, e₁] at p₁ ⊢
      refine carried set po.length_eq.symm (by simp [old, new, sorted]) pk₀ g₀ h.good gd (fun a i => h.sealed a (po.subset i)) sn nd
        (by rw [(po.filter _).length_eq, n.count]; simp [new, sorted, r, renewed])
        ((pn.map _).nodup_iff.2 (by simpa [r, renewed, comp_def, minted] using cl.2.1)) (fun a i u => ?_) ?_ p₁ p₂
      · obtain ⟨s, hs, rfl⟩ := mem i
        exact cl.2.2 _ (List.mem_map_of_mem hs) ((po.map _).subset u)
      · rw [(po.map _).sum_eq, (pn.map _).sum_eq, List.sum_map_add, n.neat.links, add_right_comm (List.sum _) (List.sum _) (List.sum _), set.2, zero_add]
        simp only [r, renewed, List.map_map]; exact set.2 _
    · have cy := (carried_closing (e := e) (known := known) (x := (l ++ l').map (·.share)) (πs := πs) (p := (k j).2) nd)
      simp only [closing, pk₀, g₀, show (v'.g (v.n + 1)).carried = _ from ca, z, e₁]
      rw [g₁, List.map_map]
      exact congrArg (fun x => γ (_, _, _, x, _)) (List.map_congr_left fun a i => congrArg (a.y, a.entry, ·) (cy a i))
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 i; rfl
  · rw [show (turned le t j (k j).2 r).items = new from rfl, List.filter_eq_self.2 fun a i => by simp [(sn a i).2]]; simp [turned, new, sorted]
  · simp only [turned, r, renewed, List.map_map] at i
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 i
    have o := n.kept s hs
    have rb : rebuild c H s.x (Anchored.pk (k j).2) (spot c H (k j) s.x) s.last.2.2 _ = _ := rebuild_minted (kind := .carried) (com := default) (e := e) o.name
    refine ⟨o.name, ⟨rfl, rfl⟩, fun a i => ⟨_, pn.symm.subset ?_, (congrArg Prod.fst (List.mem_singleton.1 i)).trans rb⟩, ⟨_, _, rfl, nofun, nofun, o.back⟩,
      o.back, o.all, ?_⟩
    · simp only [r, renewed, List.map_map]; exact List.mem_map_of_mem hs
    · simp only [Answer.history, Answer.rebuilt, follow, comp_def, List.map_append, List.map_map, List.filter_append, List.map_reverse]
      rw [show List.map _ s.all = _ from o.all, List.filter_eq_self.2 fun a i => ?_]
      · simp [rebuild, minted]; rfl
      · replace i := List.mem_map.1 (List.mem_reverse.1 i); obtain ⟨a, i, rfl⟩ := i
        simpa using (h.records a (List.mem_filter.1 i).1).1
end Vrf.Transparency.Anchored
