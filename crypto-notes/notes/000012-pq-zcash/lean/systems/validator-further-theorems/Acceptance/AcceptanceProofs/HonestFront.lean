import Acceptance.AcceptanceProofs.Prog
/-! Any list of honest items has calls on which front leaves a true claim. -/
set_option linter.deprecated false
namespace ByteValidator
namespace SealFront
variable {ι : Type} {W : ι → ℕ → ℕ → F}
theorem lay_all : ∀ gs : List (Grp ι), gs.Pairwise (fun g h => g.c + g.len ≤ h.c ∨ h.c + h.len ≤ g.c) → (∀ g ∈ gs, g.G.Wf ∧ ∀ t ∈ g.its, ∃ a, Item0 W g.G t a 0) →
    ∃ In, (∀ s, sites gs ≤ s → In s = padIn) ∧ ∀ g ∈ gs, ∀ i (l : i < g.its.size), Item0 W g.G g.its[i] In (g.c + i * g.s)
  | [], _, _ => ⟨_, fun _ _ => rfl, nofun⟩
  | g :: gs, .cons p q, h => by
    obtain ⟨In, x, y⟩ := lay_all gs q fun g m => h g (.tail _ m)
    obtain ⟨k, z⟩ := h g (.head _)
    have z : ∀ i, ∃ a, ∀ l : i < g.its.size, Item0 W g.G g.its[i] a 0 := fun i => by
      by_cases l : i < g.its.size
      exacts [(z _ (Array.getElem_mem l)).imp fun _ x _ => x, ⟨default, (absurd · l)⟩]
    choose a z using z
    refine ⟨fun m => if g.c ≤ m ∧ m < g.c + g.len then a ((m - g.c) / g.s) ((m - g.c) % g.s) else In m, fun s l => ?_, List.forall_mem_cons.2 ⟨fun i l => ?_, fun u m i l => ?_⟩⟩
    · have := max_le_iff.1 l
      exact (if_neg (by dsimp only at this; omega)).trans (x s this.2)
    · have b : Item0 W g.G g.its[i] (fun m => a i (m - (g.c + i * g.s))) (g.c + i * g.s) := by simpa only [Item0, Nat.add_sub_cancel_left, Nat.zero_add] using z i l
      have := g.site l
      have s : g.G.P.ncall ≤ g.s := by unfold Grp.s; split <;> omega
      refine b.congr k fun m v => (if_pos (by omega)).trans ?_
      rw [Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm, SealLevels.div_of (by omega), SealLevels.mod_of (by omega)]
    · have := u.site l
      have := p u m
      exact (y u m i l).congr (h u (.tail _ m)).1 fun m v => if_neg (by omega)
theorem groups_apart (zs : List (Prog × Array ι)) : (groups zs).Pairwise fun g h => g.c + g.len ≤ h.c ∨ h.c + h.len ≤ g.c := by
  unfold groups
  dsimp only
  generalize List.map _ (zs.filter _) = x
  have s : ∀ k (l : k < x.length) n, k < n → (((x.take k).filter (·.bat == x[k].bat)).map (·.len)).sum + x[k].len ≤ (((x.take n).filter (·.bat == x[k].bat)).map (·.len)).sum :=
    fun k l n m => le_trans (by rw [List.take_succ_eq_append_getElem l, List.filter_append, List.map_append, List.sum_append]; simp) ((((List.take_prefix_take_left m).sublist.filter _).map _).sum_le_sum fun _ _ => Nat.zero_le _)
  refine List.pairwise_map.2 (List.pairwise_iff_getElem.2 fun i j u v l => ?_)
  rw [List.length_zipIdx] at u v
  have a := s i u j l
  have b := s i u _ u
  have c := s j v _ v
  simp only [List.getElem_zipIdx, Nat.zero_add, List.take_length] at b c ⊢
  change _ + x[i].len ≤ _ ∨ _ + x[j].len ≤ _
  cases e : x[i].bat <;> cases f : x[j].bat <;> simp only [e, f, if_true, Bool.false_eq_true, if_false] at a b c ⊢ <;> omega
theorem groups_sub (zs : List (Prog × Array ι)) : (groups zs).map (fun g => (g.G, g.its)) = zs.filter (0 < ·.2.size) := by
  simp only [groups, List.map_map]
  exact (List.map_map (f := Prod.fst) (g := fun g : Grp ι => (g.G, g.its))).symm.trans (by rw [List.zipIdx_map_fst, List.map_map]; exact List.map_id _)
end SealFront
open SealFront
attribute [local irreducible] SealFront.covers Files.W Prog.wf
theorem front_any {f0 : Files Lib} {l : List Item} (c : covers [f0.x.pair, f0.x.full, f0.x.pair1, f0.x.full1]) (n : l.length ≤ 8192)
    (h : ∀ i ∈ l, (f0.on i.st.step).Full ∧ ∃ b e, MadeBy (f0.on i.st.step) i b e) : let gs := f0.groups l; ∃ In, (∀ s, sites gs ≤ s → In s = padIn) ∧
    FrontC (sites gs) (front (fun i => (f0.on i.st.step).wd (if i.st.step = 0 then f0.tb.pre else f0.tb1.pre) i) gs) In := by
  intro gs
  have e : gs.map _ = _ := groups_sub _
  have m : ∀ g ∈ gs, g.its.size ≤ 8192 ∧ ∀ t ∈ g.its, t ∈ l ∧ g.G = if t.pair then (f0.on t.st.step).x.pair else (f0.on t.st.step).x.full := fun g m => by
    obtain ⟨s, -, y⟩ := List.mem_flatMap.1 (List.mem_filter.1 (e ▸ List.mem_map_of_mem m)).1
    rcases List.mem_pair.1 y with y | y <;> obtain ⟨y, z⟩ := Prod.ext_iff.1 y <;> dsimp only at y z <;> rw [y, z] <;>
    exact ⟨((List.length_filter_le _ _).trans (List.length_filter_le _ _)).trans n, by simp +contextual⟩
  have sub : (gs.map (·.G)).Sublist [f0.x.pair, f0.x.full, f0.x.pair1, f0.x.full1] := by
    have := congrArg (List.map Prod.fst) e
    rw [List.map_map] at this
    exact (show gs.map (·.G) = _ from this) ▸ List.filter_sublist.map _
  refine (lay_all (W := fun t => (f0.on t.st.step).W t) gs (groups_apart _) fun g y => ⟨Prog.wf_of ?_, fun t z => ?_⟩).imp fun In x =>
    ⟨x.1, frontC (fun t => ?_) c le_rfl sub (fun g y => (m g y).1) In x.2⟩
  · unfold covers at c
    simp only [Bool.and_eq_true, List.all_eq_true] at c
    exact (c.1 _ (sub.subset (List.mem_map_of_mem y))).1.1
  · obtain ⟨ok, b, d, k⟩ := h t ((m g y).2 t z).1
    obtain ⟨a, -, v⟩ := (item_can ok k).2
    have := v a fun _ _ _ => rfl
    rw [← ((m g y).2 t z).2] at this
    unfold Item0 at this ⊢
    exact ⟨a, this⟩
  · rw [← apply_ite Tables.pre]; exact (f0.on _).wlin t
end ByteValidator
#print axioms ByteValidator.front_any
