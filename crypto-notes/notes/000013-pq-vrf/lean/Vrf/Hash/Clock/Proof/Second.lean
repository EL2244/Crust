import Vrf.Hash.Clock.Proof.Repeat
import Vrf.Hash.Clock.Proof.Passes
/-! Coinciding seeds, and second preimages. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Common.Ahead Function Shape Vrf.Ahead
open scoped ENNReal
variable {s : Shape} {Msg α : Type} {y : Name s → Node}

theorem pt_inj (a : ∀ k k' : Fin s.R, sd y k = sd y k' → k = k') (b : ∀ k k', y (.ks k) = y (.ks k') → k = k') :
    Injective (pt (Msg := Msg) y) := by
  have key : ∀ k k' : s.Key, sd y (k / s.m) = sd y (k' / s.m) → Fin.ofNat s.m k = Fin.ofNat s.m k' → k = k' := fun k k' e o => by
    rw [← key_self k, ← key_self k', o, show (k : ℕ) / s.m = k' / s.m from congrArg Fin.val (a ⟨_, run_lt k⟩ ⟨_, run_lt k'⟩ e)]
  have pre : ∀ {n : ℕ} [NeZero n] (j j' : Fin n), j.1 ≠ 0 → j'.1 ≠ 0 → Fin.ofNat n (j - 1) = Fin.ofNat n (j' - 1) → j = j' :=
    fun j j' h h' e => by
      have := j.2; have := j'.2; have := congrArg Fin.val e
      rw [ofNat_val (by omega), ofNat_val (by omega)] at this; exact Fin.ext (by omega)
  rintro (k | k | ⟨k, i, j⟩ | ⟨k, j⟩ | k | k) (k' | k' | ⟨k', i', j'⟩ | ⟨k', j'⟩ | k' | k') e <;> simp only [pt] at e <;>
    (try split_ifs at e with h h' h') <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Point.next.injEq,
      Point.seed.injEq, Point.clock.injEq, Point.start.injEq, Point.step.injEq, Point.tick.injEq, Point.leaf.injEq,
      Point.node.injEq] at e
  · exact e
  · have := k.2; have := k'.2
    have := congrArg Fin.val (a ⟨k - 1, by omega⟩ ⟨k' - 1, by omega⟩ e)
    exact congrArg _ (Fin.ext (by dsimp only at this; omega))
  · rw [key _ _ e.1 e.2]
  · rw [b _ _ e.1, e.2, Fin.ext (h.trans h'.symm)]
  · rw [e.1, e.2.1, pre _ _ h h' e.2.2.1]
  · rw [key _ _ e.1 e.2, Fin.ext (h.trans h'.symm)]
  · rw [e.1, pre _ _ h h' e.2.1]
  · rw [e.1]
  · exact e
  · rw [e.1]
theorem pairs {ι : Type} [Fintype ι] (f : ι → Name s) (hf : Injective f) :
    (mean (U (Name s → Node)) fun y => ind (¬ ∀ k k', y (f k) = y (f k') → k = k')) ≤ (Fintype.card ι) ^ 2 / 2 ^ 256 := by
  calc _ ≤ mean (U (Name s → Node)) fun y => ∑ v : ι × ι, ind (v.1 ≠ v.2 ∧ y (f v.1) = y (f v.2)) :=
        mean_mono _ fun y _ => le_trans (ind_mono fun h => by
          simp only [not_forall] at h; obtain ⟨k, k', e, n⟩ := h; exact ⟨(k, k'), Finset.mem_univ _, n, e⟩) (ind_exists_mem_le _ _)
    _ ≤ _ := by
      rw [mean_sum]
      refine (Finset.sum_le_card_nsmul _ _ ((2 : ℝ≥0∞) ^ 256)⁻¹ fun v _ => ?_).trans (by simp [div_eq_mul_inv, sq])
      by_cases n : v.1 = v.2
      · simp [n]
      · simp only [ne_eq, n, not_false_eq_true, true_and]; rw [U_two (hf.ne n), card_node]
theorem apart : (mean (U (Name s → Node)) fun y => ind (¬ Injective (pt (Msg := Msg) y))) ≤ .ofReal s.clash := by
  refine (mean_ind_mono _ fun y _ n => ?_).trans ((mean_ind_or_le ..).trans ((add_le_add
    (pairs (fun k : Fin s.R => .seed (.ofNat _ k)) fun k k' e => ?_) (pairs .ks fun _ _ => Name.ks.inj)).trans (le_of_eq ?_)))
  · exact not_and_or.1 fun h => n (pt_inj h.1 h.2)
  · have := congrArg Fin.val (Name.seed.inj e)
    rwa [ofNat_val (Nat.lt_succ_of_lt k.2), ofNat_val (Nat.lt_succ_of_lt k'.2), ← Fin.ext_iff] at this
  · rw [Shape.clash, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.add_div]
    simp [ENNReal.ofReal_pow]

/-- The table T, programmed with the values y and the digests D. -/
def real (y : Name s → Node) (D : Rows s Msg) (T : Point s Msg ⊕ Name s → Node) : Point s Msg → Node :=
  extend (pt y) y (extend (fun v => .inl (dpt y v)) (Abs.cur.symm D) T) ∘ .inl
variable {D : Rows s Msg} {T T' : Point s Msg ⊕ Name s → Node}
theorem dpt_one : Injective fun v => (Sum.inl (dpt y v) : Point s Msg ⊕ Name s) := fun _ _ e => dpt_inj (Sum.inl.inj e)
theorem read_true (h : Injective (pt (Msg := Msg) y)) (u : Abs s Msg) : u.read y D T true = real y D T := funext fun p => by
  rw [Abs.read, look_all h fun _ => .inl rfl, look_all dpt_one fun _ => .inl rfl]; rfl
theorem rows_real : rows (real y D T) y = D := by
  funext k i c
  refine (extend_apply' _ _ _ ?_).trans (dpt_one.extend_apply _ _ (k, i, c))
  rintro ⟨z, e⟩
  cases z <;> simp only [pt] at e <;> (try split_ifs at e) <;> cases e
theorem read_at {u : Abs s Msg} {p} (h : T (.inl p) = T' (.inl p)) : u.read y D T true p = u.read y D T' true p :=
  look_congr (fun _ => .rfl) (fun _ _ _ => rfl) (look_congr (fun _ => .rfl) (fun _ _ _ => rfl) h)
/-- A run reads the hash at its listed points alone. -/
def Sim.local {P N : Type} (g g' : P → N) : Sim (Log P) Id where
  rel u a := (∀ p ∈ u.2, g p = g' p) → a = u.1
  pure _ _ := rfl
  bind := fun {_ _ u _ _ _} h k e => by
    cases h fun p i => e p (List.mem_append_left _ i)
    exact k u.1 fun p i => e p (List.mem_append_right _ i)
def Abs.Accepts (g : Point s Msg → Node) (y : Name s → Node) (f : Forged s Msg) : Prop :=
  root (M := Id) g f.1 f.2.1 f.2.2 = some (roots y (s.tree (f.2.2.key f.1)))

theorem second [Finite Msg] {P : Player (Say.Reply (s := s) (Msg := Msg)) (Point s Msg) Node α} {x e : ℝ} (hP : Rule P μ x e) :
    (mean (U ((Name s → Node) × Rows s Msg)) fun w => mean (U (Point s Msg ⊕ Name s → Node)) fun T =>
      val (host (Abs.send w.1 w.2) fun u => u.read w.1 w.2 T true) (fun _ u => ind (Injective (pt (Msg := Msg) w.1) ∧
        ∃ f ∈ u.last, f.1 < s.N ∧ Abs.Accepts (real w.1 w.2 T) w.1 f ∧ ¬ Abs.Own w.1 w.2 f)) P Abs.start) ≤
      .ofReal ((√(s.checks * μ + e) + x) ^ 2) := by
  let A (w : (Name s → Node) × Rows s Msg) : Point s Msg ⊕ Name s → Set Node := Sum.elim
    (fun p => {v | ∃ z, addr p = some z ∧ pt w.1 z ≠ .inl p ∧ cut 16 v = cut 16 (w.1 z)}) fun _ => ∅
  have sub : ∀ w p, ∃ d, ∀ v ∈ A w p, cut 16 v = d := by
    rintro w (p | z)
    · exact ⟨(addr p).elim 0 fun z => cut 16 (w.1 z), fun v ⟨z, a, _, c⟩ => by rw [a]; exact c⟩
    · exact ⟨0, fun _ h => h.elim⟩
  refine search hP (by positivity) _ _ A (fun w _ => Abs.send w.1 w.2) (fun w T u => u.read w.1 w.2 T true) (fun _ _ => .inl) _
    (fun w T _ u => u.last.elim [] fun f => (root (noted (real w.1 w.2 T)) f.1 f.2.1 f.2.2).2.map .inl) _
    (fun w p => (sub w p).elim fun d h => (cut_ne d).imp fun v n k => n (h v k))
    (fun w p => (sub w p).elim fun d h => (mean_ind_mono _ fun v _ => h v).trans (cut_rare d).le) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => read_at) (fun w T _ u => ?_) fun w T T' _ u av ag ⟨i, f, l, lt, acc, n⟩ => n ?_
  · cases u.last with
    | none => exact Nat.zero_le _
    | some f => exact (List.length_map _).trans_le (le_trans (cost_root (Cost.log _) (H := noted (real w.1 w.2 T)) (a := 1)
        (fun _ => le_rfl) f.1 f.2.1 f.2.2) (one_mul _).le)
  · have v : Avoids (real w.1 w.2 T') w.1 := fun p z a c => by
      by_contra k
      refine av (.inl p) ⟨z, a, k, Eq.trans ?_ c⟩
      rw [real, comp_apply, extend_apply' _ _ _ fun ⟨z', e⟩ => k (addr_pt e a ▸ e), extend_apply']
      rintro ⟨_, e⟩; cases e; cases a
    have loc := sim_root (Sim.local (real w.1 w.2 T) (real w.1 w.2 T')) (H := noted (real w.1 w.2 T')) (H' := real w.1 w.2 T)
      (fun p h => h p (.head _)) f.1 f.2.1 f.2.2 fun p m => by
        rw [← read_true i u, ← read_true i u]
        exact read_at (ag _ (.inr (by rw [show u.last = some f from l]; exact List.mem_map_of_mem m)))
    have r := v.root ((sim_root (Sim.value _) (H := noted (real w.1 w.2 T')) (H' := real w.1 w.2 T') (fun _ => rfl) ..).symm.trans
      (loc.symm.trans acc))
    have d : real w.1 w.2 T' (.digest (f.2.2.key f.1) f.2.2.clock (.ofNat _ f.1) f.2.1 f.2.2.ctr) =
        w.2 (f.2.2.key f.1) (.ofNat _ f.1, f.2.1) f.2.2.ctr := by
      rw [r.1]; exact (congrArg _ (dpt_slot _ lt ..).symm).trans (congrFun₃ rows_real ..)
    rw [d] at r; exact r
end Vrf.Hash.Clock
