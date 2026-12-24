import Vrf.Hash.Clock.Proof.Many.Repeat
/-! Coinciding seeds, second preimages and the bound for the game on values, for many owners. -/
noncomputable section
namespace Vrf.Hash.Clock.Crowd
open Classical Common Common.Ahead Function Shape Vrf.Ahead
open scoped ENNReal
variable {s : Shape} {Msg α O P : Type} {L : Place O s Msg P} {y : Vals O s}

theorem bare_src {y y' : Name s → Node} {z z'} {q : Point s Msg} (h : pt y z = .inl q) (h' : pt y' z' = .inl q) (b : q.Bare) :
    (∃ k k' : Fin s.R, sd y k = sd y' k') ∨ ∃ k k', y (.ks k) = y' (.ks k') := by
  have e := h.trans h'.symm
  rcases z with k | k | ⟨k, i, j⟩ | ⟨k, j⟩ | k | k <;> simp only [pt] at h <;> (try split_ifs at h) <;> cases h <;> (try cases b) <;>
    rcases z' with k' | k' | ⟨k', i', j'⟩ | ⟨k', j'⟩ | k' | k' <;> simp only [pt] at h' <;> (try split_ifs at h') <;>
    simp only [Sum.inl.injEq, reduceCtorEq, Point.next.injEq, Point.seed.injEq, Point.clock.injEq, Point.start.injEq] at h'
  · have := k.2; have := k'.2; exact .inl ⟨⟨k - 1, by omega⟩, ⟨k' - 1, by omega⟩, h'.symm⟩
  · exact .inl ⟨⟨_, run_lt k⟩, ⟨_, run_lt k'⟩, h'.1.symm⟩
  · exact .inr ⟨_, _, h'.1.symm⟩
  · exact .inl ⟨⟨_, run_lt k⟩, ⟨_, run_lt k'⟩, h'.1.symm⟩
theorem PT_inj (a : ∀ k k' : O × Fin s.R, y (k.1, .seed (.ofNat _ k.2)) = y (k'.1, .seed (.ofNat _ k'.2)) → k = k')
    (b : ∀ k k' : O × s.Key, y (k.1, .ks k.2) = y (k'.1, .ks k'.2) → k = k') : Injective (PT L y) := by
  rintro ⟨u, z⟩ ⟨u', z'⟩ e
  have one : Injective (pt (Msg := Msg) (curry y u)) := pt_inj (fun k k' e => congrArg Prod.snd (a (u, k) (u, k') e))
    fun k k' e => congrArg Prod.snd (b (u, k) (u, k') e)
  simp only [PT] at e
  cases h : pt (Msg := Msg) (curry y u) z <;> cases h' : pt (Msg := Msg) (curry y u') z' <;> rw [h, h'] at e <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at e
  · obtain ⟨rfl, c⟩ := L.sep _ _ _ _ e
    obtain rfl : u = u' := c.elim id fun c => (bare_src h h' c).elim (fun ⟨k, k', e⟩ => congrArg Prod.fst (a (u, k) (u', k') e))
      fun ⟨k, k', e⟩ => congrArg Prod.fst (b (u, k) (u', k') e)
    rw [one (h.trans h'.symm)]
  · obtain ⟨rfl, rfl⟩ := e
    rw [one (h.trans h'.symm)]
theorem pairs {Z ι : Type} [Finite Z] [Fintype ι] (f : ι → Z) (hf : Injective f) :
    (mean (U (Z → Node)) fun y => ind (¬ ∀ k k', y (f k) = y (f k') → k = k')) ≤ (Fintype.card ι) ^ 2 / 2 ^ 256 := by
  calc _ ≤ mean (U (Z → Node)) fun y => ∑ v : ι × ι, ind (v.1 ≠ v.2 ∧ y (f v.1) = y (f v.2)) :=
        mean_mono _ fun y _ => le_trans (ind_mono fun h => by
          simp only [not_forall] at h; obtain ⟨k, k', e, n⟩ := h; exact ⟨(k, k'), Finset.mem_univ _, n, e⟩) (ind_exists_mem_le _ _)
    _ ≤ _ := by
      rw [mean_sum]
      refine (Finset.sum_le_card_nsmul _ _ ((2 : ℝ≥0∞) ^ 256)⁻¹ fun v _ => ?_).trans (by simp [div_eq_mul_inv, sq])
      by_cases n : v.1 = v.2
      · simp [n]
      · simp only [ne_eq, n, not_false_eq_true, true_and]; rw [U_two (hf.ne n), card_node]
theorem apart [Finite O] : (mean (U (Vals O s)) fun y => ind (¬ Injective (PT L y))) ≤ .ofReal ((Nat.card O : ℝ) ^ 2 * s.clash) := by
  have := Fintype.ofFinite O
  refine (mean_ind_mono _ fun y _ n => ?_).trans ((mean_ind_or_le ..).trans ((add_le_add
    (pairs (fun k : O × Fin s.R => (k.1, Name.seed (.ofNat _ k.2))) fun k k' e => ?_)
    (pairs (fun k : O × s.Key => (k.1, Name.ks k.2)) fun _ _ e => by simpa [Prod.ext_iff] using e)).trans (le_of_eq ?_)))
  · exact not_and_or.1 fun h => n (PT_inj h.1 h.2)
  · have := congrArg Fin.val (Name.seed.inj (congrArg Prod.snd e))
    rw [ofNat_val (Nat.lt_succ_of_lt k.2.2), ofNat_val (Nat.lt_succ_of_lt k'.2.2), ← Fin.ext_iff] at this
    exact Prod.ext (Prod.mk.inj e).1 this
  · rw [Shape.clash, ← mul_div_assoc, mul_add, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.add_div, ← mul_pow, ← mul_pow]
    simp [ENNReal.ofReal_pow, ENNReal.ofReal_mul, mul_pow]

variable (L) in
def real (y : Vals O s) (D : Grid O s Msg) (T : P ⊕ O × Name s → Node) : P → Node :=
  extend (PT L y) y (extend (fun v => .inl (DPT L y v)) (cur.symm D) T) ∘ .inl
variable {D : Grid O s Msg} {T T' : P ⊕ O × Name s → Node}
theorem dpt_one : Injective fun v => (Sum.inl (DPT L y v) : P ⊕ O × Name s) := fun v v' e => by
  obtain ⟨a, b⟩ := L.sep _ _ _ _ (Sum.inl.inj e)
  have := dpt_inj a
  exact Prod.ext (Prod.ext (b.resolve_right id) (Prod.mk.inj this).1) (Prod.mk.inj this).2
theorem read_true (h : Injective (PT L y)) (a : All O s Msg) : read L y D T a true = real L y D T := funext fun p => by
  rw [read, look_all h fun _ => .inl rfl, look_all dpt_one fun _ => .inl rfl]; rfl
theorem rows_real (u) : rows (real L y D T ∘ L.put u) (curry y u) = curry D u := by
  funext k i c
  refine (extend_apply' _ _ _ ?_).trans (dpt_one.extend_apply _ _ ((u, k), i, c))
  rintro ⟨z, e⟩
  obtain ⟨q, e, b⟩ := PT_inl.1 e
  obtain ⟨rfl, -⟩ := L.sep _ _ _ _ b
  generalize z.2 = z at e
  cases z <;> simp only [pt] at e <;> (try split_ifs at e) <;> cases e
theorem read_at {a : All O s Msg} {p} (h : T (.inl p) = T' (.inl p)) : read L y D T a true p = read L y D T' a true p :=
  look_congr (fun _ => .rfl) (fun _ _ _ => rfl) (look_congr (fun _ => .rfl) (fun _ _ _ => rfl) h)
theorem addr_salted {p : Point s Msg} {z} (h : addr p = some z) : ¬ p.Bare := by cases p <;> first | exact id | cases h

variable [Nonempty O] [Finite O] [Finite Msg] [Finite P] {A : Player (Tell.Reply (s := s) (Msg := Msg) (O := O)) P Node α} {x e : ℝ}
theorem second (hP : Rule A μ x e) :
    (mean (U (Vals O s × Grid O s Msg)) fun w => mean (U (P ⊕ O × Name s → Node)) fun T =>
      val (host (send w.1 w.2) fun a => read L w.1 w.2 T a true) (fun _ a => ind (Injective (PT L w.1) ∧
        ∃ f ∈ (a.1 a.2).last, f.1 < s.N ∧ Abs.Accepts (real L w.1 w.2 T ∘ L.put a.2) (curry w.1 a.2) f ∧
          ¬ Abs.Own (curry w.1 a.2) (curry w.2 a.2) f)) A begin) ≤ .ofReal ((√(s.checks * μ + e) + x) ^ 2) := by
  let B (w : Vals O s × Grid O s Msg) : P ⊕ O × Name s → Set Node := Sum.elim
    (fun p => {v | ∃ z, addr (src L p).2 = some z ∧ pt (curry w.1 (src L p).1) z ≠ .inl (src L p).2 ∧
      cut 16 v = cut 16 (w.1 ((src L p).1, z))}) fun _ => ∅
  have sub : ∀ w p, ∃ d, ∀ v ∈ B w p, cut 16 v = d := by
    rintro w (p | z)
    · exact ⟨(addr (src L p).2).elim 0 fun z => cut 16 (w.1 ((src L p).1, z)), fun v ⟨z, a, _, c⟩ => by rw [a]; exact c⟩
    · exact ⟨0, fun _ h => h.elim⟩
  refine search hP (by positivity) _ _ B (fun w _ => send w.1 w.2) (fun w T a => read L w.1 w.2 T a true) (fun _ _ => .inl) _
    (fun w T _ a => (a.1 a.2).last.elim [] fun f =>
      (root (noted (real L w.1 w.2 T ∘ L.put a.2)) f.1 f.2.1 f.2.2).2.map fun p => .inl (L.put a.2 p)) _
    (fun w p => (sub w p).elim fun d h => (cut_ne d).imp fun v n k => n (h v k))
    (fun w p => (sub w p).elim fun d h => (mean_ind_mono _ fun v _ => h v).trans (cut_rare d).le) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => read_at) (fun w T _ a => ?_) fun w T T' _ a av ag ⟨i, f, l, lt, acc, n⟩ => n ?_
  · cases (a.1 a.2).last with
    | none => exact Nat.zero_le _
    | some f => exact (List.length_map _).trans_le (le_trans (cost_root (Cost.log _) (H := noted (real L w.1 w.2 T ∘ L.put a.2)) (a := 1)
        (fun _ => le_rfl) f.1 f.2.1 f.2.2) (one_mul _).le)
  · have v : Avoids (real L w.1 w.2 T' ∘ L.put a.2) (curry w.1 a.2) := fun p z b c => by
      by_contra k
      have sp := src_salted (L := L) (u := a.2) (addr_salted b)
      refine av (.inl (L.put a.2 p)) ⟨z, by rwa [sp], by rwa [sp], ?_⟩
      rw [sp]; refine Eq.trans ?_ c
      rw [comp_apply, real, comp_apply, extend_apply', extend_apply']
      · rintro ⟨_, e⟩; obtain ⟨rfl, -⟩ := L.sep _ _ _ _ (Sum.inl.inj e); cases b
      · rintro ⟨⟨u, z'⟩, e⟩
        obtain ⟨q, e1, j⟩ := PT_inl.1 e
        obtain ⟨rfl, j1⟩ := L.sep _ _ _ _ j
        obtain rfl : u = a.2 := j1.resolve_right (addr_salted b)
        exact k (addr_pt e1 b ▸ e1)
    have loc := sim_root (Sim.local (real L w.1 w.2 T ∘ L.put a.2) (real L w.1 w.2 T' ∘ L.put a.2))
      (H := noted (real L w.1 w.2 T' ∘ L.put a.2)) (H' := real L w.1 w.2 T ∘ L.put a.2)
      (fun p h => h p (.head _)) f.1 f.2.1 f.2.2 fun p m => by
        rw [comp_apply, comp_apply, ← read_true i a, ← read_true i a]
        exact read_at (ag _ (.inr (by rw [show (a.1 a.2).last = some f from l]; exact List.mem_map_of_mem m)))
    have r := v.root ((sim_root (Sim.value _) (H := noted (real L w.1 w.2 T' ∘ L.put a.2)) (H' := real L w.1 w.2 T' ∘ L.put a.2)
      (fun _ => rfl) ..).symm.trans (loc.symm.trans acc))
    have d : (real L w.1 w.2 T' ∘ L.put a.2) (.digest (f.2.2.key f.1) f.2.2.clock (.ofNat _ f.1) f.2.1 f.2.2.ctr) =
        curry w.2 a.2 (f.2.2.key f.1) (.ofNat _ f.1, f.2.1) f.2.2.ctr := by
      rw [r.1]; exact (congrArg _ (dpt_slot _ lt ..).symm).trans (congrFun₃ (rows_real a.2) ..)
    rw [d] at r; exact r
end Vrf.Hash.Clock.Crowd
