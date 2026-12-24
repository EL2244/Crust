import Vrf.Math.Late.Proof.Drawn
/-! # Fresh prefixes -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open scoped ENNReal
open Vrf.Math (fixed_pure fixed_seq fixed_call fixed_sample)
attribute [-instance] instDecidableEqSum
variable {G Z St P K A D α : Type} {RG : G → Type} {V : Z → Type}
theorem length_le {side : Table RG} {once : Prop} {rep : A → Option P} {look sv} {o : Ask G Z St Unit → Bool}
    (ho : ∀ s u, o (.prove s u)) {p : Asker RG V St Unit P α} {n : ℕ} (calls : Law.Calls o p n) :
    ∀ r ∈ (lawWith (counter side once rep look sv) p []).support, r.2.length ≤ n := fun r hr => by
  obtain ⟨m, hm⟩ : ∃ m, r.2.length + m ≤ n :=
    lawWith_inv_calls (Inv := fun m l => List.length l + m ≤ n) (fun x l m hm i r hr => by
      cases x with
      | prove s u => rw [ho] at hm ⊢; rcases mem_counter hr with e | ⟨_, _, -, -, e⟩ <;> simp [e] at hm ⊢ <;> omega
      | _ => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact le_trans (by simp) i) calls (by simp) r hr
  omega
namespace Drawn
/-- A note keeps the prefix, the new table and the record of the left game. -/
abbrev Note (V : Z → Type) (P K D : Type) := D × Table V × Out V P K
variable (pre : Z → Option D) (f : Table V → St → D → PMF (Out V P K)) (n : ℕ)
def wide (y : Note V P K D) : Over V := fun z => (y.2.2.writes z).or (if pre z = some y.1 then some (y.2.1 z) else none)
def rightOf (y : Note V P K D) : Out V P K := { y.2.2 with writes := wide pre y }
def keyOf (y : Note V P K D) : Out V P D := ⟨y.2.2.reply, some y.1, wide pre y, False⟩
def Used (l : Notes St (Note V P K D)) (y : D) : Prop := ∃ e ∈ l, e.2.1 = y
def Spoilt (l : Notes St (Note V P K D)) : Prop := Bad (read (keyOf pre) l) ∨ n < l.length
def Kept (l : Notes St (Note V P K D)) (T : Over (Cell V D n)) : Prop :=
  (∀ i : Fin n, l.length ≤ i → T (.inl i) = none) ∧ (∀ i y, T (.inl i) = some y → Used l y) ∧ (∀ y, ¬ Used l y → T (.inr y) = none) ∧
  ∀ e ∈ l, (∃ g, e.2.2.2 ∈ (f g e.1 e.2.1).support) ∧
    (¬ Spoilt pre n l → (∃ i, T (.inl i) = some e.2.1) ∧ T (.inr e.2.1) = some e.2.2.1)
variable {pre n}
theorem spoilt (y) (l : Notes St (Note V P K D)) (b : Spoilt pre n l) : Spoilt pre n (y :: l) :=
  b.imp (fun b => bad_cons.2 (.inl b)) fun b => b.trans (Nat.lt_succ_self _)
theorem twice {l : Notes St (Note V P K D)} {y} (u : Used l y) (s B r) : Spoilt pre n ((s, y, B, r) :: l) :=
  let ⟨_, he, h⟩ := u; .inl (bad_cons.2 (.inr (.inr ⟨y, rfl, _, List.mem_map_of_mem he, congrArg some h⟩)))
variable [Fintype Z] [Fintype D] [Nonempty D] (ν : (z : Z) → PMF (V z)) (pre n)
def tape (g : Table V) (s : St) (l : Notes St (Note V P K D)) : Prog (Fin n ⊕ D) (Cell V D n) (Note V P K D) :=
  next n V l.length >>= fun y => take (cells ν n) (Used l y) (.inr y) >>= fun B =>
    (y, B, ·) <$> sample (f (patch (pre · = some y) B g) s y)
def widened (π : Note V P K D → A) (g : Table V) (s : St) : PMF A := (unif D).bind fun y => (pi ν).bind fun B =>
  (f (patch (pre · = some y) B g) s y).map fun r => π (y, B, r)
variable {pre n f}
theorem fits_keeps (g s l T) (i : Kept pre f n l T) :
    ∀ r ∈ (lawWith (rand (cells ν n)) (tape pre f n ν g s l) T).support, Kept pre f n ((s, r.1) :: l) r.2 := fun r hr => by
  rw [tape, next_law ν i.1] at hr
  obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  rw [take_law _ fun u => (opened_inr ..).trans (i.2.2.1 y u)] at hr
  obtain ⟨B, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hr
  obtain ⟨hv, e⟩ := mem_lawWith_sample.1 hv
  have a (j : Fin n) : v.2 (.inl j) = if j = l.length then some y else T (.inl j) := by
    rw [e, ← opened_inl]; split_ifs
    exacts [rfl, update_of_ne (by simp) ..]
  have b (y') (ne : y' ≠ y) : v.2 (.inr y') = T (.inr y') := by
    rw [e, ← opened_inr l.length y T]; split_ifs
    exacts [rfl, update_of_ne (by simpa using ne) ..]
  refine ⟨fun j hj => ?_, fun j y' h => ?_, fun y' u => ?_, List.forall_mem_cons.2 ⟨⟨⟨_, hv⟩, fun m => ?_⟩, fun x hx =>
    ⟨(i.2.2.2 x hx).1, fun m => ?_⟩⟩⟩
  · rw [List.length_cons] at hj
    exact (a j).trans ((if_neg (by omega)).trans (i.1 j (by omega)))
  · rw [a] at h
    split_ifs at h
    · exact ⟨_, List.mem_cons_self, Option.some.inj h⟩
    · exact (i.2.1 j y' h).imp fun _ h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩
  · exact (b y' fun h => u ⟨_, List.mem_cons_self, h.symm⟩).trans
      (i.2.2.1 y' fun ⟨x, hx, h⟩ => u ⟨x, List.mem_cons_of_mem _ hx, h⟩)
  · refine ⟨⟨⟨l.length, not_le.1 fun h => m (.inr (Nat.lt_succ_of_le h))⟩, (a _).trans (if_pos rfl)⟩, ?_⟩
    simp only [e, if_neg fun u => m (twice u ..), update_self]
  · obtain ⟨⟨j, hj⟩, h⟩ := (i.2.2.2 x hx).2 fun b => m (spoilt _ _ b)
    refine ⟨⟨j, (a j).trans ((if_neg fun e => ?_).trans hj)⟩, (b _ fun e => m (twice ⟨x, hx, e⟩ ..)).trans h⟩
    rw [i.1 j e.ge] at hj; cases hj
theorem tape_law (π : Note V P K D → A) (g s l T) (i : Kept pre f n l T) (ψ : A → ℝ≥0∞) :
    mean (lawWith (rand (cells ν n)) (tape pre f n ν g s l) T) (fun r => ψ (π r.1)) = mean (widened pre f ν π g s) ψ := by
  simp only [tape, widened, next_law ν i.1, mean_bind, take_law _ fun u => (opened_inr ..).trans (i.2.2.1 _ u),
    mean_lawWith_map, mean_lawWith_sample, mean_map, cells]

theorem rare (own : ∀ g s y, ∀ r ∈ (f g s y).support, ∀ z y', pre z = some y' → y' ≠ y → r.writes z = none) (g z l T)
    (i : Kept pre f n l T) (m : ¬ Spoilt pre n l) :
    mean (pi (cells (D := D) ν n)) (fun c => ind (view (read (·.2.2) l) (newOn pre (fun _ => True) (fill T c) g) z ≠
      view (read (rightOf pre) l) g z)) ≤ .ofReal (n / Fintype.card D) := by
  simp only [view_read]
  cases e : pre z with
  | none => simp [newOn, e, ind, rightOf, wide]
  | some y =>
    have off (x) (hx : x ∈ l) (h : x.2.1 ≠ y) : x.2.2.2.writes z = none ∧ (rightOf pre x.2).writes z = none := by
      obtain ⟨g', hg⟩ := (i.2.2.2 x hx).1
      have := own _ _ _ _ hg z y e h.symm
      simp [rightOf, wide, this, e, h.symm]
    simp only [newOn, e, Option.elim_some, true_and]
    by_cases u : Used l y
    · obtain ⟨x, hx, rfl⟩ := u
      have one (x') (hx' : x' ∈ l) := (Classical.em (x'.2.1 = x.2.1)).imp
        (fun h' => one_key (keyOf pre) (fun b => m (.inl b)) hx' hx (congrArg some h') rfl) (off x' hx')
      rw [findSome_one hx fun x hx => (one x hx).imp_right (·.1), findSome_one hx fun x hx => (one x hx).imp_right (·.2)]
      obtain ⟨⟨j, hj⟩, h⟩ := (i.2.2.2 x hx).2 m
      refine (mean_le _ fun c _ => (ind_neg fun ne => ne ?_).le).trans zero_le
      rw [if_pos ⟨j, by simp [fill, hj]⟩]
      simp only [fill, h, rightOf, wide, e, if_true]
      cases x.2.2.2.writes z <;> rfl
    · have no (x) (hx : x ∈ l) := off x hx fun h => u ⟨x, hx, h⟩
      rw [List.findSome?_eq_none_iff.2 fun y hy => (no y hy).1, List.findSome?_eq_none_iff.2 fun y hy => (no y hy).2]
      refine (mean_ind_mono _ fun c _ ne => ?_).trans (on_tape ν y)
      by_contra h
      refine ne (if_neg fun ⟨j, hj⟩ => ?_)
      cases hT : T (.inl j) with
      | none => exact h ⟨j, by simpa [fill, hT] using hj⟩
      | some y' => exact u (i.2.1 j y (hT.trans (by simpa [fill, hT] using hj)))
theorem step_below (apart : ∀ g g' s y, (∀ z, pre z = some y ∨ pre z = none → g z = g' z) → f g s y = f g' s y)
    (c g s l) (ψ : Out V P K → ℝ≥0∞) :
    mean (fixed c (tape pre f n ν g s l)) (fun y => ψ y.2.2 * ind (¬ Spoilt pre n ((s, y) :: l))) ≤
      mean (onTape (fun i => c (.inl i)) (f (newOn pre (fun _ => True) c g) s) (read (·.2.2) l).length) ψ := by
  by_cases lt : l.length < n
  swap
  · exact (mean_le _ fun x _ => by rw [ind_neg, mul_zero]; exact not_not.2 (.inr (Nat.lt_succ_of_le (not_lt.1 lt)))).trans zero_le
  rw [tape, fixed_next, show (read (·.2.2) l).length = l.length from List.length_map ..]
  simp only [onTape, dif_pos lt, PMF.pure_bind, fixed_seq, mean_bind, Math.fixed_map,
    fixed_sample, mean_map]
  by_cases u : Used l (c (.inl ⟨_, lt⟩))
  · exact (mean_le _ fun w _ => mean_le _ fun x _ => by rw [ind_neg (not_not.2 (twice u ..)), mul_zero]).trans zero_le
  simp only [take, if_neg u, fixed_call, mean_pure]
  rw [apart _ (newOn pre (fun _ => True) c g) s _ fun z e => by rcases e with e | e <;> simp [patch, newOn, e]]
  exact mean_mono _ fun x _ => mul_le_of_le_one_right' (ind_le_one _)
theorem clash (g s) (l : Book V St P D) : mean (widened pre f ν (keyOf pre) g s) (fun r => ind (∃ k ∈ r.key, ∃ y ∈ l, k ∈ y.2.key)) ≤
    l.length * .ofReal (1 / Fintype.card D) := by
  simp only [widened, mean_bind, mean_map, keyOf, Option.mem_def, Option.some.injEq, exists_eq_left', mean_const]
  induction l with
  | nil => simp [ind]
  | cons x l ih =>
    simp only [List.exists_mem_cons_iff, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (mean_ind_or_le ..).trans ((add_le_add (one_of x.2.key) ih).trans_eq (add_comm ..))
end Drawn
open Drawn

theorem prefixesCost [Fintype Z] [Fintype D] [Nonempty D] (side : Table RG) (once : Prop) (ν : (z : Z) → PMF (V z)) (pre : Z → Option D)
    (f : Table V → St → D → PMF (Out V P K)) (p : Asker RG V St Unit P Prop) {j q d h n : ℕ} (cnt : Plays j q d h p)
    (calls : Law.Calls (· matches .prove ..) p n) (apart : ∀ g g' s y, (∀ z, pre z = some y ∨ pre z = none → g z = g' z) → f g s y = f g' s y)
    (own : ∀ g s y, ∀ r ∈ (f g s y).support, ∀ z y', pre z = some y' → y' ≠ y → r.writes z = none) :
    |won (play side once (pi ν) (fun g s => (unif D).bind (f g s)) p) -
      won (play side once (pi ν) (fun g s => (unif D).bind fun y => (pi ν).bind fun B => (f (patch (pre · = some y) B g) s y).map fun r =>
        { r with writes := fun z => (r.writes z).or (if pre z = some y then some (B z) else none) }) p)| ≤
      cost j q d h (n / Fintype.card D) + n ^ 2 / 2 / Fintype.card D := by
  have lose := Proof.spoils _ _ _ _ _ _ RG V side once (pi ν) (widened pre f ν (keyOf pre)) p n 0 (1 / Fintype.card D) le_rfl
    (by positivity) calls (fun g s => by simp [widened, keyOf, ind]) fun g s l _ _ => clash ν g s l
  have := gap_le (play side once (pi ν) (fun g s => (unif D).bind (f g s)) p) (play side once (pi ν) (widened pre f ν (rightOf pre)) p)
    (e := .ofReal (cost j q d h (n / Fintype.card D)) +
      mean (play side once (pi ν) (widened pre f ν (keyOf pre)) p) fun r => ind (Bad r.2)) (by simp [mean_ind_ne_top]) fun out => ?_
  · rw [ENNReal.toReal_add (by simp) (mean_ind_ne_top _ _), ENNReal.toReal_ofReal (cost_nonneg (by positivity))] at this
    exact this.trans (add_le_add le_rfl (lose.trans_eq (by ring)))
  simp only [play, mean_bind, ← fun g => tape_eq ν (n := n) side once g (f g) p fun r => ind (out r.1)]
  rw [← law_on ν pre Finset.univ fun ys g => mean (lawWith (counter side once (·.reply) (view · g)
    fun s l => onTape ys (f g s) l.length) p []) fun r => ind (out r.1), ← add_assoc, ← mean_add_const, ← mean_add]
  simp only [Finset.mem_univ]
  refine mean_mono _ fun g _ => ?_
  have run {K' : Type} (π : Note V P K D → Out V P K') (a : ∀ y, (π y).reply = y.2.2.reply) (b : ∀ y, (π y).writes = wide pre y) (φ) :=
    clerk_fresh (side := side) (once := once) (rep := (·.2.2.reply)) (look := fun l => view (read (rightOf pre) l) g) (look' := (view · g))
      (sv' := fun s _ => widened pre f ν π g s) π (Drawn.cells ν n) a (fun l => funext fun z => by simp only [view_read, b]; rfl)
      (Inv := Kept pre f n) (by simp [Kept]) (fun s l T _ => fits_keeps ν g s l T) (fun s l T _ => tape_law ν π g s l T) p φ
  rw [desk_eq, ← run (rightOf pre) (fun _ => rfl) fun _ => rfl]
  refine (mean_le_add_bad (g' := fun r : Prop × Notes St (Note V P K D) × _ => ind (out r.1 ∧ ¬ Spoilt pre n r.2.1)) _
    (fun _ => ind_le_one _) fun r _ n => ind_mono fun o => ⟨o, n⟩).trans (add_le_add ?_ ?_)
  · refine (clerk_late (Drawn.cells ν n) (fun l c => view (read (·.2.2) l) (newOn pre (fun _ => True) c g))
      (sv := tape pre f n ν g) (bad := Spoilt pre n) (ε := n / Fintype.card D) (by positivity)
      (Inv := Kept pre f n) (by simp [Kept]) (fun s l T _ => fits_keeps ν g s l T) spoilt
      (rare ν own g) p cnt out).trans (add_le_add (mean_mono _ fun c _ => ?_) le_rfl)
    exact le_trans (by exact le_rfl) <| counter_below (sv := fun s l => fixed c (tape pre f n ν g s l)) (bad := Spoilt pre n)
      (sv' := fun s l => onTape (fun i => c (.inl i)) (f (newOn pre (fun _ => True) c g) s) l.length) 
      (fun y : Note V P K D => y.2.2) (fun _ => rfl)
      (fun _ => rfl) spoilt (fun s l _ => step_below ν apart c g s l) p out
  · have := run (keyOf pre) (fun _ => rfl) (fun _ => rfl) fun r => ind (Bad r.2 ∨ n < r.2.length)
    simp only [List.length_map] at this
    rw [desk_eq]
    refine this.trans_le (mean_ind_mono _ fun r hr b => b.resolve_right ?_)
    exact not_lt.2 (length_le (fun _ _ => rfl) calls r hr)
theorem Proof.prefixes : Prefixes := fun _ _ _ _ _ _ _ _ _ _ _ side once ν pre f p _ _ _ _ _ cnt calls apart own =>
  (prefixesCost side once ν pre f p cnt calls apart own).trans (add_le_add cost_le le_rfl)
end Vrf.Late
