import Vrf.Math.Late.Slices
/-! # Fresh prefixes, with both forms of closeness -/
noncomputable section
namespace Vrf.Late
open Classical Common Common.Subgaussian Vrf.Nizk Vrf.Qrom Function
open Quantum.Textbook (Close)
open scoped ENNReal
open Vrf.Math (fixed_seq fixed_sample)
attribute [-instance] instDecidableEqSum
section Reals
variable {a b c x x' e e' : ℝ}
theorem root_add (h : √a ≤ √b + x) (hb : 0 ≤ b) (hx : 0 ≤ x) (he : 0 ≤ e) : √(a + e) ≤ √(b + e) + x := by
  have h1 : a ≤ (√b + x) ^ 2 := (Real.sqrt_le_left (by positivity)).1 h
  have h2 : √b ≤ √(b + e) := Real.sqrt_le_sqrt (by linarith)
  refine (Real.sqrt_le_left (by positivity)).2 ?_
  nlinarith [Real.sq_sqrt hb, Real.sq_sqrt (add_nonneg hb he), mul_le_mul_of_nonneg_right h2 hx]
theorem close_symm (h : Close a b x e) : Close b a x e := ⟨by rw [abs_sub_comm]; exact h.1, h.2.2, h.2.1⟩
theorem close_mono (h : Close a b x e) (l : x ≤ x') (m : e ≤ e') : Close a b x' e' :=
  ⟨by linarith [h.1], h.2.1.trans (add_le_add (Real.sqrt_le_sqrt (by linarith)) l), h.2.2.trans (add_le_add (Real.sqrt_le_sqrt (by linarith)) l)⟩
theorem close_of_gap (h : |a - b| ≤ e) : Close a b 0 e := by
  rw [Close, zero_add, add_zero, add_zero]
  exact ⟨h, Real.sqrt_le_sqrt (by linarith [(abs_le.1 h).2]), Real.sqrt_le_sqrt (by linarith [(abs_le.1 h).1])⟩
theorem close_trans (h : Close a b x e) (h' : Close b c x' e') (ha : 0 ≤ a) (hc : 0 ≤ c) (hx : 0 ≤ x) (hx' : 0 ≤ x') (he : 0 ≤ e)
    (he' : 0 ≤ e') : Close a c (x + x') (e + e') := by
  have u := root_add h'.2.1 (add_nonneg hc he') hx' he
  have v := root_add h.2.2 (add_nonneg ha he) hx he'
  rw [add_assoc, add_comm e'] at u
  rw [add_assoc] at v
  exact ⟨by linarith [abs_sub_le a b c, h.1, h'.1], by linarith [h.2.1], by linarith [h'.2.2]⟩
end Reals
variable {G Z St P K D : Type} {RG : G → Type} {V : Z → Type}
/-- Kernels that agree until a flag is set. -/
theorem flagged (side : Table RG) (once : Prop) (τ : PMF (Table V)) (f f' : Table V → St → PMF (Out V P K)) {p : Asker RG V St Unit P Prop}
    {n : ℕ} {η : ℝ} (h0 : 0 ≤ η) (hn : Law.Calls (· matches .prove ..) p n) (rare : ∀ g s, mean (f' g s) (fun r => ind r.flag) ≤ .ofReal η)
    (le : ∀ g s (ψ : Out V P K → ℝ≥0∞), mean (f' g s) (fun r => ψ r * ind (¬ r.flag)) ≤ mean (f g s) ψ) :
    |won (play side once τ f p) - won (play side once τ f' p)| ≤ n * η := by
  refine (gap_le _ _ (e := n * .ofReal η) (by finiteness) fun out => ?_).trans_eq (by simp [h0])
  simp only [play, mean_bind, desk_eq]
  rw [← mean_add_const]
  refine mean_mono _ fun g _ => (mean_le_add_bad (g' := fun r : Prop × Book V St P K => ind (out r.1 ∧ ¬ ∃ y ∈ r.2, y.2.flag))
    (B := fun r => ∃ y ∈ r.2, y.2.flag) _ (fun _ => ind_le_one _) fun r _ n => ind_mono fun o => ⟨o, n⟩).trans (add_le_add ?_ ?_)
  · refine counter_below (bad := fun l => ∃ y ∈ l, y.2.flag) (look := (view · g)) (look' := (view · g)) (sv := fun s _ => f' g s)
      (sv' := fun s _ => f g s) id (fun _ => rfl) (fun l => by simp [read])
      (fun y l ⟨x, m, b⟩ => ⟨x, List.mem_cons_of_mem _ m, b⟩) (fun s l _ ψ => le_trans (mean_mono _ fun r _ => ?_) (le g s ψ)) p out
    exact mul_le_mul_right (ind_mono fun b c => b ⟨_, List.mem_cons_self, c⟩) _
  · refine (mean_lawWith_le_calls (Ψ := fun l : Book V St P K => ind (∃ y ∈ l, y.2.flag)) (δ := .ofReal η) (Inv := fun _ _ => True)
      (fun _ _ _ _ _ _ _ => trivial) (fun x l m _ _ => ?_) hn hn trivial).trans (by simp [ind])
    cases x with
    | prove s u =>
      simp only [counter]
      cases List.find? _ l with
      | some y => simp
      | none =>
        simp only [Option.elim_none, mean_map, List.exists_mem_cons_iff]
        refine (mean_ind_or_le ..).trans ((add_le_add (rare g s) (mean_const ..).le).trans ?_)
        simp [add_comm]
    | _ => simp [counter]
variable [Fintype Z] [Fintype D] [Nonempty D] (ν : (z : Z) → PMF (V z))
open Drawn
theorem tape_meets (n : ℕ) : mean (pi (cells (D := D) ν n)) (fun c => ind (∃ j : Fin n, ∃ i < j, c (.inl i) = c (.inl j))) ≤
    .ofReal (n ^ 2 / 2 / Fintype.card D) := by
  have one (j : Fin n) : mean (pi (cells (D := D) ν n)) (fun c => ind (∃ i < j, c (.inl i) = c (.inl j))) ≤ .ofReal (j / Fintype.card D) := by
    rw [Tape.pi_update _ (.inl j), mean_comm]
    refine mean_le _ fun c _ => (mean_ind_mono _ fun v _ x => ?_).trans ((mean_ind_exists_le (Finset.Iio j) _
      fun i (v : D) => v ∈ some (c (.inl i))).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => one_of _).trans_eq ?_))
    · obtain ⟨i, l, e⟩ := x
      rw [update_self, update_of_ne (by simpa using l.ne)] at e; exact ⟨i, Finset.mem_Iio.2 l, congrArg some e⟩
    · rw [Fin.card_Iio, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_one_div]
  refine (mean_ind_mono _ fun c _ ⟨j, e⟩ => ⟨j, Finset.mem_univ j, e⟩).trans ((mean_ind_exists_le ..).trans
    ((Finset.sum_le_sum fun j _ => one j).trans ?_))
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ))]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
  clear one
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; push_cast; nlinarith
variable (side : Table RG) (once : Prop) (pre : Z → Option D) (f : Table V → St → D → PMF (Out V P K)) (n : ℕ)
namespace Drawn
def late (g : Table V) (l : Notes St (Note V P K D)) := view (read (rightOf pre) l) g
def early (g : Table V) (c : Table (Cell V D n)) (l : Notes St (Note V P K D)) :=
  if Spoilt pre n l then late pre g l else view (read (·.2.2) l) (newOn pre (fun _ => True) c g)
def run (g : Table V) (c : Table (Cell V D n)) (look : Notes St (Note V P K D) → Table V) :=
  counter side once (·.2.2.reply) look fun s l => fixed c (tape pre f n ν g s l)
theorem run_lazy (g) {β : Type} (p : Asker RG V St Unit P β) (φ : β × Notes St (Note V P K D) → Table (Cell V D n) → ℝ≥0∞) :
    mean (pi (cells ν n)) (fun c => mean (lawWith (run ν side once pre f n g c (late pre g)) p []) fun y => φ y c) =
      mean (lawWith (under (rand (cells ν n)) (clerk side once (·.2.2.reply) (late pre g) (tape pre f n ν g))) p ([], fun _ => none)) fun r =>
        mean (pi (cells ν n)) fun c => φ (r.1, r.2.1) (fill r.2.2 c) := by
  simpa only [fixed_clerk, run] using eager_host (cells ν n) (clerk side once (·.2.2.reply) (late pre g) (tape pre f n ν g)) p [] φ
theorem renewed_eq (g s) : (unif D).bind (renewed ν pre f g s) = widened pre f ν (rightOf pre) g s := by
  refine congrArg _ (funext fun y => congrArg _ (funext fun B => congrArg (PMF.map · _) (funext fun r => ?_)))
  simp only [rightOf, Out.mk.injEq, true_and, and_true]
  funext z; unfold Late.cover wide; congr
theorem run_late (p : Asker RG V St Unit P Prop) : won (play side once (pi ν) (fun g s => (unif D).bind (renewed ν pre f g s)) p) =
    (mean (pi ν) fun g => mean (pi (cells ν n)) fun c => mean (lawWith (run ν side once pre f n g c (late pre g)) p []) fun r => ind r.1).toReal := by
  rw [won, play, mean_bind]
  refine congrArg ENNReal.toReal (congrArg (mean (pi ν)) (funext fun g => ?_))
  rw [run_lazy ν side once pre f n g p fun r _ => ind r.1, desk_eq]
  simp only [mean_const, renewed_eq]
  have := (clerk_fresh (sv := tape pre f n ν g) (side := side) (once := once) (rep := (·.2.2.reply)) (look := late pre g) (rep' := (·.reply))
    (look' := (view · g)) (sv' := fun s _ => widened pre f ν (rightOf pre) g s) (rightOf pre) (cells ν n) (fun _ => rfl) (fun _ => rfl)
    (Inv := Kept pre f n) (by simp [Kept]) (fun s l T _ => fits_keeps ν g s l T) (fun s l T _ => tape_law ν (rightOf pre) g s l T) p fun r => ind r.1).symm
  exact this
variable {n} {p : Asker RG V St Unit P Prop} (calls : Law.Calls (· matches .prove ..) p n)
include calls
theorem run_sound (g c look) (inj : ¬ ∃ j : Fin n, ∃ i < j, c (.inl i) = c (.inl j)) :
    ∀ r ∈ (lawWith (run ν side once pre f n g c look) p []).support, ¬ Spoilt pre n r.2 := fun r hr => by
  have len := length_le (fun _ _ => rfl) calls r hr
  have := lawWith_inv (Inv := fun l : Notes St (Note V P K D) => l.length ≤ n → ¬ Bad (read (keyOf pre) l) ∧
    ∀ e ∈ l, ∃ i : Fin n, i < l.length ∧ c (.inl i) = e.2.1) (fun x l i r hr => ?_) p (by simp [Bad]) r hr len
  · exact fun b => b.elim this.1 (not_lt.2 len)
  rcases mem_counter hr with e | ⟨s, y, -, hy, e⟩ <;> rw [e]
  · exact i
  intro lt
  rw [List.length_cons] at lt ⊢
  have ey : c (.inl ⟨l.length, lt⟩) = y.1 := by
    rw [tape, fixed_next, onTape, dif_pos (Nat.lt_of_succ_le lt), PMF.pure_bind, fixed_seq] at hy
    obtain ⟨B, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    rw [Math.fixed_map] at hy
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
  obtain ⟨a, b⟩ := i (by omega)
  refine ⟨fun bad => ?_, List.forall_mem_cons.2 ⟨⟨_, Nat.lt_succ_self _, ey⟩, fun e he => (b e he).imp fun _ h => ⟨by omega, h.2⟩⟩⟩
  rcases bad_cons.1 bad with b' | b' | ⟨k, e, y', hy', hk⟩
  · exact a b'
  · exact b'
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy'
    obtain ⟨i, l', e'⟩ := b x hx
    exact inj ⟨⟨l.length, lt⟩, i, l', e'.trans ((Option.some.inj (hk.trans e.symm)).trans ey.symm)⟩
theorem run_early (apart : ∀ g g' s y, (∀ z, pre z = some y ∨ pre z = none → g z = g' z) → f g s y = f g' s y) :
    |won (play side once (pi ν) (fun g s => (unif D).bind (f g s)) p) - (mean (pi ν) fun g => mean (pi (cells ν n)) fun c =>
      mean (lawWith (run ν side once pre f n g c (early pre n g c)) p []) fun r => ind r.1).toReal| ≤ n ^ 2 / 2 / Fintype.card D := by
  have L := gap_le (play side once (pi ν) (fun g s => (unif D).bind (f g s)) p) ((pi ν).bind fun g => (pi (cells (D := D) ν n)).bind fun c =>
    lawWith (run ν side once pre f n g c (early pre n g c)) p []) (e := .ofReal (n ^ 2 / 2 / Fintype.card D)) (by simp) fun out => ?_
  · rw [ENNReal.toReal_ofReal (by positivity)] at L
    simpa only [mean_bind, won] using L
  simp only [play, mean_bind, ← fun g => tape_eq ν (n := n) side once g (f g) p fun r => ind (out r.1)]
  rw [← law_on ν pre Finset.univ fun ys g => mean (lawWith (counter side once (·.reply) (view · g)
    fun s l => onTape ys (f g s) l.length) p []) fun r => ind (out r.1), ← mean_add_const]
  simp only [Finset.mem_univ]
  refine mean_mono _ fun g _ => (mean_le_add_bad _ (fun _ => mean_ind_le_one ..) fun c _ inj => ?_).trans (add_le_add le_rfl (tape_meets ν n))
  exact le_trans (mean_ind_mono _ fun r hr o => ⟨o, run_sound ν side once pre f calls g c _ inj r hr⟩)
    (counter_below' (sv := fun s l => fixed c (tape pre f n ν g s l)) (bad := Spoilt pre n)
    (sv' := fun s l => onTape (fun i => c (.inl i)) (f (newOn pre (fun _ => True) c g) s) l.length) (look := early pre n g c)
    (fun y : Note V P K D => y.2.2) (fun _ => rfl) (fun _ b => (if_neg b).symm) spoilt (fun s l _ => step_below ν apart c g s l) p out)
end Drawn
theorem prefixes_close {p : Asker RG V St Unit P Prop} {j q d h n : ℕ} (cnt : Plays j q d h p) (calls : Law.Calls (· matches .prove ..) p n)
    (apart : ∀ g g' s y, (∀ z, pre z = some y ∨ pre z = none → g z = g' z) → f g s y = f g' s y)
    (own : ∀ g s y, ∀ r ∈ (f g s y).support, ∀ z y', pre z = some y' → y' ≠ y → r.writes z = none) :
    Close (won (play side once (pi ν) (fun g s => (unif D).bind (f g s)) p))
      (won (play side once (pi ν) (fun g s => (unif D).bind (renewed ν pre f g s)) p))
      (2 * √(j * q * d * (n / Fintype.card D))) (h * (n / Fintype.card D) + n ^ 2 / 2 / Fintype.card D) := by
  let ans (g : Table V) : (c : Ask G Z St Unit) → c.Reply RG V P
    | .other x => side x | .hash z => g z | .prove .. => none
  have hs (g c look) : host oracles (fun x l => ans (look l) x) (run ν side once pre f n g c (late pre g)) = run ν side once pre f n g c look := by
    funext x l; cases x <;> rfl
  have := (coreBoth ((pi ν).bind fun g => (pi (cells (D := D) ν n)).map (g, ·)) [] (fun ω x l => ans (early pre n ω.1 ω.2 l) x)
    (fun ω x l => ans (late pre ω.1 l) x) (fun ω => run ν side once pre f n ω.1 ω.2 (late pre ω.1)) p (fun _ y _ => y) (ε := n / Fintype.card D)
    (by positivity) (fun ω x l a o => by cases x <;> first | rfl | exact (o rfl).elim) (fun Q => ?_) cnt.counted).1
  · simp only [hs, mean_bind, mean_map] at this
    rw [run_late ν side once pre f n]
    exact close_mono (close_trans (close_of_gap (run_early ν side once pre f calls apart)) this ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      le_rfl (by positivity) (by positivity) (by positivity)) (by rw [zero_add]) (by rw [add_comm])
  · simp only [hs, mean_bind, mean_map]
    refine mean_le _ fun g _ => ?_
    rw [run_lazy ν side once pre f n g Q fun r c => ind (oracles r.1 ∧ hashes r.1 ∧ ans (early pre n g c r.2) r.1 ≠ ans (late pre g r.2) r.1)]
    refine mean_le _ fun r hr => ?_
    have inv := lawWith_inv (Inv := fun u : Notes St (Note V P K D) × Over (Cell V D n) => Kept pre f n u.1 u.2) (fun x u i r hr => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact clerk_keeps _ (fun s l T _ => fits_keeps ν g s l T) x _ _ i y hy) Q (by simp [Kept]) r hr
    by_cases b : Spoilt pre n r.2.1
    · simp [early, b, ind]
    · rcases r with ⟨_ | z | _, u⟩
      · simp [hashes, ind]
      · exact (mean_ind_mono _ fun c _ e => by simpa only [early, late, ans, if_neg b] using e.2.2).trans (rare ν own g z _ _ inv b)
      · simp [hashes, ind]
end Vrf.Late
