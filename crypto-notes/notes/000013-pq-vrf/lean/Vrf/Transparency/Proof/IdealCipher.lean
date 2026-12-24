import Vrf.Transparency.Statement.IdealCipher
import Vrf.Transparency.Proof.Entries
import Vrf.Transparency.Proof.Block
import Vrf.Transparency.Proof.Even
/-! # The AES form over an ideal cipher -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Vrf.Transparency.Block
open Classical Common Vrf.Core Vrf.Early Fintype Function
open scoped ENNReal
variable {B K Q α σ : Type} {A : Q → Type}

def entry (z : K × Bool × B) (v : B) : K × B × B := (z.1, Ideal.entry z.2 v)
def Has (L : List (K × B × B)) (E : K → Equiv.Perm B) : Prop := ∀ e ∈ L, E e.1 e.2.1 = e.2.2
theorem has_entry (z : K × Bool × B) (v : B) (L) (E : K → Equiv.Perm B) :
    Has (entry z v :: L) E ↔ Has L E ∧ both (E z.1) z.2 = v := by
  rcases z with ⟨k, _ | _, x⟩ <;> simp [Has, entry, Ideal.entry, both, Equiv.symm_apply_eq, eq_comm (a := x), and_comm]
def beside (h : Host A σ) (E : K → Equiv.Perm B) : Host (Two (fun _ : K × Bool × B => B) A) σ
  | .inl z, s => .pure (both (E z.1) z.2, s)
  | .inr c, s => h c s
theorem out_fixing (h : Host A σ) (E : K → Equiv.Perm B) (D : Prog ((K × Bool × B) ⊕ Q) (Two (fun _ => B) A) α) (s : σ) (φ) :
    out h (fixing E D) s φ = out (beside h E) D s φ := by
  rw [fixing, out_via]; congr 1; funext c s; cases c <;> simp [beside, lawWith_call]
def logged (h : Host A σ) (E : K → Equiv.Perm B) : Host (Two (fun _ : K × Bool × B => B) A) (List (K × B × B) × σ)
  | .inl z, s => .pure (both (E z.1) z.2, entry z (both (E z.1) z.2) :: s.1, s.2)
  | .inr c, s => (h c s.2).map fun r => (r.1, s.1, r.2)

variable [Fintype B] [Fintype K]
def part (L : List (K × B × B)) (F : (K → Equiv.Perm B) → ℝ≥0∞) : ℝ≥0∞ := mean (unif _) fun E => ind (Has L E) * F E
abbrev weight (L : List (K × B × B)) : ℝ≥0∞ := part L fun _ => 1
theorem part_mean (L : List (K × B × B)) (l : PMF α) (F : α → (K → Equiv.Perm B) → ℝ≥0∞) :
    part L (fun P => mean l fun a => F a P) = mean l fun a => part L (F a) := by
  simp only [part, ← mean_mul]; exact mean_comm ..
theorem part_read (L : List (K × B × B)) (z : K × Bool × B) (F : B → (K → Equiv.Perm B) → ℝ≥0∞) :
    part L (fun E => F (both (E z.1) z.2) E) = ∑ v, part (entry z v :: L) (F v) := by
  simp only [part, ← mean_sum, has_entry]
  refine mean_congr _ fun E _ => ?_
  rw [Finset.sum_eq_single (both (E z.1) z.2) (fun v _ h => by simp [h.symm]) (by simp)]; simp
theorem weight_le {L : List (K × B × B)} {e : K × B × B} (h : e ∉ L) {n : ℕ} (hn : L.length ≤ n) (lt : n < card B) :
    weight (e :: L) ≤ weight L / (card B - n : ℕ) := by
  let at' := (L.filter (·.1 = e.1)).map (·.2)
  have s : ∀ (E : K → Equiv.Perm B) P, Has L (update E e.1 P) ↔ (∀ a ∈ L, a.1 ≠ e.1 → E a.1 a.2.1 = a.2.2) ∧ Fits at' P := fun E P => by
    simp only [Has, Fits, at', List.forall_mem_map, List.mem_filter, decide_eq_true_eq, and_imp, ← forall_and]
    refine forall_congr' fun a => ?_
    by_cases g : a.1 = e.1 <;> simp [g]
  have s' : ∀ (E : K → Equiv.Perm B) P, Has (e :: L) (update E e.1 P) ↔
      (∀ a ∈ L, a.1 ≠ e.1 → E a.1 a.2.1 = a.2.2) ∧ Fits (e.2 :: at') P := fun E P => by
    have := s E P
    simp only [Has, Fits, List.forall_mem_cons, update_self] at this ⊢; tauto
  rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 (by omega))) (.inl (by simp)), mul_comm]
  simp only [weight, part, mul_one]
  rw [Vrf.Ideal.mean_table_update e.1, Vrf.Ideal.mean_table_update e.1 fun E => ind (Has L E), mean_comm, mean_comm (unif (Equiv.Perm B)),
    ← mean_mul]
  refine mean_mono _ fun E _ => ?_
  simp only [s, s', ind_and, mean_mul]; rw [mul_left_comm]; gcongr
  refine le_trans ?_ ((Ideal.weight_le (L := at') (e := e.2) fun m => h ?_).trans_eq (by simp [Ideal.weight, Ideal.part]))
  · simp only [Ideal.weight, Ideal.part, mul_one]; gcongr
    exact (by simp [at']; exact List.length_filter_le .. : at'.length ≤ L.length).trans hn
  · simp only [at', List.mem_map, List.mem_filter, decide_eq_true_eq] at m
    obtain ⟨a, ⟨ha, g⟩, g'⟩ := m; rwa [← Prod.ext g g']
theorem part_mono {L : List (K × B × B)} {F G : (K → Equiv.Perm B) → ℝ≥0∞} (h : ∀ E, Has L E → F E ≤ G E) : part L F ≤ part L G :=
  mean_mono _ fun E _ => by by_cases g : Has L E <;> simp [g, h]
theorem part_add (L : List (K × B × B)) (F G) : part L (fun E => F E + G E) = part L F + part L G := by
  simp only [part, mul_add, mean_add]
theorem agree_new {L : List (K × B × B)} {k k' : K} (ne : k ≠ k') {x : B} (o : ∀ y, (k, x, y) ∉ L) {n : ℕ} (hn : L.length < n)
    (lt : n < card B) : part L (fun E => ind (E k x = E k' x)) ≤ weight L / (card B - n : ℕ) := by
  have a := part_read L (k', true, x) fun v E => ind (E k x = v)
  have b := part_read L (k', true, x) fun _ _ => 1
  simp only [both, if_true] at a
  rw [a, weight, b, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => le_trans (le_of_eq ?_) ((weight_le (e := (k, x, y)) ?_ hn lt).trans_eq (by
    rw [ENNReal.div_eq_inv_mul]))
  · simp only [weight, part, mul_one, ← ind_and, Has, List.forall_mem_cons (a := (k, x, y)), and_comm]
  · simp [entry, ne, o]
/-- Two keys agree at a block, and not both have a listed entry there. -/
theorem agree_le {L : List (K × B × B)} {k k' : K} (ne : k ≠ k') (x : B) {n : ℕ} (hn : L.length < n) (lt : n < card B) :
    part L (fun E => ind (E k x = E k' x ∧ ¬ ((k, x, E k x) ∈ L ∧ (k', x, E k x) ∈ L))) ≤ weight L / (card B - n : ℕ) := by
  by_cases o : ∀ y, (k, x, y) ∉ L
  · exact (part_mono fun E _ => ind_mono (·.1)).trans (agree_new ne o hn lt)
  by_cases o' : ∀ y, (k', x, y) ∉ L
  · exact (part_mono fun E _ => ind_mono (·.1.symm)).trans (agree_new ne.symm o' hn lt)
  push Not at o o'
  obtain ⟨⟨y, hy⟩, y', hy'⟩ := And.intro o o'
  refine (part_mono (G := fun _ => 0) fun E g => (ind_neg fun ⟨a, b⟩ => b ?_).le).trans (by simp [part])
  exact ⟨(g _ hy).symm ▸ hy, a.symm ▸ (g _ hy').symm ▸ hy'⟩

section Binding
variable [AddCommGroup B] {d : B}
/-- Two keys have listed entries that agree, and agree at one of the two neighbours at distance `d`. -/
def Win (d : B) (L : List (K × B × B)) (E : K → Equiv.Perm B) : Prop := ∃ k k' x y, k ≠ k' ∧ (k, x, y) ∈ L ∧ (k', x, y) ∈ L ∧
  (E k (x + d) = E k' (x + d) ∨ E k (x - d) = E k' (x - d))
theorem win_step (hd : d ≠ 0) (L : List (K × B × B)) (z) {n : ℕ} (hn : L.length + 1 < n) (lt : n < card B) :
    ∑ v, part (entry z v :: L) (fun E => ind (Win d (entry z v :: L) E)) ≤
      part L (fun E => ind (Win d L E)) + L.length * (2 / (card B - n : ℕ) ^ 2) * weight L := by
  let T (e e' : K × B × B) (x : B) (E : K → Equiv.Perm B) :=
    E e.1 x = E e'.1 x ∧ ¬ ((e.1, x, E e.1 x) ∈ e :: L ∧ (e'.1, x, E e.1 x) ∈ e :: L)
  have one : ∀ e : K × B × B, part (e :: L) (fun E => ind (Win d (e :: L) E)) ≤ part (e :: L) (fun E => ind (Win d L E)) +
      ∑ e' ∈ L.toFinset, ind (e'.2 = e.2) * (2 / (card B - n : ℕ) ^ 2 * weight L) := fun e => by
    calc _ ≤ part (e :: L) fun E => ind (Win d L E) + ∑ e' ∈ L.toFinset, ind (e'.2 = e.2 ∧ e ∉ L ∧ e.1 ≠ e'.1) *
          (ind (T e e' (e.2.1 + d) E) + ind (T e e' (e.2.1 - d) E)) := part_mono fun E g => by
          by_cases w : Win d L E
          · rw [ind_pos w]; exact le_add_right (ind_le_one _)
          by_cases w' : Win d (e :: L) E
          swap; · simp [w']
          obtain ⟨k, k', x, y, ne, m, m', a⟩ := w'
          wlog h : e = (k, x, y) generalizing k k' with H
          · have : e = (k', x, y) := by
              by_contra h'
              exact w ⟨k, k', x, y, ne, by simpa [Ne.symm h] using m, by simpa [Ne.symm h'] using m', a⟩
            exact H k' k ne.symm m' m (a.imp .symm .symm) this
          subst h
          have m'' : (k', x, y) ∈ L := by simpa [ne.symm] using m'
          have same : E k x = E k' x := (g _ m).trans (g _ m').symm
          refine le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (List.mem_toFinset.2 m'')))
          rw [ind_pos (p := _ ∧ _) ⟨rfl, fun n => w ⟨k, k', x, y, ne, n, m'', a⟩, ne⟩, one_mul]
          refine (ind_mono fun _ => a.imp (fun a => ⟨a, fun n => w ?_⟩) fun a => ⟨a, fun n => w ?_⟩).trans (ind_or_le ..)
          · exact ⟨k, k', x + d, _, ne, by simpa [hd] using n.1, by simpa [hd] using n.2, .inr (by simpa using same)⟩
          · exact ⟨k, k', x - d, _, ne, by simpa [hd] using n.1, by simpa [hd] using n.2, .inl (by simpa using same)⟩
      _ ≤ _ := by
          rw [part_add]; gcongr
          simp only [part, Finset.mul_sum, mean_sum]
          refine Finset.sum_le_sum fun e' _ => ?_
          by_cases c : e'.2 = e.2 ∧ e ∉ L ∧ e.1 ≠ e'.1
          swap; · simp [c]
          simp only [ind_pos c, ind_pos c.1, one_mul]
          refine (part_add ..).trans_le ((add_le_add (agree_le c.2.2 _ hn lt) (agree_le c.2.2 _ hn lt)).trans ?_)
          refine (add_le_add (ENNReal.div_le_div_right (weight_le c.2.1 (by omega) lt) _)
            (ENNReal.div_le_div_right (weight_le c.2.1 (by omega) lt) _)).trans_eq ?_
          simp only [div_eq_mul_inv, ENNReal.inv_pow, weight, part]; ring
  refine (Finset.sum_le_sum fun v _ => one _).trans ?_
  rw [Finset.sum_add_distrib, ← part_read L z fun _ E => ind (Win d L E), Finset.sum_comm, mul_assoc]
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ _ fun e' _ => ?_).trans (by rw [nsmul_eq_mul]; gcongr; exact List.toFinset_card_le _)
  rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left zero_le ?_
  rcases z with ⟨k, b, x⟩
  refine (Finset.sum_le_sum (g := fun v => ind (v = if b then e'.2.2 else e'.2.1)) fun v _ => ind_mono fun h => ?_).trans
    (by simp [ind])
  cases b <;> simp [h, entry, Ideal.entry]
theorem win_le (hd : d ≠ 0) (h : Host A σ) {n : ℕ} (lt : n < card B) (D : Prog ((K × Bool × B) ⊕ Q) (Two (fun _ => B) A) α) :
    ∀ m L s, Law.Calls Sum.isLeft D m → L.length + m < n →
    part L (fun E => mean (lawWith (logged h E) D (L, s)) fun r => ind (Win d r.2.1 E)) ≤
      part L (fun E => ind (Win d L E)) + (m * L.length + m.choose 2 : ℕ) * (2 / (card B - n : ℕ) ^ 2) * weight L := by
  induction D with
  | ret a => intro m L s _ _; simp only [lawWith, mean_pure]; exact le_self_add
  | draw l k ih =>
    intro m L s c e; simp only [lawWith, mean_bind, part_mean]; exact mean_le _ fun b hb => ih b m L s (c b hb) e
  | ask x k ih =>
    intro m L s c e
    rcases x with z | x
    swap
    · simp only [lawWith, mean_bind, logged, mean_map, part_mean]
      exact mean_le _ fun r _ => ih r.1 m L r.2 (c.2 r.1) e
    obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel c.1).symm⟩
    simp only [lawWith, mean_bind, logged, mean_pure]
    rw [part_read L z fun v E => mean (lawWith (logged h E) (k v) (entry z v :: L, s)) fun r => ind (Win d r.2.1 E)]
    refine (Finset.sum_le_sum fun v _ => ih v m _ s (c.2 v) (by simp; omega)).trans ?_
    rw [Finset.sum_add_distrib, ← Ideal.choose_step, Nat.cast_add L.length, add_mul, add_mul, ← add_assoc]
    simp only [List.length_cons, ← Finset.mul_sum]
    exact add_le_add (win_step hd L z (by omega) lt) (by rw [← part_read L z fun _ _ => 1])
end Binding
theorem ideally_toReal (f : (K → Equiv.Perm B) → ℝ≥0∞) (h : ∀ P, f P ≤ 1) :
    ideally (fun P => (f P).toReal) = (mean (unif _) f).toReal := by
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun P _ => ne_top_of_le_ne_top ENNReal.one_ne_top (h P), ideally,
    Finset.sum_div]; simp

theorem binding : Binding := by
  intro X K S B Q A _ _ _ _ _ _ p W D q c lt ε
  have main : ε ≤ 2 * (q + 2).choose 2 / (card B - (q + 3)) ^ 2 := by
    let D' : Prog ((K × Bool × B) ⊕ Q) (Two (fun _ => B) A) Unit := D.bind fun r =>
      .ask (.inl (r.2.1, true, p.r₀ + r.1.β)) fun _ => .ask (.inl (r.2.2, true, p.r₀ + r.1.β)) fun _ => .ret ()
    have c' : Law.Calls Sum.isLeft D' (q + 2) := calls_bind c fun _ => by simp [Law.Calls]
    have key := fun s => win_le (sub_ne_zero.2 p.ne.symm) W.answer lt D' _ [] s c' (by simp)
    have run : ∀ E s, out W.answer ((fun r => r.2.1 ≠ r.2.2 ∧ (labelling E p).opens r.1 r.2.1 ∧ (labelling E p).opens r.1 r.2.2) <$>
        fixing E D) s ind ≤ mean (lawWith (logged W.answer E) D' ([], s)) fun r => ind (Win (p.r₁ - p.r₀) r.2.1 E) := fun E s => by
      rw [out_map, out_fixing, abs (h := logged W.answer E) Prod.snd (fun _ => True) (by simp)
        (by rintro (z | c) s - ψ <;> simp [logged, beside]) D _ ([], s) trivial]
      simp only [D', ← Prog.bind_eq, mean_lawWith_seq, lawWith, logged, mean_bind, mean_pure, out]
      refine mean_mono _ fun r _ => ind_mono fun ⟨h₀, h₁, h₂⟩ => ⟨_, _, p.r₀ + r.1.1.β, r.1.1.c₀, h₀, ?_, ?_, .inl ?_⟩
      · exact .tail _ (h₁.1 ▸ .head _)
      · exact h₂.1 ▸ .head _
      · rw [show p.r₀ + r.1.1.β + (p.r₁ - p.r₀) = p.r₁ + r.1.1.β by abel]; exact h₁.2.trans h₂.2.symm
    simp only [ε, pr_eq_out]
    rw [ideally_toReal _ fun P => mean_le_one _ fun s => Ideal.out_le_one ..]
    refine (ENNReal.toReal_mono (b := ((q + 2).choose 2 : ℕ) * (2 / (card B - (q + 3) : ℕ) ^ 2)) ?_ ?_).trans_eq ?_
    · exact ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))))
    · rw [mean_comm]
      refine mean_le _ fun s _ => (mean_mono _ fun P _ => run P s).trans ?_
      simpa [part, Has, Win] using key s
    · rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow]
      simp only [ENNReal.toReal_natCast, Nat.cast_sub lt.le]; push_cast; simp; ring
  refine ⟨main, fun hB hq => main.trans ?_⟩
  have hq' : (q : ℝ) + 3 ≤ 2 ^ 120 := by exact_mod_cast hq
  have hc : ((q + 2).choose 2 : ℝ) ≤ (q + 2) ^ 2 / 2 := by simpa using Nat.choose_le_pow_div (α := ℝ) 2 (q + 2)
  rw [hB]; push_cast
  calc _ ≤ 2 * ((q + 2 : ℝ) ^ 2 / 2) / (2 ^ 128 - 2 ^ 120) ^ 2 := 
        div_le_div₀ (by positivity) (by linarith) (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
    _ ≤ _ := by linarith [sq_nonneg (q + 2 : ℝ)]

omit [Fintype B] [Fintype K] in
theorem until_key (h : Host A σ) (E : K → Equiv.Perm B) (k : K) (P : Equiv.Perm B) (φ : α → ℝ≥0∞)
    (D : Prog ((K × Bool × B) ⊕ Q) (Two (fun _ => B) A) α) : ∀ L s,
    mean (lawWith (logged h E) D (L, s)) (fun r => φ r.1 * ind (k ∉ r.2.1.map (·.1))) ≤
      ind (k ∉ L.map (·.1)) * out (beside h (update E k P)) D s φ := by
  induction D with
  | ret a => intro L s; simp [lawWith, mul_comm]
  | draw l κ ih => intro L s; simp only [lawWith, mean_bind, out_draw, ← mean_mul]; exact mean_mono _ fun b _ => ih b L s
  | ask x κ ih =>
    intro L s
    rcases x with z | x <;> simp only [lawWith, mean_bind, out_ask, logged, beside, mean_map, mean_pure, ← mean_mul]
    · refine (ih ..).trans ?_
      by_cases e : z.1 = k <;> simp [entry, e, Ne.symm]
    · exact mean_mono _ fun r _ => ih ..
theorem prp : Prp := by
  intro K B Q A _ _ _ W D q c
  let h (P : Equiv.Perm B) : Host (Two A fun _ : B => B) W.σ | .inl c, s => W.answer c s | .inr x, s => .pure (P x, s)
  let x (φ : Prop → ℝ≥0∞) := mean W.start fun s => mean (unif (K → Equiv.Perm B)) fun E => mean (unif K) fun k =>
    out (beside (h (E k)) E) D s φ
  let y (φ : Prop → ℝ≥0∞) := mean W.start fun s => mean (unif (K → Equiv.Perm B)) fun E => mean (unif (Equiv.Perm B)) fun P =>
    out (beside (h P) E) D s φ
  refine le_of_eq_of_le (b := |(x ind).toReal - (y ind).toReal|) ?_ ?_
  · have sub (f g : (K → Equiv.Perm B) → ℝ) : ideally (fun P => f P - g P) = ideally f - ideally g := by simp [ideally, sub_div]
    simp only [Core.prp, sub, pr_eq_out]
    rw [ideally_toReal _ fun P => mean_le_one _ fun s => Ideal.out_le_one .., ideally_toReal _ fun P => mean_le_one _ fun s =>
      Ideal.out_le_one .., mean_comm, mean_comm (unif _)]
    congr 3 <;> refine mean_congr _ fun s _ => mean_congr _ fun E _ => ?_ <;> rw [out_sample] <;>
      refine mean_congr _ fun k _ => ?_ <;> rw [out_via, out_fixing] <;> congr 2 <;> funext c t <;> cases c <;> simp [h, lawWith_call]
  have g : ∀ φ : Prop → ℝ≥0∞, (∀ a, φ a ≤ 1) → (y φ).toReal ≤ (x φ).toReal + q / card K := fun φ hφ => by
    refine (toReal_le_add (b := x φ) (e := q / card K) (mean_ne_top _ fun s => mean_le_one _ fun P => mean_le_one _ fun k =>
      mean_le_one _ fun r => hφ _) (ENNReal.div_ne_top (by simp) (by simp)) ?_).trans_eq (by simp)
    simp only [x, y]
    rw [← mean_add_const]; refine mean_mono _ fun s _ => ?_
    have e : (mean (unif (K → Equiv.Perm B)) fun E => mean (unif K) fun k => out (beside (h (E k)) E) D s φ) =
        mean (unif (K → Equiv.Perm B)) fun E => mean (unif (Equiv.Perm B)) fun P => mean (unif K) fun k =>
          out (beside (h P) (update E k P)) D s φ := by
      rw [mean_comm]; simp only [mean_comm _ (unif K)]
      refine mean_congr _ fun k _ => ?_
      rw [Vrf.Ideal.mean_table_update k, mean_comm]; simp [out]
    rw [e, ← mean_add_const]; refine mean_mono _ fun E _ => ?_
    rw [← mean_add_const]; refine mean_mono _ fun P _ => ?_
    have len := lawWith_grows (h := logged (h P) E) (μ := fun t => t.1.length) (k := 1) (o := Sum.isLeft) (by
      rintro (z | c) t r hr <;> simp only [logged, PMF.mem_support_pure_iff, PMF.mem_support_map_iff] at hr
      · subst hr; simp
      · obtain ⟨_, -, rfl⟩ := hr; simp) c ([], s)
    rw [abs (h := logged (h P) E) Prod.snd (fun _ => True) (by simp)
      (by rintro (z | c) s - ψ <;> simp [logged, beside]) D _ ([], s) trivial]
    calc _ ≤ mean (lawWith (logged (h P) E) D ([], s)) fun r =>
          mean (unif K) (fun k => φ r.1 * ind (k ∉ r.2.1.map (·.1))) + q / card K := mean_mono _ fun r hr => by
          refine le_trans (le_mean (unif K) fun k _ => ?_) ((mean_add ..).trans_le (add_le_add le_rfl
            (mean_unif_set {k | k ∈ r.2.1.map (·.1)} q ?_)))
          · by_cases g : k ∈ r.2.1.map (·.1) <;> simp [g, hφ, -List.mem_map]
          · have : r.2.1.length ≤ q := by simpa using len r hr
            rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
            exact_mod_cast (List.toFinset_card_le _).trans (by simpa)
      _ ≤ _ := by
          rw [mean_add_const, mean_comm]; gcongr
          exact mean_mono _ fun k _ => by simpa using until_key (h P) E k P φ D [] s
  have co : ∀ x y : ℝ≥0∞, x + y = 1 → y.toReal = 1 - x.toReal := fun x y h => by
    have hx : x ≠ ⊤ := by rintro rfl; simp at h
    have hy : y ≠ ⊤ := by rintro rfl; simp at h
    rw [← ENNReal.toReal_one, ← h, ENNReal.toReal_add hx hy]; ring
  have g₂ := g (fun p => ind (¬ p)) fun _ => ind_le_one _
  rw [co (x ind) (x _) (by simp [x, out, ← mean_add, ind_add_ind_not]),
    co (y ind) (y _) (by simp [y, out, ← mean_add, ind_add_ind_not])] at g₂
  rw [abs_le]; constructor <;> linarith [g ind ind_le_one]
end Vrf.Transparency.Block

namespace Vrf.Transparency
theorem strayFigures : StrayFigures := by
  refine ⟨fun X K S B _ _ _ _ _ _ E p hB hK => ?_, fun K S F C P Sd _ _ _ _ _ _ _ _ E κ hF hK le => ?_⟩
  · convert (Block.fresh X Empty K S B (fun _ => Unit) E p (.random fun _ => Common.unif B) fun _ => .pure ()).1 using 1
    rw [hB, hK]; norm_num
  · have e : (1 / 2 ^ (320 - κ) : ℝ) = Fintype.card K / Fintype.card F := by
      rw [hF, hK, ← Nat.sub_add_cancel le, Nat.add_sub_cancel]; push_cast; field_simp; ring
    rw [e]
    exact ⟨(Alternating.fresh Empty Empty K S F (fun _ => Unit) E fun _ => .pure ()).1,
      (Anchored.fresh Empty K S F C Sd Empty P (fun _ => Unit) E fun _ => .pure ()).1⟩
end Vrf.Transparency
