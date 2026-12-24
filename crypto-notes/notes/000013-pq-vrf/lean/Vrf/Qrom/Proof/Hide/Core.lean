import Vrf.Qrom.Proof.Plant.Core
import Quantum.Textbook.Proof.Core
import Quantum.Proof.HideNames
/-! # Two hosts, stopped at the first classical difference

The induction of Quantum.Textbook.core (note 000001), for hosts with a state and with weights that end at a bad call. The
weights are then bounded by naming programs in the second game, which notes the event. -/
noncomputable section
namespace Vrf.Qrom.Stop
open Classical Common Quantum Quantum.Reset Matrix
open Quantum.Textbook (M M_op M_shift Leaf layer_step)
open scoped ENNReal
variable {Q α β σ : Type} {R : Q → Type} {S : Regs}

section
variable (h : (x : Q) → σ → PMF (R x × σ)) (val : σ → Prog Q R S.V → S.V) (bad : σ → Q → Prop)
def hits (hit : σ → Prog Q R S.V → Prop) : Tree S Q R α → (S.Basis → ℂ) → σ → ℝ≥0∞
  | .ret _, _, _ => 0
  | .draw p k, ψ, s => ∑' b, p b * hits hit (k b) ψ s
  | .ask x k, ψ, s => if bad s x then 0 else ∑' r, h x s r * hits hit (k r.1) ψ r.2
  | .act _ op k, ψ, s => ∑ o, hits hit (k o) (op o *ᵥ ψ) s
  | .layer l f k, ψ, s => Textbook.part (fun z => ∃ u ∈ l, hit s (f (z.1 u))) ψ + hits hit k (shift l (fun x => val s (f x)) ψ) s
def lost : Tree S Q R α → (S.Basis → ℂ) → σ → ℝ≥0∞
  | .ret _, _, _ => 0
  | .draw p k, ψ, s => ∑' b, p b * lost (k b) ψ s
  | .ask x k, ψ, s => if bad s x then M ψ else ∑' r, h x s r * lost (k r.1) ψ r.2
  | .act _ op k, ψ, s => ∑ o, lost (k o) (op o *ᵥ ψ) s
  | .layer l f k, ψ, s => lost k (shift l (fun x => val s (f x)) ψ) s
end

theorem core {K L a b a' b' : ℝ≥0∞} (leaf : Leaf S K L a b a' b') (H : Bool → (x : Q) → σ → PMF (R x × σ))
    (val : Bool → σ → Prog Q R S.V → S.V) {bad : σ → Q → Prop} {hit : σ → Prog Q R S.V → Prop} {o ok}
    (hH : ∀ s x, ¬ bad s x → H true x s = H false x s) (hv : ∀ s f, ¬ hit s f → val true s f = val false s f)
    {φ : α × σ → ℝ≥0∞} (hφ : ∀ y, φ y ≤ 1) (e : Bool) (t : Tree S Q R α) :
    ∀ {q d n : ℕ} (u w : S.Basis → ℂ) (s : σ) (c : ℝ), 0 < c → t.Caps o ok q d n →
    t.form (H e) (val e) φ u s + (a * M u + b * M w) ≤
      K * (t.form (H !e) (val !e) φ w s + lost (H false) (val false) bad t (cond e w u) s) + (a' * M u + b' * M w) +
      L * (.ofReal ((c + d) / c * mass (u - w)) + .ofReal (4 * (c + d)) * hits (H false) (val false) bad hit t (cond e w u) s) := by
  have far (u w : S.Basis → ℂ) (c : ℝ) (hc : 0 < c) (d : ℕ) (y) : L * M (u - w) ≤ L * (.ofReal ((c + d) / c * mass (u - w)) + y) :=
    mul_le_mul_right (le_add_right (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (mass_nonneg _)
      ((le_div_iff₀ hc).2 (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))))) _
  induction t with
  | ret y => exact fun u w s c hc _ => (leaf.2 _ (hφ _) u w).trans (add_le_add (by simp [Tree.form, lost, M]) (far u w c hc _ _))
  | draw p k ih =>
    intro q d n u w s c hc h
    simp only [Tree.form, lost, hits]
    rw [← psum_const p (a * M u + b * M w), ← psum_const p (a' * M u + b' * M w),
      ← psum_const p (ENNReal.ofReal ((c + d) / c * mass (u - w)))]
    simp only [← wsum_add, ← wsum_mul]
    exact wsum_le fun y hy => ih y u w s c hc (h y hy)
  | ask x k ih =>
    intro q d n u w s c hc h
    by_cases hx : bad s x
    · have top : _ ≤ M u := form_le_mass (H e) (val e) h hφ u s
      simp only [lost, hx, if_true]
      cases e
      · have := leaf.2 0 zero_le u w
        simp only [zero_mul, mul_zero, zero_add] at this
        rw [add_assoc]
        exact add_le_add (top.trans (le_add_self.trans (le_mul_of_one_le_left' leaf.1)))
          (this.trans (add_le_add_right (far u w c hc _ _) _))
      · have := leaf.2 1 le_rfl u w
        simp only [one_mul] at this
        exact (add_le_add_left top _).trans (this.trans (add_le_add (add_le_add_left
          (mul_le_mul_right le_add_self _) _) (far u w c hc _ _)))
    · have e1 : H e x s = H false x s := by cases e <;> simp [hH s x hx]
      have e2 : H (!e) x s = H false x s := by cases e <;> simp [hH s x hx]
      simp only [Tree.form, lost, hits, hx, if_false, e1, e2]
      rw [← psum_const (H false x s) (a * M u + b * M w), ← psum_const (H false x s) (a' * M u + b' * M w),
        ← psum_const (H false x s) (ENNReal.ofReal ((c + d) / c * mass (u - w)))]
      simp only [← wsum_add, ← wsum_mul]
      exact wsum_le fun y _ => ih y.1 u w y.2 c hc (h.2 _)
  | act m op k ih =>
    intro q d n u w s c hc h
    have hd : ENNReal.ofReal ((c + d) / c * mass (u - w)) = ∑ i, .ofReal ((c + d) / c * mass (op i *ᵥ u - op i *ᵥ w)) := by
      simp only [← mulVec_sub]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by positivity) (mass_nonneg _), ← Finset.mul_sum,
        sum_mass_op h.1]
    have hs (i) : op i *ᵥ cond e w u = cond e (op i *ᵥ w) (op i *ᵥ u) := by cases e <;> rfl
    simp only [Tree.form, lost, hits, hs]
    rw [hd, ← M_op h.1 u, ← M_op h.1 w]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ih i _ _ s c hc (h.2 i)
  | layer l f k ih =>
    intro q d n u w s c hc h
    have key := ih (shift l (fun x => val e s (f x)) u) (shift l (fun x => val (!e) s (f x)) w) s (c + 1) (by linarith) h.2.2.2
    have hs : cond e (shift l (fun x => val (!e) s (f x)) w) (shift l (fun x => val e s (f x)) u) =
        shift l (fun x => val false s (f x)) (cond e w u) := by cases e <;> rfl
    have hd : c + 1 + ((d - 1 : ℕ) : ℝ) = c + d := by rw [Nat.cast_sub h.2.2.1]; push_cast; ring
    rw [hs, hd, M_shift, M_shift] at key
    refine key.trans (add_le_add_right (mul_le_mul_right ?_ _) _)
    rw [hits, mul_add (ENNReal.ofReal (4 * (c + d))), ← add_assoc]
    refine add_le_add_left (layer_step l _ _ (fun x => val true s (f x)) u w _ (fun y => ∃ i ∈ l, hit s (f (y i)))
      (fun z hz i hi => ?_) hc (by positivity) ?_) _
    · have := hv s (f (z.1 i)) fun r => hz ⟨i, hi, r⟩
      cases e <;> simp [this]
    · cases e <;> simp only [cond, Bool.not_true, Bool.not_false, shift_sub] <;> abel

/-! ## The host that notes the event -/
variable (h : (x : Q) → σ → PMF (R x × σ)) (ev : σ → Q → Prop)
def noting (x : Q) (u : σ × Prop) : PMF (R x × σ × Prop) := (h x u.1).map fun r => (r.1, r.2, u.2 ∨ ev u.1 x)
variable (val : σ → Prog Q R S.V → S.V)
theorem noted {o ok} {t : Tree S Q R α} {q d n} (c : t.Caps o ok q d n) (ψ s) {f : Prop} (hf : f) :
    M ψ ≤ t.form (noting h ev) (fun u => val u.1) (fun y => ind y.2.2) ψ (s, f) := by
  induction t generalizing q d n ψ s f with
  | ret y => simp [Tree.form, ind_pos hf, M]
  | draw p k ih => exact (psum_const p _).ge.trans (wsum_le fun b hb => ih b (c b hb) ψ s hf)
  | ask x k ih =>
    rw [Tree.form, noting, tsum_map_mul']
    exact (psum_const _ _).ge.trans (wsum_le fun r _ => ih r.1 (c.2 _) ψ r.2 (.inl hf))
  | act m op k ih => exact (M_op c.1 ψ).ge.trans (Finset.sum_le_sum fun i _ => ih i (c.2 i) _ s hf)
  | layer l g k ih => exact (M_shift _ _ ψ).ge.trans (ih c.2.2.2 _ s hf)
theorem weights_le (pt : σ → Q → Prop) (hit : σ → Prog Q R S.V → Prop) {o ok} {t : Tree S Q R α} {q d n}
    (c : t.Caps o ok q d n) (ψ s) {f : Prop} (hf : ¬ f) :
    hits h val (fun s x => pt s x ∨ ev s x) hit t ψ s ≤
      Hiding.hits (noting h ev) (fun u => val u.1) (fun u g => ¬ u.2 ∧ hit u.1 g) t ψ (s, f) ∧
    lost h val (fun s x => pt s x ∨ ev s x) t ψ s ≤
      Hiding.lost (noting h ev) (fun u => val u.1) (fun u x => ¬ u.2 ∧ pt u.1 x) t ψ (s, f) +
      t.form (noting h ev) (fun u => val u.1) (fun y => ind y.2.2) ψ (s, f) := by
  induction t generalizing q d n ψ s f with
  | ret y => exact ⟨le_rfl, zero_le⟩
  | draw p k ih =>
    exact ⟨wsum_le fun b hb => (ih b (c b hb) ψ s hf).1, (wsum_le fun b hb => (ih b (c b hb) ψ s hf).2).trans (wsum_add ..).le⟩
  | ask x k ih =>
    simp only [hits, lost, Hiding.hits, Hiding.lost, Tree.form, noting, tsum_map_mul']
    by_cases b : pt s x ∨ ev s x
    · simp only [if_pos b]
      refine ⟨zero_le, b.elim (fun b => ?_) fun b => le_add_left ?_⟩
      · rw [if_pos ⟨hf, b⟩]; exact le_add_right le_self_add
      · exact (psum_const _ _).ge.trans (wsum_le fun r _ => noted h ev val (c.2 _) ψ r.2 (.inr b))
    · simp only [if_neg b]
      have nf : ¬ (f ∨ ev s x) := fun u => u.elim hf fun u => b (.inr u)
      refine ⟨wsum_le fun r _ => (ih r.1 (c.2 _) ψ r.2 nf).1, ?_⟩
      rw [add_assoc, ← wsum_add]
      exact le_add_left (wsum_le fun r _ => (ih r.1 (c.2 _) ψ r.2 nf).2)
  | act m op k ih =>
    exact ⟨Finset.sum_le_sum fun i _ => (ih i (c.2 i) _ s hf).1,
      (Finset.sum_le_sum fun i _ => (ih i (c.2 i) _ s hf).2).trans Finset.sum_add_distrib.le⟩
  | layer l g k ih =>
    refine ⟨add_le_add ?_ (ih c.2.2.2 _ s hf).1, (ih c.2.2.2 _ s hf).2⟩
    simp only [part_eq, hf, not_false_eq_true, true_and, Textbook.part]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_left (ind_exists_mem_le l fun u => hit s (g (z.1 u))) _

/-- Names the routine's counted call number i. -/
def pick (o : Q → Bool) : Prog Q R β → ℕ → Prog Q R (Option Q)
  | .ask x k, i => if o x ∧ i = 0 then .ret (some x) else .ask x fun r => pick o (k r) (i - (o x).toNat)
  | _, _ => .ret none
variable {a o : Q → Bool} {H : Bool → (x : Q) → σ → PMF (R x × σ)} {B : σ → Q → Prop}
/-- The score of a name: a counted point with different answers, before the event. -/
def score (a o : Q → Bool) (B : σ → Q → Prop) (y : Option Q × σ × Prop) : ℝ≥0∞ :=
  ind (∃ x ∈ y.1, a x ∧ o x ∧ ¬ y.2.2 ∧ B y.2.1 x)
theorem noting_still (still : Still a (H false)) {x} (hx : a x) (u : σ × Prop) {r} (e : H false x u.1 = .pure (r, u.1)) :
    noting (H false) (fun s x => ¬ a x ∧ B s x) x u = .pure (r, u) := by
  rw [noting, e, PMF.pure_map]; simp [hx]
theorem pick_hits [Zero β] (still : ∀ b, Still a (H b)) (agree : ∀ s x, (a x ∧ ¬ o x) ∨ ¬ B s x → H true x s = H false x s)
    {f : Prog Q R β} {j} (c : Reads a o f j) (u : σ × Prop) (nf : ¬ u.2) (ne : value (H true) u.1 f ≠ value (H false) u.1 f) :
    ∃ i < j, 1 ≤ mean (noting (H false) fun s x => ¬ a x ∧ B s x) (pick o f i) u (score a o B) := by
  induction f generalizing j with
  | ret b => exact (ne rfl).elim
  | draw p k ih => exact c.elim
  | ask x k ih =>
    obtain ⟨r, e⟩ := still false x u.1 c.1
    by_cases hit : o x ∧ B u.1 x
    · refine ⟨0, lt_of_lt_of_le (by simp [hit.1]) c.2.1, ?_⟩
      rw [pick, if_pos ⟨hit.1, rfl⟩, mean_ret, score, ind_pos ⟨x, rfl, c.1, hit.1, nf, hit.2⟩]
    · have same := agree u.1 x (by by_cases b : B u.1 x; exacts [.inl ⟨c.1, fun z => hit ⟨z, b⟩⟩, .inr b])
      rw [value_ask e, value_ask (same.trans e)] at ne
      obtain ⟨i, hi, m⟩ := ih r (c.2.2 r) ne
      refine ⟨i + (o x).toNat, by omega, ?_⟩
      rw [pick, if_neg (by cases o x <;> simp), mean_ask, noting_still (still false) c.1 u e, tsum_pure_mul', Nat.add_sub_cancel]
      exact m
theorem law_noting [Zero β] (still : Still a (H false)) {f : Prog Q R β} {j} (c : Reads a o f j) (u : σ × Prop) :
    lawWith (noting (H false) fun s x => ¬ a x ∧ B s x) f u = .pure (value (H false) u.1 f, u) := by
  induction f generalizing j with
  | ret b => rfl
  | draw p k ih => exact c.elim
  | ask x k ih =>
    obtain ⟨r, e⟩ := still x u.1 c.1
    rw [value_ask e, lawWith, noting_still still c.1 u e, PMF.pure_bind]
    exact ih r (c.2.2 r)

/-- The bound at one table and one first state. -/
theorem perState {K L x y x' y' : ℝ≥0∞} (leaf : Leaf S K L x y x' y') (still : ∀ b, Still a (H b))
    (agree : ∀ s x, (a x ∧ ¬ o x) ∨ ¬ B s x → H true x s = H false x s) {t : Tree S Q R α} {j q d n}
    (cap : t.Caps o (Reads a o · j) q d n) {ψ} (one : mass ψ = 1) {φ : α × σ → ℝ≥0∞} (hφ : ∀ y, φ y ≤ 1) (e : Bool) (s : σ)
    {c : ℝ} (hc : 0 < c) : let N := noting (H false) fun s x => ¬ a x ∧ B s x
    mean (H e) (t.shadow ψ) s φ + (x + y) ≤ K * (mean (H !e) (t.shadow ψ) s φ +
      (∑ i ∈ Finset.range n, mean N (Hiding.atCall o some t ψ i) (s, False) (score a o B) +
        mean N (t.shadow ψ) (s, False) fun y => ind y.2.2)) + (x' + y') + L * (.ofReal (4 * (c + d)) *
      ∑ i ∈ Finset.range q, ∑ k ∈ Finset.range j, mean N (Hiding.atSlot (pick o · k) t ψ i) (s, False) (score a o B)) := by
  intro N
  have form (b) := mean_eq_form (H b) (value (H b)) φ cap (fun f s u => law_reads (still b) u s) one s
  have main := core leaf H (fun b => value (H b)) (bad := fun s x => (a x ∧ o x ∧ B s x) ∨ (¬ a x ∧ B s x))
    (hit := fun s f => value (H true) s f ≠ value (H false) s f) (fun s x nb => agree s x (by tauto))
    (fun _ _ => not_not.1) hφ e t ψ ψ s c hc cap
  have M1 : M ψ = 1 := by rw [M, one, ENNReal.ofReal_one]
  simp only [Bool.cond_self, sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add, M1, mul_one, ← form] at main
  obtain ⟨w1, w2⟩ := weights_le (H false) (fun s x => ¬ a x ∧ B s x) (value (H false)) (fun s x => a x ∧ o x ∧ B s x)
    (fun s f => value (H true) s f ≠ value (H false) s f) cap ψ s not_false
  have lawN := fun f u (c : Reads a o f j) => law_noting (B := B) (β := S.V) (still false) c u
  obtain ⟨n1, n2⟩ := Hiding.names Q Q α _ R S t _ _ q d n N (fun u => value (H false) u.1) (score a o B) ψ (s, False) cap lawN
  have n1 := n1 (fun u g => ¬ u.2 ∧ value (H true) u.1 g ≠ value (H false) u.1 g) j (fun k => (pick o · k)) fun u f c hit => by
    obtain ⟨i, hi, m⟩ := pick_hits still agree c u hit.1 hit.2
    exact m.trans (Finset.single_le_sum (f := fun i => mean N (pick o f i) u (score a o B)) (fun _ _ => zero_le)
      (Finset.mem_range.2 hi))
  have n2 := n2 (fun u x => ¬ u.2 ∧ a x ∧ o x ∧ B u.1 x) some fun u x b =>
    ⟨b.2.2.1, (ind_pos ⟨x, rfl, b.2.1, b.2.2.1, b.1, b.2.2.2⟩).ge⟩
  simp only [one, ENNReal.ofReal_one, mul_one] at n1 n2
  rw [← mean_eq_form N _ _ cap lawN one] at w2
  exact main.trans (add_le_add (add_le_add_left (mul_le_mul_right (add_le_add_right (w2.trans (add_le_add_left n2 _)) _) _) _)
    (mul_le_mul_right (mul_le_mul_right (w1.trans n1) _) _))
end Vrf.Qrom.Stop
