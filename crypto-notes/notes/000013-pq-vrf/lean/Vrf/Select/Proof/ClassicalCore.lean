import Vrf.Select.Proof.TieSide
/-! # Digests against a classical player, on a finite table

A set of asked points is safe if no two digests of one oracle in it agree and it holds no chain with a lucky answer. A new
point ends safety with chance ε if it is a last call, and with chance n / M if it is a digest. -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {X α : Type} {V : X → Type}

/-- The mean number of new points at which the event comes. -/
def hits (Ev : Finset X → X → Table V → Prop) (g : Table V) : Prog X V α → Finset X → ℝ≥0∞
  | .ret _, _ => 0
  | .draw p k, A => mean p fun b => hits Ev g (k b) A
  | .ask x k, A => ind (x ∉ A ∧ Ev A x g) + hits Ev g (k (g x)) (insert x A)
theorem hits_le [Fintype X] [∀ x, Fintype (V x)] (ν : (x : X) → PMF (V x)) {Ev : Finset X → X → Table V → Prop} {δ : ℕ → ℝ≥0∞}
    (rare : ∀ A x g n, x ∉ A → A.card ≤ n → mean (ν x) (fun v => ind (Ev A x (update g x v))) ≤ δ n) {p : Prog X V α} {m : ℕ}
    (c : Law.Calls all p m) (A : Finset X) {n : ℕ} (hA : A.card ≤ n) (w : Table V → ℝ≥0∞)
    (hw : ∀ g x v, x ∉ A → w (update g x v) = w g) :
    mean (tables ν) (fun g => w g * hits Ev g p A) ≤ (∑ s ∈ Finset.range m, δ (n + s)) * mean (tables ν) w := by
  induction p generalizing m n A w with
  | ret y => simp [hits]
  | draw p k ih =>
    simp only [hits, ← Common.mean_mul (p := p)]
    rw [mean_comm]
    exact Common.mean_le _ fun b hb => ih b (c b hb) A hA w hw
  | ask x k ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have : 1 ≤ m := c.1; omega⟩
    simp only [hits, mul_add, Common.mean_add, Finset.sum_range_succ', add_mul, add_zero]
    simp only [← Nat.add_assoc n, Nat.add_right_comm n _ 1]
    rw [add_comm]
    refine add_le_add ?_ ?_
    · have split (F : V x → Table V → ℝ≥0∞) : mean (tables ν) (fun g => F (g x) g) =
          ∑ v, mean (tables ν) fun g => ind (g x = v) * F v g := by
        rw [← mean_sum]
        exact congrArg _ (funext fun g => by rw [Finset.sum_eq_single (g x) (fun v _ n => by simp [ind_neg n.symm]) (by simp)]; simp)
      rw [split fun v g => w g * hits Ev g (k v) (insert x A), split fun _ g => w g, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      simp only [← mul_assoc]
      refine ih v (c.2 v) _ (n := n + 1) (by have := Finset.card_insert_le x A; omega) (fun g => ind (g x = v) * w g) fun g y u hy => ?_
      rw [Finset.mem_insert, not_or] at hy
      rw [hw _ _ _ hy.2, update_of_ne (Ne.symm hy.1)]
    · by_cases hx : x ∈ A
      · simp [hx]
      · rw [tables_redraw ν x, ← Common.mean_mul]
        refine Common.mean_mono _ fun g _ => ?_
        simp only [hw _ _ _ hx, hx, not_false_eq_true, true_and, Common.mean_mul]
        rw [mul_comm (δ n)]; exact mul_le_mul_right (rare A x g n hx hA) _
/-- Asks the listed points. -/
def asks (y : α) : List X → Prog X V α | [] => .ret y | x :: l => .ask x fun _ => asks y l
theorem calls_asks {p : Prog X V α} {h n : ℕ} (c : Law.Calls all p h) (need : α → List X) (hn : ∀ y, (need y).length ≤ n) :
    Law.Calls all (p.bind fun y => asks y (need y)) (h + n) := by
  induction p generalizing h with
  | ret y =>
    have (l : List X) (m) (e : l.length ≤ m) : Law.Calls all (asks (V := V) y l) m := by
      induction l generalizing m with
      | nil => trivial
      | cons x l ih => exact ⟨by simp at e ⊢; omega, fun _ => ih _ (by simp at e ⊢; omega)⟩
    exact this _ _ ((hn y).trans (Nat.le_add_left ..))
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih =>
    have : 1 ≤ h := c.1
    exact ⟨by simp; omega, fun r => by rw [show h + n - (all x).toNat = h - (all x).toNat + n by simp; omega]; exact ih r (c.2 r)⟩
theorem le_hits {Ev : Finset X → X → Table V → Prop} {g : Table V} {Safe : Finset X → Prop}
    (step : ∀ A x, Safe A → x ∉ A → ¬ Ev A x g → Safe (insert x A)) (need : α → List X) (win : α → Prop)
    (lose : ∀ y A, win y → (∀ x ∈ need y, x ∈ A) → ¬ Safe A) (p : Prog X V α) (A : Finset X) (s : Safe A) :
    mean (fixed g p) (fun y => ind (win y)) ≤ hits Ev g (p.bind fun y => asks y (need y)) A := by
  have next {A x} (s : Safe A) {a b : ℝ≥0∞} (one : a ≤ 1) (h : Safe (insert x A) → a ≤ b) : a ≤ ind (x ∉ A ∧ Ev A x g) + b := by
    by_cases e : x ∉ A ∧ Ev A x g
    · rw [ind_pos e]; exact one.trans le_self_add
    · refine (h ?_).trans le_add_self
      by_cases hx : x ∈ A
      · rwa [Finset.insert_eq_of_mem hx]
      · exact step A x s hx fun u => e ⟨hx, u⟩
  induction p generalizing A with
  | ret y =>
    have (l : List X) (A) (s : Safe A) (e : ∀ x ∈ need y, x ∈ A ∨ x ∈ l) : ind (win y) ≤ hits Ev g (asks y l) A := by
      induction l generalizing A with
      | nil => rw [ind_neg fun u => lose y A u (fun x hx => (e x hx).resolve_right (by simp)) s]; exact zero_le
      | cons x l ih => exact next s (ind_le_one _) fun s => ih _ s fun z hz => by have := e z hz; simp at this ⊢; tauto
    exact (Common.mean_pure ..).le.trans (this _ A s fun _ => .inr)
  | draw p k ih => exact (Common.mean_bind ..).le.trans (Common.mean_mono _ fun b _ => ih b A s)
  | ask x k ih => exact next s (mean_ind_le_one ..) fun s => ih _ _ s

variable {J : ℕ} {D : Fin J → Type} (uses : X → Fin J → Prop) (kind : X → Fin J → Prop)
  (digest : (i : Fin J) → (x : X) → V x → D i) (want : (i : Fin J) → (Fin J → Option X) → X → D i)
/-- The link i of the transcript holds, at a point of A. -/
def Link (A : Finset X) (g : Table V) (m : Fin J → Option X) (z : X) (i : Fin J) : Prop :=
  if uses z i then ∃ x ∈ A, m i = some x ∧ kind x i ∧ digest i x (g x) = want i m z else m i = none
/-- No two digests of one oracle agree. -/
def Free (A : Finset X) (g : Table V) : Prop :=
  ∀ i, ∀ x ∈ A, ∀ x' ∈ A, kind x i → kind x' i → digest i x (g x) = digest i x' (g x') → x = x'
variable {uses kind digest want}
theorem Link.congr {A : Finset X} {g g' : Table V} (e : ∀ x ∈ A, g x = g' x) {m z i} (l : Link uses kind digest want A g m z i) :
    Link uses kind digest want A g' m z i := by
  unfold Link at l ⊢
  split_ifs at l ⊢
  · obtain ⟨x, hx, a, b, c⟩ := l; exact ⟨x, hx, a, b, e x hx ▸ c⟩
  · exact l
theorem Free.congr {A : Finset X} {g g' : Table V} (e : ∀ x ∈ A, g x = g' x) (f : Free kind digest A g) : Free kind digest A g' :=
  fun i x hx x' hx' a b c => f i x hx x' hx' a b (by rw [e x hx, e x' hx', c])
theorem Free.unique (later : ∀ i m m' z, (∀ l, i < l → m l = m' l) → want i m z = want i m' z) {A : Finset X} {g : Table V}
    (f : Free kind digest A g) {m m' z} (P : Fin J → Prop) (up : ∀ i l, P i → i < l → P l)
    (l : ∀ i, P i → Link uses kind digest want A g m z i) (l' : ∀ i, P i → Link uses kind digest want A g m' z i) (i) :
    P i → m i = m' i := by
  induction i using WellFoundedGT.induction with | _ i ih
  intro hi
  have a := l i hi; have b := l' i hi
  unfold Link at a b
  split_ifs at a b
  · obtain ⟨x, hx, e, k, d⟩ := a
    obtain ⟨x', hx', e', k', d'⟩ := b
    rw [e, e', f i x hx x' hx' k k' (by rw [d, d', later i m m' z fun l hl => ih l hl (up i l hi hl)])]
  · rw [a, b]

theorem classical_core [Fintype X] [∀ x, Fintype (V x)] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (ν : (x : X) → PMF (V x))
    {lucky : Table V → (Fin J → Option X) → X → Prop} {p : Prog X V α} (script : α → Option ((Fin J → Option X) × X))
    {h κ : ℕ} {ε M : ℝ} (hM : 0 < M) (card : ∀ i, M ≤ Fintype.card (D i)) (few : ∀ x, (Finset.univ.filter (kind x)).card ≤ κ)
    (law : ∀ x i, kind x i → (ν x).map (digest i x) = unif (D i))
    (later : ∀ i m m' z, (∀ l, i < l → m l = m' l) → want i m z = want i m' z) (last : ∀ g m z, lucky g m z → ∀ i, m i ≠ some z)
    (rare : ∀ g m z, mean (ν z) (fun v => ind (lucky (update g z v) m z)) ≤ .ofReal ε) (c : Law.Calls all p h) :
    mean (tables ν) (fun g => mean (fixed g p) fun y => ind (∃ m z, script y = some (m, z) ∧ lucky g m z ∧ ∀ i,
      if uses z i then ∃ x, m i = some x ∧ kind x i ∧ digest i x (g x) = want i m z else m i = none)) ≤
      ∑ s ∈ Finset.range (h + (J + 1)), (ENNReal.ofReal ε + κ * ((2 * s : ℕ) * ENNReal.ofReal M⁻¹)) := by
  let L := Link uses kind digest want
  let Ev (A : Finset X) (x : X) (g : Table V) : Prop := Free kind digest A g ∧
    ((∃ m, (∀ i, L A g m x i) ∧ lucky g m x) ∨ ∃ i ∈ Finset.univ.filter (kind x),
      (∃ x' ∈ A, digest i x (g x) = digest i x' (g x')) ∨
        ∃ z ∈ A, ∃ m, (∀ l, i < l → L A g m z l) ∧ digest i x (g x) = want i m z)
  let need (y : α) : List X := (script y).elim [] fun s => s.2 :: List.ofFn fun i => (s.1 i).getD s.2
  refine le_trans (Common.mean_mono _ fun g _ => ?_) ((hits_le ν (Ev := Ev)
    (δ := fun s => ENNReal.ofReal ε + κ * ((2 * s : ℕ) * ENNReal.ofReal M⁻¹)) (fun A x g n hx hA => ?_)
    (calls_asks (n := J + 1) c need fun y => by rcases e : script y with _ | s <;> simp [need, e]) ∅ (n := 0) (by simp)
    (fun _ => 1) fun _ _ _ _ => rfl).trans (by simp only [Common.mean_const, mul_one, zero_add, le_refl]))
  · rw [one_mul]
    refine le_hits (Safe := fun A => Free kind digest A g ∧ ∀ z ∈ A, ∀ m, (∀ i, L A g m z i) → ¬ lucky g m z)
      (fun A x s hx ev => ?_) need _ (fun y A ⟨m, z, e, l, ch⟩ inn s => ?_) p ∅ ⟨fun _ _ h => by simp at h, fun _ h => by simp at h⟩
    · have down {m z i} (l : L (insert x A) g m z i) :
          L A g m z i ∨ m i = some x ∧ kind x i ∧ digest i x (g x) = want i m z := by
        unfold L Link at l ⊢
        split_ifs at l ⊢
        · obtain ⟨y, hy, u⟩ := l
          rcases Finset.mem_insert.1 hy with rfl | hy'
          exacts [.inr u, .inl ⟨y, hy', u⟩]
        · exact .inl l
      refine ⟨fun i y hy y' hy' a b d => ?_, fun z hz m ch l => ?_⟩
      · rcases Finset.mem_insert.1 hy with rfl | u <;> rcases Finset.mem_insert.1 hy' with rfl | u'
        · rfl
        · exact (ev ⟨s.1, .inr ⟨i, by simpa using a, .inl ⟨_, u', d⟩⟩⟩).elim
        · exact (ev ⟨s.1, .inr ⟨i, by simpa using b, .inl ⟨_, u, d.symm⟩⟩⟩).elim
        · exact s.1 i y u y' u' a b d
      · rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact ev ⟨s.1, .inl ⟨m, fun i => (down (ch i)).resolve_right fun u => last _ _ _ l i u.1, l⟩⟩
        · refine s.2 z hz' m (fun i => ?_) l
          induction i using WellFoundedGT.induction with | _ i ih
          exact (down (ch i)).resolve_right fun u => ev ⟨s.1, .inr ⟨i, by simpa using u.2.1, .inr ⟨z, hz', m, ih, u.2.2⟩⟩⟩
    · refine s.2 z (inn z (by simp [need, e])) m (fun i => ?_) l
      have := ch i
      unfold L Link
      split_ifs at this ⊢
      · obtain ⟨x, a, b⟩ := this
        exact ⟨x, inn x (by simp only [need, e, Option.elim]; exact List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i, by simp [a]⟩)), a, b⟩
      · exact this
  · have off (v) (y) (hy : y ∈ A) : update g x v y = g y := update_of_ne (fun e : y = x => hx (e ▸ hy)) ..
    by_cases f : Free kind digest A g
    swap
    · rw [(mean_ind_eq_zero ..).2 fun v _ ev => f (ev.1.congr (off v))]; exact zero_le
    refine ((mean_ind_mono _ fun v _ ev => ev.2).trans (mean_ind_or_le ..)).trans (add_le_add ?_ ?_)
    · by_cases ex : ∃ m, ∀ i, L A g m x i
      · obtain ⟨m, hm⟩ := ex
        refine le_trans (mean_ind_mono _ fun v _ ⟨m', ch, l⟩ => ?_) (rare g m x)
        rwa [show m = m' from funext fun i => f.unique later (fun _ => True) (fun _ _ _ _ => trivial) (fun i _ => hm i)
          (fun i _ => (ch i).congr (off v)) i trivial]
      · rw [(mean_ind_eq_zero ..).2 fun v _ ⟨m', ch, _⟩ => ex ⟨m', fun i => (ch i).congr (off v)⟩]; exact zero_le
    · refine (mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun i k => ?_).trans
        (by rw [nsmul_eq_mul]; exact mul_le_mul_left (Nat.cast_le.2 (few x)) _))
      let aim (z : X) : D i := if e : ∃ m, ∀ l, i < l → L A g m z l then want i e.choose z else Classical.arbitrary _
      let S : Finset (D i) := A.image (fun x' => digest i x' (g x')) ∪ A.image aim
      refine le_trans (mean_ind_mono (E' := fun v => digest i x v ∈ (S : Set (D i))) _ fun v _ ev => ?_) ?_
      · rw [update_self] at ev
        refine Finset.mem_coe.2 (Finset.mem_union.2 (ev.imp (fun ⟨y, hy, d⟩ => ?_) fun ⟨z, hz, m, ch, d⟩ => ?_))
        · exact Finset.mem_image.2 ⟨y, hy, by rw [d, off v y hy]⟩
        · have e : ∃ m, ∀ l, i < l → L A g m z l := ⟨m, fun l hl => (ch l hl).congr (off v)⟩
          exact Finset.mem_image.2 ⟨z, hz, by
            rw [d]; exact (dif_pos e).trans (later _ _ _ _ (f.unique later (i < ·) (fun _ _ => lt_trans) e.choose_spec
              fun l hl => (ch l hl).congr (off v)))⟩
      · rw [← Common.mean_map (ν x) (digest i x) fun d => ind (d ∈ (S : Set (D i))), law x i (by simpa using k)]
        refine mean_ind_mem_le _ (fun d => ?_) _ _ ?_
        · rw [unif_apply, ENNReal.ofReal_inv_of_pos hM]
          exact ENNReal.inv_le_inv.2 (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (card i))
        · rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
          have := Finset.card_union_le (A.image fun x' => digest i x' (g x')) (A.image aim)
          have := Finset.card_image_le (s := A) (f := fun x' => digest i x' (g x'))
          have := Finset.card_image_le (s := A) (f := aim)
          simp only [S]; omega
end Vrf.Select
