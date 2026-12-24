import LayeredFrontEnd

/-! The front end of the flat proof, for any gate tables, glue forms, layout and
pad places.  Signs are those of characteristic 0; read - as + in characteristic 2. -/
open Finset Polynomial
namespace SampledLists.FlatSoundness
open Pt Module MaskedFront
open UniformProbability (Pr Pr_mono Pr_false)
variable {K W Hd : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [AddCommGroup Hd]
  [Module K Hd] {l : ℕ}
local notation "q" => (Fintype.card K : ℚ)

/-- V's state: U weighs the wires of an instance, Γ the global vector (cell values, pads, one) -/
structure St (K W Hd : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup Hd] [Module K Hd]
    (l : ℕ) where
  v : K
  τ : Fin l → K
  U : Dual K W
  Γ : Dual K Hd
  ok : Prop

def TV (ω : Hd) (del : K) (x : Cube l → W) (s : St K W Hd l) : K :=
  ∑ c, ten eqw s.τ c * s.U (x c) + (s.Γ ω + del)

noncomputable abbrev Er (τ : Fin l → K) := iter (2 / q) (Fin 2 → K) l fun b x m v => v + wP (fun _ => τ b) x m
noncomputable abbrev Hr (K : Type) [Field K] [Fintype K] (h : ℕ) :=
  iter (2 / (Fintype.card K : ℚ)) (K × K) h fun _ x m v => 1 * v + (x⁻¹ * m.1 + x * m.2)

/-- one layer.  Product positions (a, i): a = ten bits, i = slice; ep = the gate wire there; operands are
a form in the wires below plus a per-instance global form (glue entries, tail pads) -/
structure Lay (K W Hd : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup Hd] [Module K Hd]
    (l : ℕ) where
  (h n f : ℕ)
  εt : ℚ
  ep : Cube h → Fin n → W
  (A B : Cube h → Fin n → Dual K W)
  C : W →ₗ[K] W
  (gA gB : Cube l → Cube h → Fin n → Dual K Hd)
  gC : Cube l → Hd →ₗ[K] W
  pE : Fin l → Fin 2 → Dual K Hd
  pH : Fin h → Dual K Hd × Dual K Hd
  /-- check rows of the layer below; public forms and their values -/
  Ck : Cube h → Dual K W
  Fm : Cube f → Dual K Hd
  pub : Cube f → K

variable (L : Lay K W Hd l)
def Lay.Gate (ω : Hd) (x y : Cube l → W) : Prop := ∀ c, x c = ∑ a, ∑ i,
  ((L.A a i (y c) + L.gA c a i ω) * (L.B a i (y c) + L.gB c a i ω)) • L.ep a i + (L.C (y c) + L.gC c ω)
def Lay.Good (ω : Hd) (y : Cube l → W) : Prop := (∀ c a, L.Ck a (y c) = 0) ∧ ∀ i, L.Fm i ω = L.pub i
/-- coins ((c_sl, c3), (c5.., c4)) -/
abbrev Lay.Co := ((Fin L.n → K) × K) × ((Fin L.f → K) × K)

noncomputable def Lay.next (s : St K W Hd l) (r : Fin l → K) (x : Fin L.h → K) (m : Fin L.n → K)
    (c : L.Co) (v : K) : St K W Hd l :=
  let cy := fun a i => c.1.1 i * ten tw x a
  let cu := fun a i => m i * ten twi x a * s.U (L.ep a i)
  { v := v + ∑ i, c.1.1 i * m i + c.2.2 * tfold tw c.2.1 L.pub
    τ := r
    U := ∑ a, ∑ i, (cy a i • L.A a i + cu a i • L.B a i) + s.U ∘ₗ L.C + c.1.2 • tfold tw x L.Ck
    Γ := s.Γ + ∑ I, ten eqw r I • (∑ a, ∑ i, (cy a i • L.gA I a i + cu a i • L.gB I a i) + s.U ∘ₗ L.gC I) +
      ∑ b, ((r b - s.τ b) • L.pE b 0 + (r b ^ 2 - s.τ b) • L.pE b 1) +
      ∑ b, ((x b)⁻¹ • (L.pH b).1 + x b • (L.pH b).2) + c.2.2 • tfold tw c.2.1 L.Fm
    ok := s.ok ∧ ∀ b, x b ≠ 0 }

noncomputable def Lay.run (s : St K W Hd l) : Pt (St K W Hd l) :=
  (Er s.τ s.v).bind fun o => (Hr K L.h o.2).bind fun o' =>
    round L.εt (Fin L.n → K) L.Co inferInstance fun m c => ret (L.next s o.1 o'.1 m c o'.2)

lemma tail3 {n f : ℕ} (A B m : Fin n → K) (ρ v R : K) (e : Cube f → K)
    (h : v ≠ ∑ i, A i * B i + ρ ∨ R ≠ 0 ∨ e ≠ 0) :
    Pr (fun c : ((Fin n → K) × K) × ((Fin f → K) × K) => v + ∑ i, c.1.1 i * m i =
      ∑ i, m i * B i + ∑ i, c.1.1 i * A i + ρ + c.1.2 * R + c.2.2 * tfold tw c.2.1 e) ≤ (f + 1) / q := by
  by_cases hp : e = 0
  · refine (Pr_step (fun c : (Fin n → K) × K => v + ∑ i, c.1 i * m i =
      ∑ i, m i * B i + ∑ i, c.1 i * A i + ρ + c.2 * R) _ le_rfl fun c hc =>
        le_of_eq (Pr_false fun b z => hc (by simpa [hp, tfold] using z))).trans ?_
    rw [add_zero]
    refine le_trans ?_ (show 1 / q ≤ _ by gcongr; simp)
    by_cases hR : R = 0
    · refine (Pr_step _ _ le_rfl fun c hc => le_of_eq (Pr_false fun b z => hc ?_)).trans
        ((add_zero _).le.trans (tail_err (m := m) (h.resolve_right (by simp [hp, hR]))))
      rw [sub_eq_zero]; simpa [hR] using z
    · refine (Pr_step (fun _ => False) _ (by positivity) fun c _ => Pr_one fun a b ha hb =>
        mul_right_cancel₀ hR (add_left_cancel (ha.symm.trans hb))).trans ?_
      rw [Pr_false (by simp), zero_add]
  refine (Pr_step (fun _ => False) _ (c := (f + 1) / q) (by positivity) fun g _ => ?_).trans
    (by rw [Pr_false (by simp), zero_add])
  rw [add_div]
  exact (Pr_step (fun x => tfold tw x e = 0) _ (by positivity) fun x hx => Pr_one fun a b ha hb =>
    mul_right_cancel₀ hx (add_left_cancel (ha.symm.trans hb))).trans
    (add_le_add (Pr_tfold oneRoot_tw f e hp) le_rfl)

lemma run_triv (h : 0 ≤ L.εt) (s : St K W Hd l) : Holds (fun _ => True) (L.run s) :=
  (iter_triv (by positivity) _ _ _).bind fun _ _ => (iter_triv (by positivity) _ _ _).bind fun _ _ =>
    .round (fun _ _ => False) (fun _ => by rwa [Pr_false (by simp)]) fun _ _ _ => .ret trivial

variable {L}
theorem layer {ω : Hd} {del : K} {x y : Cube l → W} (H : L.Gate ω x y) (ht : (L.f + 1) / q ≤ L.εt)
    (s : St K W Hd l) :
    ((s.ok → s.v ≠ TV ω del x s) ∨ ¬ L.Good ω y → Holds (fun s => s.ok → s.v ≠ TV ω del y s) (L.run s)) ∧
    ((s.ok → s.v = TV ω del x s) → L.Good ω y → Wins (fun s => s.ok → s.v = TV ω del y s) (L.run s)) := by
  let Sl := Cube L.h → Fin L.n → K
  let T : Cube l → (Sl × Sl) × K := fun c => ((fun a i => L.A a i (y c) + L.gA c a i ω,
    fun a i => s.U (L.ep a i) * (L.B a i (y c) + L.gB c a i ω)), s.U (L.C (y c) + L.gC c ω))
  let pa : ∀ a i, (Sl × Sl) × K →ₗ[K] K := fun a i =>
    .proj i ∘ₗ .proj (φ := fun _ => Fin L.n → K) a ∘ₗ .fst _ _ _ ∘ₗ .fst _ _ _
  let pb : ∀ a i, (Sl × Sl) × K →ₗ[K] K := fun a i =>
    .proj i ∘ₗ .proj (φ := fun _ => Fin L.n → K) a ∘ₗ .snd _ _ _ ∘ₗ .fst _ _ _
  let pc : (Sl × Sl) × K →ₗ[K] K := .snd _ _ _
  have rE := eq_rounds (ε := 2 / q) ((Deg.sum univ fun a => Deg.sum univ fun i => (Deg.lin (pa a i)).mul
    (Deg.lin (pb a i))).add ((Deg.lin pc).mono one_le_two)) (by norm_num) l s.τ T (s.Γ ω + del)
    fun b j => L.pE b j ω
  rw [show tfold eqw s.τ _ + _ = TV ω del x s by
    unfold TV tfold
    congr 1
    refine sum_congr rfl fun c _ => congrArg _ ?_
    rw [H c, map_add _ (∑ _, _)]
    simp only [map_sum, map_smul, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
    exact (mul_left_comm _ _ _).trans (mul_comm _ _)] at rE
  let ρ := fun r => pc (tfold eqw r T) + (s.Γ ω + del + ∑ b, wP (fun _ => s.τ b) (r b) fun j => L.pE b j ω)
  have rH := fun r => H_rounds (dotProductBilin K K) (le_refl (2 / q)) (fun a i => pa a i (tfold eqw r T))
    (fun a i => pb a i (tfold eqw r T)) (ρ r) fun b => ((L.pH b).1 ω, (L.pH b).2 ω)
  have mid : ∀ r, (∑ a, ∑ i, pa a i (tfold eqw r T) * pb a i (tfold eqw r T) + pc (tfold eqw r T)) +
      (s.Γ ω + del + ∑ b, wP (fun _ => s.τ b) (r b) fun j => L.pE b j ω) =
      ∑ a, dotProductBilin K K (fun i => pa a i (tfold eqw r T)) (fun i => pb a i (tfold eqw r T)) + ρ r :=
    fun r => add_assoc _ _ _
  let E : Cube l → Cube L.h → K := fun c a => L.Ck a (y c)
  let e : Cube L.f → K := fun i => L.Fm i ω - L.pub i
  have post : ∀ r x m (c : L.Co) v, (L.next s r x m c v).v = TV ω del y (L.next s r x m c v) ↔
      v + ∑ i, c.1.1 i * m i = ∑ i, m i * tfold twi x (fun a i => pb a i (tfold eqw r T)) i +
        ∑ i, c.1.1 i * tfold tw x (fun a i => pa a i (tfold eqw r T)) i +
        (ρ r + ∑ b, ((x b)⁻¹ * (L.pH b).1 ω + x b * (L.pH b).2 ω)) + c.1.2 * tfold tw x (tfold eqw r E) +
        c.2.2 * tfold tw c.2.1 e := by
    intro r x m c v
    have k : ∀ (w : K → Bool → K) (m : Fin L.n → K) (p : Cube L.h → Fin L.n → (Sl × Sl) × K →ₗ[K] K),
        ∑ i, m i * tfold w x (fun a i => p a i (tfold eqw r T)) i =
        ∑ I, ten eqw r I * ∑ a, ∑ i, m i * ten w x a * p a i (T I) := fun w m p => by
      simp only [tfold, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ten]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have k2 : tfold tw x (tfold eqw r E) = ∑ I, ten eqw r I * tfold tw x L.Ck (y I) := by
      simp only [tfold, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_sum, ten, E]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have k3 : tfold tw c.2.1 e = tfold tw c.2.1 L.Fm ω - tfold tw c.2.1 L.pub := by
      simp [tfold, e, mul_sub]
    have k4 : pc (tfold eqw r T) = ∑ I, ten eqw r I * s.U (L.C (y I) + L.gC I ω) := tfold_map pc _ _ _
    have k5 : ∀ a i I, pa a i (T I) = L.A a i (y I) + L.gA I a i ω := fun _ _ _ => rfl
    have k6 : ∀ a i I, pb a i (T I) = s.U (L.ep a i) * (L.B a i (y I) + L.gB I a i ω) := fun _ _ _ => rfl
    simp only [ρ, k, k2, k3, k4, k5, k6, wP_two, TV, Lay.next, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, map_add, mul_add, sum_add_distrib, mul_assoc,
      mul_left_comm _ c.1.2, ← mul_sum _ _ c.1.2]
    constructor <;> intro z <;> linear_combination z
  have t0 : 0 ≤ L.εt := le_trans (by positivity) ht
  have fin : ∀ r x v, ((s.ok ∧ ∀ b, x b ≠ 0) → v ≠ dotProductBilin K K
      (tfold tw x fun a i => pa a i (tfold eqw r T)) (tfold twi x fun a i => pb a i (tfold eqw r T)) +
      (ρ r + ∑ b, ((x b)⁻¹ * (L.pH b).1 ω + x b * (L.pH b).2 ω)) ∨ tfold tw x (tfold eqw r E) ≠ 0 ∨ e ≠ 0) →
      Holds (fun s => s.ok → s.v ≠ TV ω del y s)
        (round L.εt (Fin L.n → K) L.Co inferInstance fun m c => ret (L.next s r x m c v)) := fun r x v h => by
    by_cases k : s.ok ∧ ∀ b, x b ≠ 0
    · exact .round _ (fun m => (tail3 _ _ m _ v _ e (h k)).trans ht) fun m c z =>
        .ret fun _ n => z ((post ..).1 n)
    · exact .round (fun _ _ => False) (fun _ => by rwa [Pr_false (by simp)]) fun _ _ _ => .ret fun z => absurd z k
  have o2 : (1 : ℚ) / q ≤ 2 / q := by gcongr; norm_num
  refine ⟨fun h => ?_, fun h g => ?_⟩
  · by_cases h3 : e ≠ 0 ∨ ¬ s.ok
    · exact (iter_triv (by positivity) _ _ _).bind fun _ _ => (iter_triv (by positivity) _ _ _).bind
        fun _ _ => fin _ _ _ fun k => .inr (.inr (h3.resolve_right fun z => z k.1))
    push Not at h3
    by_cases h2 : E = 0
    · have := h.resolve_right (fun z => z ⟨fun c a => congrFun (congrFun h2 c) a,
        fun i => sub_eq_zero.1 (congrFun h3.1 i)⟩) h3.2
      exact (rE.sound _ this).bind fun o a => ((rH o.1).sound _ (mid _ ▸ a fun _ => trivial)).bind
        fun _ b => fin _ _ _ fun k => .inl (b k.2)
    · exact (alive oneRoot_eqw o2 _ _ _ E h2).bind fun o a => (alive oneRoot_tw o2 _ _ _ _ a).bind
        fun _ b => fin _ _ _ fun _ => .inr (.inl b)
  · by_cases k : s.ok
    swap
    · exact (iter_triv' _ _ _).bind fun _ _ => (iter_triv' _ _ _).bind fun _ _ =>
        .round 0 fun _ => .ret fun z => absurd z.1 k
    unfold Lay.run
    rw [h k]
    refine rE.compl.bind fun o a => ?_
    rw [(a fun _ => trivial).trans (mid _)]
    refine (rH o.1).compl.bind fun o' b => .round (tfold tw o'.1 fun a i => pa a i (tfold eqw o.1 T))
      fun c => .ret fun z => (post ..).2 ?_
    rw [b z.2, show E = 0 from funext₂ g.1, show e = 0 from funext fun i => sub_eq_zero.2 (g.2 i)]
    have z1 : tfold tw o'.1 (tfold eqw o.1 (0 : Cube l → Cube L.h → K)) = 0 := by simp [tfold]
    have z2 : tfold tw c.2.1 (0 : Cube L.f → K) = 0 := by simp [tfold]
    rw [z1, z2]
    rw [mul_zero, mul_zero, add_zero, add_zero]
    exact add_right_comm _ _ _

noncomputable def runs (Ls : ℕ → Lay K W Hd l) : ℕ → St K W Hd l → Pt (St K W Hd l)
  | 0, s => ret s
  | d + 1, s => ((Ls d).run s).bind (runs Ls d)

theorem layers {Ls : ℕ → Lay K W Hd l} {ω : Hd} {del : K} {x : ℕ → Cube l → W} : ∀ (d : ℕ) (s : St K W Hd l),
    (∀ i < d, (Ls i).Gate ω (x (i + 1)) (x i) ∧ ((Ls i).f + 1) / q ≤ (Ls i).εt) →
    ((s.ok → s.v ≠ TV ω del (x d) s) ∨ ¬ (∀ i < d, (Ls i).Good ω (x i)) →
      Holds (fun s => s.ok → s.v ≠ TV ω del (x 0) s) (runs Ls d s)) ∧
    ((s.ok → s.v = TV ω del (x d) s) → (∀ i < d, (Ls i).Good ω (x i)) →
      Wins (fun s => s.ok → s.v = TV ω del (x 0) s) (runs Ls d s)) ∧ Holds (fun _ => True) (runs Ls d s)
  | 0, _, _ => ⟨fun k => .ret (k.resolve_right (by simp)), fun k _ => .ret k, .ret trivial⟩
  | d + 1, s, H => by
    obtain ⟨a, b⟩ := H d (by omega)
    have := layer (del := del) a b s
    have tr := run_triv (Ls d) (le_trans (by positivity) b) s
    have ih := fun s => layers (del := del) d s fun i c => H i (by omega)
    refine ⟨fun k => ?_, fun k g => (this.2 k (g d (by omega))).bind fun s z =>
      (ih s).2.1 z fun i c => g i (by omega), tr.bind fun s _ => (ih s).2.2⟩
    by_cases g : ∀ i < d, (Ls i).Good ω (x i)
    · refine (this.1 (k.imp_right fun n z => n fun i c => ?_)).bind fun s z => (ih s).1 (.inl z)
      rcases Nat.lt_succ_iff_lt_or_eq.1 c with c | rfl
      exacts [g i c, z]
    · exact tr.bind fun s _ => (ih s).1 (.inr g)

/-! Coin draws in groups -/
section MA
variable {V : Type} [AddCommGroup V] [Module K V]
/-- affine in each coordinate -/
def MA {N : Type} [DecidableEq N] (F : (N → K) → V) : Prop :=
  ∀ i x, ∃ a b : V, ∀ t, F (Function.update x i t) = a + t • b
lemma Pr_MA : ∀ (g : ℕ) (F : (Fin g → K) → V), MA F → F ≠ 0 → Pr (fun x => F x = 0) ≤ g / q
  | 0, F, _, h => by
    rw [Pr_false fun x e => h (funext fun y => by rwa [Subsingleton.elim y x])]; simp
  | g + 1, F, m, h => by
    rw [← Pr_equiv (Fin.consEquiv fun _ => K)]
    obtain ⟨x0, h0⟩ := Function.ne_iff.1 h
    obtain ⟨a, b, e⟩ := m 0 x0
    refine (Pr_step (fun t : K => a + t • b = 0) (fun o : K × (Fin g → K) => F (Fin.cons o.1 o.2) = 0)
      (c := g / q) (by positivity) fun t ht => ?_).trans ?_
    · dsimp only
      refine Pr_MA g (fun xs => F (Fin.cons t xs)) (fun i x => ?_) fun z => ht ?_
      · simpa only [Fin.cons_update] using m i.succ (Fin.cons t x)
      · rw [← e, ← Fin.cons_self_tail x0, Fin.update_cons_zero]; exact congrFun z _
    · push_cast
      rw [add_div, add_comm]
      refine add_le_add le_rfl (Pr_one fun s t hs ht => by_contra fun n => h0 ?_)
      have : b = 0 := by
        have := add_left_cancel (hs.trans ht.symm)
        rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at this
        exact this.resolve_left (sub_ne_zero.2 n)
      rw [← Function.update_eq_self 0 x0, e]
      simpa [this] using hs
variable (K) in
/-- n empty steps of g coins -/
def draws (ε : ℚ) (g : ℕ) : (n : ℕ) → Pt (Fin n → Fin g → K)
  | 0 => ret Fin.elim0
  | n + 1 => round ε Unit (Fin g → K) inferInstance fun _ c => (draws ε g n).bind fun o => ret (Fin.cons c o)
lemma draws_triv {ε : ℚ} (h : 0 ≤ ε) (g : ℕ) : ∀ n, Holds (fun _ => True) (draws K ε g n) ∧
    Wins (fun _ => True) (draws K ε g n)
  | 0 => ⟨.ret trivial, .ret trivial⟩
  | n + 1 => ⟨.round (fun _ _ => False) (fun _ => by rwa [Pr_false (by simp)]) fun _ _ _ =>
      (draws_triv h g n).1.bind fun _ _ => .ret trivial,
      .round () fun _ => (draws_triv h g n).2.bind fun _ _ => .ret trivial⟩
lemma draws_MA {ε : ℚ} {g : ℕ} (h : g / q ≤ ε) : ∀ n (F : (Fin n → Fin g → K) → V),
    (∀ i x, MA fun c => F (Function.update x i c)) → F ≠ 0 → Holds (fun x => F x ≠ 0) (draws K ε g n)
  | 0, F, _, n => .ret fun e => n (funext fun y => by rwa [Subsingleton.elim y Fin.elim0])
  | n + 1, F, m, h0 => by
    obtain ⟨x0, h0⟩ := Function.ne_iff.1 h0
    refine .round _ (fun _ => (Pr_MA g _ (m 0 x0) fun z => h0 (by simpa using congrFun z (x0 0))).trans h)
      fun _ c hc => (draws_MA h n (fun xs => F (Fin.cons c xs)) (fun i x => ?_) fun z => hc ?_).bind
        fun o k => .ret k
    · simpa only [Fin.cons_update] using m i.succ (Fin.cons c x)
    · rw [← Fin.cons_self_tail x0, Fin.update_cons_zero]; exact congrFun z _
lemma draws_named {ε : ℚ} {g n : ℕ} (h : g / q ≤ ε) {N : Type} [DecidableEq N] {nm : N → Fin n × Fin g}
    (hn : Function.Injective nm) (F : (N → K) → V) (m : MA F) (h0 : F ≠ 0) :
    Holds (fun x => F (fun i => x (nm i).1 (nm i).2) ≠ 0) (draws K ε g n) := by
  refine draws_MA h n _ (fun i x j c => ?_) fun z => h0 (funext fun y => ?_)
  · have e : ∀ t, (fun k => Function.update x i (Function.update c j t) (nm k).1 (nm k).2) =
        Function.update (Function.uncurry (Function.update x i c)) (i, j) t ∘ nm := fun t => by
      funext k
      rcases hk : nm k with ⟨a, b⟩
      by_cases c1 : a = i <;> by_cases c2 : b = j <;> simp [hk, c1, c2]
    simp only [e]
    by_cases k : ∃ k, nm k = (i, j)
    · obtain ⟨k, hk⟩ := k
      simp only [← hk, Function.update_comp_eq_of_injective _ hn]
      exact m _ _
    · push Not at k
      simp only [Function.update_comp_eq_of_forall_ne _ _ k]
      exact ⟨_, 0, fun t => by rw [smul_zero, add_zero]⟩
  · simpa [hn.extend_apply] using congrFun z fun a b => Function.extend nm y 0 (a, b)
lemma MA_tfold {w : K → Bool → K} (hw : ∀ c, ∃ a b, ∀ t, w t c = a + t * b) (T : Cube l → V) :
    MA fun x => tfold w x T := fun i x => by
  choose a b e using hw
  refine ⟨∑ c, (a (c i) * ∏ j ∈ univ.erase i, w (x j) (c j)) • T c,
    ∑ c, (b (c i) * ∏ j ∈ univ.erase i, w (x j) (c j)) • T c, fun t => ?_⟩
  simp only [tfold, smul_sum, smul_smul, ← sum_add_distrib, ← add_smul]
  refine sum_congr rfl fun c _ => congrArg (· • T c) ?_
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self, e, prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (ne_of_mem_erase hj)]]
  ring
lemma tfold_ne {w : K → Bool → K} (hw : OneRoot w) : ∀ l (T : Cube l → V), (∀ x, tfold w x T = 0) → T = 0
  | 0, T, h => funext fun c => by
    rw [Subsingleton.elim c Fin.elim0]; exact (tfold_zero w 0 T).symm.trans (h _)
  | l + 1, T, h => by_contra fun n => by
    have a := Pr_fold1 hw n
    have : ∀ x, fold1 w x T = 0 := fun x => tfold_ne hw l _ fun xs => by rw [← tfold_cons, h]
    have q1 : (1 : ℚ) < q := by exact_mod_cast Fintype.one_lt_card
    simp only [this, Pr, filter_true, card_univ] at a
    rw [div_le_div_iff_of_pos_right (by positivity)] at a
    linarith
lemma tfold_lin (w : K → Bool → K) (x : Fin l → K) (a b : Cube l → V) (t : K) :
    tfold w x (a + t • b) = tfold w x a + t • tfold w x b := by
  simp [tfold, sum_add_distrib, smul_sum, smul_comm t]

/-- coin names: r, kap, (c', zz) -/
abbrev Nm (l f : ℕ) := (Fin l ⊕ Fin f) ⊕ Bool
def phi {f : ℕ} (E G : Cube l → Cube f → V) (d : V) (c : Nm l f → K) : V :=
  tfold tw (fun j => c (.inl (.inr j))) (tfold eqw (fun b => c (.inl (.inl b)))
    (c (.inr true) • E + c (.inr false) • G)) + d
lemma phi_MA {f : ℕ} (E G : Cube l → Cube f → V) (d : V) : MA (phi (K := K) E G d) := by
  rintro ((b | j) | _ | _) x <;> unfold phi
  · obtain ⟨a, a', e⟩ := MA_tfold (w := eqw) (by
      rintro (_ | _); exacts [⟨1, -1, by simp [eqw, sub_eq_add_neg]⟩, ⟨0, 1, by simp [eqw]⟩])
      (x (.inr true) • E + x (.inr false) • G) b fun b => x (.inl (.inl b))
    refine ⟨tfold tw (fun j => x (.inl (.inr j))) a + d, tfold tw (fun j => x (.inl (.inr j))) a', fun t => ?_⟩
    rw [add_right_comm, ← tfold_lin, ← e]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne, Sum.inl.injEq]
    congr 3; funext k; simp [Function.update_apply]
  · obtain ⟨a, a', e⟩ := MA_tfold (w := tw) (by
      rintro (_ | _); exacts [⟨1, 0, by simp [tw]⟩, ⟨0, 1, by simp [tw]⟩])
      (tfold eqw (fun b => x (.inl (.inl b))) (x (.inr true) • E + x (.inr false) • G)) j
      fun b => x (.inl (.inr b))
    refine ⟨a + d, a', fun t => ?_⟩
    rw [add_right_comm, ← e]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne, Sum.inl.injEq]
    congr 2; funext k; simp [Function.update_apply]
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      Sum.inr.injEq, Bool.true_eq_false]
    exact ⟨_, _, fun t => by rw [tfold_lin, tfold_lin, add_right_comm]⟩
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      Sum.inr.injEq, Bool.false_eq_true]
    exact ⟨_, _, fun t => by rw [add_comm (t • E), tfold_lin, tfold_lin, add_right_comm]⟩
lemma phi_zero {f : ℕ} {E G : Cube l → Cube f → V} {d : V} (h : phi (K := K) E G d = 0) : E = 0 ∧ G = 0 := by
  have d0 : d = 0 := by simpa [phi, tfold] using congrFun h 0
  constructor <;> refine tfold_ne (K := K) oneRoot_eqw _ _ fun r => tfold_ne (K := K) oneRoot_tw _ _ fun k => ?_
  · simpa [phi, d0] using congrFun h (Sum.elim (Sum.elim r k) fun b => cond b 1 0)
  · simpa [phi, d0] using congrFun h (Sum.elim (Sum.elim r k) fun b => cond b 0 1)
lemma phi_map {V' : Type} [AddCommGroup V'] [Module K V'] (M : V →ₗ[K] V') {f : ℕ} (E G : Cube l → Cube f → V)
    (d : V) (c : Nm l f → K) : M (phi E G d c) = phi (fun a b => M (E a b)) (fun a b => M (G a b)) (M d) c := by
  simp [phi, tfold]
end MA
end SampledLists.FlatSoundness
#print axioms SampledLists.FlatSoundness.layers
#print axioms SampledLists.FlatSoundness.draws_named
