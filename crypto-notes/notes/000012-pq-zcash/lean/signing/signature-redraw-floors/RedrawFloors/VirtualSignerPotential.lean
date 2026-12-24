import RedrawFloors.MarkedRuns
/-! Virtual signers: the potential. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

section sums
variable {A B : Type} [Fintype B]
def sumS : List A → (List (A × B) → ℝ) → ℝ
  | [], F => F []
  | m :: ms, F => ∑ s, sumS ms fun t => F ((m, s) :: t)
lemma sumS_mono : ∀ (ms : List A) {F G : List (A × B) → ℝ},
    (∀ t, t.map Prod.fst = ms → F t ≤ G t) → sumS ms F ≤ sumS ms G
  | [], _, _, h => h [] rfl
  | _ :: ms, _, _, h => sum_le_sum fun _ _ => sumS_mono ms fun t ht => h _ (by simp [ht])
lemma sumS_mul (c : ℝ) : ∀ (ms : List A) (F : List (A × B) → ℝ),
    sumS ms (fun t => F t * c) = sumS ms F * c
  | [], _ => rfl
  | _ :: ms, _ => by simp only [sumS, sumS_mul c ms, sum_mul]
lemma sumS_E {Ω : Type} [Fintype Ω] (L : Law Ω) : ∀ (ms : List A) (F : Ω → List (A × B) → ℝ),
    sumS ms (fun t => L.E fun ω => F ω t) = L.E fun ω => sumS ms (F ω)
  | [], _ => rfl
  | _ :: ms, _ => by simp only [sumS, sumS_E L ms, Law.E_sum]
lemma sumS_nonneg (ms : List A) {F : List (A × B) → ℝ} (h : ∀ t, 0 ≤ F t) : 0 ≤ sumS ms F := by
  have := sumS_mono ms (F := fun t => F t * 0) (G := F) fun t _ => by simpa using h t
  rwa [sumS_mul, mul_zero] at this
lemma le_sumS : ∀ (t : List (A × B)) {F : List (A × B) → ℝ}, (∀ t, 0 ≤ F t) →
    F t ≤ sumS (t.map Prod.fst) F
  | [], _, _ => le_rfl
  | p :: t, F, h => (le_sumS t (F := fun t => F (p :: t)) fun _ => h _).trans
      (single_le_sum (f := fun s => sumS (t.map Prod.fst) fun t => F ((p.1, s) :: t))
        (fun _ _ => sumS_nonneg _ fun _ => h _) (mem_univ p.2))
lemma sumS_split (G : List (A × B) → ℝ) (m2 : List A) : ∀ (m1 : List A) (F : List (A × B) → ℝ),
    sumS (m1 ++ m2) (fun t => F (t.take m1.length) * G (t.drop m1.length)) = sumS m1 F * sumS m2 G
  | [], F => by
      simp only [List.nil_append, List.length_nil, List.take_zero, List.drop_zero, sumS, mul_comm (F [])]
      exact sumS_mul _ _ _
  | m :: m1, F => by
      simp only [List.cons_append, sumS, List.length_cons, List.take_succ_cons, List.drop_succ_cons,
        sum_mul]
      exact sum_congr rfl fun s _ => sumS_split G m2 m1 fun t => F ((m, s) :: t)
end sums

lemma Law.iid_acc {Ω : Type} [Fintype Ω] (L : Law Ω) (acc : List Ω) : ∀ (n : ℕ) (G : List Ω → ℝ),
    L.iid n acc G = L.iid n [] fun l => G (l ++ acc)
  | 0, _ => rfl
  | n + 1, G => by rw [Law.iid_succ, Law.iid_succ, Law.iid_acc L acc n]; rfl

def bern (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Law Bool where
  p b := if b then θ else 1 - θ
  nonneg b := by split_ifs <;> linarith
  sum_one := by simp

def blue (col : X → Bool) : Finset X := univ.filter fun x => col x = false

lemma colour' (ν : X → Law Bool) {I B : Finset X} (h : Disjoint I B) :
    (∏ x ∈ I, (ν x).p false) * ∏ x ∈ B, (ν x).p true ≤
    (Law.pi ν).E fun col => ind (I ⊆ blue col ∧ Disjoint B (blue col)) := by
  have := E_cyl ν (I ∪ B) fun x => decide (x ∈ B)
  rw [cyl, prod_union h, prod_congr rfl (s₁ := I) (g := fun x => (ν x).p false)
    fun x hx => by simp [disjoint_left.1 h hx], prod_congr rfl (s₁ := B) (g := fun x => (ν x).p true)
    fun x hx => by simp [hx]] at this
  rw [← this]
  refine Law.E_mono _ fun col => ind_mono fun H => ⟨fun x hx => ?_, disjoint_left.2 fun x hx => ?_⟩
  · simpa [blue, H x (mem_union_left _ hx)] using disjoint_left.1 h hx
  · simpa [blue, H x (mem_union_right _ hx)] using hx

lemma Scheme.EE_suf (sc : Scheme X Y M R0 R SK PK S) {n N : ℕ} (hn : n ≤ N)
    (G : R0 → (X → Y) → List (M × R) → ℝ) : (sc.EE N fun r f l => G r f (suf n l)) = sc.EE n G := by
  have key : ∀ G : R0 → (X → Y) → List (M × R) → ℝ, sc.EE n G ≤ sc.EE N fun r f l => G r f (suf n l) :=
    fun G => sc.EE_extend hn fun r f l' l hl => by rw [suf_append _ _ hl.ge, suf_self hl]
  have := key fun r f l => -1 * G r f l
  rw [sc.EE_mul, sc.EE_mul] at this
  linarith [key G]

lemma Scheme.D_suf (sc : Scheme X Y M R0 R SK PK S) (r f n l) : sc.D r f (suf n l) ⊆ sc.D r f l := by
  obtain ⟨u, hu⟩ := suf_suffix n l
  conv_rhs => rw [← hu]
  exact sc.D_sub ..

variable [Fintype S]
namespace MS
open Scheme
variable (sc : MS X Y M R0 R SK PK S)

def rec1 (r : R0) (f : X → Y) (ρ : M × R) : M × Option S :=
  (ρ.1, if sc.Acc r f ρ f then some (sc.sg r f ρ f) else none)
def Vt1 (k : PK) (f : X → Y) : M × Option S → Finset X
  | (_, none) => ∅
  | (m, some s) => ((sc.Ver k m s).calls f).toFinset
def SeenT (r : R0) (f : X → Y) (t : List (M × Option S)) : Finset X :=
  t.toFinset.biUnion (sc.Vt1 (sc.pk r f) f)

lemma map_rec (r f) (l : List (M × R)) : (l.map (sc.rec1 r f)).map Prod.fst = l.map Prod.fst := by
  simp [rec1]
lemma SeenT_mono (r f) {t t' : List (M × Option S)} (h : t ⊆ t') : sc.SeenT r f t ⊆ sc.SeenT r f t' :=
  biUnion_subset_biUnion_of_subset_left _ fun x hx => by simpa using h (by simpa using hx)
lemma SeenT_congr (r gl t) {f g : X → Y} (h : ∀ x ∈ sc.D r f gl ∪ sc.SeenT r f t, g x = f x) :
    sc.SeenT r g t = sc.SeenT r f t := by
  unfold SeenT
  rw [(sc.key_hist r gl fun x hx => h x (mem_union_left _ hx)).2.1]
  refine biUnion_congr rfl fun p hp => ?_
  obtain ⟨m, _ | s⟩ := p
  · rfl
  · simp only [Vt1]
    rw [((sc.Ver _ m s).congr fun x hx => h x (mem_union_right _
      (mem_biUnion.2 ⟨_, hp, List.mem_toFinset.2 hx⟩))).2]
lemma SeenT_card {Q0 qS v} (hb : sc.toScheme.Bounds Q0 qS v) (r f t) :
    (sc.SeenT r f t).card ≤ t.length * v := by
  refine (card_biUnion_le_card_mul _ _ v fun p _ => ?_).trans
    (Nat.mul_le_mul_right _ (List.toFinset_card_le _))
  obtain ⟨m, _ | s⟩ := p
  · simp [Vt1]
  · exact (List.toFinset_card_le _).trans ((hb.ver _ _ _).len f)

abbrev Wt (X Y M R0 R S β : Type) := R0 → List (M × R) → List (M × Option S) → (X → Y) → β
def Meas {β : Type} (u : Wt X Y M R0 R S β) : Prop :=
  ∀ r gl t f g, (∀ x ∈ sc.D r f gl ∪ sc.SeenT r f t, g x = f x) → u r gl t g = u r gl t f
structure Adm (u : Wt X Y M R0 R S ℝ) : Prop where
  nonneg : ∀ r gl t f, 0 ≤ u r gl t f
  pos : ∀ r gl (l : List (M × R)) f, 0 < u r gl (l.map (sc.rec1 r f)) f
  meas : sc.Meas u
def E2 (g n : ℕ) (Φ : R0 → (X → Y) → List (M × R) → List (M × R) → ℝ) : ℝ :=
  sc.EE g fun r f gl => sc.rho.iid n [] (Φ r f gl)
def lw (u : Wt X Y M R0 R S ℝ) (r : R0) (f : X → Y) (gl l : List (M × R)) : ℝ :=
  Real.log (sumS (l.map Prod.fst) fun t => u r gl t f) - Real.log (u r gl (l.map (sc.rec1 r f)) f)
/-- C(n, g) ≤ c -/
def Pot (g n : ℕ) (c : ℝ) : Prop := ∃ u, sc.Adm u ∧ sc.E2 g n (sc.lw u) ≤ c

lemma E2_mono {g n : ℕ} {Φ Ψ} (h : ∀ r f gl l, gl.length = g → l.length = n → Φ r f gl l ≤ Ψ r f gl l) :
    sc.E2 g n Φ ≤ sc.E2 g n Ψ :=
  sc.EE_mono fun r f gl hg => Law.iid_mono' _ _ _ fun l hl => h r f gl _ hg (by simpa using hl)
lemma E2_add (g n : ℕ) (Φ Ψ : R0 → (X → Y) → List (M × R) → List (M × R) → ℝ) :
    sc.E2 g n (fun r f gl l => Φ r f gl l + Ψ r f gl l) = sc.E2 g n Φ + sc.E2 g n Ψ := by
  simp only [E2, Law.iid_add, EE_add]
lemma E2_mul (g n : ℕ) (c : ℝ) (Φ : R0 → (X → Y) → List (M × R) → List (M × R) → ℝ) :
    sc.E2 g n (fun r f gl l => c * Φ r f gl l) = c * sc.E2 g n Φ := by
  simp only [E2, Law.iid_mul, EE_mul]
lemma E2_const (g n : ℕ) (c : ℝ) : sc.E2 g n (fun _ _ _ _ => c) = c := by
  simp only [E2, Law.iid_const, EE_const]
lemma E2_le {g n : ℕ} {Φ : R0 → (X → Y) → List (M × R) → List (M × R) → ℝ} {c : ℝ}
    (h : ∀ r gl, gl.length = g → ((Law.pi sc.μ).E fun f => sc.rho.iid n [] (Φ r f gl)) ≤ c) :
    sc.E2 g n Φ ≤ c := by
  refine Law.E_le _ fun r => ?_
  rw [← Law.iid_comm, ← sc.rho.iid_const c g []]
  exact Law.iid_mono' _ _ _ fun gl hg => h r _ (by simpa using hg)

variable {sc}
lemma Adm.le_Z {u} (h : sc.Adm u) (r gl) (l : List (M × R)) (f) :
    u r gl (l.map (sc.rec1 r f)) f ≤ sumS (l.map Prod.fst) fun t => u r gl t f :=
  sc.map_rec r f l ▸ le_sumS _ (F := fun t => u r gl t f) fun t => h.nonneg ..
lemma Adm.Z_pos {u} (h : sc.Adm u) (r gl) (l : List (M × R)) (f) :
    0 < sumS (l.map Prod.fst) fun t => u r gl t f := (h.pos r gl l f).trans_le (h.le_Z ..)
lemma Pot.nonneg {g n c} (h : sc.Pot g n c) : 0 ≤ c := by
  obtain ⟨u, h1, h2⟩ := h
  refine le_trans ((sc.E2_const g n 0).ge.trans (sc.E2_mono fun r f gl l _ _ => ?_)) h2
  exact sub_nonneg.2 (Real.log_le_log (h1.pos ..) (h1.le_Z ..))

lemma Pot.add {g n1 n2 c1 c2} (h1 : sc.Pot g n1 c1) (h2 : sc.Pot g n2 c2) :
    sc.Pot g (n1 + n2) (c1 + c2) := by
  obtain ⟨u1, a1, b1⟩ := h1
  obtain ⟨u2, a2, b2⟩ := h2
  refine ⟨fun r gl t f => u2 r gl (t.take n2) f * u1 r gl (t.drop n2) f,
    ⟨fun _ _ _ _ => mul_nonneg (a2.nonneg ..) (a1.nonneg ..), fun r gl l f => ?_, fun r gl t f g' h => ?_⟩,
    le_trans ?_ (add_le_add b1 b2)⟩
  · rw [← List.map_take, ← List.map_drop]; exact mul_pos (a2.pos ..) (a1.pos ..)
  · beta_reduce
    rw [a2.meas r gl _ f g' fun x hx => h x (union_subset_union_right
      (sc.SeenT_mono r f (List.take_subset _ _)) hx), a1.meas r gl _ f g' fun x hx => h x
      (union_subset_union_right (sc.SeenT_mono r f (List.drop_subset _ _)) hx)]
  · unfold E2
    rw [← EE_add]
    refine sc.EE_mono fun r f gl _ => ?_
    rw [Law.iid_add_len, ← sc.rho.iid_const (sc.rho.iid n2 [] _) n1 [], ← Law.iid_add]
    refine Law.iid_mono _ _ _ fun l1 => ?_
    rw [Law.iid_acc, ← sc.rho.iid_const (sc.lw u1 r f gl l1) n2 [], ← Law.iid_add]
    refine Law.iid_mono' _ _ _ fun l2 hl => le_of_eq ?_
    subst hl
    have e := sumS_split (fun t => u1 r gl t f) (l1.map Prod.fst) (l2.map Prod.fst) fun t => u2 r gl t f
    rw [List.length_map] at e
    simp only [lw, List.append_nil, ← List.map_take, ← List.map_drop, List.take_left, List.drop_left]
    rw [List.map_append, e, Real.log_mul (a2.Z_pos ..).ne' (a1.Z_pos ..).ne',
      Real.log_mul (a2.pos ..).ne' (a1.pos ..).ne']
    ring

lemma Pot.mul {g n c} (h : sc.Pot g n c) : ∀ k : ℕ, sc.Pot g ((k + 1) * n) ((k + 1 : ℕ) * c)
  | 0 => by simpa using h
  | k + 1 => by
      have := (h.mul k).add h
      rwa [show (k + 1) * n + n = (k + 1 + 1) * n by ring,
        show ((k + 1 : ℕ) : ℝ) * c + c = (k + 1 + 1 : ℕ) * c by push_cast; ring] at this

lemma ratio {u} (h : sc.Adm u) (r : R0) (G : List (M × R)) (ms : List M) (Bl : Finset X)
    (W : List (M × Option S) → (X → Y) → ℝ) (W0 : ∀ t f, 0 ≤ W t f) {K : ℝ} (hK : 0 ≤ K)
    (hW : ∀ t f, sc.SeenT r f t ⊆ Bl → ((Law.pi sc.μ).E fun f' =>
      W t fun x => if x ∈ sc.D r f G ∪ Bl then f x else f' x) ≤ K) :
    ((Law.pi sc.μ).E fun f => sumS ms fun t => u r G t f * ind (sc.SeenT r f t ⊆ Bl)
      * (sumS ms fun t => u r G t f)⁻¹ * W t f) ≤ K := by
  let w : List (M × Option S) → (X → Y) → ℝ := fun t f => u r G t f * ind (sc.SeenT r f t ⊆ Bl)
  have w0 : ∀ t f, 0 ≤ w t f := fun t f => mul_nonneg (h.nonneg ..) (ind_nonneg _)
  have hD : ∀ f g : X → Y, (∀ x ∈ sc.D r f G ∪ Bl, g x = f x) → sc.D r g G = sc.D r f G :=
    fun f g H => sc.D_hist r G f g fun x hx => H x (mem_union_left _ hx)
  have wc : ∀ t (f g : X → Y), (∀ x ∈ sc.D r f G ∪ Bl, g x = f x) → w t g = w t f := by
    intro t f g H
    by_cases hs : sc.SeenT r f t ⊆ Bl
    · have H' : ∀ x ∈ sc.D r f G ∪ sc.SeenT r f t, g x = f x :=
        fun x hx => H x (union_subset_union_right hs hx)
      simp only [w, h.meas r G t f g H', sc.SeenT_congr r G t H']
    · have : ¬ sc.SeenT r g t ⊆ Bl := fun hs' => hs (by
        rwa [sc.SeenT_congr r G t (f := g) (g := f) fun x hx => (H x (by
          rw [hD f g H] at hx; exact union_subset_union_right hs' hx)).symm])
      simp only [w, ind_neg hs, ind_neg this, mul_zero]
  refine le_trans (b := (Law.pi sc.μ).E fun f => sumS ms fun t => w t f
      * (sumS ms fun t => w t f)⁻¹ * W t f) (Law.E_mono _ fun f => sumS_mono _ fun t ht => ?_) ?_
  · refine mul_le_mul_of_nonneg_right ?_ (W0 t f)
    rcases (w0 t f).eq_or_lt with e | e
    · show w t f * _ ≤ _
      rw [← e]; simp
    · refine mul_le_mul_of_nonneg_left (inv_anti₀ (e.trans_le (ht ▸ le_sumS t (F := fun t => w t f)
        fun t => w0 t f)) (sumS_mono _ fun t _ => ?_)) (w0 t f)
      exact mul_le_of_le_one_right (h.nonneg ..) (ind_le_one _)
  · rw [pi_stop sc.μ (fun f => sc.D r f G ∪ Bl) fun f g H => by rw [hD f g H]]
    refine Law.E_le _ fun f => ?_
    have e : ∀ t (f' : X → Y), w t (fun x => if x ∈ sc.D r f G ∪ Bl then f x else f' x) = w t f :=
      fun t f' => wc t f _ fun x hx => if_pos hx
    simp only [e]
    rw [← sumS_E]
    have z0 := sumS_nonneg ms fun t => w0 t f
    refine (sumS_mono ms (G := fun t => w t f * (sumS ms fun t => w t f)⁻¹ * K) fun t _ => ?_).trans ?_
    · rw [Law.E_mul]
      by_cases hs : sc.SeenT r f t ⊆ Bl
      · exact mul_le_mul_of_nonneg_left (hW t f hs) (mul_nonneg (w0 t f) (inv_nonneg.2 z0))
      · simp [w, ind_neg hs]
    · rw [sumS_mul, sumS_mul]
      exact mul_le_of_le_one_left hK mul_inv_le_one

/-- Two steps of the potential in one. -/
lemma Pot.step {Q0 qS v} (hb : sc.toScheme.Bounds Q0 qS v) (hv : 1 ≤ v) {g' g n c} (hg : g' ≤ g)
    (h : sc.Pot g' n c) (Bx : Wt X Y M R0 R S (Finset X)) (hm : sc.Meas Bx)
    (hd : ∀ r gl t f, Disjoint (sc.SeenT r f t) (Bx r gl t f)) {a κ : ℝ} (ha : 0 < a)
    (hB : ∀ r gl t f Bl, gl.length = g → sc.SeenT r f t ⊆ Bl → ((Law.pi sc.μ).E fun f' =>
      (fun g => ind (Disjoint (Bx r gl t g) Bl) * a ^ (Bx r gl t g).card)
        fun x => if x ∈ sc.D r f (suf g' gl) ∪ Bl then f x else f' x) ≤ Real.exp κ) :
    sc.Pot g n (c - Real.log (a / (2 * v)) *
      (sc.E2 g n fun r f gl l => (Bx r gl (l.map (sc.rec1 r f)) f).card) + n + κ) := by
  obtain ⟨u, h1, h2⟩ := h
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  set θ : ℝ := 1 / (2 * v) with hθ
  have t0 : 0 < θ := by positivity
  have t1 : θ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have t2 : 0 < 1 - θ := by linarith
  let u' : Wt X Y M R0 R S ℝ := fun r gl t f => u r (suf g' gl) t f *
    ((1 - θ) ^ (sc.SeenT r f t).card * θ ^ (Bx r gl t f).card * a ^ (Bx r gl t f).card)
  have a' : sc.Adm u' := ⟨fun r gl t f => mul_nonneg (h1.nonneg ..) (by positivity),
    fun r gl l f => mul_pos (h1.pos ..) (by positivity), fun r gl t f g H => by
      simp only [u', hm r gl t f g H, sc.SeenT_congr r gl t H, h1.meas r (suf g' gl) t f g
        fun x hx => H x (union_subset_union_left (sc.D_suf r f g' gl) hx)]⟩
  let ρt : R0 → (X → Y) → List (M × R) → List (M × R) → ℝ := fun r f gl l =>
    (sumS (l.map Prod.fst) fun t => u' r gl t f) * (sumS (l.map Prod.fst) fun t => u r (suf g' gl) t f)⁻¹
  have hρ : sc.E2 g n ρt ≤ Real.exp κ := by
    refine sc.E2_le fun r gl hl => ?_
    rw [← Law.iid_comm, ← sc.rho.iid_const (Real.exp κ) n []]
    refine Law.iid_mono _ _ _ fun l => ?_
    refine le_trans ?_ ((Law.pi fun _ : X => bern θ t0.le (by linarith)).E_le fun col =>
      ratio h1 r (suf g' gl) (l.map Prod.fst) (blue col)
        (fun t g => ind (Disjoint (Bx r gl t g) (blue col)) * a ^ (Bx r gl t g).card)
        (fun _ _ => mul_nonneg (ind_nonneg _) (by positivity)) (Real.exp_pos κ).le
        fun t f hs => hB r gl t f _ hl hs)
    rw [Law.E_comm]
    refine Law.E_mono _ fun f => ?_
    simp only [ρt]
    rw [← sumS_E, ← sumS_mul]
    refine sumS_mono _ fun t _ => ?_
    have c1 := colour' (fun _ : X => bern θ t0.le (by linarith)) (hd r gl t f)
    rw [prod_const, prod_const] at c1
    have c2 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ u r (suf g' gl) t f *
      (sumS (l.map Prod.fst) fun t => u r (suf g' gl) t f)⁻¹ * a ^ (Bx r gl t f).card from
      mul_nonneg (mul_nonneg (h1.nonneg ..) (inv_nonneg.2 (h1.Z_pos ..).le)) (by positivity))
    rw [← Law.E_mul] at c2
    refine le_trans (le_of_eq ?_) (c2.trans (Law.E_mono _ fun col => le_of_eq ?_))
    · simp only [u', bern]; simp; ring
    · rw [ind_and]; ring
  refine ⟨u', a', le_trans (sc.E2_mono (Ψ := fun r f gl l => sc.lw u r f (suf g' gl) l +
    (-Real.log (a / (2 * v)) * (Bx r gl (l.map (sc.rec1 r f)) f).card +
      (Real.exp (-κ) * ρt r f gl l + (n + κ - 1)))) fun r f gl l _ hl => ?_) ?_⟩
  · have p1 := a'.Z_pos r gl l f
    have p2 := h1.Z_pos r (suf g' gl) l f
    have p3 := h1.pos r (suf g' gl) l f
    have e1 := Real.log_le_sub_one_of_pos (show 0 < Real.exp (-κ) * ρt r f gl l by positivity)
    simp only [ρt] at e1 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
      Real.log_mul p1.ne' (by positivity), Real.log_inv] at e1
    have e2 : ((sc.SeenT r f (l.map (sc.rec1 r f))).card : ℝ) ≤ n * v := by
      have := sc.SeenT_card hb r f (l.map (sc.rec1 r f))
      rw [List.length_map, hl] at this; exact_mod_cast this
    have e3 : -(1 / v) ≤ Real.log (1 - θ) := by
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos t2)
      have : (1 - θ)⁻¹ ≤ 1 + 2 * θ := by rw [inv_le_iff_one_le_mul₀ t2]; nlinarith
      have e : (1 : ℝ) / v = 2 * θ := by rw [hθ]; field_simp
      linarith
    have e4 := mul_le_mul_of_nonneg_left e3 (Nat.cast_nonneg (α := ℝ) (sc.SeenT r f (l.map (sc.rec1 r f))).card)
    have e5 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ 1 / (v : ℝ) by positivity)
    rw [show n * v * (1 / (v : ℝ)) = n by field_simp] at e5
    have e6 : Real.log (a / (2 * v)) = Real.log θ + Real.log a := by
      rw [← Real.log_mul t0.ne' ha.ne', hθ]; congr 1; ring
    have e7 : Real.log (u' r gl (l.map (sc.rec1 r f)) f) =
        Real.log (u r (suf g' gl) (l.map (sc.rec1 r f)) f) +
        ((sc.SeenT r f (l.map (sc.rec1 r f))).card * Real.log (1 - θ)
          + (Bx r gl (l.map (sc.rec1 r f)) f).card * Real.log θ
          + (Bx r gl (l.map (sc.rec1 r f)) f).card * Real.log a) := by
      simp only [u']
      rw [Real.log_mul p3.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    simp only [lw]
    rw [e7, e6]; linarith
  · rw [E2_add, E2_add, E2_add, E2_mul, E2_mul, E2_const]
    have e1 : (sc.E2 g n fun r f gl l => sc.lw u r f (suf g' gl) l) = sc.E2 g' n (sc.lw u) :=
      sc.EE_suf hg fun r f gl => sc.rho.iid n [] (sc.lw u r f gl)
    have e2 := mul_le_mul_of_nonneg_left hρ (Real.exp_pos (-κ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at e2
    linarith
end MS
end PlainSigFloors
