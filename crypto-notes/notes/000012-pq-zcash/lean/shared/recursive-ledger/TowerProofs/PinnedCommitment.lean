import TowerProofs.PinnedLevels
/-! The pinned commitment scheme as a protocol: levels, code switch, clear end, tail; extractor. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
/-- One level. H = pin coins, Q = position coins; pin, fch, qch read the ground challenges off a cell. -/
structure Lv (K Cell S : Type) where
  c : Code K
  (R nv np t a0 d D G : ℕ)
  (H Q : Type)
  [fH : Fintype H]
  [fQ : Fintype Q]
  pin : Cell → Option H
  eta : H → ℕ → List K
  fch : Cell → Option K
  qch : Cell → Option (Q × (Fin (np + t) → K))
  ps : Q → List (Fin c.n)
  dec : S → ℕ → K
attribute [instance] Lv.fH Lv.fQ
structure Pd (K : Type) where
  eta : ℕ → List K
  (al de : ℕ → K)
variable {K Msg Cell S α : Type} [Field K] [Fintype K] (dK : Msg → ℕ → K)
def sh {β : Type} (n : ℕ) (f : ℕ → β) : ℕ → β := fun i => f (n + i)
def trunc (n : ℕ) (f : ℕ → K) : ℕ → K := fun i => if i < n then f i else 0
/-- quadratic sumcheck rounds -/
def qrounds (ch : Cell → Option K) (n : ℕ) (v : K) : IP Msg Cell (List K × K) :=
  rounds ch 32 (fun _ v m r => quad v (dK m 0) (dK m 1) r) n [] v
noncomputable def tail (ch : Cell → Option K) (n : ℕ) (A D : ℕ → K) (v : K) : IP Msg Cell Unit :=
  (qrounds dK ch n v).bind fun a => check (a.2 = mle a.1 A * mle a.1 D) (.ret ())
namespace Lv
variable (L : Lv K Cell S)
def orc (T : List (Tab S)) (l : ℕ) : Orc K := fun x => (T[l]?.bind fun u => u x).map L.dec
/-- root, pins, answers -/
def com (k : Pd K → IOP Msg Cell S α) : IOP Msg Cell S α :=
  .commit 0 (if L.np = 0 then k ⟨fun _ => [], 0, 0⟩ else (chal L.pin fun η => send (32 * L.np) fun m => .ret ⟨L.eta η, dK m, sh L.np (dK m)⟩).andThen k)
noncomputable def foldP (P : Pd K) (v : K) : IP Msg Cell (List K × K × (ℕ → K)) :=
  rounds L.fch 0 (fun rs s m r => (quad s.1 (dK m 0) (dK m 1) r,
    fun p => s.2 p + (r - (P.eta p).getD rs.length 0) * (if rs = [] then P.de p else dK m (2 + p)))) L.R [] (v, P.al)
def reads (l : ℕ) : List (Fin L.c.n) → (List (ℕ → K) → IOP Msg Cell S α) → IOP Msg Cell S α
  | [], k => k []
  | x :: xs, k => .read l x fun s => reads l xs fun cs => k (L.dec s :: cs)
def wt (P : Pd K) (xs : List (Fin L.c.n)) (j : ℕ) : ℕ → K :=
  if j < L.np then eqT ((P.eta j).drop L.R) else (xs[j - L.np]?.map fun x : Fin L.c.n => L.c.gen x).getD 0
def vl (zs : List K) (al : ℕ → K) (cs : List (ℕ → K)) (j : ℕ) : K := if j < L.np then al j else (cs[j - L.np]?.map (mle zs)).getD 0
/-- positions and coefficients; pin and column claims are added to the running claim -/
def qry (l : ℕ) (P : Pd K) (zs : List K) (A : ℕ → K) (v : K) (al : ℕ → K) (k : (ℕ → K) → K → IOP Msg Cell S α) : IOP Msg Cell S α :=
  (chal L.qch .ret).andThen fun w => L.reads l (L.ps w.1) fun cs =>
    k (fun i => A i + ∑ j, w.2 j * L.wt P (L.ps w.1) j i) (v + ∑ j, w.2 j * L.vl zs al cs j)
/-- the array that agrees with the table on all but R d positions of I (unique: decode_eq) -/
noncomputable def decode (u : Orc K) (I : Finset (Fin L.c.n)) : ℕ → K :=
  epsilon fun f => Sup (2 ^ L.R * L.c.k) f ∧ #(I \ L.c.ag L.R u f) ≤ L.R * L.d
end Lv
/-- open the table number l (the next commit gets number n) on the claim <A, .> = v; output: the fold coins of each level and the clear vector -/
noncomputable def opn (tch : Cell → Option K) : List (Lv K Cell S) → Lv K Cell S → ℕ → ℕ → Pd K → (ℕ → K) → K → IOP Msg Cell S (List (List K) × (ℕ → K))
  | [], L, l, _, P, A, v => (L.foldP dK P v).andThen fun a => .send (16 * L.c.k) fun m =>
      L.qry l P a.1 (folds a.1 A) a.2.1 a.2.2 fun A v => (tail dK tch L.nv A (trunc L.c.k (dK m)) v).andThen fun _ => .ret ([a.1], trunc L.c.k (dK m))
  | L' :: r, L, l, n, P, A, v => (L.foldP dK P v).andThen fun a => L'.com dK fun P' =>
      L.qry l P a.1 (folds a.1 A) a.2.1 a.2.2 fun A v => (opn tch r L' n (n + 1) P' A v).bind fun o => .ret (a.1 :: o.1, o.2)
/-- the extractor: from the clear vector down, fold the table, take the agreement set, decode -/
noncomputable def ext (T : List (Tab S)) (D : ℕ → K) : List (Lv K Cell S) → Lv K Cell S → ℕ → ℕ → List (List K) → ℕ → K
  | [], L, l, _, z => L.decode (L.orc T l) (L.c.ag 0 (ofolds (z.headD []) (L.orc T l)) D)
  | L' :: r, L, l, n, z => L.decode (L.orc T l) (L.c.ag 0 (ofolds (z.headD []) (L.orc T l)) (ext T D r L' n (n + 1) z.tail))
variable [Fintype Cell] {ε : ℝ}
/-- the certificate of a level -/
structure Lv.OK (L : Lv K Cell S) (ε : ℝ) (θ : ℕ → ℝ) : Prop where
  dist : L.c.Dist
  R : 0 < L.R
  G : (L.G : ℝ) ≤ L.c.n / (L.d + 1) + L.D + 2
  k : L.c.k ≤ 2 ^ L.nv
  a : L.c.k + L.R * L.d + L.d ≤ L.a0
  len : ∀ η, ∀ p < L.np, (L.eta η p).length = L.R + L.nv
  ps : ∀ w, (L.ps w).length ≤ L.t
  th : ∀ h, 0 ≤ θ h
  /-- without pins: lines exist for every table (unique decoding) -/
  free : L.np = 0 → ∀ h < L.R, ∀ pt u, Good L.c L.a0 L.D L.G 0 h pt u
  pins : L.np ≠ 0 → ∃ (N : ℕ) (κ : ℝ), 0 < L.D ∧ (∀ h, 0 < θ h) ∧ Draw ε (∑ h ∈ range L.R, θ h) L.pin ∧ 0 ≤ κ ∧ (L.c.n : ℤ) * (L.a0 - (L.c.k - 1 : ℕ)) < (N + 1) * (L.a0 ^ 2 - L.c.n * (L.c.k - 1 : ℕ)) ∧
    ∀ h < L.R, (Fintype.card K * N / L.D) ^ 3 * κ ≤ θ h ^ (L.R - h) ∧
      ∀ f, Sup (2 ^ h * L.c.k) f → f ≠ 0 → (pr fun η => ∀ p < L.np, mle ((L.eta η p).drop (L.R - h)) f = 0) ≤ κ
  fch : Draw ε ((L.c.n / (L.d + 1) + L.D + 2) / Fintype.card K + ∑ h ∈ range L.R, θ h) L.fch
  qch : ∃ μ, 0 ≤ μ ∧ (∀ I : Finset (Fin L.c.n), #I + L.d < L.a0 + L.R * L.d → (pr fun w => ∀ x ∈ L.ps w, x ∈ I) ≤ μ) ∧ Draw ε (μ + 1 / Fintype.card K) L.qch
def Chain (ε : ℝ) : Lv K Cell S → List (Lv K Cell S) → Prop
  | _, [] => True
  | L, L' :: r => L.c.k = 2 ^ L'.R * L'.c.k ∧ L.nv = L'.R + L'.nv ∧ (∃ θ, L'.OK ε θ) ∧ Chain ε L' r
theorem qrounds_safe {ch : Cell → Option K} (hc : Draw ε (2 / Fintype.card K) ch) (t : ℕ → List K → K)
    (d : ∀ n rs, Deg 2 fun r => t n (rs ++ [r])) (s : ∀ n rs, t (n + 1) rs = t n (rs ++ [0]) + t n (rs ++ [1])) {n v} (h : v ≠ t n []) :
    Safe ε (fun a => a.2 ≠ t 0 a.1 ∧ a.1.length = n) (qrounds dK ch n v) :=
  (safe_rounds hc (fun n rs v => v ≠ t n rs) (fun n rs v m i => by simpa using quad_pr (d n rs) (by rwa [← s]) _ _) n [] v h).mono fun _ x => by simpa using x
/-- the tail keeps a false claim false off the bad coins -/
theorem tail_safe (he : 0 ≤ ε) {ch : Cell → Option K} (hc : Draw ε (2 / Fintype.card K) ch) (n A D v) :
    Safe ε (fun _ => ip n A D = v) (tail dK ch n A D v) := by
  by_cases e : ip n A D = v
  · exact safe_true he _ fun _ => e
  refine (qrounds_safe dK hc (fun n rs => ip n (folds rs A) (folds rs D)) (fun n rs => by simpa using ip_deg _ _ _)
    (fun n rs => by simpa using ip_succ _ _ _) (Ne.symm e)).bind fun a x => safe_check fun y => absurd ?_ x.1
  simpa [ip, mle] using y
namespace Lv
variable {L : Lv K Cell S} {θ : ℕ → ℝ}
def Unlucky (L : Lv K Cell S) (θ : ℕ → ℝ) (η : ℕ → List K) (n : ℕ) (u : Orc K) : Prop :=
  ∀ h < n, Unl L.c L.a0 L.D L.G L.np h (fun p => (η p).drop (L.R - h)) (θ h) (n - 1 - h) u
/-- after the commit phase: f is the pinned array -/
def Pinned (L : Lv K Cell S) (θ : ℕ → ℝ) (u : Orc K) (P : Pd K) (f : ℕ → K) : Prop :=
  (∀ p < L.np, (P.eta p).length = L.R + L.nv) ∧ L.Unlucky θ P.eta L.R u ∧
    IsLine L.c L.a0 L.D L.G L.np (L.R - 1) (fun p => (P.eta p).drop 1) u (fun p => P.al p - (P.eta p).getD 0 0 * P.de p) P.de f
theorem Pinned.sup (o : L.OK ε θ) {u P f} (h : L.Pinned θ u P f) : Sup (2 ^ L.R * L.c.k) f := by
  have := h.2.2.1; rwa [Nat.sub_add_cancel o.R] at this
theorem com_safe (o : L.OK ε θ) {Φ T} {k : Pd K → IOP Msg Cell S α}
    (h : ∀ u P f, L.Pinned θ (L.orc (T ++ [u]) T.length) P f → IOP.Safe ε Φ (k P) (T ++ [u])) : IOP.Safe ε Φ (L.com dK k) T := by
  intro u
  split_ifs with z
  · have : ∀ h < L.R, ∀ pt j u, Unl L.c L.a0 L.D L.G L.np h pt (θ h) j u := fun h hh pt j => by
      induction j with
      | zero => intro u; rw [z]; exact o.free z h hh pt u
      | succ j ih => exact fun u => (pr_false fun r => not_not.mpr (ih _)).le.trans (o.th h)
    obtain ⟨f, hf⟩ := this (L.R - 1) (by have := o.R; omega) _ 0 _ _ _
    exact h u _ f ⟨fun p hp => by omega, fun h hh => this h hh _ _ _, hf⟩
  rw [safe_andThen]
  obtain ⟨N, κ, D0, t0, pin, k0, j, hk⟩ := o.pins z
  refine safe_chal pin (fun η => ¬ L.Unlucky θ (L.eta η) L.R (L.orc (T ++ [u]) T.length)) ?_ fun η x m => ?_
  · refine le_trans (pr_mono fun η x => by simpa [Unlucky] using x) ((pr_ex L.R).trans (sum_le_sum fun h hh => ?_))
    have hh := mem_range.mp hh
    refine (unl_pr (t0 h) (good_pr o.dist j D0 _ k0 (hk h hh).2) _ _).trans ?_
    rw [div_le_iff₀ (pow_pos (t0 h) _), ← pow_succ', show L.R - 1 - h + 1 = L.R - h by omega]; exact (hk h hh).1
  · have x := not_not.mp x
    have := x (L.R - 1) (by have := o.R; omega)
    rw [Nat.sub_self, show L.R - (L.R - 1) = 1 by have := o.R; omega] at this
    obtain ⟨f, hf⟩ := this _ _
    exact h u _ f ⟨o.len η, x, hf⟩
theorem unlucky_step (o : L.OK ε θ) {η n u} (l : n < L.R) (h : L.Unlucky θ η (n + 1) u) :
    (pr fun z => ¬ L.Unlucky θ η n (ofold z u)) ≤ ∑ h ∈ range L.R, θ h := by
  refine le_trans (pr_mono fun η x => by simpa [Unlucky] using x) ((pr_ex n).trans ((sum_le_sum fun i hi => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono l.le) fun i _ _ => o.th i)))
  have hi := mem_range.mp hi
  have := h i (by omega)
  rwa [show n + 1 - 1 - i = n - 1 - i + 1 by omega] at this
theorem drop_cons {η : List K} {j} (h : j < η.length) : η.drop j = η.getD j 0 :: η.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons h]; simp [h]
theorem foldP_safe (o : L.OK ε θ) {u P f} (hp : L.Pinned θ u P f) (A v) :
    Safe ε (fun a => a.1.length = L.R ∧ ∀ g, Sup L.c.k g → L.a0 + L.R * L.d ≤ #(L.c.ag 0 (ofolds a.1 u) g) + L.d → ip L.nv (folds a.1 A) g = a.2.1 →
      (∀ p < L.np, mle ((P.eta p).drop L.R) g = a.2.2 p) →
      ip (L.R + L.nv) A f = v ∧ folds a.1 f = g ∧ #(L.c.ag 0 (ofolds a.1 u) g) ≤ #(L.c.ag L.R u f) + L.R * L.d) (L.foldP dK P v) := by
  refine (safe_rounds o.fch (fun n rs s => n + rs.length = L.R ∧ L.Unlucky θ P.eta n (ofolds rs u) ∧ (rs = [] → s = (v, P.al)) ∧ (rs ≠ [] →
    ∀ g, Sup (2 ^ n * L.c.k) g → L.a0 + rs.length * L.d ≤ #(L.c.ag n (ofolds rs u) g) + L.d → ip (n + L.nv) (folds rs A) g = s.1 →
      (∀ p < L.np, mle ((P.eta p).drop rs.length) g = s.2 p) →
      ip (L.R + L.nv) A f = v ∧ folds rs f = g ∧ #(L.c.ag n (ofolds rs u) g) ≤ #(L.c.ag L.R u f) + rs.length * L.d)) ?_ L.R [] _
      ⟨rfl, by rw [ofolds_nil]; exact hp.2.1, fun _ => rfl, fun x => absurd rfl x⟩).mono ?_
  · rintro n rs s m ⟨e, un, i0, i1⟩
    obtain ⟨l, hl, el⟩ : ∃ l, IsLine L.c L.a0 L.D L.G L.np n (fun p => (P.eta p).drop (rs.length + 1)) (ofolds rs u)
        (fun p => s.2 p - (P.eta p).getD rs.length 0 * (if rs = [] then P.de p else dK m (2 + p))) (fun p => if rs = [] then P.de p else dK m (2 + p)) l ∧
        (rs = [] → l = f) := by
      by_cases z : rs = []
      · subst z; refine ⟨f, ?_, fun _ => rfl⟩
        obtain rfl : n = L.R - 1 := by simp at e; omega
        simpa [i0 rfl, ofolds_nil] using hp.2.2
      · have := un n (by omega)
        rw [show n + 1 - 1 - n = 0 by omega, show L.R - n = rs.length + 1 by omega] at this
        obtain ⟨l, hl⟩ := this _ _
        exact ⟨l, hl, fun x => absurd x z⟩
    refine le_trans (pr_or fun z x => ?_) (add_le_add (fold_step hl L.d (n + L.nv) o.G (folds rs A) s.1 (dK m 0) (dK m 1)) (unlucky_step o (by omega) un))
    by_contra y; simp only [not_or, not_not] at y
    refine x ⟨by simp; omega, by rw [ofolds_snoc]; exact y.2, by simp, fun _ g sg a c p => ?_⟩
    simp only [ofolds_snoc, folds_snoc, List.length_append, List.length_singleton, add_mul, one_mul] at a c p ⊢
    obtain ⟨rfl, c1, p1, a1⟩ := y.1 g ⟨sg, by omega, fun q hq => by rw [p q hq]; ring⟩ c
    by_cases z : rs = []
    · obtain rfl := el z
      subst z
      simp only [i0 rfl, ofolds_nil, List.length_nil, add_zero, folds_nil] at *
      rw [← e]; exact ⟨by rwa [add_right_comm], trivial, by omega⟩
    · obtain ⟨b1, b2, b3⟩ := i1 z l hl.1 (by omega) (by rwa [add_right_comm]) fun q hq => by
        rw [drop_cons (by rw [hp.1 q hq]; omega), p1 q hq]; ring
      exact ⟨b1, by rw [b2], by omega⟩
  · rintro a ⟨⟨e, -, -, i⟩, -⟩
    simp only [zero_add, pow_zero, one_mul] at e i
    rw [e] at i
    exact ⟨e, i (by rintro z; rw [z] at e; have := o.R; simp at e; omega)⟩
theorem reads_safe {Φ T l} : ∀ (xs : List (Fin L.c.n)) {k : List (ℕ → K) → IOP Msg Cell S α},
    ((∀ x ∈ xs, L.orc T l x ≠ none) → IOP.Safe ε Φ (k (xs.map fun x : Fin L.c.n => (L.orc T l x).getD 0)) T) → IOP.Safe ε Φ (L.reads l xs k) T
  | [], _, h => h (by simp)
  | x :: xs, k, h => fun s e => reads_safe xs fun a => by
      have : L.orc T l x = some (L.dec s) := by simp [orc, e]
      simpa [this] using h (by simpa [this] using a)
theorem ip_gen (o : L.OK ε θ) {g} (sg : Sup L.c.k g) (x) : ip L.nv (L.c.gen x) g = L.c.col 0 g x 0 := by
  simp only [ip, Code.col, Code.enc, pow_zero, one_mul, zero_add, mul_comm (g _)]
  exact (sum_subset (range_mono o.k) fun i _ n => by rw [sg i (by simpa using n), mul_zero]).symm
theorem qry_safe (o : L.OK ε θ) {T l zs A v al g} {P : Pd K} (hl : ∀ p < L.np, (P.eta p).length = L.R + L.nv) (sg : Sup L.c.k g)
    {k : (ℕ → K) → K → IOP Msg Cell S α} {X : List (Tab S) → α → Prop}
    (h : ∀ A v, IOP.Safe ε (fun T a => ip L.nv A g = v ∧ X T a) (k A v) T) :
    IOP.Safe ε (fun T' a => (L.a0 + L.R * L.d ≤ #(L.c.ag 0 (ofolds zs (L.orc T l)) g) + L.d ∧ ip L.nv A g = v ∧
      ∀ p < L.np, mle ((P.eta p).drop L.R) g = al p) ∧ X T' a) (L.qry l P zs A v al k) T := by
  obtain ⟨μ, μ0, hq, hd⟩ := o.qch
  set I := L.c.ag 0 (ofolds zs (L.orc T l)) g
  let e := fun w j => ip L.nv (L.wt P (L.ps w) j) g - L.vl zs al ((L.ps w).map fun x : Fin L.c.n => (L.orc T l x).getD 0) j
  rw [qry, safe_andThen]
  refine safe_chal hd (fun w => (#I + L.d < L.a0 + L.R * L.d ∧ ∀ x ∈ L.ps w.1, x ∈ I) ∨
    (ip L.nv A g - v ≠ 0 ∨ ∃ j < L.np + L.t, e w.1 j ≠ 0) ∧ ip L.nv A g - v + ∑ j, w.2 j * e w.1 j = 0) ?_ fun w x => ?_
  · refine (pr_prod2 (b := fun w => #I + L.d < L.a0 + L.R * L.d ∧ ∀ x ∈ L.ps w, x ∈ I) (δ := 1 / Fintype.card K) (by positivity) fun w x => ?_).trans ?_
    · by_cases y : ip L.nv A g - v ≠ 0 ∨ ∃ j < L.np + L.t, e w j ≠ 0
      · exact (pr_mono fun _ z => (z.resolve_left x).2).trans (aff_pr _ _ _ y)
      · rw [pr_false fun _ z => y (z.resolve_left x).1]; positivity
    · gcongr
      by_cases y : #I + L.d < L.a0 + L.R * L.d
      · exact (pr_mono fun _ z => z.2).trans (hq I y)
      · rw [pr_false fun _ z => y z.1]; exact μ0
  · refine reads_safe _ fun pres => IOP.Safe.mono le_rfl (fun T' a _ b => ⟨?_, b.2⟩) (h _ _)
    have s : ip L.nv A g - v + ∑ j, w.2 j * e w.1 j = 0 := by
      have := b.1
      simp only [ip, add_mul, sum_add_distrib, sum_mul] at this
      simp only [e, ip, mul_sub, sum_sub_distrib, mul_sum, ← mul_assoc]
      rw [sum_comm]; linear_combination this
    simp only [not_or, not_and_or, s, not_true, or_false, not_not, not_exists, not_lt] at x
    obtain ⟨x1, x2, x3⟩ := x
    refine ⟨x1.resolve_right (not_not.mpr fun y hy => ?_), sub_eq_zero.mp x2, fun p hp => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have := (x3 (L.np + i)).resolve_left (by have := o.ps w.1; omega)
      simp only [e, wt, vl, add_lt_iff_neg_left, not_lt_zero, if_false, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some, ip_gen o sg] at this
      obtain ⟨s, es⟩ := Option.ne_none_iff_exists'.mp (pres _ hy)
      simp only [I, Code.mem_ag, ofolds, es] at this ⊢
      exact ⟨_, rfl, fun ρ r => by obtain rfl : ρ = 0 := by omega
                                   exact sub_eq_zero.mp this⟩
    · have := (x3 p).resolve_left (by omega)
      simp only [e, wt, vl, hp, if_true] at this
      rw [mle_eq, List.length_drop, hl p hp, Nat.add_sub_cancel_left]; exact sub_eq_zero.mp this
theorem ag_folds (c : Code K) (f u) : ∀ (zs : List K) (h), c.ag (h + zs.length) u f ⊆ c.ag h (ofolds zs u) (folds zs f) := by
  intro zs; induction zs using List.reverseRecOn with
  | nil => simp [ofolds_nil]
  | append_singleton zs z ih =>
    intro h; rw [ofolds_snoc, folds_snoc, List.length_append, List.length_singleton, ← add_assoc, add_right_comm]
    exact (ih _).trans (c.ag_fold _ _ _ _)
/-- unique decoding on I -/
theorem decode_eq (o : L.OK ε θ) {u f} {I : Finset (Fin L.c.n)} (a : L.a0 + L.R * L.d ≤ #I + L.d) (s : Sup (2 ^ L.R * L.c.k) f)
    (h : #(I \ L.c.ag L.R u f) ≤ L.R * L.d) : L.decode u I = f := by
  have := epsilon_spec (p := fun f => Sup (2 ^ L.R * L.c.k) f ∧ #(I \ L.c.ag L.R u f) ≤ L.R * L.d) ⟨f, s, h⟩
  by_contra n
  have b := Code.ag_inter (u := u) o.dist this.1 s n
  have : #I ≤ #(I \ L.c.ag L.R u (L.decode u I)) + #(I \ L.c.ag L.R u f) + #(L.c.ag L.R u (L.decode u I) ∩ L.c.ag L.R u f) :=
    (card_le_card fun x m => by simp only [mem_union, mem_sdiff, mem_inter]; tauto).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have := o.a; unfold decode at *; omega
theorem orc_pre {T T' : List (Tab S)} (p : T <+: T') {l} (h : l < T.length) : L.orc T' l = L.orc T l := by
  obtain ⟨t, rfl⟩ := p; funext x; simp [orc, List.getElem?_append_left h]
theorem close (o : L.OK ε θ) {u f g} {zs : List K} (s : Sup (2 ^ L.R * L.c.k) f) (e : zs.length = L.R) (a : L.a0 + L.R * L.d ≤ #(L.c.ag 0 (ofolds zs u) g) + L.d)
    (b : folds zs f = g) (c : #(L.c.ag 0 (ofolds zs u) g) ≤ #(L.c.ag L.R u f) + L.R * L.d) :
    L.decode u (L.c.ag 0 (ofolds zs u) g) = f ∧ L.c.k ≤ #(L.c.ag L.R u f) := by
  have := ag_folds L.c f u zs 0
  rw [zero_add, e, b] at this
  exact ⟨decode_eq o a s (by rw [card_sdiff_of_subset this]; omega), by have := o.a; omega⟩
end Lv
/-- Opening with the code switch and the tail: an accepted opening off the bad coins has a true claim on the pinned array,
which the extractor outputs and which meets the table on k positions. -/
theorem opn_safe (he : 0 ≤ ε) {tch : Cell → Option K} (ht : Draw ε (2 / Fintype.card K) tch) :
    ∀ (r : List (Lv K Cell S)) (L : Lv K Cell S) {θ} (_ : L.OK ε θ) (_ : Chain ε L r) {T l n P f} (_ : T.length = n ∧ l < n) (_ : L.Pinned θ (L.orc T l) P f) (A v),
    IOP.Safe ε (fun T' o => ip (L.R + L.nv) A f = v ∧ ext T' o.2 r L l n o.1 = f ∧ L.c.k ≤ #(L.c.ag L.R (L.orc T l) f)) (opn dK tch r L l n P A v) T
  | [], L, _, o, _, T, l, n, P, f, hT, hp, A, v => (Lv.foldP_safe dK o hp A v).andThen fun a x m => by
    have sg : Sup L.c.k (trunc L.c.k (dK m)) := fun i hi => if_neg (by omega)
    refine IOP.Safe.mono le_rfl ?_ (Lv.qry_safe (X := fun _ o => o = ([a.1], trunc L.c.k (dK m))) o hp.1 sg fun A v =>
      (tail_safe dK he ht _ _ _ _).andThen fun _ y => ⟨y, rfl⟩)
    rintro T' _ p ⟨⟨y1, y2, y3⟩, rfl⟩
    obtain ⟨b1, b2, b3⟩ := x.2 _ sg y1 y2 y3
    simp only [ext, List.headD_cons, Lv.orc_pre p (l := l) (by omega)]
    exact ⟨b1, Lv.close o (hp.sup o) x.1 y1 b2 b3⟩
  | L' :: r, L, _, o, ⟨c1, c2, ⟨_, o'⟩, c3⟩, T, l, n, P, f, hT, hp, A, v => (Lv.foldP_safe dK o hp A v).andThen fun a x =>
    Lv.com_safe dK o' fun u P' g hg => by
    have sg : Sup L.c.k g := c1 ▸ hg.sup o'
    rw [hT.1] at hg
    refine IOP.Safe.mono le_rfl ?_ (Lv.qry_safe (X := fun T' o => o.1.headD [] = a.1 ∧ ext T' o.2 r L' n (n + 1) o.1.tail = g) o hp.1 sg fun A v =>
      (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun _ _ _ y => ⟨c2 ▸ y.1, rfl, y.2.1⟩) (opn_safe he ht r L' o' c3 (by simp [hT.1]) hg A v)))
    rintro T' b p ⟨⟨y1, y2, y3⟩, e1, e2⟩
    rw [Lv.orc_pre (List.prefix_append _ _) (by omega)] at y1
    obtain ⟨b1, b2, b3⟩ := x.2 _ sg y1 y2 y3
    simp only [ext, e1, e2, Lv.orc_pre ((List.prefix_append _ _).trans p) (l := l) (by omega)]
    exact ⟨b1, Lv.close o (hp.sup o) x.1 y1 b2 b3⟩
#print axioms opn_safe
#print axioms Lv.com_safe
end TowerProofs
