import Vrf.Transparency.Proof.Layer
/-! Each step keeps a true state true for the honest prover, and a false state false for all but two challenges. -/
noncomputable section
namespace Vrf.Transparency.Lists
open Classical Function Finset Vrf.Vole Vrf.Math.Sumcheck
variable {K X R J W : Type} [Field K] [Algebra F2 K] [Fintype W] {z : Size} (L : Lists K X R J W z) (s : L.St) (key : J → K)
abbrev State (K W : Type) (z : Size) := Open K W z.ν × Hidden K
def step (σ : State K W z) (m : Fin 2 → K) (t : K) (a : z.Step) : State K W z :=
  (L.openStep s σ.1 t a, hiddenStep σ.1 σ.2 m t a)
/-- Whatever the prover sends, `Q` is reached unless some challenge takes one of two values. -/
def forced : List z.Step → (State K W z → Prop) → State K W z → Prop
  | [], Q, σ => Q σ
  | a :: l, Q, σ => ∀ m, AllBut 2 fun t => forced l Q (L.step s σ m t a)
/-- The honest prover reaches `Q`. -/
def reached : List z.Step → (State K W z → Prop) → State K W z → Prop
  | [], Q, σ => Q σ
  | a :: l, Q, σ => ∀ t, reached l Q (L.step s σ (L.message s key σ.1 a) t a)
omit [Algebra F2 K] in
theorem forced_append {P Q : State K W z → Prop} {l' : List z.Step} (h : ∀ τ, P τ → L.forced s l' Q τ) :
    ∀ (l : List z.Step) σ, L.forced s l P σ → L.forced s (l ++ l') Q σ
  | [], σ, p => h σ p
  | _ :: l, _, p => fun m => (p m).mono le_rfl fun _ => forced_append h l _
theorem reached_append {P Q : State K W z → Prop} {l' : List z.Step} (h : ∀ τ, P τ → L.reached s key l' Q τ) :
    ∀ (l : List z.Step) σ, L.reached s key l P σ → L.reached s key (l ++ l') Q σ
  | [], σ, p => h σ p
  | _ :: l, _, p => fun t => reached_append h l _ (p t)
/-- What always holds at a place in the protocol, and what holds there if nothing false has been claimed. -/
structure Inv (K W : Type) (z : Size) where (S Ok : State K W z → Prop)
def Leads (l : List z.Step) (I I' : Inv K W z) : Prop := ∀ σ, I.S σ →
  (I.Ok σ → L.reached s key l (fun τ => I'.S τ ∧ I'.Ok τ) σ) ∧ (¬ I.Ok σ → L.forced s l (fun τ => I'.S τ ∧ ¬ I'.Ok τ) σ)
variable {L s key}
theorem Leads.nil {I I' : Inv K W z} (h : ∀ σ, I.S σ → I'.S σ ∧ (I.Ok σ ↔ I'.Ok σ)) : L.Leads s key [] I I' :=
  fun σ p => ⟨fun o => ⟨(h σ p).1, (h σ p).2.1 o⟩, fun o => ⟨(h σ p).1, fun c => o ((h σ p).2.2 c)⟩⟩
theorem Leads.append {l l' : List z.Step} {I I' I'' : Inv K W z} (a : L.Leads s key l I I') (b : L.Leads s key l' I' I'') :
    L.Leads s key (l ++ l') I I'' := fun σ p =>
  ⟨fun o => L.reached_append s key (fun τ h => (b τ h.1).1 h.2) l σ ((a σ p).1 o),
   fun o => L.forced_append s (fun τ h => (b τ h.1).2 h.2) l σ ((a σ p).2 o)⟩
theorem Leads.one {a : z.Step} {I I' : Inv K W z} (hS : ∀ σ m t, I.S σ → I'.S (L.step s σ m t a))
    (hC : ∀ σ t, I.S σ → I.Ok σ → I'.Ok (L.step s σ (L.message s key σ.1 a) t a))
    (hF : ∀ σ m, I.S σ → ¬ I.Ok σ → AllBut 2 fun t => ¬ I'.Ok (L.step s σ m t a)) : L.Leads s key [a] I I' :=
  fun σ p => ⟨fun o t => ⟨hS σ _ t p, hC σ t p o⟩, fun o m => (hF σ m p o).mono le_rfl fun t h => ⟨hS σ m t p, h⟩⟩
theorem Leads.up (I : ℕ → Inv K W z) : ∀ {n : ℕ} (f : Fin n → z.Step), (∀ k, L.Leads s key [f k] (I k) (I (k + 1))) →
    L.Leads s key ((List.finRange n).map f) (I 0) (I n)
  | 0, _, _ => Leads.nil fun _ p => ⟨p, .rfl⟩
  | n + 1, f, h => by
    rw [List.finRange_succ_last, List.map_append, List.map_map]
    exact (Leads.up I _ fun k => h k.castSucc).append (h (Fin.last n))
theorem Leads.down (I : ℕ → Inv K W z) : ∀ {n : ℕ} (f : Fin n → List z.Step), (∀ k, L.Leads s key (f k) (I (k + 1)) (I k)) →
    L.Leads s key ((List.finRange n).reverse.flatMap f) (I n) (I 0)
  | 0, _, _ => Leads.nil fun _ p => ⟨p, .rfl⟩
  | n + 1, f, h => by
    rw [List.finRange_succ_last, List.reverse_append, ← List.map_reverse, List.flatMap_append, List.flatMap_map]
    simpa using (h (Fin.last n)).append (Leads.down I _ fun k => h k.castSucc)

variable (L s key)
abbrev E (r : Fin z.ν → K) : W → K := (L.circuit s).ext key (L.table s) r
def Met (z : Size) (h : Hidden K) : Prop := ∀ e < z.top, h.req e = 0
def Base (D : ℕ) (σ : State K W z) : Prop := (L.circuit s).Supp D σ.1.w ∧ ∀ e < D, σ.2.req e = 0
def early (m j : ℕ) : Finset (Fin m) := univ.filter fun k => k.val < j
def gateSum (d : Fin z.top) (o : Open K W z.ν) (y : Fin (z.lg d) → K) : K :=
  mle (L.left s key d o.w o.r) y * mle (L.right s key d o.w o.r) y
def atCoord (k : ℕ) : Inv K W z := ⟨fun σ => σ.1.w = 0 ∧ σ.2.c = 0 ∧ σ.2.req = 0,
  fun σ => ¬ ∃ n ∈ (L.circuit s).out, Alive (early _ k) (fun y => L.E s key y n) σ.1.r⟩
def atWeight (i : ℕ) : Inv K W z := ⟨fun σ => σ.2.c = 0 ∧ σ.2.req = 0, fun σ => σ.1.w ⬝ᵥ L.E s key σ.1.r = 0 ∧
  ∀ j (h : j < (L.circuit s).out.length), i ≤ j → L.E s key σ.1.r ((L.circuit s).out[j]) = 0⟩
def atTop (D : ℕ) : Inv K W z := ⟨L.Base s D, fun σ => σ.2.c = σ.1.w ⬝ᵥ L.E s key σ.1.r ∧ Met z σ.2⟩
def atRow (d : Fin z.top) (k : ℕ) : Inv K W z := ⟨L.Base s (d + 1),
  fun σ => σ.2.c = part (eqW σ.1.r) (later _ k) (L.summand s key d σ.1.w) σ.1.r ∧ Met z σ.2⟩
def atGate (d : Fin z.top) (k : ℕ) : Inv K W z := ⟨L.Base s (d + 1),
  fun σ => σ.2.p = part oneW (later _ k) (L.gateSum s key d σ.1) (spot d σ.1) ∧
    σ.2.c = (L.circuit s).rest (d + 1) σ.1.w ⬝ᵥ L.E s key σ.1.r ∧ Met z σ.2⟩
def atMu (d : Fin z.top) : Inv K W z := ⟨fun σ => (L.circuit s).Supp (d + 1) σ.1.w ∧ ∀ e < d.val, σ.2.req e = 0,
  fun σ => σ.2.c = (L.circuit s).rest (d + 1) σ.1.w ⬝ᵥ L.E s key σ.1.r + σ.1.lam * mle (L.left s key d σ.1.w σ.1.r) (spot d σ.1) ∧
    σ.2.b = mle (L.right s key d σ.1.w σ.1.r) (spot d σ.1) ∧ Met z σ.2⟩

omit [Fintype W] in
theorem char2 (K : Type) [Field K] [Algebra F2 K] : CharP K 2 := charP_of_injective_algebraMap (algebraMap F2 K).injective 2
theorem deg_summand (d : Fin z.top) (w : W → K) : DegEach 2 (L.summand s key d w) :=
  (DegEach.sum univ fun _ _ => (Circuit.degEach_dot _ _ _ _).mul (Circuit.degEach_dot _ _ _ _)).add
    ((Circuit.degEach_dot _ _ _ _).mono one_le_two)
theorem deg_gateSum (d : Fin z.top) (o : Open K W z.ν) : DegEach 2 (L.gateSum s key d o) :=
  (degEach_mle _).mul (degEach_mle _)

theorem coord (k : Fin z.ν) : L.Leads s key [.coord k] (L.atCoord s key k) (L.atCoord s key (k + 1)) := by
  have e : early z.ν (k + 1) = insert k (early _ k) := by ext j; simp [early, Fin.ext_iff]; omega
  have n : k ∉ early z.ν k := by simp [early]
  refine Leads.one (fun σ m t p => p) (fun σ t _ o ⟨w, hw, y, a, b⟩ => o ⟨w, hw, y, fun j hj => ?_, b⟩) fun σ m _ o => ?_
  · have : j ≠ k := fun c => n (c ▸ hj)
    simpa [step, openStep, this] using a j (e ▸ mem_insert_of_mem hj)
  · obtain ⟨w, hw, al⟩ := not_not.1 o
    exact (al.fix (degEach_mle _) n).mono one_le_two fun t h c => c ⟨w, hw, e ▸ h⟩
theorem coord_weight : L.Leads s key [] (L.atCoord s key z.ν) (L.atWeight s key 0) := by
  have e : early z.ν z.ν = univ := by ext j; simp [early]
  refine Leads.nil fun σ p => ⟨p.2, fun o => ⟨by simp [p.1], fun j h _ => ?_⟩, fun o ⟨w, hw, al⟩ => ?_⟩
  · by_contra c; exact o ⟨_, List.getElem_mem h, σ.1.r, fun _ _ => rfl, c⟩
  · obtain ⟨j, h, rfl⟩ := List.getElem_of_mem hw
    rw [e] at al; exact al.univ (o.2 j h (Nat.zero_le _))
theorem weight (i : Fin z.outs) : L.Leads s key [.weight i] (L.atWeight s key i) (L.atWeight s key (i + 1)) := by
  have hi : i.val < (L.circuit s).out.length := i.2.trans_eq (L.outs s).symm
  refine Leads.one (fun σ m t p => p) (fun σ t _ o => ⟨?_, fun j h e => o.2 j h (by omega)⟩) fun σ m _ o => ?_
  · simp [step, openStep, o.1, o.2 i hi le_rfl]
  · by_cases c : ∀ j (h : j < (L.circuit s).out.length), i + 1 ≤ j → L.E s key σ.1.r ((L.circuit s).out[j]) = 0
    · refine (line_allBut (K := K) (u := σ.1.w ⬝ᵥ L.E s key σ.1.r)
        (e := L.E s key σ.1.r ((L.circuit s).out[i.val])) ?_).mono one_le_two fun t h g => h ?_
      · by_contra n; push Not at n
        refine o ⟨n.1, fun j h e => ?_⟩
        obtain rfl | e := e.eq_or_lt
        exacts [n.2, c j h e]
      · simpa [step, openStep] using g.1
    · exact AllBut.of_all fun t g => c g.2
theorem weight_top : L.Leads s key [] (L.atWeight s key z.outs) (L.atTop s key z.top) :=
  Leads.nil fun σ p => ⟨⟨fun n _ _ => L.top s ▸ (L.circuit s).depth_le n, fun e _ => by simp [p.2]⟩,
    fun o => ⟨p.1.trans o.1.symm, fun e _ => by simp [p.2]⟩,
    fun o => ⟨o.1.symm.trans p.1, fun j h e => absurd (L.outs s ▸ h) (not_lt.2 e)⟩⟩
theorem top_row (d : Fin z.top) : L.Leads s key [] (L.atTop s key (d + 1)) (L.atRow s key d 0) := by
  refine Leads.nil fun σ p => ⟨p, and_congr_left' (iff_of_eq (congrArg _ ?_))⟩
  rw [later_zero, part_univ_eq, Circuit.dot_ext]
  congr 1; funext i
  simp only [summand, left, right, Circuit.ext_vertex]
  exact Circuit.split_dot _ _ _ _ _ (by rw [L.gates]; exact Nat.le_pow_clog one_lt_two _)
theorem row (d : Fin z.top) (k : Fin z.ν) : L.Leads s key [.row d k] (L.atRow s key d k) (L.atRow s key d (k + 1)) := by
  have := char2 K
  have e : ∀ (r : Fin z.ν → K) t F, part (eqW (update r k t)) (later _ (k + 1)) F (update r k t) =
      part (eqW r) (later _ (k + 1)) F (update r k t) := fun r t F => part_congr F (fun j hj => by
    have : j ≠ k := fun c => not_mem_later k (c ▸ hj)
    simp [eqW, this]) fun _ _ => rfl
  refine Leads.one (fun σ m t p => p) (fun σ t _ o => ⟨?_, o.2⟩) fun σ m _ o => ?_
  · have := eqStep_honest ((L.deg_summand s key d σ.1.w).round (eqW σ.1.r) σ.1.r (not_mem_later k)) (σ.1.r k) t
    simp only [step, openStep, hiddenStep, message, e, o.1, later_succ k, part_insert _ _ _ (not_mem_later k)]
    exact this
  · by_cases c : Met z σ.2
    · refine (eqStep_sound (L.deg_summand s key d σ.1.w) σ.1.r σ.1.r (not_mem_later k) (c := σ.2.c)
        (fun g => o ⟨later_succ k ▸ g, c⟩) (m 0) (m 1)).mono le_rfl fun t h g => h ?_
      simpa only [step, openStep, hiddenStep, e] using g.1
    · exact AllBut.of_all fun t g => c g.2
theorem inner (d : Fin z.top) : L.Leads s key [.inner d] (L.atRow s key d z.ν) (L.atGate s key d 0) := by
  have := char2 K
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  refine Leads.one (fun σ m t p => p) (fun σ t _ o => ?_) fun σ m _ o => AllBut.of_all fun t g => o ?_
  · simp only [atRow, later_end le_rfl, part_empty, summand] at o
    simp only [atGate, step, openStep, hiddenStep, message, later_zero, part_univ_one, gateSum, mle_vertex]
    exact ⟨rfl, by simp only [Matrix.cons_val_zero, o.1]; rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add], o.2⟩
  · simp only [atGate, step, openStep, hiddenStep, later_zero, part_univ_one, gateSum, mle_vertex] at g
    simp only [atRow, later_end le_rfl, part_empty, summand]
    exact ⟨by linear_combination g.2.1 + g.1 - m 0 * two, g.2.2⟩
omit [Field K] [Algebra F2 K] [Fintype W] in
theorem spot_update (d : Fin z.top) (o : Open K W z.ν) (k : Fin (z.lg d)) (t : K) :
    spot d { o with s := update o.s k t } = update (spot d o) k t := by
  funext j; by_cases h : j = k
  · subst h; simp [spot]
  · simp [spot, h, Fin.val_ne_of_ne h]
theorem gate (d : Fin z.top) (k : Fin (z.lg d)) :
    L.Leads s key [.gate d k] (L.atGate s key d k) (L.atGate s key d (k + 1)) := by
  have := char2 K
  refine Leads.one (fun σ m t p => p) (fun σ t _ o => ⟨?_, o.2⟩) fun σ m _ o => ?_
  · have := plainStep_honest ((L.deg_gateSum s key d σ.1).round oneW (spot d σ.1) (not_mem_later k)) t
    simp only [step, openStep, hiddenStep, message, spot_update, o.1, later_succ k, part_insert _ _ _ (not_mem_later k),
      oneW, one_mul]
    exact this
  · by_cases c : σ.2.c = (L.circuit s).rest (d + 1) σ.1.w ⬝ᵥ L.E s key σ.1.r ∧ Met z σ.2
    · refine (plainStep_sound (L.deg_gateSum s key d σ.1) (spot d σ.1) (not_mem_later k) (p := σ.2.p)
        (fun g => o ⟨later_succ k ▸ g, c⟩) (m 0) (m 1)).mono le_rfl fun t h g => h ?_
      have := g.1
      simp only [step, openStep, hiddenStep, spot_update] at this
      exact this
    · exact AllBut.of_all fun t g => c g.2
theorem ends (d : Fin z.top) : L.Leads s key [.ends d] (L.atGate s key d (z.lg d)) (L.atMu s key d) := by
  have := char2 K
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  refine Leads.one (fun σ m t p => ⟨p.1, fun e he => ?_⟩) (fun σ t _ o => ?_) fun σ m p o => ?_
  · simpa [step, hiddenStep, he.ne] using p.2 e (by omega)
  · simp only [atGate, later_end le_rfl, part_empty, gateSum] at o
    refine ⟨congrArg (· + _) o.2.1, rfl, fun e he => ?_⟩
    by_cases h : e = d
    · subst h; simp [step, hiddenStep, message, o.1, CharTwo.add_self_eq_zero]
    · simpa [step, hiddenStep, h] using o.2.2 e he
  · simp only [atGate, later_end le_rfl, part_empty, gateSum] at o
    by_cases c : m 1 = mle (L.right s key d σ.1.w σ.1.r) (spot d σ.1) ∧ m 0 * m 1 + σ.2.p = 0 ∧ Met z σ.2
    · refine (line_allBut (K := K) (u := σ.2.c - (L.circuit s).rest (d + 1) σ.1.w ⬝ᵥ L.E s key σ.1.r)
        (e := m 0 - mle (L.left s key d σ.1.w σ.1.r) (spot d σ.1)) ?_).mono one_le_two fun t h g => h ?_
      · by_contra n; push Not at n
        refine o ⟨?_, sub_eq_zero.1 n.1, c.2.2⟩
        rw [← c.1, ← sub_eq_zero.1 n.2]; linear_combination c.2.1 - m 0 * m 1 * two
      · have : σ.2.c + t * m 0 = (L.circuit s).rest (d + 1) σ.1.w ⬝ᵥ L.E s key σ.1.r +
          t * mle (L.left s key d σ.1.w σ.1.r) (spot d σ.1) := g.1
        rw [smul_eq_mul]; linear_combination this
    · refine AllBut.of_all fun t g => c ⟨g.2.1, by simpa [step, hiddenStep] using g.2.2 d d.2, fun e he => ?_⟩
      by_cases h : e = d
      · exact p.2 e (by omega)
      · simpa [step, hiddenStep, h] using g.2.2 e he
theorem mu (d : Fin z.top) : L.Leads s key [.mu d] (L.atMu s key d) (L.atTop s key d) := by
  have e : ∀ (σ : State K W z) m t, (L.step s σ m t (.mu d)).1.w ⬝ᵥ L.E s key σ.1.r =
      (L.circuit s).rest (d + 1) σ.1.w ⬝ᵥ L.E s key σ.1.r + σ.1.lam * mle (L.left s key d σ.1.w σ.1.r) (spot d σ.1) +
        t * mle (L.right s key d σ.1.w σ.1.r) (spot d σ.1) := fun σ m t => by
    simp only [step, openStep, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, mle, left, right, mul_sum,
      add_assoc, ← sum_add_distrib]
    congr 1; exact sum_congr rfl fun i _ => by ring
  refine Leads.one (fun σ m t p => ⟨fun n hn => ?_, p.2⟩) (fun σ t _ o => ⟨?_, o.2.2⟩) fun σ m p o => ?_
  · by_contra c
    apply hn
    have z1 : ∀ {w : W → K}, (L.circuit s).Supp d w → w n = 0 := fun h => by by_contra g; exact c (h n g)
    simp [step, openStep, z1 (Circuit.rest_supp _ p.1), z1 (Circuit.factors_supp _ _ _ _).1,
      z1 (Circuit.factors_supp _ _ _ _).2]
  · refine Eq.trans ?_ (e σ _ t).symm
    rw [← o.1, ← o.2.1]; rfl
  · by_cases c : Met z σ.2
    · refine (line_allBut (K := K) (u := σ.2.c - ((L.circuit s).rest (d + 1) σ.1.w ⬝ᵥ L.E s key σ.1.r +
          σ.1.lam * mle (L.left s key d σ.1.w σ.1.r) (spot d σ.1)))
        (e := σ.2.b - mle (L.right s key d σ.1.w σ.1.r) (spot d σ.1)) ?_).mono one_le_two fun t h g => h ?_
      · by_contra n; push Not at n
        exact o ⟨sub_eq_zero.1 n.1, sub_eq_zero.1 n.2, c⟩
      · have : σ.2.c + t * σ.2.b = _ := g.1.trans (e σ m t)
        rw [smul_eq_mul]; linear_combination this
    · exact AllBut.of_all fun t g => c g.2
theorem layer (d : Fin z.top) : L.Leads s key (z.layer d) (L.atTop s key (d + 1)) (L.atTop s key d) := by
  simpa [Size.layer] using (L.top_row s key d).append <| (Leads.up _ _ (L.row s key d)).append <|
    (L.inner s key d).append <| (Leads.up _ _ (L.gate s key d)).append <| (L.ends s key d).append (L.mu s key d)
theorem whole : L.Leads s key z.steps (L.atCoord s key 0) (L.atTop s key 0) := by
  simpa [Size.steps] using (Leads.up _ _ (L.coord s key)).append <| (L.coord_weight s key).append <|
    (Leads.up _ _ (L.weight s key)).append <| (L.weight_top s key).append (Leads.down _ _ (L.layer s key))
omit [Fintype W] in
theorem first_iff (σ : State K W z) : (L.atCoord s key 0).Ok σ ↔
    ∀ i, (L.circuit s).Accepts key fun j => algebraMap F2 K (L.rows s i j) := by
  have e : early z.ν 0 = ∅ := by simp [early]
  refine ⟨fun o i n hn => ?_, fun a ⟨n, hn, y, _, h⟩ => h ?_⟩
  · by_contra c
    refine o ⟨n, hn, e ▸ alive_empty (i := z.order.symm i) ?_ _⟩
    have : L.table s (z.order.symm i) = fun j => algebraMap F2 K (L.rows s i j) := by funext j; simp [table]
    rwa [this]
  · have : ∀ i, (L.circuit s).val key (L.table s i) n = 0 := fun i => a _ n hn
    simp [E, Circuit.ext, this, mle]
theorem last_iff (σ : State K W z) (p : (L.atTop s key 0).S σ) :
    (L.atTop s key 0).Ok σ ↔ L.last s key σ.1 σ.2 = 0 ∧ Met z σ.2 := by
  have := char2 K
  rw [last, Circuit.pass_input _ _ _ p.1, CharTwo.add_eq_zero]; rfl
end Vrf.Transparency.Lists
