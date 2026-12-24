import Vrf.Hash.KeyGen.Proof.Round
/-! # The rounds in the game, and their sum -/
noncomputable section
namespace Vrf.Hash.KeyGen
open Classical Common Vrf.Core Vrf.Bounds Function
open scoped ENNReal
variable {P D α β : Type} {Y : P → Type} {S : Scheme P Y} {x : ℕ → S.In} {a : S.Aux} {ν : (x : P) → PMF (Y x)}
  {M : ℕ} [NeZero M] {shows : S.In → S.In → Prop} {C : Finset (Cand S)} {hC : C.Nonempty} {i : ℕ} {T T' : Table P Y}
  {Q K E v σ : ℕ} {dig : (x : P) → Y x → D} {t : Cand S} {ε : ℝ≥0∞} {N : ℕ}

theorem serve_left (Sy : System P Y) (p : Prog P Y α) (s : Sy.State) : (left p).serve Sy.host s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem leaves_bind {p : Prog P Y α} {f : α → Prog P Y β} {A B} (h : Leaves A p) (k : ∀ c, A c → Leaves B (f c)) :
    Leaves B (p >>= f) := by
  induction p with
  | ret c => exact k c h
  | draw μ g ih => exact fun b => ih b (h b)
  | ask z g ih => exact fun b => ih b (h b)
theorem leaves_map {p : Prog P Y α} {f : α → β} {B} (k : ∀ c, B (f c)) : Leaves B (f <$> p) := by
  induction p with
  | ret c => exact k c
  | draw μ g ih => exact ih
  | ask z g ih => exact ih
theorem bind_congr_leaves {p : Prog P Y α} {f g : α → Prog P Y β} {A} (h : Leaves A p) (k : ∀ c, A c → f c = g c) :
    p >>= f = p >>= g := by
  induction p with
  | ret c => exact k c h
  | draw μ g ih => exact congrArg (Prog.draw μ) (funext fun b => ih b (h b))
  | ask z g ih => exact congrArg (Prog.ask z) (funext fun b => ih b (h b))
theorem serve_pub (Sy : System P Y) (p : Prog (P ⊕ Sy.Ask) (Two Y Sy.Reply) α) (s : Sy.State) :
    Leaves (·.2.1 = s.1) (p.serve Sy.host s) := by
  induction p generalizing s with
  | ret c => rfl
  | draw μ g ih => exact fun b => ih b s
  | ask z g ih =>
    refine leaves_bind (A := (·.2.1 = s.1)) ?_ fun c e => e ▸ ih c.1 c.2
    rcases z with z | z | z | z <;> exact leaves_map fun _ => rfl
abbrev St (S : Scheme P Y) (shows : S.In → S.In → Prop) := (PMF (Cand S) × Table P Y) × (owner S shows).State
variable (S x a ν M shows C hC) in
/-- The first rounds, with the owner's answers. -/
def served (t : Cand S) (i : ℕ) : Prog P Y (St S shows) :=
  (learn S x a ν M shows C hC t.1.1 i).serve (owner S shows).host (fun _ => t.1.1, fun _ => (t.1.2, t.1.2), [])
variable (S x a ν shows) in
def next (i : ℕ) (z : St S shows) (r : Table P Y × Option S.Out × Table P Y)
    (q : ((Option S.Proof × S.Leak) × S.SK) × Option S.Out × Table P Y) : St S shows :=
  ((reweigh S x ν z.1.1 i (q.2.2.union r.1) q.2.1, r.2.2.union (q.2.2.union r.1)),
    z.2.1, update z.2.2.1 (0 : Fin 1) ((z.2.2.1 (0 : Fin 1)).1, q.1.2), ⟨.act (.prove (0 : Fin 1) (x i) a), q.1.1⟩ :: z.2.2.2)
theorem served_succ : served S x a ν M shows C hC t (i + 1) = served S x a ν M shows C hC t i >>= fun z =>
    predict S x M z.1.1 i z.1.2 >>= fun r => next S x a ν shows i z r <$> pv S x a t.1.1 (z.2.2.1 (0 : Fin 1)).2 i := by
  unfold served
  rw [learn, Prog.bind_eq, Prog.serve_bind, ← Prog.bind_eq]
  refine bind_congr_leaves (serve_pub ..) fun z e => ?_
  rw [Prog.bind_eq, Prog.serve_bind, serve_left, ← Prog.bind_eq, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  show ((_ <$> (_ <$> S.prove _ _ _ _)) >>= _) = _
  simp only [pv, bind_map_left]
  rw [_root_.map_bind, show z.2.1 (0 : Fin 1) = t.1.1 from congrFun e _]
  refine congrArg _ (funext fun π => ?_)
  show Prog.serve _ (Prog.bind (left _) _) _ = _
  rw [Prog.serve_bind, serve_left, ← Prog.bind_eq, bind_map_left, Functor.map_map, ← bind_pure_comp]
  rfl

variable (x a) in
/-- What holds after i rounds. -/
structure Good (t : Cand S) (K E v M i : ℕ) (z : St S shows) (T : Table P Y) : Prop where
  (key : Le t.2 T) (known : Le z.1.2 T) (state : ∀ H, T.Fits H → Can H (replay S x a t.1.1 t.1.2 i) (z.2.2.1 (0 : Fin 1)).2)
  (hidden : (dom T \ dom z.1.2).encard ≤ (K + i * E : ℕ)) (size : (dom T).encard ≤ (K + i * (M * E + (E + v)) : ℕ))
  (pub : z.2.1 (0 : Fin 1) = t.1.1) (first : (z.2.2.1 (0 : Fin 1)).1 = t.1.2)
  (log : ∀ e ∈ z.2.2.2, ∃ j < i, ∃ r, e = ⟨.act (.prove (0 : Fin 1) (x j) a), r⟩)
theorem Good.step (hn : Counts S a K E v) {z : St S shows}
    (g : Good x a t K E v M i z T) {r U q} (r1 : Reach (predict S x M z.1.1 i z.1.2) T r U)
    (r2 : Reach (pv S x a t.1.1 (z.2.2.1 (0 : Fin 1)).2 i) U q T') :
    Good x a t K E v M (i + 1) (next S x a ν shows i z r q) T' := by
  obtain ⟨a1, a2, a3⟩ := reach_predict r1 g.known
  obtain ⟨U₁, b1, b2⟩ := reach_pv r2
  refine ⟨(g.key.trans r1.le).trans r2.le, (a2.trans r2.le).union (b2.noted_le.union (a1.trans r2.le)), fun H f => ?_, ?_, ?_, g.pub,
    by simpa [next] using g.first, ?_⟩
  · exact can_bind.2 ⟨_, g.state H ((r1.le.trans r2.le).fits f), can_map.2 ⟨q.1, b1.can (b2.le.fits f), by simp [next]⟩⟩
  · refine le_trans (Set.encard_le_encard fun z hz => ?_) ((b1.size (hn.2.2.1 ..) (dom r.2.2 ∪ dom r.1)).trans ?_)
    · have := Reach.noted_dom (a := q.2.1) b2 hz.1
      simp only [next, dom_union, Set.mem_sdiff, Set.mem_union] at hz this ⊢; tauto
    · refine (add_le_add_left ((Set.encard_le_encard a3).trans g.hidden) _).trans (le_of_eq ?_)
      push_cast; ring
  · have h1 := r1.size (asks_predict hn.guess) ∅
    have h2 := r2.size (asks_pv hn ..) ∅
    simp only [Set.sdiff_empty] at h1 h2
    refine (h2.trans (add_le_add_left (h1.trans (add_le_add_left g.size _)) _)).trans (le_of_eq ?_)
    push_cast; ring
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨i, i.lt_succ_self, _, rfl⟩
    · obtain ⟨j, hj, e⟩ := g.log e he; exact ⟨j, hj.trans i.lt_succ_self, e⟩
theorem reach_served (hn : Counts S a K E v)
    (l : Le t.2 T) (s : (dom T).encard ≤ K) {z} (h : Reach (served S x a ν M shows C hC t i) T z T') :
    Good x a t K E v M i z T' := by
  induction i generalizing z T' with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨l, le_none _, fun _ _ => can_pure.2 rfl, by simpa [dom_none] using s, by simpa using s, rfl, rfl, fun _ h => nomatch h⟩
  | succ i ih =>
    rw [served_succ] at h
    obtain ⟨z', U, h1, h2⟩ := reach_bind h; obtain ⟨r, U₁, h3, h4⟩ := reach_bind h2; obtain ⟨q, h5, rfl⟩ := reach_map h4
    exact (ih h1).step hn h3 h5
theorem asks_served (hn : Counts S a K E v) :
    Asks (served S x a ν M shows C hC t i) (i * (M * E + (E + v))) := by
  induction i with
  | zero => trivial
  | succ i ih =>
    rw [served_succ]
    exact ih.bind_le (fun _ => (asks_predict hn.guess).bind fun _ => (asks_pv hn ..).map)
      (by rw [Nat.succ_mul])

variable (x ν M) in
/-- The chance of a wrong prediction in round i. -/
def wrong (t : Cand S) (i : ℕ) (z : St S shows) (T : Table P Y) : ℝ≥0∞ := ex ν (predict S x M z.1.1 i z.1.2) T fun r U =>
  ex ν (guess S x t i) U fun y _ => ind ¬(y ≠ none ∧ r.2.1 = y)
/-- The potential: minus the logarithm of the true candidate's weight. -/
def pot (dig : (x : P) → Y x → D) (t : Cand S) (z : St S shows) (T : Table P Y) : ℝ≥0∞ :=
  if Collides dig T then 0 else nl (z.1.1 t)
theorem round_le (hc : Complete S x a Q) (hb : CollisionBound S dig) (hn : Counts S a K E v) (hε : Far ν dig ε)
    (ht : Real t) (hi : i < Q) {δ} (hδ : ((Q + 1) * E + v : ℕ) * (N * ε) ≤ δ) (h2 : δ ≤ 1 / 2)
    (hN : K + Q * (M * E + (E + v)) + ((Q + 1) * E + v) ≤ N) {z : St S shows} (g : Good x a t K E v M i z T) :
    wrong x ν M t i z T + (ex ν (predict S x M z.1.1 i z.1.2) T fun r U =>
      ex ν (pv S x a t.1.1 (z.2.2.1 (0 : Fin 1)).2 i) U fun q => pot dig t (next S x a ν shows i z r q)) ≤
    pot dig t z T + ((K + Q * E : ℕ) / M + 2 * δ) + ex ν (predict S x M z.1.1 i z.1.2) T fun _ U =>
      ex ν (pv S x a t.1.1 (z.2.2.1 (0 : Fin 1)).2 i) U fun _ U' => ind (Collides dig U') := by
  refine (add_le_add_left (wrong_le (h := K + Q * E) hc hi ht hn g.key g.known g.state
    ((add_le_add_left g.hidden _).trans ?_)) _).trans ?_
  · have := Nat.mul_le_mul_right E (Nat.succ_le_of_lt hi)
    exact_mod_cast (by rw [Nat.succ_mul] at this; omega : K + i * E + E ≤ K + Q * E)
  rw [add_right_comm, ← ex_add, add_comm (_ / _), ← add_assoc, add_right_comm _ (_ / _)]
  refine add_le_add_left ?_ _
  rw [add_comm (pot dig t z T + _), ← ex_add_const]
  refine ex_mono fun r U r1 => ?_
  rw [← ex_add, ← ex_add_const]
  refine ex_mono fun q U' r2 => ?_
  by_cases c : Collides dig U'
  · rw [pot, if_pos c, add_zero, ind_pos c]; exact loss_le_one.trans le_self_add
  have g' := g.step (ν := ν) hn r1 r2
  rw [pot, pot, if_neg c, if_neg fun c' => c (c'.mono (r1.le.trans r2.le)), ind_neg c, zero_add]
  obtain ⟨H, f⟩ := exists_fits ν U'
  obtain ⟨y, e⟩ := can_some H (guess S x t i)
  obtain ⟨e1, e2, e3, π, e4⟩ := pv_ok hc hi r2 f (ht.can (g'.key.fits f)) (g.state H ((r1.le.trans r2.le).fits f)) e
  refine weight_step z.1.1 (fun c => lazy ν (guess S x c i) (c.2.union (q.2.2.union r.1))) q.2.1 t h2
    ((true_loss hc hb hn hε hi ht (e1 ▸ e2) e4 g'.key e3 ((reach_predict r1 g.known).1.trans r2.le) c
      ((add_le_add_left g'.size _).trans ?_)).trans hδ)
  have := Nat.mul_le_mul_right (M * E + (E + v)) (Nat.succ_le_of_lt hi)
  exact_mod_cast (by simp only [Nat.succ_eq_add_one] at this; omega : K + (i + 1) * (M * E + (E + v)) + ((Q + 1) * E + v) ≤ N)
theorem rounds_le (hc : Complete S x a Q) (hb : CollisionBound S dig) (hn : Counts S a K E v) (hε : Far ν dig ε)
    (ht : Real t) {δ κ} (hδ : ((Q + 1) * E + v : ℕ) * (N * ε) ≤ δ) (h2 : δ ≤ 1 / 2)
    (hN : K + Q * (M * E + (E + v)) + ((Q + 1) * E + v) ≤ N) (l : Le t.2 T) (s : (dom T).encard ≤ K)
    (hκ : ∀ i ≤ Q, ex ν (served S x a ν M shows C hC t i) T (fun _ U => ind (Collides dig U)) ≤ κ) (n : ℕ) (hQ : n ≤ Q) :
    ∑ i ∈ Finset.range n, ex ν (served S x a ν M shows C hC t i) T (wrong x ν M t i) +
      ex ν (served S x a ν M shows C hC t n) T (pot dig t) ≤
    nl (PMF.uniformOfFinset C hC t) + n * ((K + Q * E : ℕ) / M + 2 * δ + κ) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, zero_mul, add_zero]
    show pot .. ≤ _
    unfold pot; split; exacts [zero_le, le_rfl]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, Nat.cast_succ, add_mul, one_mul, ← add_assoc (nl _)]
    refine le_trans ?_ (add_le_add_left (ih (Nat.le_of_succ_le hQ)) _)
    rw [add_assoc]
    refine add_le_add_right ?_ _
    have := hκ _ hQ
    rw [served_succ] at this ⊢
    simp only [ex_bind, ex_map] at this ⊢
    rw [← ex_add, ← add_assoc]
    refine le_trans ?_ (add_le_add_right this _)
    rw [← ex_add_const, ← ex_add]
    exact ex_mono fun z U r => round_le hc hb hn hε ht hQ hδ h2 hN (reach_served hn l s r)
end Vrf.Hash.KeyGen
