import MaskedHiding.QuantumHiddenSetMeans
import MaskedHiding.QuantumSeededLeafDefs
/-! tools for quantum trees: simulation, identical until bad, lazy tables, stripping -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B Pt Pt' Val Rq Rc Out σ σ' I I' In D : Type} [Fintype B]
namespace QAdv

theorem val_sim (π : σ' → σ) (Inv : σ' → Prop) {rd : σ → Pt → Val} {rd' : σ' → Pt → Val}
    {tick : σ → Option ℕ → σ} {tick' : σ' → Option ℕ → σ'} {O : σ → Rq → Law (Rc × σ)}
    {O' : σ' → Rq → Law (Rc × σ')} {f : Out → σ → ℝ} {f' : Out → σ' → ℝ}
    (h1 : ∀ s, Inv s → rd' s = rd (π s)) (h2 : ∀ s e, Inv s → π (tick' s e) = tick (π s) e ∧ Inv (tick' s e))
    (h3 : ∀ s q, Inv s → (O' s q).map (fun a => (a.1, π a.2)) = O (π s) q ∧ ∀ a, (O' s q).w a ≠ 0 → Inv a.2)
    (h4 : ∀ o s, Inv s → f' o s = f o (π s)) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ s ψ, Inv s → A.val rd' tick' O' f' s ψ = A.val rd tick O f (π s) ψ := by
  induction A with
  | done o => intro s ψ i; simp only [val, h4 _ _ i]
  | call x k ih => intro s ψ i; simp only [val, h1 _ i, ih _ _ _ (h2 s none i).2, (h2 s none i).1]
  | req q k ih =>
    intro s ψ i
    simp only [val, ← (h3 s q i).1, E_map]
    exact E_congr' _ fun a m => ih _ _ _ ((h3 s q i).2 a m)
  | query Q k ih => intro s ψ i; simp only [val, h1 _ i, ih _ _ (h2 s _ i).2, (h2 s _ i).1]
  | meas n M hM k ih => intro s ψ i; simp only [val, ih _ _ _ i]

theorem val_one (rd : σ → Pt → Val) (tick) (O : σ → Rq → Law (Rc × σ)) (c : ℝ)
    (A : QAdv B Pt Val Rq Rc Out) (s ψ) : A.val rd tick O (fun _ _ => c) s ψ = c * ‖ψ‖ ^ 2 := by
  simpa using val_aff rd tick O (fun _ _ => 0) 0 c A s ψ

theorem val_unit (rd : σ → Pt → Val) (tick) (O : σ → Rq → Law (Rc × σ)) {f : Out → σ → ℝ}
    (hf : ∀ o s, 0 ≤ f o s ∧ f o s ≤ 1) (A : QAdv B Pt Val Rq Rc Out) (s ψ) :
    0 ≤ A.val rd tick O f s ψ ∧ A.val rd tick O f s ψ ≤ ‖ψ‖ ^ 2 := by
  have a := val_mono rd tick O (fun o s => (hf o s).1) A s ψ
  have b := val_mono rd tick O (fun o s => (hf o s).2) A s ψ
  rw [val_one] at a b
  constructor <;> linarith

theorem until_bad (Bad : σ → Prop) {rd rd' : σ → Pt → Val} {tick : σ → Option ℕ → σ}
    {O O' : σ → Rq → Law (Rc × σ)} {f : Out → σ → ℝ} (hf : ∀ o s, 0 ≤ f o s ∧ f o s ≤ 1)
    (h1 : ∀ s, ¬ Bad s → rd s = rd' s) (h2 : ∀ s e, Bad s → Bad (tick s e))
    (h3 : ∀ s q, Bad s → ∀ a, (O' s q).w a ≠ 0 → Bad a.2)
    (h4 : ∀ s q, O s q = O' s q ∨ ∀ a, (O' s q).w a ≠ 0 → Bad a.2) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ s ψ, |A.val rd tick O f s ψ - A.val rd' tick O' f s ψ|
      ≤ A.val rd' tick O' (fun _ s => if Bad s then 1 else 0) s ψ := by
  have one : ∀ (A : QAdv B Pt Val Rq Rc Out) s ψ, Bad s →
      A.val rd' tick O' (fun _ s => if Bad s then 1 else 0) s ψ = ‖ψ‖ ^ 2 := fun A s ψ b => by
    rw [val_sim id Bad (rd := rd') (tick := tick) (O := O') (f := fun _ _ => 1) (rd' := rd') (tick' := tick)
      (O' := O') (f' := fun _ s => if Bad s then 1 else 0) (fun _ _ => rfl)
      (fun s e b => ⟨rfl, h2 s e b⟩) (fun s q b => ⟨map_id' _, h3 s q b⟩) (fun o s b => if_pos b) A s ψ b,
      val_one, one_mul]
  have le : ∀ (A : QAdv B Pt Val Rq Rc Out) s ψ,
      |A.val rd tick O f s ψ - A.val rd' tick O' f s ψ| ≤ ‖ψ‖ ^ 2 := fun A s ψ => by
    have := val_unit rd tick O hf A s ψ; have := val_unit rd' tick O' hf A s ψ
    rw [abs_le]; constructor <;> linarith
  induction A with
  | done o => intro s ψ; simp only [val, sub_self, abs_zero]; split_ifs <;> positivity
  | call x k ih =>
    intro s ψ
    by_cases b : Bad s
    · rw [one _ _ _ b]; exact le _ _ _
    · simp only [val, h1 s b]; exact ih _ _ _
  | req q k ih =>
    intro s ψ
    rcases h4 s q with e | e
    · simp only [val, e, ← E_sub]
      exact (abs_E_le _ _).trans (E_mono _ fun a => ih _ _ _)
    · refine (le _ _ _).trans (le_of_eq ?_)
      simp only [val]
      rw [E_congr' _ fun a m => one _ _ _ (e a m), E_const]
  | query Q k ih =>
    intro s ψ
    by_cases b : Bad s
    · rw [one _ _ _ b]; exact le _ _ _
    · simp only [val, h1 s b]; exact ih _ _
  | meas n M hM k ih =>
    intro s ψ
    simp only [val, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ih _ _ _)

/-- draws kept in a list; a new key takes its draws from ν -/
def memo (key : Rq → I) (att : Rq → D → Rc) (ν : Rq → Law D) (s : σ × List (Rq × D)) (q : Rq) :
    Law (Rc × σ × List (Rq × D)) :=
  ((look key q s.2).elim (ν q) ret).map fun d => (att q d, s.1, (q, d) :: s.2)

/-- no request at late states -/
def Quiet (late : σ → Prop) (tick : σ → Option ℕ → σ) : QAdv B Pt Val Rq Rc Out → σ → Prop
  | done _, _ => True
  | call _ k, s => ∀ y, Quiet late tick (k y) (tick s none)
  | req _ k, s => ¬ late s ∧ ∀ r, Quiet late tick (k r) s
  | query Q k, s => Quiet late tick k (tick s (some Q.s))
  | meas _ _ _ k, s => ∀ i, Quiet late tick (k i) s

theorem quiet_false (tick : σ → Option ℕ → σ) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ s, A.Quiet (fun _ => False) tick s := by
  induction A with
  | done o => intro s; trivial
  | call x k ih => intro s y; exact ih _ _
  | req q k ih => intro s; exact ⟨id, fun r => ih _ _⟩
  | query Q k ih => intro s; exact ih _
  | meas n M hM k ih => intro s i; exact ih _ _

theorem quiet_val {late : σ → Prop} {tick : σ → Option ℕ → σ} (hl : ∀ s e, late s → late (tick s e))
    (rd : σ × σ' → Pt → Val) (O O' : σ × σ' → Rq → Law (Rc × σ × σ')) (f) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ s ψ, late s.1 → A.Quiet late tick s.1 → A.val rd (fun s e => (tick s.1 e, s.2)) O f s ψ
      = A.val rd (fun s e => (tick s.1 e, s.2)) O' f s ψ := by
  induction A with
  | done o => intro s ψ _ _; rfl
  | call x k ih => intro s ψ l q; exact ih _ _ _ (hl _ _ l) (q _)
  | req q k ih => intro s ψ l q; exact (q.1 l).elim
  | query Q k ih => intro s ψ l q; exact ih _ _ (hl _ _ l) q
  | meas n M hM k ih => intro s ψ l q; exact sum_congr rfl fun i _ => ih _ _ _ l (q i)

theorem look_ne (key : Rq → I) (q : Rq) (e : Rq × D) (l : List (Rq × D)) (h : look key q l ≠ none) :
    look key q (e :: l) ≠ none := by
  simp only [look]; split_ifs <;> simp [h]

/-- a step whose tick leaves the state early does not read F; tables do not read F at used keys -/
theorem lazyQ [Finite I] [Finite D] [Nonempty D] (key : Rq → I) (att : Rq → D → Rc)
    {late : σ → Prop} {tick : σ → Option ℕ → σ} (hl : ∀ s e, late s → late (tick s e))
    (rd : (I → D) → σ × List (Rq × D) → Pt → Val)
    (r1 : ∀ F F' s, ¬ late s.1 → rd F s = rd F' s)
    (r2 : ∀ F q d s, look key q s.2 ≠ none → rd (Function.update F (key q) d) s = rd F s)
    (f : Out → σ × List (Rq × D) → ℝ) (A : QAdv B Pt Val Rq Rc Out) : ∀ s ψ, A.Quiet late tick s.1 →
    ((unif (I → D)).E fun F => A.val (rd F) (fun s e => (tick s.1 e, s.2))
        (memo key att fun q => ret (F (key q))) f s ψ)
      = (unif (I → D)).E fun F => A.val (rd F) (fun s e => (tick s.1 e, s.2))
        (memo key att fun _ => unif D) f s ψ := by
  obtain ⟨F0⟩ : Nonempty (I → D) := inferInstance
  induction A with
  | done o => intro s ψ _; rfl
  | call x k ih =>
    intro s ψ q
    by_cases l : late s.1
    · exact E_congr _ fun F => quiet_val hl _ _ _ _ _ _ _ l q
    · simp only [val, fun F => r1 F F0 s l]; exact ih _ _ _ (q _)
  | query Q k ih =>
    intro s ψ q
    by_cases l : late s.1
    · exact E_congr _ fun F => quiet_val hl _ _ _ _ _ _ _ l q
    · simp only [val, fun F => r1 F F0 s l]; exact ih _ _ q
  | meas n M hM k ih =>
    intro s ψ q
    simp only [val, E_sum]
    exact sum_congr rfl fun i _ => ih _ _ _ (q i)
  | req q k ih =>
    intro s ψ hq
    simp only [val]
    simp only [memo, E_map]
    cases c : look key q s.2 with
    | some d => simp only [Option.elim_some, E_ret]; exact ih _ (s.1, (q, d) :: s.2) _ (hq.2 _)
    | none =>
      simp only [Option.elim_none, E_ret]
      rw [E_updS (key q), E_comm (unif (I → D))]
      refine E_congr _ fun d => ?_
      refine Eq.trans (E_congr _ fun F => ?_) (ih (att q d) (s.1, (q, d) :: s.2) ψ (hq.2 _))
      simp only [Function.update_self]
      refine val_sim (fun s : σ × List (Rq × D) => s) (fun s => look key q s.2 ≠ none) (fun s i => ?_)
        (fun s e i => ?_) (fun s q' i => ⟨?_, fun a m => ?_⟩) (fun _ _ _ => ?_) (k (att q d))
        (s.1, (q, d) :: s.2) ψ (by simp [look])
      · exact r2 _ _ _ _ i
      · exact ⟨rfl, i⟩
      rotate_right
      · rfl
      · refine (map_id' _).trans ?_
        unfold memo
        by_cases e : key q = key q'
        · rw [look_congr key e] at i
          obtain ⟨d', e'⟩ := Option.ne_none_iff_exists'.mp i
          simp only [id, e', Option.elim_some]
        · simp only [id, Function.update_of_ne (Ne.symm e)]
      · obtain ⟨d', -, rfl⟩ := supp_map m
        exact look_ne _ _ _ _ i

theorem look_mem (key : Rq → I) (q : Rq) {d : D} : ∀ l : List (Rq × D), look key q l = some d →
    ∃ e ∈ l, key e.1 = key q ∧ e.2 = d
  | [], h => by cases h
  | e :: l, h => by
    simp only [look] at h; split_ifs at h with c
    · exact ⟨e, by simp, c, by simpa using h⟩
    · obtain ⟨e', m, r⟩ := look_mem key q l h; exact ⟨e', by simp [m], r⟩

theorem memo_ret (key : Rq → I) (att : Rq → D → Rc) (F : I → D) (s : σ × List (Rq × D)) (q : Rq)
    (i : ∀ e ∈ s.2, e.2 = F (key e.1)) :
    memo key att (fun q => ret (F (key q))) s q = ret (att q (F (key q)), s.1, (q, F (key q)) :: s.2) := by
  unfold memo
  cases c : look key q s.2 with
  | none => exact ext_E fun f => by simp
  | some d =>
    obtain ⟨e, m, e1, e2⟩ := look_mem key q _ c
    rw [← e2, i e m, e1]; exact ext_E fun f => by simp

/-- a uniform table read by the prover alone is lazy sampling -/
theorem lazy_tab [Finite I] [Finite D] [Nonempty D] (key : Rq → I) (att : Rq → D → Rc) (h : Pt → Val)
    (f : Out → List Rq → ℝ) (A : QAdv B Pt Val Rq Rc Out) (ψ) :
    ((unif (I → D)).E fun F => A.val (fun _ => h) (fun l _ => l)
        (fun l q => ret (att q (F (key q)), q :: l)) f [] ψ)
      = A.val (fun _ => h) (fun s _ => s) (memo key att fun _ => unif D)
          (fun o s => f o (s.2.map Prod.fst)) ((), []) ψ := by
  have := lazyQ key att (late := fun _ : Unit => False) (tick := fun s _ => s) (fun _ _ => id)
    (fun _ _ => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun o s => f o (s.2.map Prod.fst)) A
    ((), []) ψ (quiet_false _ _ _)
  rw [E_const] at this
  refine Eq.trans (E_congr _ fun F => ?_) this
  refine (val_sim (fun s : Unit × List (Rq × D) => s.2.map Prod.fst) (fun s => ∀ e ∈ s.2, e.2 = F (key e.1))
    (fun _ _ => rfl) (fun s e i => ⟨rfl, i⟩) (fun s q i => ?_) (fun _ _ _ => rfl) A ((), []) ψ (by simp)).symm
  rw [memo_ret key att F s q i]
  refine ⟨ext_E fun f => by simp, fun a m => ?_⟩
  rw [← supp_ret m]; simpa using i

theorem reindexQ [Finite I] [Finite I'] [Finite D] [Nonempty D] (key : Rq → I) (key' : Rq → I')
    (att : Rq → D → Rc) (h : Pt → Val) (A : QAdv B Pt Val Rq Rc Out) (bad : Rq → Rq → Prop)
    (hb : ∀ q' q, ¬ bad q' q → (key q' = key q ↔ key' q' = key' q)) {f : Out → ℝ}
    (hf : ∀ o, 0 ≤ f o ∧ f o ≤ 1) (ψ) :
    |((unif (I → D)).E fun F => A.val (fun _ => h) (fun l _ => l)
        (fun l q => ret (att q (F (key q)), q :: l)) (fun o _ => f o) [] ψ)
      - A.val (fun _ => h) (fun s _ => s) (memo key' att fun _ => unif D) (fun o _ => f o) ((), []) ψ|
    ≤ (unif (I' → D)).E fun F => A.val (fun _ => h) (fun l _ => l) (fun l q => ret (att q (F (key' q)), q :: l))
        (fun _ l => if ∃ q' ∈ l, ∃ q ∈ l, bad q' q then 1 else 0) [] ψ := by
  rw [lazy_tab, lazy_tab]
  refine (until_bad (fun s : Unit × List (Rq × D) => ∃ q' ∈ s.2.map Prod.fst, ∃ q ∈ s.2.map Prod.fst, bad q' q)
    (fun o _ => hf o) (fun _ _ => rfl) (fun _ _ b => b) (fun s q b a m => ?_) (fun s q => ?_) A _ ψ).trans
    (le_of_eq (by congr!))
  · obtain ⟨d, -, rfl⟩ := supp_map m
    obtain ⟨q1, m1, q2, m2, b⟩ := b
    exact ⟨q1, List.mem_cons_of_mem _ m1, q2, List.mem_cons_of_mem _ m2, b⟩
  · by_cases c : ∃ q' ∈ s.2.map Prod.fst, bad q' q
    · refine Or.inr fun a m => ?_
      obtain ⟨d, -, rfl⟩ := supp_map m
      obtain ⟨q1, m1, b⟩ := c
      exact ⟨q1, List.mem_cons_of_mem _ m1, q, List.mem_cons_self, b⟩
    · left; unfold memo
      rw [look_pat key key' q s.2 fun q' m => hb _ _ fun b => c ⟨q', m, b⟩]

theorem look_map (key : Rq → I) (att : Rq → D → Rc) (hk : ∀ q q', key q = key q' → att q = att q') (q : Rq) :
    ∀ l : List (Rq × D), look key q (l.map fun e => (e.1, att e.1 e.2)) = (look key q l).map (att q)
  | [] => rfl
  | e :: l => by
    simp only [List.map_cons, look]; split_ifs with c
    · simp [hk _ _ c]
    · exact look_map key att hk q l

theorem memo_replay [Finite D] [Nonempty D] (key : Rq → I) (inp : Rq → In)
    (hk : ∀ q q', key q = key q' → inp q = inp q') (att : In → D → Rc) (h : Pt → Val) (f : Out → ℝ)
    (A : QAdv B Pt Val Rq Rc Out) (ψ) :
    A.val (fun _ => h) (fun s _ => s) (memo key (fun q => att (inp q)) fun _ => unif D) (fun o _ => f o) ((), []) ψ
      = A.val (fun _ => h) (fun s _ => s)
        (replay key inp fun (_ : Unit) i => (unif D).map fun d => (att i d, ())) (fun o _ => f o) ((), []) ψ := by
  refine val_sim (fun s : Unit × List (Rq × D) => ((), s.2.map fun e => (e.1, att (inp e.1) e.2)))
    (fun _ => True) (fun _ _ => ?_) (fun _ _ _ => ⟨?_, trivial⟩) (fun s q _ => ⟨?_, fun _ _ => trivial⟩)
    (fun _ _ _ => ?_) A ((), []) ψ trivial
  · rfl
  · rfl
  rotate_right
  · rfl
  unfold memo replay
  rw [look_map key (fun q => att (inp q)) (fun q q' e => by rw [hk _ _ e])]
  cases look key q s.2 <;> exact ext_E fun f => by simp

def _root_.MaskedHiding.Qry.fix (hm : Pt → Val) (Q : Qry B (Pt ⊕ Pt') Val) : Qry B Pt' Val where
  s := Q.s
  pts b := (Q.pts b).filterMap Sum.getRight?
  act h := Q.act (Sum.elim hm h)
  len b := (List.length_filterMap_le _ _).trans (Q.len b)
  loc h h' b e := Q.loc _ _ b fun x m => by
    cases x with
    | inl x => rfl
    | inr x => exact e x (List.mem_filterMap.mpr ⟨_, m, rfl⟩)

def strip (hm : Pt → Val) (key : Rq → I) (inp : Rq → In) :
    QAdv B (Pt ⊕ Pt') Val Rq Rc Out → List (Rq × Rc) → QAdv B Pt' Val In Rc Out
  | .done o, _ => .done o
  | .call (.inl x) k, l => strip hm key inp (k (hm x)) l
  | .call (.inr x) k, l => .call x fun y => strip hm key inp (k y) l
  | .req q k, l => match look key q l with
    | none => .req (inp q) fun r => strip hm key inp (k r) ((q, r) :: l)
    | some r => strip hm key inp (k r) ((q, r) :: l)
  | .query Q k, l => .query (Q.fix hm) (strip hm key inp k l)
  | .meas n M hM k, l => .meas n M hM fun i => strip hm key inp (k i) l

theorem strip_win (hm : Pt → Val) (key : Rq → I) (inp : Rq → In) (rd : σ → Pt' → Val)
    (O : σ → In → Law (Rc × σ)) (A : QAdv B (Pt ⊕ Pt') Val Rq Rc Bool) : ∀ s l ψ,
    A.win (fun t => Sum.elim hm (rd t.1)) (replay key inp O) (s, l) ψ
      = (strip hm key inp A l).win rd O s ψ := by
  unfold win
  induction A with
  | done o => intro s l ψ; rfl
  | call x k ih => intro s l ψ; cases x <;> exact ih _ s l ψ
  | req q k ih =>
    intro s l ψ
    simp only [val, replay, strip]
    cases look key q l with
    | some r => simp only [Option.elim_some, E_ret]; exact ih _ _ _ _
    | none => simp only [Option.elim_none, E_map, val]; exact E_congr _ fun a => ih _ _ _ _
  | query Q k ih => intro s l ψ; exact ih _ _ _
  | meas n M hM k ih => intro s l ψ; exact sum_congr rfl fun i _ => ih _ _ _ _

theorem strip_bud (hm : Pt → Val) (key : Rq → I) (inp : Rq → In) (T0 C0 : ℕ)
    (A : QAdv B (Pt ⊕ Pt') Val Rq Rc Out) : ∀ l,
    (∀ d T C N C' N', C ≤ C' → N ≤ N' → A.Total d T C N → (strip hm key inp A l).Total d T C' N')
    ∧ ∀ t c c', c' ≤ c → A.Early T0 C0 t c → (strip hm key inp A l).Early T0 C0 t c' := by
  unfold Total
  induction A with
  | done o => intro l; exact ⟨fun _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  | call x k ih =>
    intro l
    cases x with
    | inl x => exact ⟨fun d T C N C' N' a b ⟨c, e, h⟩ => (ih _ l).1 _ _ _ _ _ _ (by simp at e; omega) b (h _),
        fun t c c' e h => (ih _ l).2 _ _ _ (by omega) (h _)⟩
    | inr x => exact ⟨fun d T C N C' N' a b ⟨c, e, h⟩ => ⟨c, e.trans a, fun y => (ih _ l).1 _ _ _ _ _ _ le_rfl b (h _)⟩,
        fun t c c' e h y => (ih _ l).2 _ _ _ (by omega) (h _)⟩
  | req q k ih =>
    intro l
    simp only [strip]
    cases look key q l with
    | some r => exact ⟨fun d T C N C' N' a b ⟨c, e, h⟩ => (ih _ _).1 _ _ _ _ _ _ a (by simp at e; omega) (h _),
        fun t c c' e h => (ih _ _).2 _ _ _ e (h.2.2 _)⟩
    | none => exact ⟨fun d T C N C' N' a b ⟨c, e, h⟩ => ⟨c, e.trans b, fun y => (ih _ _).1 _ _ _ _ _ _ a le_rfl (h _)⟩,
        fun t c c' e h => ⟨h.1, e.trans h.2.1, fun r => (ih _ _).2 _ _ _ e (h.2.2 _)⟩⟩
  | query Q k ih =>
    intro l
    exact ⟨fun d T C N C' N' a b ⟨d', T', e1, e2, h⟩ => ⟨d', T', e1, e2, (ih _).1 _ _ _ _ _ _ a b h⟩,
      fun t c c' e h => (ih _).2 _ _ _ e h⟩
  | meas n M hM k ih =>
    intro l
    exact ⟨fun d T C N C' N' a b h i => (ih _ _).1 _ _ _ _ _ _ a b (h i), fun t c c' e h i => (ih _ _).2 _ _ _ e (h i)⟩
end QAdv
end MaskedHiding
