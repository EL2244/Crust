import MaskedHiding.LateQueryTools
import MaskedHiding.LateQueryDefs
/-! late queries -/
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law QAdv
namespace QRom
variable {B Pt Val Rq Rc NS NF Wd In Dg Tag σ : Type} [Fintype B] [Finite Pt] [Finite Val] [Nonempty Val]
  [Finite NS] [Finite NF] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Tag] [Finite In]
  (g : QRom B Pt Val Rq Rc NS NF Wd In Dg Tag) (tick : σ → Option ℕ → σ) (s₀ : σ) (Ho : Pt → Val)

def Vl (Φ : (NS ⊕ NF) × Wd × Dg → Tag → Val) (tb : σ × List Rq → Wd × Wd × Dg × Tag → Val) : ℝ :=
  g.A.pr (fun s => Sum.elim (tb s) Ho) (fun _ q => g.att Ho (g.inp q) (Φ (g.ix Ho q)))
    (fun s e => (tick s.1 e, s.2)) (fun s q _ => (s.1, q :: s.2)) (s₀, []) g.ψ

def Go (κ : NS ⊕ NF → Wd) (l : List Rq) (Φ : (NS ⊕ NF) × Wd × Dg → Tag → Val)
    (H : Wd × Wd × Dg × Tag → Val) (x : Wd × Wd × Dg × Tag) : Val :=
  Sum.elim (fun i => if ∃ q ∈ l, g.ix Ho q = i.1 then Φ i.1 i.2 else H x) (fun _ => H x) (Rom.io κ x)

def InS (κ : NS ⊕ NF → Wd) (x : Wd × Wd × Dg × Tag) : Prop :=
  ∃ n, κ n = Sum.elim (fun _ => x.1) (fun _ => x.2.1) n

omit [Finite NS] [Finite NF] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Tag] in
theorem io_cases (κ : NS ⊕ NF → Wd) (x : Wd × Wd × Dg × Tag) :
    (¬ InS κ x ∧ Rom.io κ x = .inr x) ∨ ∃ i, Rom.io κ x = .inl i ∧ i.1.2.2 = x.2.2.1 ∧
      κ i.1.1 = Sum.elim (fun _ => x.1) (fun _ => x.2.1) i.1.1 := by
  unfold Rom.io
  split_ifs with h h'
  · exact Or.inr ⟨_, rfl, rfl, h.choose_spec⟩
  · exact Or.inr ⟨_, rfl, rfl, h'.choose_spec⟩
  · refine Or.inl ⟨?_, rfl⟩
    rintro ⟨n | n, e⟩
    · exact h ⟨n, e⟩
    · exact h' ⟨n, e⟩

theorem InS_pr (x : Wd × Wd × Dg × Tag) : ((unif (NS ⊕ NF → Wd)).Pr fun κ => InS κ x)
    ≤ Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹ :=
  Pr_fin _ (fun n (κ : NS ⊕ NF → Wd) => κ n = Sum.elim (fun _ => x.1) (fun _ => x.2.1) n) fun n => Pr_hit n _ fun _ _ => rfl

theorem Go_pr {m : ℕ} {l} (h : ¬ g.Many m Ho l) (Φ H x) :
    ((unif (NS ⊕ NF → Wd)).Pr fun κ => g.Go Ho κ l Φ H x ≠ H x) ≤ m * (Nat.card Wd : ℝ)⁻¹ := by
  have fin := Set.toFinite {n | ∃ q ∈ l, g.name q = n ∧ g.dg Ho (g.inp q) = x.2.2.1}
  refine le_trans (Pr_mono _ fun κ _ e => ?_) ((Pr_list _
    (fun n κ => κ n = Sum.elim (fun _ => x.1) (fun _ => x.2.1) n) (fun n => Pr_hit n _ fun _ _ => rfl)
    fin.toFinset.toList).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  · unfold Go at e
    rcases io_cases κ x with ⟨-, c⟩ | ⟨i, c, c1, c2⟩
    · simp [c] at e
    · rw [c, Sum.elim_inl] at e
      split_ifs at e with u
      · obtain ⟨q, mq, eq⟩ := u
        refine ⟨i.1.1, ?_, c2⟩
        simp only [mem_toList, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
        exact ⟨q, mq, congrArg (·.1) eq, (congrArg (·.2.2) eq).trans c1⟩
      · exact (e rfl).elim
  · rw [length_toList, ← Set.ncard_eq_toFinset_card _ fin]
    exact_mod_cast not_lt.mp fun c => h ⟨_, c⟩

variable {late : σ → Prop} (hl : ∀ s e, late s → late (tick s e)) (hq : g.A.Quiet late tick s₀)
include hl hq

theorem late_step (κ : NS ⊕ NF → Wd) :
    ((unif _).E fun Φ => (unif _).E fun H => g.Vl tick s₀ Ho Φ fun s => if late s.1 then Rom.G κ Φ H else H)
    = (unif _).E fun Φ => (unif _).E fun H => (unif _).E fun H2 : Wd × Wd × Dg × Tag → Val =>
        g.Vl tick s₀ Ho Φ fun s =>
        if late s.1 then g.Go Ho κ s.2 Φ H else fun x => if InS κ x then H2 x else H x := by
  rw [E_comm]
  have a := fun H => lazy_mix (g.ix Ho) (fun q => g.att Ho (g.inp q)) hl
    (fun s Φ => Sum.elim (if late s then Rom.G κ Φ H else H) Ho) (fun s F F' n => by simp only [if_neg n])
    (fun o => if o = true then (1:ℝ) else 0) g.A s₀ g.ψ hq
  refine (E_congr _ a).trans ?_
  rw [E_comm]
  refine E_congr _ fun Φ => ?_
  rw [← swap_pair (InS κ) fun a b => g.Vl tick s₀ Ho Φ fun s => if late s.1 then g.Go Ho κ s.2 Φ b else a]
  refine E_congr _ fun H => ?_
  rw [← Rom.G_unif κ]
  refine E_congr _ fun Φ' => ?_
  refine (E_const (unif (Wd × Wd × Dg × Tag → Val)) _).symm.trans (E_congr _ fun H' => ?_)
  unfold Vl pr
  congr 1; funext s; congr 2; funext x
  unfold Rom.G Go
  rcases io_cases κ x with ⟨n, c⟩ | ⟨i, c, -, c2⟩
  · simp only [c, Sum.elim_inr, if_neg n]
  · simp only [c, Sum.elim_inl, if_pos (show InS κ x from ⟨_, c2⟩)]
    split_ifs <;> rfl

theorem early_hop (h1 : ‖g.ψ‖ = 1) {d T C N : ℕ}
    (b : g.A.BudFree (fun s => ¬ late s) tick (fun s _ _ => s) s₀ d T C N) (Φ) (H : Wd × Wd × Dg × Tag → Val)
    (Lt : (NS ⊕ NF → Wd) → List Rq → Wd × Wd × Dg × Tag → Val) (Ea : (NS ⊕ NF → Wd) → Wd × Wd × Dg × Tag → Val)
    (a' : (NS ⊕ NF → Wd) → Rq → Rc) {P P' : ℝ} (P0 : 0 ≤ P) (P0' : 0 ≤ P')
    (hP : ∀ x, ((unif _).Pr fun κ => Ea κ x ≠ H x) ≤ P)
    (hP' : ∀ q, ((unif _).Pr fun κ => a' κ q ≠ g.att Ho (g.inp q) (Φ (g.ix Ho q))) ≤ P') :
    |((unif _).E fun κ => g.Vl tick s₀ Ho Φ fun s => if late s.1 then Lt κ s.2 else H)
      - (unif _).E fun κ => g.A.pr (fun s => Sum.elim (if late s.1 then Lt κ s.2 else Ea κ) Ho) (fun _ => a' κ)
        (fun s e => (tick s.1 e, s.2)) (fun s q _ => (s.1, q :: s.2)) (s₀, []) g.ψ|
      ≤ 2 * √(d * (T * P)) + (C * P + N * P') := by
  have := hiddenQ (unif (NS ⊕ NF → Wd))
    (fun κ (s : σ × List Rq) => Sum.elim (if late s.1 then Lt κ s.2 else H) Ho)
    (fun κ s => Sum.elim (if late s.1 then Lt κ s.2 else Ea κ) Ho)
    (fun _ _ q => g.att Ho (g.inp q) (Φ (g.ix Ho q)))
    (fun κ s => if late s.1 then fun q => g.att Ho (g.inp q) (Φ (g.ix Ho q)) else a' κ)
    (fun s e => (tick s.1 e, s.2)) (fun s q _ => (s.1, q :: s.2)) (fun s κ κ' => late s.1 → κ = κ')
    (fun s => ¬ late s.1) ⟨fun s e κ κ' r => ⟨fun l => r (hl _ _ l), ?_⟩, fun _ _ _ _ _ r => ⟨r, rfl⟩⟩
    (fun κ s n => by simp only [if_pos (not_not.mp n), and_self]) P0 P0'
    (fun s x n => condLe_of (fun _ _ l => (n l).elim) ?_) (fun s q n => condLe_of (fun _ _ l => (n l).elim) ?_)
    g.A (s₀, []) g.ψ h1 (bud_map Prod.fst (fun _ _ => rfl) (fun _ _ _ => rfl) _ (s₀, []) _ _ _ _ b)
  · refine le_trans (le_of_eq ?_) this
    congr 2
    exact E_congr _ fun κ => quiet_congr _ _ _ (fun s n => by simp only [if_neg n]) _ g.A (s₀, []) g.ψ hq
  · by_cases l : late s.1
    · rw [r (hl _ _ l)]
    · simp only [if_neg l]
  · simp only [if_neg n]
    cases x with
    | inl x => exact hP x
    | inr x => simpa [Pr] using P0
  · simp only [if_neg n]; exact hP' q

omit hl hq in
theorem to_unit (h : (Wd × Wd × Dg × Tag) ⊕ Pt → Val) (a : Rq → Rc) :
    g.A.pr (fun _ => h) (fun _ => a) (fun s e => (tick s.1 e, s.2)) (fun s q _ => (s.1, q :: s.2)) (s₀, []) g.ψ
      = g.A.win (fun _ : Unit => h) (fun _ q => ret (a q, ())) () g.ψ := by
  unfold pr win
  refine val_sim (fun _ : σ × List Rq => ()) (fun _ => True) (fun _ _ => ?_) (fun _ _ _ => ⟨?_, trivial⟩)
      (fun s q _ => ⟨?_, fun _ _ => trivial⟩) (fun _ _ _ => ?_) g.A (s₀, []) g.ψ trivial
  · rfl
  · rfl
  · exact ext_E fun f => by simp
  · rfl

theorem late_hop (h1 : ‖g.ψ‖ = 1) {d T C N : ℕ} (b : g.A.BudFree (fun _ : Unit => True) (fun s _ => s) (fun s _ _ => s) () d T C N) (m : ℕ) (Φ)
    (H : Wd × Wd × Dg × Tag → Val) :
    |g.Vl tick s₀ Ho Φ (fun _ => H)
      - (unif _).E fun κ => g.Vl tick s₀ Ho Φ fun s => if late s.1 then g.Go Ho κ s.2 Φ H else H|
    ≤ 2 * √(d * (T * (m * (Nat.card Wd : ℝ)⁻¹))) + C * (m * (Nat.card Wd : ℝ)⁻¹)
      + g.A.val (fun _ => Sum.elim H Ho) (fun l _ => l) (fun l q => ret (g.att Ho (g.inp q) (Φ (g.ix Ho q)), q :: l))
        (fun _ l => if g.Many m Ho l then 1 else 0) [] g.ψ := by
  refine (abs_sub_le _ ((unif _).E fun κ => g.Vl tick s₀ Ho Φ fun s =>
    if late s.1 ∧ ¬ g.Many m Ho s.2 then g.Go Ho κ s.2 Φ H else H) _).trans (add_le_add ?_ ?_)
  · have := hiddenQ (unif (NS ⊕ NF → Wd)) (fun κ (s : σ × List Rq) => Sum.elim H Ho)
      (fun κ s => Sum.elim (if late s.1 ∧ ¬ g.Many m Ho s.2 then g.Go Ho κ s.2 Φ H else H) Ho)
      (fun _ _ q => g.att Ho (g.inp q) (Φ (g.ix Ho q))) (fun _ _ q => g.att Ho (g.inp q) (Φ (g.ix Ho q)))
      (fun s e => (tick s.1 e, s.2)) (fun s q _ => (s.1, q :: s.2)) (fun _ _ _ => True) (fun _ => True)
      ⟨fun _ _ _ _ _ => ⟨trivial, rfl⟩, fun _ _ _ _ _ _ => ⟨trivial, rfl⟩⟩ (fun _ _ n => (n trivial).elim)
      (P := m * (Nat.card Wd : ℝ)⁻¹) (P' := 0) (by positivity) le_rfl (fun s x _ => condLe_top ?_)
      (fun _ q _ => condLe_top (by simp [Pr])) g.A (s₀, []) g.ψ h1
      (bud_map (fun _ => ()) (fun _ _ => rfl) (fun _ _ _ => rfl) _ (s₀, []) _ _ _ _ b)
    · rw [E_const, mul_zero, add_zero] at this; exact this
    · by_cases c : late s.1 ∧ ¬ g.Many m Ho s.2
      · simp only [if_pos c]
        cases x with
        | inl x => exact g.Go_pr Ho c.2 Φ H x
        | inr x => simp [Pr]
      · simp only [if_neg c]; simp [Pr]
  · refine (abs_E_subS _ _ _).trans (E_le _ fun κ => ?_)
    unfold Vl pr
    refine (until_bad (fun s : σ × List Rq => g.Many m Ho s.2) (fun o _ => ?_)
      (fun s n => ?_) (fun _ _ b => ?_) (fun s q b a ma => ?_)
      (fun _ _ => ?_) g.A _ _).trans (le_of_eq ?_)
    · cases o <;> simp
    · simp only [n, not_false_iff, and_true]
    · exact b
    rotate_left
    · exact Or.inl rfl
    rotate_left
    · rw [← supp_ret ma]
      obtain ⟨d, hd⟩ := b
      exact ⟨d, hd.trans_le (Set.ncard_le_ncard (fun n ⟨q', m', e⟩ => ⟨q', List.mem_cons_of_mem _ m', e⟩)
        (Set.toFinite _))⟩
    · refine (quiet_early hl _ (fun _ => Sum.elim H Ho) (fun s n => by simp only [if_neg n]) _
        (fun l => if g.Many m Ho l then 1 else 0) g.A (s₀, []) g.ψ hq).trans ?_
      refine val_sim (fun s : σ × List Rq => s.2) (fun _ => True) (fun _ _ => ?_) (fun _ _ _ => ⟨?_, trivial⟩)
        (fun s q _ => ⟨?_, fun _ _ => trivial⟩) (fun _ _ _ => ?_) g.A (s₀, []) g.ψ trivial
      · rfl
      · rfl
      · exact ext_E fun f => by simp
      · rfl

theorem late_all (h1 : ‖g.ψ‖ = 1) {d d' T C T' C' N : ℕ} (b' : g.A.BudFree (fun _ : Unit => True) (fun s _ => s) (fun s _ _ => s) () d' T' C' N)
    (b : g.A.BudFree (fun s => ¬ late s) tick (fun s _ _ => s) s₀ d T C N) (m : ℕ) :
    |g.mid - g.real| ≤ 4 * √(d * (T * (Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹)))
      + (2 * C + N) * (Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹)
      + (2 * √(d' * (T' * (m * (Nat.card Wd : ℝ)⁻¹))) + C' * (m * (Nat.card Wd : ℝ)⁻¹))
      + g.chance g.ix (g.Many m) := by
  rw [real_eq]
  unfold mid chance
  simp only [E_unif_prod]
  simp only [E_comm (unif (Wd × Wd × Dg × Tag → Val)) (unif (Pt → Val)),
    E_comm (unif (Wd × Wd × Dg × Tag → Val)) (unif ((NS ⊕ NF) × Wd × Dg → Tag → Val))]
  rw [← E_const (unif (Pt → Val)) (4 * _ + _ + _), ← E_add]
  refine (abs_E_subS _ _ _).trans (E_mono _ fun Ho => ?_)
  simp only [← g.to_unit tick s₀]
  have A := (abs_E_subS (unif _) _ _).trans (E_le _ fun Φ => (abs_E_subS (unif _) _ _).trans (E_le _ fun H =>
    g.early_hop tick s₀ Ho hl hq h1 b Φ H (fun κ _ => Rom.G κ Φ H) (fun κ => Rom.G κ Φ H)
      (fun κ q => g.att Ho (g.inp q) fun t =>
        Rom.G κ Φ H ((g.words κ q).1, (g.words κ q).2, g.dg Ho (g.inp q), t)) (by positivity) (by positivity)
      (Rom.G_call Φ H) fun q => le_trans (Pr_mono _ fun κ _ h e => h (congrArg _ e))
        (g.rom.G_req Φ H q (g.dg Ho (g.inp q)))))
  have Bq := (abs_E_subS (unif _) _ _).trans (E_le _ fun Φ => (abs_E_subS (unif _) _ _).trans (E_le _ fun H =>
    (abs_E_subS (unif _) _ _).trans (E_le _ fun H2 : Wd × Wd × Dg × Tag → Val =>
    g.early_hop tick s₀ Ho hl hq h1 b Φ H (fun κ l => g.Go Ho κ l Φ H)
      (fun κ x => if InS κ x then H2 x else H x) (fun _ q => g.att Ho (g.inp q) (Φ (g.ix Ho q)))
      (P' := 0) (by positivity) le_rfl
      (fun x => le_trans (Pr_mono _ fun κ _ h => by by_contra n; exact h (if_neg n)) (InS_pr x))
      fun q => by simp [Pr])))
  have Cq := (abs_E_subS (unif _) _ _).trans (E_mono _ fun Φ => (abs_E_subS (unif _) _ _).trans (E_mono _ fun H =>
    g.late_hop tick s₀ Ho hl hq h1 b' m Φ H))
  have S := (unif (NS ⊕ NF → Wd)).E_congr fun κ => g.late_step tick s₀ Ho hl hq κ
  simp only [E_comm (unif (NS ⊕ NF → Wd)) (unif ((NS ⊕ NF) × Wd × Dg → Tag → Val)),
    E_comm (unif (NS ⊕ NF → Wd)) (unif (Wd × Wd × Dg × Tag → Val))] at S
  simp only [E_const, E_add, ite_self] at A Bq Cq
  rw [S] at A
  unfold Vl at A Bq Cq
  rw [abs_le] at A Bq Cq ⊢
  constructor <;> linarith [A.1, A.2, Bq.1, Bq.2, Cq.1, Cq.2]
end QRom

namespace QAdv
variable {B Pt Val Rq Rc Out σ : Type} [Fintype B]
def idle (n : ℕ) : Qry B Pt Val := ⟨n, fun _ => [], fun _ => Equiv.refl _, fun _ => Nat.zero_le _, fun _ _ _ _ => rfl⟩

/-- an idle round is put before the step that passes the early budget -/
def mark (T C : ℕ) : QAdv B Pt Val Rq Rc Out → ℕ → ℕ → QAdv B Pt Val Rq Rc Out
  | done o, _, _ => done o
  | call x k, t, c => if c + 1 ≤ C then call x fun y => mark T C (k y) t (c + 1)
      else query (idle (T + 1)) (call x k)
  | req q k, t, c => req q fun r => mark T C (k r) t c
  | query Q k, t, c => if t + Q.s ≤ T then query Q (mark T C k (t + Q.s) c)
      else query (idle (T + 1)) (query Q k)
  | meas n M hM k, t, c => meas n M hM fun i => mark T C (k i) t c

theorem mark_val (T C : ℕ) (rd : σ → Pt → Val) (O : σ → Rq → Law (Rc × σ)) (f) (A : QAdv B Pt Val Rq Rc Out) :
    ∀ t c s ψ, (mark T C A t c).val rd (fun s _ => s) O f s ψ = A.val rd (fun s _ => s) O f s ψ := by
  induction A with
  | done o => intros; rfl
  | call x k ih => intro t c s ψ; simp only [mark]; split_ifs; exact ih _ _ _ _ _; rfl
  | req q k ih => intro t c s ψ; exact E_congr _ fun a => ih _ _ _ _ _
  | query Q k ih => intro t c s ψ; simp only [mark]; split_ifs; exact ih _ _ _ _; rfl
  | meas n M hM k ih => intro t c s ψ; exact sum_congr rfl fun i _ => ih _ _ _ _ _

theorem past (T C : ℕ) (A : QAdv B Pt Val Rq Rc Out) : ∀ t c s d T' C' N, T < t ∨ C < c → A.Early T C t c →
    T < s → A.Quiet (fun s => T < s) (fun s e => s + e.getD 0) s ∧
      A.BudFree (fun s => ¬ T < s) (fun s e => s + e.getD 0) (fun s _ _ => s) s d T' C' N := by
  induction A with
  | done o => intros; exact ⟨trivial, trivial⟩
  | call x k ih =>
    intro t c s d T' C' N h e l
    exact ⟨fun y => (ih y _ _ s d T' C' N (by omega) (e y) l).1, C', by simp [l],
      fun y => (ih y _ _ s d T' C' N (by omega) (e y) l).2⟩
  | req q k ih => intro t c s d T' C' N h e l; have := e.1; have := e.2.1; omega
  | query Q k ih =>
    intro t c s d T' C' N h e l
    have := ih _ _ (s + Q.s) d T' C' N (by omega) e (by omega)
    exact ⟨this.1, d, T', by simp [l], by simp [l], this.2⟩
  | meas n M hM k ih =>
    intro t c s d T' C' N h e l
    exact ⟨fun i => (ih i _ _ s d T' C' N h (e i) l).1, fun i => (ih i _ _ s d T' C' N h (e i) l).2⟩

theorem mark_bud (T C : ℕ) (A : QAdv B Pt Val Rq Rc Out) : ∀ t c d T' C' N, t ≤ T → A.Early T C t c →
    A.Total d T' C' N → (mark T C A t c).Quiet (fun s => T < s) (fun s e => s + e.getD 0) t ∧
    (mark T C A t c).BudFree (fun s => ¬ T < s) (fun s e => s + e.getD 0) (fun s _ _ => s) t d (T - t) (C - c) N ∧
    (mark T C A t c).BudFree (fun _ : Unit => True) (fun s _ => s) (fun s _ _ => s) () d T' C' N := by
  unfold Total
  induction A with
  | done o => intros; exact ⟨trivial, trivial, trivial⟩
  | call x k ih =>
    intro t c d T' C' N le e b
    simp only [mark]; split_ifs with h
    · obtain ⟨c', hc, b⟩ := b
      have i := fun y => ih y t (c + 1) d T' c' N le (e y) (b y)
      exact ⟨fun y => (i y).1, ⟨_, by split_ifs <;> omega, fun y => (i y).2.1⟩, c', hc, fun y => (i y).2.2⟩
    · have i := fun y => past T C (k y) t (c + 1) (t + (T + 1)) d (T - t) (C - c) N (by omega) (e y) (by omega)
      exact ⟨fun y => (i y).1, ⟨d, T - t, by simp [idle], by simp [idle], C - c,
        by rw [if_neg (by simp [idle]; omega)], fun y => (i y).2⟩,
        d, T', by simp [idle], by simp [idle], budFree _ _ _ _ _ _ _ _ _ b⟩
  | req q k ih =>
    intro t c d T' C' N le e ⟨n, hn, b⟩
    have i := fun y => ih y t c d T' C' n le (e.2.2 y) (b y)
    exact ⟨⟨by simpa using le, fun y => (i y).1⟩, ⟨n, by simp only [if_true] at hn; split_ifs <;> omega,
      fun y => (i y).2.1⟩, n, hn, fun y => (i y).2.2⟩
  | query Q k ih =>
    intro t c d T' C' N le e b
    simp only [mark]; split_ifs with h
    · obtain ⟨d', t', hd, ht, b⟩ := b
      have i := ih (t + Q.s) c d' t' C' N h e b
      simp only [if_true] at hd ht
      exact ⟨i.1, ⟨d', _, by split_ifs <;> omega, by split_ifs <;> omega, i.2.1⟩, d', t',
        by split_ifs <;> omega, by split_ifs <;> omega, i.2.2⟩
    · have i := past T C k (t + Q.s) c (t + (T + 1) + Q.s) d (T - t) (C - c) N (by omega) e (by omega)
      exact ⟨i.1, ⟨d, T - t, by simp [idle], by simp [idle], d, T - t,
        by rw [if_neg (by simp [idle]; omega)], by rw [if_neg (by simp [idle]; omega)], i.2⟩,
        d, T', by simp [idle], by simp [idle], budFree _ _ _ _ _ _ _ _ _ b⟩
  | meas n M hM k ih =>
    intro t c d T' C' N le e b
    have i := fun y => ih y t c d T' C' N le (e y) (b y)
    exact ⟨fun y => (i y).1, fun y => (i y).2.1, fun y => (i y).2.2⟩
end QAdv

theorem QRom.late_exact {B Pt Val Rq Rc NS NF Wd In Dg Tag : Type} [Fintype B] [Finite Pt] [Finite Val]
    [Nonempty Val] [Finite NS] [Finite NF] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Tag] [Finite In]
    (g : QRom B Pt Val Rq Rc NS NF Wd In Dg Tag) (h1 : ‖g.ψ‖ = 1) {d T C T' C' N : ℕ}
    (b : g.A.Total d T' C' N) (e : g.A.Early T C 0 0) (m : ℕ) :
    |g.mid - g.real| ≤ 4 * √(d * (T * (Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹)))
      + (2 * C + N) * (Nat.card (NS ⊕ NF) * (Nat.card Wd : ℝ)⁻¹)
      + (2 * √(d * (T' * (m * (Nat.card Wd : ℝ)⁻¹))) + C' * (m * (Nat.card Wd : ℝ)⁻¹))
      + g.chance g.ix (g.Many m) := by
  have x := QAdv.mark_bud T C g.A 0 0 d T' C' N (Nat.zero_le _) e b
  have := QRom.late_all {g with A := QAdv.mark T C g.A 0 0} _ 0 (fun s e l => lt_of_lt_of_le l (Nat.le_add_right _ _))
    x.1 h1 x.2.2 x.2.1 m
  simp only [QRom.mid, QRom.real, QRom.chance, QAdv.win, QAdv.mark_val] at this
  exact this
end MaskedHiding
