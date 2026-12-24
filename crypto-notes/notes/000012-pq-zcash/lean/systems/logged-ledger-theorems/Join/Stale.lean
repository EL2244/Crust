import Join.PlainLeafSimulation
/-! The simulator's stops, by a shadow key that is never shown. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger.Prover
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys Prog
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] (P : Prover S) {Gb Out O α : Type} [Fintype Gb] [Fintype α]
/-- The shadow: it runs like the simulator, but draws a query from (ν, qf) before the key, and outputs True if it was asked before. -/
noncomputable def shadow (ν : Law α) (qf : P.Req → (P.Pos → S.Hash) → α → S.Qry) : P.Impl Gb Prop := fun e stop k =>
  P.chals (S.last P.id + 1) 0 fun l => draw (P.sc e l) fun z => draw (Law.pi fun _ : P.Pos => P.sl) fun s =>
    draw (Law.pi fun _ => Law.uniform _) fun u => let lv := fun p => ((P.sv z).2 p).elim (u p) fun c => S.h (P.col (s p) c)
    draw ν fun a => .peek (qf e lv a) fun b => if b then .done True else draw P.kl fun κ =>
      P.loop true (stop (P.root e κ lv)) (fun c => (P.sv z).1 c.length) (fun τ _ => k (P.root e κ lv)
        (τ, lv, fun p => ((P.sv z).2 p).map (·, s p))) (l.map some) (.inl (P.x e)) (.first (P.y e) (P.root e κ lv)) []
/-- The first query under a key. -/
def first (e : P.Req) (lv : P.Pos → S.Hash) (κ : P.Key) : S.Qry := P.qry 0 (.inl (P.x e)) (.first (P.y e) (P.root e κ lv))
def Few (tb : Table S.Qry S.Ans Gb) (n : ℕ) : Prop := ∃ D : Finset S.Qry, #D ≤ n ∧ ∀ q, tb q ≠ none → q ∈ D
variable {P} {fl : S.Ask → Law (Gb × S.Ans)} {K : Table S.Qry S.Ans Gb → Out → ℝ} {tb : Table S.Qry S.Ans Gb} {n : ℕ}
local notation "V" => Prog.val S.oracle fl K
local notation "W" => Prog.val S.oracle fl fun _ (o : Prop) => ind o
theorem Few.mono (h : Few tb n) {m} (le : n ≤ m) : Few tb m := h.imp fun _ x => ⟨x.1.trans le, x.2⟩
theorem Few.put (h : Few tb n) (q a) : Few (Function.update tb q a) (n + 1) := h.elim fun D x =>
  ⟨insert q D, (card_insert_le _ _).trans (Nat.succ_le_succ x.1), fun y m => mem_insert.mpr (or_iff_not_imp_left.mpr fun c =>
    x.2 y (by rwa [Function.update_of_ne c] at m))⟩
theorem Few.hit [Nonempty α] (h : Few tb n) {f : α → S.Qry} (inj : Function.Injective f) :
    (Law.uniform α).P (fun a => tb (f a) ≠ none) ≤ n / Fintype.card α := by
  obtain ⟨D, a, b⟩ := h
  refine (Law.P_mono _ fun x m => ⟨x, mem_preimage.mpr (b _ m), rfl⟩).trans ((Law.P_exists _ (D.preimage f inj.injOn)
    fun y x => x = y).trans ((sum_le_card_nsmul _ _ _ fun y _ => (Law.P_uniform_eq y).le).trans ?_))
  rw [nsmul_eq_mul, mul_one_div]
  gcongr
  exact (card_le_card_of_injOn f (fun _ => mem_preimage.mp) inj.injOn).trans a
theorem W0 (p : Pg S Gb Prop) (tb) : 0 ≤ W p tb := (Law.E_nonneg _ fun _ => ind_nonneg _).trans_eq (val_tree _ _ (fun _ o => ind o) p tb)
theorem E_rel (μ : Law α) {f g : α → ℝ} {x c : ℝ} (h : ∀ a, f a ≤ x * g a + c) : μ.E f ≤ x * μ.E g + c :=
  (μ.E_mono h).trans_eq (by rw [Law.E_add, Law.E_mul, Law.E_const])
theorem ask_rel {q nx nx'} {x c : ℝ} (f : Few tb n) (h : ∀ a tb, Few tb (n + 1) → V (nx a) tb ≤ x * W (nx' a) tb + c) :
    V (.ask q nx) tb ≤ x * W (.ask q nx') tb + c := by
  simp only [Prog.val]
  cases tb q.1
  · exact (add_le_add (mul_le_mul_of_nonneg_left (E_rel _ fun _ => h _ _ (f.put _ _)) (sub_nonneg.mpr (S.oracle.γ1 q)))
      (mul_le_mul_of_nonneg_left (E_rel _ fun _ => h _ _ (f.put _ _)) (S.oracle.γ0 q))).trans_eq (by simp only [Option.elim_none]; ring)
  · exact h _ _ (f.mono (Nat.le_succ _))
theorem EC_rel {x c : ℝ} (m) : ∀ i {k k'}, (∀ l, l.length = m → k l ≤ x * k' l + c) → P.EC m i k ≤ x * P.EC m i k' + c := by
  induction m with
  | zero => exact fun _ _ _ h => h _ rfl
  | succ m ih => exact fun i _ _ h => E_rel _ fun ρ => ih _ fun l e => h _ (congrArg (· + 1) e)
variable {T : ℕ} (K1 : ∀ tb o, K tb o ≤ 1)
include K1
theorem loop_rel {stop stop' msg k k' N} {c : ℝ} (c0 : 0 ≤ c) (NT : N ≤ T) (hk : ∀ τ x tb, Few tb N → V (k τ x) tb ≤ 2 * W (k' τ x) tb + c)
    (l : List S.Chal) : ∀ prev τ x tb n, Few tb n → n + l.length ≤ N → tb (P.qry x.length prev τ) = none →
    V (P.loop true stop msg k (l.map some) prev τ x) tb ≤ 2 * W (P.loop true stop' msg k' (l.map some) prev τ x) tb +
      (c + l.length * (T / Fintype.card S.Link)) := by
  induction l with
  | nil => exact fun _ τ x tb n f le _ => by simpa [loop] using hk τ x tb (f.mono le)
  | cons ρ l ih =>
    intro prev τ x tb n f le h
    have g : ∀ q, S.oracle.γ (q, some ρ) = 1 ∧ S.oracle.law (q, some ρ) = (Law.uniform _).prod (Law.dirac ρ) :=
      fun q => by cases q <;> exact ⟨rfl, rfl⟩
    simp only [List.map_cons, loop, Prog.val, h, Option.isSome_none, Bool.false_eq_true, and_false, if_false, Option.elim_none,
      if_true, g, sub_self, zero_mul, zero_add, one_mul, Law.E_prod, Law.E_dirac]
    rw [List.length_cons] at le
    generalize (if l.map some = [] then τ else τ.next (msg (ρ :: x))) = τ'
    have hit := (f.mono (by omega : n ≤ T)).hit (f := fun lk => P.qry (ρ :: x).length (.inr lk) τ')
      fun _ _ e => Sum.inr.inj (Qry.step.inj e).2.2.1
    refine le_trans (Law.E_mono _ fun lk => ?_) ((Law.E_add _ _ _).trans_le ((add_le_add (E_rel _ (x := 2) (c := c + l.length *
      (T / Fintype.card S.Link)) fun _ => le_rfl) hit).trans_eq (by simp only [List.length_cons]; push_cast; ring)))
    by_cases z : tb (P.qry (ρ :: x).length (.inr lk) τ') = none
    · exact le_add_of_le_of_nonneg (ih _ _ _ _ _ (f.put _ _) (by omega) ((Function.update_of_ne
        (fun e => absurd (Qry.step.inj e).2.1 (Nat.succ_ne_self _)) _ _).trans z)) (ind_nonneg _)
    · rw [ind_pos z]
      exact le_add_of_nonneg_of_le (add_nonneg (mul_nonneg zero_le_two (W0 _ _)) (by positivity)) (val_le _ _ K1 _ _)
/-- The simulator stops at most twice as often as the shadow hits, but for links named before they are drawn. -/
theorem stop_le {fin : Option O → _ → Out} (K0 : ∀ tb o hs, K tb (fin (some o) hs) = 0) (A : P.Adv Gb O) : ∀ hs tb n m, A.Asks m →
    Few tb n → n + m ≤ T → V (A.run fin P.sim hs) tb ≤
      2 * W (A.run (fun _ _ => False) (P.shadow P.kl P.first) hs) tb + m * (T / Fintype.card S.Link) := by
  have u : (0 : ℝ) ≤ T / Fintype.card S.Link := by positivity
  induction A with
  | done o => exact fun _ _ _ _ _ _ _ => (K0 _ _ _).trans_le (add_nonneg (mul_nonneg zero_le_two (W0 _ _)) (by positivity))
  | coin _ μ nx ih => exact fun hs tb n m h f le => E_rel _ fun i => ih i hs tb n m (h i) f le
  | query q nx ih =>
    exact fun hs tb n m h f le => ask_rel f fun a tb f => (ih a hs tb _ _ (h.2 a) f (by have := h.1; omega)).trans
      (by gcongr; exact Nat.sub_le _ _)
  | press e nx ih =>
    intro hs tb n m h f le
    have h1 := h.1
    simp only [Adv.run, sim, shadow, fromView, val_chals, val_draw]
    refine EC_rel _ _ fun l len => E_rel _ fun z => (Law.E_comm _ _ _).trans_le (E_rel _ fun s => (Law.E_comm _ _ _).trans_le
      (E_rel _ fun u => ?_))
    generalize (fun p => ((P.sv z).2 p).elim (u p) fun c => S.h (P.col (s p) c)) = lv
    have key : ∀ (a b : P.Key → ℝ) (c : ℝ), 0 ≤ c → (∀ κ, a κ ≤ 1 ∧ 0 ≤ b κ ∧ (tb (P.first e lv κ) = none → a κ ≤ 2 * b κ + c)) →
        P.kl.E a ≤ 2 * P.kl.E (fun κ => if (tb (P.first e lv κ)).isSome then 1 else P.kl.E b) + c := fun a b c c0 h => by
      let p := fun κ => ind (tb (P.first e lv κ) ≠ none)
      have p1 : P.kl.E p ≤ 1 := Law.E_le _ fun _ => ind_le_one _
      have p0 : 0 ≤ P.kl.E p := Law.E_nonneg _ fun _ => ind_nonneg _
      have a1 : P.kl.E a ≤ 1 := Law.E_le _ fun κ => (h κ).1
      have a2 : P.kl.E a ≤ 2 * P.kl.E b + c + P.kl.E p := (Law.E_mono _ fun κ => by
        by_cases z : tb (P.first e lv κ) = none
        exacts [le_add_of_le_of_nonneg ((h κ).2.2 z) (ind_nonneg _), by simp only [p, ind_pos z]; linarith [h κ]]).trans
        ((Law.E_add _ _ _).trans_le (add_le_add (E_rel _ fun _ => le_rfl) le_rfl))
      rw [show (fun κ => if (tb (P.first e lv κ)).isSome then 1 else P.kl.E b) = fun κ => (1 - P.kl.E b) * p κ + P.kl.E b from
        funext fun κ => by cases z : tb (P.first e lv κ) <;> simp [p, z, ind], Law.E_add, Law.E_mul, Law.E_const]
      nlinarith [mul_le_mul_of_nonneg_left a2 (sub_nonneg.mpr p1), mul_le_mul_of_nonneg_left a1 p0, mul_nonneg p0 c0, mul_nonneg p0 p0]
    refine (key _ _ _ (by positivity) fun κ => ⟨val_le _ _ K1 _ _, W0 _ _, fun new => (loop_rel K1 (stop' := False) (by positivity)
      (by omega : n + (S.last P.id + 1) ≤ T) (fun _ _ tb f => ih _ _ tb _ _ (h.2 _) f (by omega)) l _ _ [] tb n f (by omega) new).trans_eq
      (by rw [len, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel h1])⟩).trans_eq (congrArg (2 * · + _) (Law.E_congr _ fun κ => ?_))
    rw [Prog.val]
    split_ifs
    exacts [(ind_pos trivial).symm, (val_draw _ _ _ _ _ _).symm]
omit K1
/-- A shadow with a uniform digest. -/
theorem shadow_le [Nonempty α] {qf : P.Req → _ → α → S.Qry} (inj : ∀ e lv, Function.Injective (qf e lv)) (A : P.Adv Gb O) :
    ∀ hs tb n m, A.Asks m → Few tb n → n + m ≤ T →
      W (A.run (fun _ _ => False) (P.shadow (Law.uniform α) qf) hs) tb ≤ m * (T / Fintype.card α) := by
  have ask : ∀ {tb n q} {nx : _ → Pg S Gb Prop} {c : ℝ}, Few tb n → (∀ a tb, Few tb (n + 1) → W (nx a) tb ≤ c) → W (.ask q nx) tb ≤ c :=
    fun f h => by simpa using ask_rel (x := 0) (nx' := fun _ => .done True) f fun a tb f => by simpa using h a tb f
  have lp : ∀ msg (k : _ → _ → Pg S Gb Prop) N (c : ℝ), 0 ≤ c → (∀ τ x tb, Few tb N → W (k τ x) tb ≤ c) → ∀ ms prev τ x tb n,
      Few tb n → n + ms.length ≤ N → W (P.loop true False msg k ms prev τ x) tb ≤ c := fun msg k N c c0 hk ms => by
    induction ms with
    | nil => exact fun _ τ x tb n f le => hk τ x tb (f.mono le)
    | cons m ms ih =>
      intro prev τ x tb n f le
      rw [loop, Prog.val]
      cases (tb _).isSome
      swap; · exact (ind_neg not_false).trans_le c0
      refine ask f fun a tb f => ?_
      by_cases g : a.1 = none <;> simp only [g, if_true, if_false]
      exacts [ih _ _ _ _ _ f (by rw [List.length_cons] at le; omega), (ind_neg not_false).trans_le c0]
  induction A with
  | done o => exact fun _ _ _ _ _ _ _ => (ind_neg not_false).trans_le (by positivity)
  | coin _ μ nx ih => exact fun hs tb n m h f le => Law.E_le _ fun i => ih i hs tb n m (h i) f le
  | query q nx ih =>
    exact fun hs tb n m h f le => ask f fun a tb f => (ih a hs tb _ _ (h.2 a) f (by have := h.1; omega)).trans
      (by gcongr; exact Nat.sub_le _ _)
  | press e nx ih =>
    intro hs tb n m h f le
    have h1 := h.1
    simp only [Adv.run, shadow, val_chals, val_draw]
    refine (EC_mono _ _ fun l len => Law.E_le _ fun z => Law.E_le _ fun s => Law.E_le _ fun u => ?_).trans_eq (EC_const _ _ _)
    generalize (fun p => ((P.sv z).2 p).elim (u p) fun c => S.h (P.col (s p) c)) = lv
    refine (E_rel _ (x := 1) (c := (m - 1 : ℕ) * (T / Fintype.card α)) fun a => ?_).trans ((add_le_add ((one_mul _).trans_le
      ((f.mono (by omega : n ≤ T)).hit (inj e lv))) le_rfl).trans_eq (by rw [Nat.cast_pred (by omega)]; ring))
    rw [Prog.val, one_mul]
    split_ifs with c
    · exact le_add_of_le_of_nonneg (ind_mono fun _ => Option.isSome_iff_ne_none.mp c) (by positivity)
    · exact le_add_of_nonneg_of_le (ind_nonneg _) ((val_draw _ _ _ _ _ _).trans_le (Law.E_le _ fun κ => lp _ _ (n + (S.last P.id + 1)) _
        (by positivity) (fun _ _ tb f => (ih _ _ tb _ _ (h.2 _) f (by omega)).trans (by gcongr; omega)) _ _ _ _ _ _ f (by simp [len])))
end LoggedLedger.Prover
