import Concrete.Level
/-! A prover that grinds round after round, as a tree; main lines on which the finders never succeed; an IOP that
opens the witness. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
namespace TapeTheorems.Concrete
section grind
variable {Qry Ans Out : Type} [Fintype Ans]
abbrev Ends (Qry Ans Out : Type) := Σ t : Tree Qry Ans, t.Run → Out

/-- Try the nonces n - 1, …, 0 until g = 0, and stop if none succeeds. -/
def grind (q : ℕ → Qry) (next : ℕ → Ans → Ends Qry Ans Out) (stop : Out) : ℕ → Ends Qry Ans Out
  | 0 => ⟨.leaf, fun _ => stop⟩
  | n + 1 => ⟨.sample (q n) (grind q next stop n).1 fun a => (next n a).1,
      Sum.elim (grind q next stop n).2 fun H => (next n H.1).2 H.2⟩
theorem grind_run (q : ℕ → Qry) (next : ℕ → Ans → Ends Qry Ans Out) (stop : Out) (n : ℕ) : ∀ H : (grind q next stop n).1.Run,
    ((grind q next stop n).2 H = stop ∧ Tree.qlog _ H = [] ∧ Tree.nq _ H ≤ n) ∨ ∃ m x, ∃ H' : (next m x).1.Run,
      (grind q next stop n).2 H = (next m x).2 H' ∧ Tree.qlog _ H = (q m, x) :: Tree.qlog _ H' ∧
      Tree.nq _ H ≤ n + Tree.nq _ H' := by
  induction n with
  | zero => intro H; exact Or.inl ⟨rfl, rfl, le_rfl⟩
  | succ n ih =>
    rintro (H | ⟨a, H⟩)
    · have e : Tree.qlog (grind q next stop (n + 1)).1 (.inl H) = Tree.qlog _ H := List.map_map
      rcases ih H with ⟨h1, h2, h3⟩ | ⟨m, x, H', h1, h2, h3⟩
      · exact Or.inl ⟨h1, e.trans h2, Nat.succ_le_succ h3⟩
      · exact Or.inr ⟨m, x, H', h1, e.trans h2, (Nat.succ_le_succ h3).trans (by omega)⟩
    · exact Or.inr ⟨n, a, H, rfl, congrArg (List.cons _) List.map_map,
        show Tree.nq (next n a).1 H + 1 ≤ n + 1 + Tree.nq (next n a).1 H by omega⟩
theorem grind_mean (O : Oracle Qry Ans) (q : ℕ → Qry) (next : ℕ → Ans → Ends Qry Ans Out) (stop : Out) (f : Out → ℝ)
    (f0 : ∀ o, 0 ≤ f o) {g c : ℝ} (g1 : g ≤ 1) (c0 : 0 ≤ c) (hg : ∀ m, g ≤ O.γ (q m))
    (hc : ∀ m, c ≤ ∑ a, (O.law (q m)).w a * (Tree.law O (next m a).1).E fun H => f ((next m a).2 H)) (n : ℕ) :
    (1 - (1 - g) ^ n) * c ≤ (Tree.law O (grind q next stop n).1).E fun H => f ((grind q next stop n).2 H) := by
  induction n with
  | zero => simpa using Law.E_nonneg _ fun _ => f0 _
  | succ n ih =>
    refine le_trans ?_ (Tree.E_sample O _).ge
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (O.γ1 (q n)))
    have h2 := mul_le_mul_of_nonneg_left (hc n) (O.γ0 (q n))
    have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hg n)) (pow_nonneg (sub_nonneg.mpr g1) n)) c0
    refine le_trans ?_ (add_le_add h1 h2)
    rw [pow_succ]; nlinarith

abbrev Hist (Ans : Type) := ℕ → ℕ × Ans
variable (mk : ℕ → Hist Ans → ℕ → Qry) (cap : ℕ)
/-- r more steps from step k. The output is the step reached and the nonce and answer of each step. -/
def steps : ℕ → ℕ → Hist Ans → Ends Qry Ans (ℕ × Hist Ans)
  | 0, k, a => ⟨.leaf, fun _ => (k, a)⟩
  | r + 1, k, a => grind (mk k a) (fun n x => steps r (k + 1) (Function.update a k (n, x))) (k, a) cap
theorem steps_run (loc : ∀ i a a' n, (∀ j < i, a j = a' j) → mk i a n = mk i a' n) (r : ℕ) :
    ∀ k a (H : (steps mk cap r k a).1.Run), ∃ d ≤ r, ∃ a', (steps mk cap r k a).2 H = (k + d, a') ∧ (∀ j < k, a' j = a j) ∧
      Tree.qlog _ H = (List.range' k d).map (fun i => (mk i a' (a' i).1, (a' i).2)) ∧ Tree.nq _ H ≤ r * cap := by
  induction r with
  | zero => intro k a H; exact ⟨0, le_rfl, a, rfl, fun _ _ => rfl, rfl, by simp [steps, Tree.nq]⟩
  | succ r ih =>
    intro k a H
    rcases grind_run _ _ _ _ H with ⟨h1, h2, h3⟩ | ⟨m, x, H', h1, h2, h3⟩
    · exact ⟨0, Nat.zero_le _, a, h1, fun _ _ => rfl, h2, h3.trans (by nlinarith)⟩
    · obtain ⟨d, hd, a', e1, e2, e3, e4⟩ := ih _ _ H'
      have old : ∀ j < k, a' j = a j := fun j hj => (e2 j (by omega)).trans (Function.update_of_ne hj.ne _ _)
      have new : a' k = (m, x) := (e2 k (by omega)).trans (Function.update_self _ _ _)
      refine ⟨d + 1, by omega, a', h1.trans (e1.trans (by rw [add_assoc, add_comm 1])), old, h2.trans ?_,
        h3.trans (by nlinarith)⟩
      rw [e3, List.range'_succ, List.map_cons, new, loc k a' a m old]
/-- Two runs through one fork point have outputs related by R, given the query there. -/
def Meet (R : Qry → Out → Out → Prop) (c : Ends Qry Ans Out) : Prop :=
  ∀ s H H' x x', (s, x) ∈ c.1.log H → (s, x') ∈ c.1.log H' → R (c.1.qry s) (c.2 H) (c.2 H')
theorem log_cases {q : Qry} {fl : Tree Qry Ans} {fk : Ans → Tree Qry Ans} {s : (Tree.sample q fl fk).Fork} {x}
    {H : (Tree.sample q fl fk).Run} (h : (s, x) ∈ Tree.log _ H) :
    (s = none ∧ ∃ H₀, H = .inr ⟨x, H₀⟩) ∨ (∃ s₀ H₀, s = some (.inl s₀) ∧ H = .inl H₀ ∧ (s₀, x) ∈ fl.log H₀) ∨
      ∃ b s₀ H₀, s = some (.inr ⟨b, s₀⟩) ∧ H = .inr ⟨b, H₀⟩ ∧ (s₀, x) ∈ (fk b).log H₀ := by
  rcases H with H | ⟨b, H⟩
  · obtain ⟨e, he, h⟩ := List.mem_map.mp h
    cases h; exact .inr (.inl ⟨_, _, rfl, rfl, he⟩)
  · rcases List.mem_cons.mp h with h | h
    · cases h; exact .inl ⟨rfl, _, rfl⟩
    · obtain ⟨e, he, h⟩ := List.mem_map.mp h
      cases h; exact .inr (.inr ⟨_, _, _, rfl, rfl, he⟩)
theorem grind_meet {R : Qry → Out → Out → Prop} (q : ℕ → Qry) (next : ℕ → Ans → Ends Qry Ans Out) (stop : Out)
    (top : ∀ m x x' H H', R (q m) ((next m x).2 H) ((next m x').2 H')) (low : ∀ m x, Meet R (next m x)) (n : ℕ) :
    Meet R (grind q next stop n) := by
  induction n with
  | zero => exact fun s => s.elim
  | succ n ih =>
    intro s H H' x x' h h'
    rcases log_cases h with ⟨rfl, H, rfl⟩ | ⟨s, H, rfl, rfl, g⟩ | ⟨b, s, H, rfl, rfl, g⟩ <;>
      rcases log_cases h' with ⟨e, H', rfl⟩ | ⟨s', H', e, rfl, g'⟩ | ⟨b', s', H', e, rfl, g'⟩ <;> cases e
    exacts [top n x x' H H', ih s H H' x x' g g', low n b s H H' x x' g g']
/-- Two runs through one fork point agree on all earlier steps and on the nonce of that step. -/
theorem steps_meet (loc : ∀ i a a' n, (∀ j < i, a j = a' j) → mk i a n = mk i a' n) (K r : ℕ) : ∀ k a, k + r = K →
    Meet (fun q o o' => ∃ m < K, q = mk m o.2 (o.2 m).1 ∧ (o.2 m).1 = (o'.2 m).1 ∧ ∀ j < m, o.2 j = o'.2 j)
      (steps mk cap r k a) := by
  induction r with
  | zero => exact fun _ _ _ s => s.elim
  | succ r ih =>
    intro k a e
    refine grind_meet _ _ _ (fun m x x' H H' => ?_) (fun m x => ih _ _ (by omega)) cap
    obtain ⟨d, -, b, e1, e2, -⟩ := steps_run mk cap loc r _ _ H
    obtain ⟨d', -, b', e1', e2', -⟩ := steps_run mk cap loc r _ _ H'
    have old : ∀ {b : Hist Ans} {x}, (∀ j < k + 1, b j = Function.update a k (m, x) j) → (∀ j < k, a j = b j) ∧ (b k).1 = m :=
      fun h => ⟨fun j hj => ((h j (by omega)).trans (Function.update_of_ne hj.ne _ _)).symm, by
        rw [h k (by omega), Function.update_self]⟩
    rw [e1, e1']
    exact ⟨k, by omega, (loc k a b m (old e2).1).trans (congrArg _ (old e2).2.symm), (old e2).2.trans (old e2').2.symm,
      fun j hj => ((old e2).1 j hj).symm.trans ((old e2').1 j hj)⟩
/-- All steps finish, weighted by F of the last answer. -/
theorem steps_mean (O : Oracle Qry Ans) (F : Ans → ℝ)
    (F0 : ∀ x, 0 ≤ F x) {g c : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (c0 : 0 ≤ c) (hg : ∀ q, g ≤ O.γ q) (hc : ∀ q, c ≤ (O.law q).E F)
    (K r : ℕ) : ∀ k a, k + r = K → (1 - (1 - g) ^ cap) ^ (r + 1) * c ≤ (Tree.law O (steps mk cap (r + 1) k a).1).E fun H =>
      ind (((steps mk cap (r + 1) k a).2 H).1 = K + 1) * F (((steps mk cap (r + 1) k a).2 H).2 K).2 := by
  have p0 : 0 ≤ 1 - (1 - g) ^ cap := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have f0 : ∀ o : ℕ × Hist Ans, 0 ≤ ind (o.1 = K + 1) * F (o.2 K).2 := fun o => mul_nonneg (ind_nonneg _) (F0 _)
  induction r with
  | zero =>
    rintro k a rfl
    rw [zero_add, pow_one]
    refine grind_mean O _ _ _ _ f0 g1 c0 (fun _ => hg _) (fun m => (hc (mk k a m)).trans_eq (sum_congr rfl fun x _ => ?_)) cap
    refine congrArg _ (Eq.trans (Law.E_const _ (F x)).symm (Law.E_congr _ fun _ => ?_))
    simp [steps, ind]
  | succ r ih =>
    intro k a e
    rw [pow_succ', mul_assoc]
    refine grind_mean O _ _ _ _ f0 g1 (by positivity) (fun _ => hg _) (fun m => le_trans ?_ (sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (ih (k + 1) _ (by omega)) (Law.nonneg _ _))) cap
    rw [← sum_mul, Law.total, one_mul]
end grind

theorem skip : ((Law.uniform (Fin (2 ^ 16))).prod (Law.uniform (Fin (2 ^ 100)))).P (fun ρ => ρ.2 = 0) = 1 / 2 ^ 100 := by
  refine (Law.E_prod _ _ _).trans ((Law.E_congr _ fun _ => Law.P_uniform_eq (0 : Fin (2 ^ 100))).trans ?_)
  rw [Law.E_const, Fintype.card_fin]; norm_num
/-- Four rounds and 2^16 columns, each meant to hold the witness. The last challenge opens one column, and the
verifier tests the relation on it, but skips the test with probability 2^-100. -/
noncomputable def clear {Inst Wit : Type} [Inhabited Wit] (R : Inst → Wit → Prop) :
    IOP Inst Unit Wit (Fin (2 ^ 16) × Fin (2 ^ 100)) Wit where
  last := 3
  ℓ := 2 ^ 16
  law _ := (Law.uniform _).prod (Law.uniform _)
  pos ρ := {ρ.1.val}
  pos_ne _ := singleton_nonempty _
  pos_sub ρ := singleton_subset_iff.mpr (mem_range.mpr ρ.1.2)
  V X _ ρ f := ρ.2 = 0 ∨ R X (f ρ.1)
  V_local X c ρ f f' h := by rw [h _ (mem_singleton_self _)]; exact id
  R := R
  ε i := if i = 3 then 1 / 2 ^ 100 else 0
  ε0 i := by split_ifs <;> positivity
  B _ _ _ _ := False
  B_small _ _ c h := (Law.P_false _).le.trans (by split_ifs <;> positivity)
  Dec X _ g := if h : ∃ w, (∃ p, g p = some w) ∧ R X w then h.choose else default
  CK X f c _ _ A _ h := by
    have ex : ∃ w, (∃ p, (if p ∈ A then some (f p) else none) = some w) ∧ R X w := by
      by_contra hn
      refine absurd h (not_lt.mpr ((Law.P_mono _ (B := fun ρ => ρ.2 = 0) fun ρ hρ => hρ.2.resolve_right fun r =>
        hn ⟨_, ⟨_, if_pos (singleton_subset_iff.mp hρ.1)⟩, r⟩).trans ?_))
      rw [if_pos rfl, skip]
    simp only [dif_pos ex]; exact ex.choose_spec.2

variable {S : Sys} (M : MainLine S)
/-- The fork point determines the value and the columns. -/
def Bound : Prop := ∀ s H H' π π', M.At s H π → M.At s H' π' →
  π.val (M.t.qry s).i = π'.val (M.t.qry s).i ∧ ∀ p, (π.opn p).col = (π'.opn p).col
variable {M}
theorem Bound.filter (h : Bound M) (K1 : ∀ id i, 1 ≤ S.K id i) (id : S.Ty) (i : ℕ) (hi : i ≤ (S.iop id).last) (H tp) :
    ¬ M.FWin id i H tp := by
  rintro ⟨π, hπ, rfl, U, hU⟩
  obtain ⟨s, hs, -⟩ := M.node_spec hπ i hi
  obtain ⟨hat, rfl⟩ := M.at_of_node hπ hi hs
  simp only [MainLine.Fil, hs, Option.elim_some] at hU
  obtain ⟨h1, h2⟩ := fail_spec _ _ _ _ _ hU
  have : insert (π.val (M.t.qry s).i) U ⊆ {π.val (M.t.qry s).i} := fun u hu => mem_singleton.mpr <|
    (mem_insert.mp hu).elim id fun hu => by
      obtain ⟨a, -, ha⟩ := h2 u hu
      obtain ⟨π', h', rfl⟩ := M.val_eq.mp ha
      exact (h _ _ _ _ _ h' hat).1
  have c : S.K π.id (M.t.qry s).i + 1 ≤ 1 := le_trans (by convert h1) ((card_le_card this).trans (card_singleton _).le)
  have := K1 π.id (M.t.qry s).i
  omega
/-- Ext finds no collision, and decodes from columns of the proof itself. -/
theorem Bound.ext (h : Bound M) {H tp π} (hπ : π ∈ M.Out H) : M.Ext H tp π = .nothing ∨ ∃ g : ℕ → Option S.Sym,
    (∀ p c, g p = some c → c = (π.opn p).col) ∧ M.Ext H tp π = .wit ((S.iop π.id).Dec (π.x, π.y) (π.c π.last) g) := by
  obtain ⟨s, hs, -⟩ := M.node_spec hπ 0 (Nat.zero_le _)
  obtain ⟨hat, h0⟩ := M.at_of_node hπ (Nat.zero_le _) hs
  have tb : ∀ p l o, M.table s (π.val 0) p l = some o → o.col = (π.opn p).col := fun p l o e => by
    obtain ⟨a, π', h', -, -, rfl⟩ := M.table_src _ _ _ _ e
    exact (h _ _ _ _ _ h' hat).2 p
  simp only [MainLine.Ext, hs, Option.elim_some, MainLine.finish, MainLine.close]
  split_ifs with c1 c2
  · obtain ⟨z, -, e, ne⟩ := c2; exact absurd (tb _ _ _ e) ne
  · refine Or.inr ⟨_, fun p c e => ?_, rfl⟩
    obtain ⟨o, e', rfl⟩ := Option.map_eq_some_iff.mp e
    exact tb _ _ _ e'
  · exact Or.inl rfl
/-- Brk finds nothing if all the calls that it lists lie in a set with no collision. -/
theorem unsolved {t : Tree S.Query S.Ans} {G : Game S t} {L : Ledger S.Hash} (P : Supply G L) (h : Bound G.line)
    {snaps claims ws} (free : NoColl L.h (Ledger.calls snaps claims ws)) (e1 : ∀ H, P.snaps H = snaps) (e2 : ∀ H, P.claims H = claims)
    (dec : ∀ H, ∀ π ∈ G.line.Out H, ∀ g : ℕ → Option S.Sym, (∀ p c, g p = some c → c = (π.opn p).col) →
      (P.wit ((S.iop π.id).Dec (π.x, π.y) (π.c π.last) g)).calls ⊆ ws.flatMap Ledger.SpendWit.calls) (H tp) :
    ¬ P.toBreak.Solved (G.line.ExtBrk P.toBreak H tp) := by
  intro s
  unfold MainLine.ExtBrk at s
  split_ifs at s with c
  · obtain ⟨x, -, π, hπ, e⟩ := c
    rcases h.ext (tp := tp) hπ with h | ⟨g, -, h⟩ <;> cases h.symm.trans e
  obtain ⟨x, e, ne, eq⟩ := s
  have mem := List.mem_product.mp (List.mem_of_find?_eq_some e)
  have sub : ∀ c ∈ Ledger.calls (P.snaps H) (P.claims H) ((P.spends H).filterMap fun π => (G.line.wits H tp π).map P.wit),
      c ∈ Ledger.calls snaps claims ws := by
    intro c hc
    rw [e1 H, e2 H] at hc
    refine (List.mem_append.mp hc).elim (List.mem_append_left _) fun hc => List.mem_append_right _ ?_
    obtain ⟨w, hw, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨π, hπ, hw⟩ := List.mem_filterMap.mp hw
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hw
    unfold MainLine.wits at hz
    split_ifs at hz with o
    rcases h.ext (tp := tp) o with h | ⟨g, hg, h⟩ <;> rw [h] at hz
    · cases hz
    · exact dec H π o g hg (Option.some.inj hz ▸ hc)
  obtain ⟨a, ha, e1⟩ := List.mem_map.mp mem.1
  obtain ⟨b, hb, e2⟩ := List.mem_map.mp mem.2
  exact ne (by rw [← e1, ← e2, free a (sub a ha) b (sub b hb) (by rw [P.h_eq, P.h_eq, e1, e2]; exact eq)])
theorem clear_dec {Inst Wit : Type} [Inhabited Wit] (R : Inst → Wit → Prop) (X c g w) (h : ∀ p c, g p = some c → c = w) :
    (clear R).Dec X c g = w ∨ (clear R).Dec X c g = default := by
  simp only [clear]; split_ifs with ex
  · obtain ⟨p, hp⟩ := ex.choose_spec.1; exact Or.inl (h p _ hp)
  · exact Or.inr rfl
end TapeTheorems.Concrete
