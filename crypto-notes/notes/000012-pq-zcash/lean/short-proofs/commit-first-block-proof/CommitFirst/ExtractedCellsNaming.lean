import CommitFirst.GoodEventOnLog
/-! The extracted cells as a function of the asked pairs and the wire; call counts and tags of the check. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open LayoutChecks SampledLists
section
variable [Fact (cOk = true)] (m : Img)
/-- cells that have every property the extractor gets at τ -/
noncomputable def Img.ext (τ : Tr) : ℕ → TowerField.K := Classical.epsilon fun v => ∀ Wit, m.Got Wit τ → Wit (Img.stm τ.1.M[0]!) v
theorem Img.Got.ext {m : Img} {Wit τ} (g : m.Got Wit τ) : Wit (Img.stm τ.1.M[0]!) (m.ext τ) := by
  refine Classical.epsilon_spec (p := fun v => ∀ Wit, m.Got Wit τ → Wit (Img.stm τ.1.M[0]!) v) ?_ Wit g
  obtain ⟨f, g⟩ := g
  obtain ⟨π, e, -⟩ := good_ext (good_ext g)
  refine ⟨cells (envV f) m.lk ((envV f).L1.arr π), fun Wit ⟨_, g⟩ => ?_⟩
  obtain ⟨π', e', w⟩ := good_ext (good_ext g)
  have := e.symm.trans e'
  have h := (envV f).L1.hT
  obtain rfl : π = π' := Prod.ext (congrArg (·.1) this) (funext fun r => mul_left_cancel₀
    ((minpoly.monic (.of_finite _ _)).comp h.1 (by rw [h.deg]; have := h.pos; omega)).ne_zero (congrFun (congrArg (·.2) this) r))
  exact w
/-- the cells named by h, cid and the wire -/
noncomputable def Img.cellsOf (h : Hs) (c : D4) (w : ByteArray) : ℕ → TowerField.K := (((decW m.s c m.b w).run (Gh h)).bind fun R =>
  (chP (Gh h) m.s.lane (msgs m.s R) 0 c).map fun a => m.ext (trOf m.s (lgOf h []) R a)).getD 0
omit m
omit [Fact (cOk = true)] in
theorem on_bind2 {α β h} {f : α → OP β} : ∀ p : OP α, (p.bind f).On h → (f (p.run (Gh h))).On h
  | .ret _, o => o
  | .ask _ k, o => on_bind2 (k _) o.2
attribute [local irreducible] decW check chP parseF
theorem GoodF.wire {Adm img Wit h c w} (g : GoodF (img c).s.lane Adm img Wit h) (a : Adm c) (o : (chkW (img c).s c (img c).b w).On h) (r : (chkW (img c).s c (img c).b w).run (Gh h) = 0) :
    ∃ x, (∀ j < 4, x j = (TerminalVerifier.u64 w (8 * j)).toBitVec) ∧ Wit c x ((img c).cellsOf h c w) := by
  replace o := on_bind2 _ o
  rw [chkW, run_bind] at r
  rcases e : Option.filter _ _ with _ | R <;> rw [e] at o r; · cases r
  obtain ⟨p, q⟩ := Option.mem_filter_iff.1 e
  obtain ⟨b, x, y⟩ := g c R a o r
  refine ⟨_, fun j l => ?_, by rw [Img.cellsOf, p, Option.bind_some, x]; exact y.ext⟩
  have q := of_decide_eq_true q
  rw [Img.stm, show (trOf _ _ R b).1.M[0]! = pad R.M[0]! (4 + 4 * (img c).s.mt) by simp [trOf, msgs, Sh.rounds]]
  simp only [d4, TerminalVerifier.D4.rd, TerminalVerifier.D4.mk.injEq] at q
  rw [show (pad R.M[0]! _)[j]! = (pad R.M[0]! 4)[j]! by simp (disch := omega) [pad]]
  interval_cases j; exacts [congrArg _ q.1, congrArg _ q.2.1, congrArg _ q.2.2.1, congrArg _ q.2.2.2]
end
theorem _root_.CommitFirst.RelF.stm {b B Cn v x y} (h : RelF b B Cn v x) (e : ∀ j < 4, x j = y j) : RelF b B Cn v y := ⟨h.1, h.2, h.3, h.4, fun i l => e i l ▸ h.5 i l⟩
/-! every program has a bound on its calls; the check of a record asks points of the slice only, at most calls s of them -/
variable {β : Type}
theorem OP.Dep.le : ∀ {p : OP β} {n k}, p.Dep n → n ≤ k → p.Dep k
  | .ret _, _, _, _, _ => trivial
  | .ask .., _, _, h, e => ⟨by have := h.1; omega, fun c => (h.2 c).le (by omega)⟩
theorem dep_ex : ∀ p : OP β, ∃ n, p.Dep n
  | .ret _ => ⟨0, trivial⟩
  | .ask _ k => by
    choose n h using fun c => dep_ex (k c)
    exact ⟨Finset.univ.sup n + 1, by omega, fun c => (h c).le (Finset.le_sup (f := n) (Finset.mem_univ c))⟩
def slT (t : UInt64) : Prop := t.toNat / 2 ^ 54 = 4 ∧ t.toNat / 2 ^ 44 % 16 ∉ [0, 7, 8, 10]
/-- at most n calls, all with tag 4 and no set-up kind -/
def OP.Sl : OP β → ℕ → Prop
  | .ret _, _ => True
  | .ask z k, n => (0 < n ∧ slT z.t) ∧ ∀ c, (k c).Sl (n - 1)
theorem OP.Sl.dep : ∀ {p : OP β} {n}, p.Sl n → p.Dep n
  | .ret _, _, _ => trivial
  | .ask .., _, h => ⟨h.1.1, fun c => (h.2 c).dep⟩
theorem tg_sl {a k j i u} (h : k % 16 ∉ [0, 7, 8, 10]) : slT (tg a k j i u) := by rw [slT, tg_nat]; exact ⟨by omega, by convert h using 2; omega⟩
theorem walk_sl {k : Out → OP β} {n} (h : ∀ o, (k o).Sl n) : ∀ l o, (∀ b ∈ l, slT b.1) → (walk k l o).Sl (n + l.length)
  | [], _, _ => h _
  | b :: l, _, t => ⟨⟨Nat.succ_pos _, t b (.head _)⟩, fun _ => walk_sl h l _ fun b x => t b (.tail _ x)⟩
theorem sqz_sl {st} {k : _ → OP β} {n} (h : ∀ o, (k o).Sl n) : ∀ l a, (∀ b ∈ l, slT b) → (sqz st k l a).Sl (n + l.length)
  | [], _, _ => h _
  | b :: l, _, t => ⟨⟨Nat.succ_pos _, t b (.head _)⟩, fun _ => sqz_sl h l _ fun b x => t b (.tail _ x)⟩
theorem climb_sl {lane id x} {k : _ → OP β} {n} (h : ∀ o, (k o).Sl n) : ∀ l j a, (climb lane k id x l j a).Sl (n + l.length)
  | [], _, _ => h _
  | _ :: l, _, _ => ⟨⟨Nat.succ_pos _, tg_sl (by decide)⟩, fun _ => climb_sl h l _ _⟩
theorem opens_sl {lane} (f : Bool → β) : ∀ l, (opens lane (fun b => .ret (f b)) l).Sl (l.map fun o => o.path.length + max 1 ((o.w + 3) / 8)).sum
  | [] => trivial
  | o :: l => by
    have := walk_sl (fun a : Out => climb_sl (lane := lane) (id := o.id) (x := o.x) (k := fun a => if a = o.top then opens lane (fun b => .ret (f b)) l else .ret (f false))
      (fun a => by split; exacts [opens_sl f l, trivial]) o.path 0 a.d) (colB lane o.id o.x o.w o.col) ⟨d4 (pad o.col 4) 0, {}⟩ (by simp only [colB, List.forall_mem_map]; exact fun _ _ => tg_sl (by split <;> decide))
    exact Eq.mp (congrArg _ (by simp [colB]; omega)) this
theorem chain_sl {lane} {k : _ → OP β} {n} (h : ∀ o, (k o).Sl n) (h0 : ∀ j, (k none).Sl j) : ∀ l s st a, (∀ x ∈ l, x.1.sk % 16 ∉ [0, 7, 8, 10]) → (chain lane k l s st a).Sl (n + (l.map fun x => 2 + 3 * ((x.1.n + 9) / 10) + 2 * x.1.k).sum)
  | [], _, _, _, _ => h _
  | x :: l, s, st, a, u => by
    rw [chain]
    refine Eq.mp (congrArg _ ?_) (walk_sl (n := n + (l.map fun x => 2 + 3 * ((x.1.n + 9) / 10) + 2 * x.1.k).sum + (x.1.tags lane (s + x.1.k)).length) (fun o => ?_) _ _
      (by simp only [Rs.blks, List.forall_mem_map]; exact fun _ _ => tg_sl (by decide)))
    swap
    · split; exacts [sqz_sl (fun _ => chain_sl h h0 l _ _ _ fun y v => u y (.tail _ v)) _ _ (by simp only [Rs.tags, List.forall_mem_map, Rs.tag]; intro _ _; split; exacts [tg_sl (by decide), tg_sl (u x (.head _))]), h0 _]
    · simp [Rs.tags, Rs.blks]; omega
def Sh.calls (s : Sh) : ℕ := let c := fun d r => d + max 1 ((lanes r + 3) / 8)
  s.q * c s.d s.RD + s.q2 * c s.d2 s.rE + s.q2 * c s.d2 s.rL + (s.rounds.map fun r => 2 + 3 * ((r.n + 9) / 10) + 2 * r.k).sum
theorem check_sl (s : Sh) (c f R) : (check s c f R).Sl s.calls := by
  rw [check, Sh.calls, ← msgs_fst s R, List.map_map]
  refine chain_sl (fun o => ?_) (fun _ => by trivial) _ _ _ _ fun x y => (by simp [Sh.rounds, or_imp, forall_and] : ∀ r ∈ s.rounds, r.sk % 16 ∉ [0, 7, 8, 10]) _ (msgs_fst s R ▸ List.mem_map_of_mem y)
  cases o; · trivial
  dsimp only; split; swap; · trivial
  convert opens_sl _ _ using 1; simp [ops, dz, Function.comp_def, Nat.add_assoc]
theorem OP.Sl.le : ∀ {p : OP β} {n k}, p.Sl n → n ≤ k → p.Sl k
  | .ret _, _, _, _, _ => trivial
  | .ask .., _, _, h, e => ⟨⟨by have := h.1.1; omega, h.1.2⟩, fun c => (h.2 c).le (by omega)⟩
theorem clip_sl {f : _ → OP β} {k} (h : ∀ a, (f a).Sl k) : ∀ n p, ((clip n p).bind f).Sl (k + n)
  | _, .ret _ => by rw [clip]; exact (h _).le (by omega)
  | 0, .ask .. => h _
  | n + 1, .ask .. => by rw [clip]; split; exacts [⟨⟨by omega, ‹_›⟩, fun _ => clip_sl h n _⟩, (h _).le (by omega)]
theorem chkW_sl (s : Sh) (c b w) : (chkW s c b w).Sl (s.calls + 2 ^ 20) := by
  rw [chkW, decW]; refine clip_sl (fun R => ?_) _ _
  cases Option.filter _ R; exacts [trivial, by rw [chkR, Option.elim]; exact check_sl s c _ _]
theorem OP.Sl.trace {G} : ∀ {p : OP β} {n}, p.Sl n → ∀ e ∈ p.trace G, slT e.1.t
  | .ret _, _, _ => nofun
  | .ask .., _, h => List.forall_mem_cons.2 ⟨h.1.2, (h.2 _).trace⟩
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.GoodF.wire
#print axioms CommitFirst.ByteVerifier.chkW_sl
