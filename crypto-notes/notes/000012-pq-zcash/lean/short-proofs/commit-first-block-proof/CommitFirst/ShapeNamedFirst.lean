import CommitFirst.EarlyDataTiming
import CommitFirst.LayoutIndependentNaming
/-! Named first with the array a function of the shape and the early data, for all dumps, menus and relations; collisions summed over the log. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open SampledLists SampledLists.Pt SampledLists.BuiltInstances UniformProbability LayoutChecks
attribute [local irreducible] Pr front2 decW check chP B1 B2 Cs T2 parseF lkM final last Lv.init envV w2 back
variable [Fact (cOk = true)]
abbrev Arr (s : Sh) := Pl (Fin s.RD) s.mu s.J → F
/-- the cells of an array under the image's bit table -/
noncomputable def Img.read (m : Img) (u : Arr m.s) : ℕ → TowerField.K := vOf (cnOf m.l) m.lk (celOf fun p z => bit1.e.repr (u p) z)
theorem safeA (s : Sh) : ∃ N : Early E s → Arr s, ∀ (m : Img) (e : s = m.s) (Wit : (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop), m.Ok → (∀ x v, RelF m.b (parseF m.b) (cnOf m.l) v x → Wit x v) →
    HB (1 / 2 ^ m.s.lam) m.s.rounds 0 fun τ => ∀ col, verdict (alg m.s m.b τ.1 col) = 0 → range m.s τ.1 = true → Opd m.s τ col →
      m.Got (fun x v => v = m.read ((e ▸ N : Early E m.s → Arr m.s) (early toE m.s τ)) ∧ Wit x v) τ := by
  by_cases y : s.fit = true ∧ s.Cert; swap
  · exact ⟨fun _ => 0, fun m e _ h _ => (y (e ▸ ⟨(Img.adm h).1.1, h.2.2.2⟩)).elim⟩
  obtain ⟨f, y⟩ := y
  obtain ⟨bad, badE, b1, b2, k⟩ := named_all (envV f) (ax _ _) y (Nat.mul_assoc .. ▸ le_clog s.Cn)
  choose! N k using k
  refine ⟨fun e => N e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2, fun m e Wit h hW => ?_⟩
  subst e
  obtain ⟨⟨-, l⟩, a, g, -⟩ := Img.adm h
  have c : cnOf m.l = 2 * (m.s.mu * m.s.J) := Nat.mul_assoc ..
  have rd : ∀ u, cells (envV f) m.lk u = m.read u := fun u => by rw [cells, (isV f).b1]; rfl
  refine ((walk_N (envV f) toE (fun x => ((ax _ _).fr m.b (cnOf m.l) m.lk x).run) (·.ok) (·.v) (Ws (ax (parseF m.b).d.NI _).nC) Img.stm a (front_fol m.s m.b _ m.lk rfl g)
    fun e x g a got => g → a → got fun u => cells (envV f) m.lk u = m.read (N e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) ∧ Wit x (cells (envV f) m.lk u)).close (Q := id) ?_).mono ?_
  · refine .round (fun y => bad y.2) (fun y => b1 y.2) fun y ω n => ?_
    split; swap; · exact .ret trivial
    refine .round badE b2 fun mE ωE nE => ?_
    split; swap; · exact .ret trivial
    refine .round (fun _ _ => False) (fun _ => (Pr_false fun _ => id).le) fun yE _ _ => (T3.mid_mono (cl := fun g a got => g → a → got fun u => u = N y.2 ω mE ωE yE ∧
      RelF m.b (parseF m.b) (cnOf m.l) (cells (envV f) m.lk u) y.1) (fun _ _ _ mo z u v => mo _ _ (fun _ w => ⟨w.1 ▸ rd _, hW _ _ w.2⟩) (z u v)) ..).holds ?_
    unfold cells; rw [c]
    exact k _ _ _ _ yE ‹_› ‹_› n nE ⟨(m.b, parseF m.b, m.lk, y.1), c ▸ h.2.1, h.2.2.1, l⟩
  rintro τ ⟨_, p, q⟩ col v r O
  have v : ∀ x ∈ alg m.s m.b τ.1 col, x = true := by
    rw [verdict] at v; split at v; exacts [List.all_eq_true.1 ‹_›, by omega]
  obtain ⟨v0, v⟩ := List.forall_mem_cons.1 v
  obtain ⟨⟨o1, o2, o3, o4, o5⟩, u, rfl⟩ := q (ref_ok v).1
  obtain ⟨u1, u2, u3, u4, u5⟩ := u fun _ _ => rfl
  obtain rfl := eq_true (u5 v0); obtain rfl := funext u2; obtain rfl := funext u3; obtain rfl := funext u4; cases u1
  have := back_leaf (front := fun x => ((ax _ _).fr m.b (cnOf m.l) m.lk x).run) (ck := (·.ok)) (val := (·.v)) (W := Ws (ax (parseF m.b).d.NI _).nC) (dX := Img.stm) v f (isV f) r O
    (o := m.out τ.1) trivial rfl fun p u => congrArg (_ * · * _) ((congrFun (hx_eq fun _ => rfl) _).trans (by simp [gt, getElem!_def]; split <;> simp [*]; rfl))
  exact ⟨f, p this.1 this.2⟩
/-- **Named first on bytes, the shape's name.**  N precedes menu, dumps, Wit, G and the program. -/
theorem goodA_rom : ∃ N : ∀ s, Early E s → Arr s, ∀ lane lam (Adm : D4 → Prop) (img : D4 → Img) (Wit : D4 → (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop),
    (∀ c, Adm c → (img c).Ok ∧ (img c).s.lane = lane ∧ lam ≤ (img c).s.lam ∧ ∀ x v, RelF (img c).b (parseF (img c).b) (cnOf (img c).l) v x → Wit c x v) → ∀ (α Q) (B : OP α), B.Dep Q →
    Pr (fun G => ¬ GoodT lane Adm img Wit (fun c e => (img c).read (N _ e)) (B.trace G)) ≤ Q * (1 / 2 ^ lam + (2 * Q + 1) / 2 ^ 256) := by
  choose N hN using safeA
  refine ⟨N, fun lane lam Adm img Wit H α Q B d => (Pr_mono fun G n k => n ⟨fun c R ad o r => ?_, (lg_trace B []).symm ▸ good_strip k.1⟩).trans
    (log_rom2 (by positivity) Adm (fun c => (img c).s) (fun c t col => verdict (alg (img c).s (img c).b t col)) _ (fun c h => have k := H c h; have a := Img.adm k.1
      ⟨k.2.1, a.2.2.2.2, a.2.2.2.1, (hN _ _ rfl _ k.1 k.2.2.2).le (by gcongr; exacts [one_le_two, k.2.2.1])⟩) B d)⟩
  have t := fun β => on_run (α := β) (trace_ok B) (trace_in B (log_in (G := G) B [] nofun).2)
  obtain ⟨a, x, y⟩ := k.2 c R ad (t _ _ o).2 ((t _ _ o).1.symm.trans r)
  have := (t _ (chain _ .ret (msgs (img c).s R) 0 c []) (on_bind _ (by rw [chain_bind]; rw [chkR, Option.elim, check] at o; exact o))).1
  rw [chain_run, chain_run, (H c ad).2.1] at this
  refine ⟨a, by simpa [OP.run, Option.mem_def.1 x] using this, ?_⟩
  rw [show lgOf _ [] = _ from lg_trace B []]; dsimp only; rw [early_strip]
  exact got_strip (y.1 _ y.2.1 y.2.2.1 (opd y.2.2.1 y.2.2.2))
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.goodA_rom
