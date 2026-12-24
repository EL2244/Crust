import CommitFirst.RandomOracleStep
import CommitFirst.OracleTrace
/-! The good event as a property of the list of asked pairs alone. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F D4)
open UniformProbability LayoutChecks
abbrev Hs := List (In × Out)
variable {α β : Type} (h : Hs)
def Gh (z : In) : Out := (h.lookup z).getD default
/-- the run under h asks points of h only -/
def OP.On : OP α → Prop
  | .ret _ => True
  | .ask z k => z ∈ h.map (·.1) ∧ (k (Gh h z)).On
/-- the log of h (no squeezes, newest first) -/
def lgOf (L : Lg) : Lg := h.foldl (fun L e => if e.1.sq ∨ e.1 ∈ L.map (·.1) then L else (e.1, e.2, default) :: L) L
def strip (L : Lg) : Lg := L.map fun e => (e.1, e.2.1, default)
def Tm.strip : Tm → Tm
  | .leaf => .leaf | .node z c a l r => .node z (c.1, default) a.strip l.strip r.strip
variable {h} {G : In → Out}
theorem lg_trace : ∀ (p : OP α) L, lgOf (p.trace G) (strip L) = strip (p.log G L)
  | .ret _, _ => rfl
  | .ask z k, L => by
    rw [OP.log, ← lg_trace (k (G z)), OP.trace, lgOf, List.foldl_cons, show (strip L).map (·.1) = L.map (·.1) by simp [strip]]
    split <;> rfl
theorem unf_strip : ∀ L d, unf (strip L) d = (unf L d).strip
  | [], _ => rfl
  | e :: L, d => by
    rw [show strip (e :: L) = _ :: strip L from rfl, unf, unf]; simp only [unf_strip L]; split <;> rfl
theorem down_strip (x) : ∀ n t, down x n t.strip = (down x n t).strip
  | 0, _ => by simp [down] | _ + 1, .leaf => rfl
  | n + 1, .node .. => by rw [Tm.strip, down, down, ← down_strip x n]; split <;> rfl
theorem rdc_strip : ∀ n t, rdc n t.strip = rdc n t
  | 0, .leaf | _ + 1, .leaf | 0, .node .. => rfl
  | n + 1, .node .. => by rw [Tm.strip, rdc, rdc, rdc_strip n]
theorem trace_ok : ∀ (p : OP α), ∀ e ∈ p.trace G, e.2 = G e.1
  | .ret _ => nofun
  | .ask _ k => List.forall_mem_cons.2 ⟨rfl, trace_ok (k _)⟩
theorem trace_in {L} : ∀ (p : OP α), p.In G L → ∀ e ∈ p.trace G, e.1.sq ∨ (e.1, cel G e.1) ∈ L
  | .ret _, _ => nofun
  | .ask _ k, i => List.forall_mem_cons.2 ⟨i.1, trace_in (k _) i.2⟩
theorem Gh_eq {z} : ∀ {h : Hs}, (∀ e ∈ h, e.2 = G e.1) → z ∈ h.map (·.1) → Gh h z = G z
  | e :: h, c, m => by
    by_cases y : z = e.1
    · rw [y, ← c e (.head _)]; simp [Gh, List.lookup]
    · rw [← Gh_eq (fun e x => c e (.tail _ x)) ((List.mem_cons.1 m).resolve_left y)]; simp [Gh, List.lookup, beq_false_of_ne y]
theorem on_run {L} (c : ∀ e ∈ h, e.2 = G e.1) (l : ∀ e ∈ h, e.1.sq ∨ (e.1, cel G e.1) ∈ L) : ∀ p : OP α, p.On h → p.run (Gh h) = p.run G ∧ p.In G L
  | .ret _, _ => ⟨rfl, trivial⟩
  | .ask z k, o => by
    have := on_run c l _ o.2
    rw [OP.run, OP.run, OP.In, ← Gh_eq c o.1]
    obtain ⟨e, x, rfl⟩ := List.mem_map.1 o.1
    exact ⟨this.1, l e x, this.2⟩
theorem on_bind {f : α → OP β} : ∀ p : OP α, (p.bind f).On h → p.On h
  | .ret _, _ => trivial
  | .ask _ k, o => ⟨o.1, on_bind (k _) o.2⟩
variable (f : α → OP β)
theorem walk_bind (k) : ∀ l o, (walk k l o).bind f = walk (fun x => (k x).bind f) l o
  | [], _ => rfl | _ :: l, _ => congrArg _ (funext (walk_bind k l))
theorem sqz_bind (st k) : ∀ l a, (sqz st k l a).bind f = sqz st (fun x => (k x).bind f) l a
  | [], _ => rfl | _ :: l, _ => congrArg _ (funext fun _ => sqz_bind st k l _)
theorem chain_bind (lane k) : ∀ l s st a, (chain lane k l s st a).bind f = chain lane (fun x => (k x).bind f) l s st a
  | [], _, _, _ => rfl
  | _ :: l, _, _, _ => by simp only [chain, walk_bind, apply_ite (OP.bind f), sqz_bind, chain_bind lane k l]
variable [Fact (cOk = true)]
theorem got_strip {m : Img} {Wit L R a} (g : m.Got Wit (trOf m.s L R a)) : m.Got Wit (trOf m.s (strip L) R a) := by
  have e : ∀ o d r n i, dTb toE o d r n ((trOf m.s (strip L) R a).2 i) = dTb toE o d r n ((trOf m.s L R a).2 i) := fun o d r n i => by
    have : ∀ j, (trOf m.s (strip L) R a).2 i j = ((trOf m.s L R a).2 i j).strip := fun j => by
      simp only [trOf]; cases (msgs m.s R)[i]?; · rfl
      simp only [Option.elim, nmOf, unf_strip]; split <;> rfl
    simp only [dTb, this, tb, down_strip, rdc_strip]
  refine g.imp fun f g => ?_
  rw [leafT, t1, e, e, e]; exact g
variable (lane : ℕ) (Adm : D4 → Prop) (img : D4 → Img) (Wit : D4 → (ℕ → TowerField.K) → (ℕ → TowerField.K) → Prop)
/-- every record that is accepted inside h has its witness at h's tables -/
def GoodF (h : Hs) : Prop := ∀ c R, Adm c → let V := chkR (img c).s c (img c).b (some R); V.On h → V.run (Gh h) = 0 →
  ∃ a ∈ chP (Gh h) lane (msgs (img c).s R) 0 c, (img c).Got (Wit c) (trOf (img c).s (lgOf h []) R a)
variable {lane Adm img Wit}
theorem goodF_rom {lam Q : ℕ} (H : ∀ c, Adm c → (img c).Ok ∧ (img c).s.lane = lane ∧ lam ≤ (img c).s.lam ∧ ∀ x v, RelF (img c).b (parseF (img c).b) (cnOf (img c).l) v x → Wit c x v)
    (B : OP α) (d : B.Dep Q) : Pr (fun G => ¬ GoodF lane Adm img Wit (B.trace G)) ≤ Q * (1 / 2 ^ lam + 4 * Q / 2 ^ 256) := by
  refine (Pr_mono fun G n k => n fun c R ad o r => ?_).trans (log_step H B d)
  have t := fun β => on_run (α := β) (trace_ok B) (trace_in B (log_in (G := G) B [] nofun).2)
  obtain ⟨a, x, y⟩ := k c R ad (t _ _ o).2 ((t _ _ o).1.symm.trans r)
  have := (t _ (chain _ .ret (msgs (img c).s R) 0 c []) (on_bind _ (by rw [chain_bind]; exact o))).1
  rw [chain_run, chain_run, (H c ad).2.1] at this
  refine ⟨a, ?_, by rw [show lgOf _ [] = _ from lg_trace B []]; exact got_strip y⟩
  simpa [OP.run, Option.mem_def.1 x] using this
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.goodF_rom
