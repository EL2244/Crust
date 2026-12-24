import Hiding.Code.BodyChecks
import NextBlock.Proofs.LaidRows
import Acceptance.AcceptanceProofs.TreeMachine
/-! What the tests of bodies mean; runs of Derive. -/
open Finset Polynomial
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator
open ReferenceRows LaidStrings
theorem cut_get : ∀ (w : List ℕ) (s : Str) k, k < w.length → (cut w s)[k]! = sl s (w.take k).sum w[k]!
  | _ :: _, _, 0, _ => rfl
  | a :: w, s, k + 1, h => by rw [cut, List.getElem!_cons_succ, cut_get w _ k (Nat.lt_of_succ_lt_succ h), sl, List.drop_drop]; rfl
theorem cut_flat {f : ℕ → Str} {w : ℕ → ℕ} : ∀ l : List ℕ, (∀ k ∈ l, (f k).length = w k) → cut (l.map w) (l.flatMap f) = l.map f ∧ (l.flatMap f).length = (l.map w).sum
  | [], _ => ⟨rfl, rfl⟩
  | a :: l, h => by
    have := cut_flat l fun k m => h k (.tail _ m)
    have e := h a (.head _)
    rw [List.map_cons, List.flatMap_cons, cut, List.take_left' e, List.drop_left' e, this.1, List.length_append, this.2, e]; exact ⟨rfl, rfl⟩
/-- Packed segments are read back. -/
theorem segs_flat {n} {f : ℕ → Str} {w} (h : ∀ k < n, (f k).length = w k) : let s := (List.range n).flatMap f
    sized n w s (segs n w s) ∧ ∀ k < n, (segs n w s)[k]! = f k := by
  have := cut_flat (List.range n) fun k m => h k (List.mem_range.1 m)
  have g : ∀ k < n, (segs n w ((List.range n).flatMap f))[k]! = f k := fun k l => by rw [segs, this.1]; simp [l]
  exact ⟨decide_eq_true ⟨this.2, fun k l => by rw [g k l, h k l]⟩, g⟩
theorem pc_at (T s) : (segs 624 (GP.wid T) s)[2]! = (s.drop 1728).take 112 := by
  rw [segs, List.getElem!_toArray, cut_get _ _ _ (by simp), ← List.map_take, List.take_range, getElem!_pos _ 2 (by simp), List.getElem_map, List.getElem_range]; rfl
theorem Opn.top_of {D pl col path rs} (h : (Opn.of D pl col path rs).ok D pl) {q} (l : q < pl.length) (u : pl[q]! / 2 ^ D < 64) :
    (Opn.of D pl col path rs).top (pl[q]! / 2 ^ D) = upTo (col q) (path q) pl[q]! D := by
  have e : pl[q]! / 2 ^ D = (pl.map (· / 2 ^ D))[q]'(by simpa using l) := by rw [List.getElem_map, getElem!_pos pl q l]
  simp only [Opn.of, tab_get _ u]
  rw [e, if_pos (List.getElem_mem _), (of_decide_eq_true h).2.idxOf_getElem]
namespace GP
variable (b : GP) (x : Stmt) (T : Tables)
theorem alg_iff (w : V) (n3 : T.NP3 ≤ 1024) : b.alg x T w ↔ Alg T (w[·]!) (b.c x 0) (b.o.rt b.pc) (b.ms x) := by
  have e : ∀ n : ℕ, (tab 1664 fun n => (entIx n).elim 0 (kw (b.ms x 5)))[n]! = ent (b.ms x 5) n := fun n => by
    rw [tab_get']; split; rfl; rw [ent, entIx, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  simp only [alg, decide_eq_true_eq, sum_eq, gatesV_eq, e]
  rw [sum_congr (s₁ := range T.NP3) rfl fun j l => congrArg (· * _) (sum_congr rfl fun n m => by
      rw [tab_get _ (mem_range.1 m), Xt_get _ _ ((mem_range.1 l).trans_le n3), one_mul]),
    sum_congr (s₁ := range 112) rfl fun i l => by rw [tab_get _ (mem_range.1 l), sym_rc (u := fun n => (tab 192 (w[T.PRC + ·]!))[n]!) (v := fun n => w[T.PRC + n]!) _ _ fun n m => tab_get _ m]]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
theorem hints_iff (G : GW) : (b.hints x T G).all (·.toNat % 2 ^ 16 = 0) ↔
    ∀ q < 40, ColOk T (fun j => G.w[T.PC + 64 * T.NB * q + j]!) (G.p q) (b.ms x 1) (b.ms x 6) (frame 28 0 (b.o.col q)) := by
  have s : (b.hints x T G).size = 40 := by rw [hints, tab_size]
  have e := fun q => hints_get b x T G (q := q)
  generalize b.hints x T G = h at s e ⊢
  simp only [Array.all_eq_true, decide_eq_true_eq, ColOk]
  exact ⟨fun u q l => by rw [← e q l, getElem!_pos h q (s ▸ l)]; exact u q _, fun u q l => by rw [← getElem!_pos h q l, e q (s ▸ l)]; exact u q (s ▸ l)⟩
end GP
variable {α β : Type} {g : Log}
theorem chain_run {a n} {e : Ans → Q α} : ∀ k i f r c p d o, (chainQ a n e k i f r c p d).run g = (gbGo g a k i f r c p d o).bind fun z => (g z.1).bind (e · |>.run g)
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, _, _, _, _ => by rw [chainQ, gbGo, Q.run, Option.bind_assoc]; exact congrArg _ (funext fun _ => chain_run k ..)
theorem call_run {a ro d n} {e : Ans → Q α} : (callQ a ro d n e).run g = (gb g a (role ro) d).bind fun z => (g z.1).bind (e · |>.run g) := chain_run ..
theorem Q.pg_play : ∀ {t : Q α}, t.Bare → ∀ e : α → Q β, t.pg.play (·.u.elim0) e = t.bind e
  | .done _, _, _ => rfl
  | .ask p _ _, ⟨rfl, h⟩, e => congrArg (Q.ask p none) (funext fun a => pg_play (h a) e)
theorem Q.pg_run (e : α → Q β) : ∀ t : Q α, (t.pg.play (·.u.elim0) e).run g = (t.run g).bind (e · |>.run g)
  | .done _ => rfl
  | .ask p _ k => by simp only [Q.pg, Pg.play, Q.run, Option.bind_assoc, fun a => pg_run e (k a)]
theorem rnd_run (hd stub no d) : ∀ n, ((rndQ hd stub no n).run g).join = (rnds g hd stub no d n).map fun u => (u.1.map (·.ans), u.2.1)
  | 0 => rfl
  | n + 1 => by
    have := rnd_run hd stub no d n
    rw [rndQ, rnds, Q.run_bind]
    rcases e : (rndQ hd stub no n).run g with _ | _ | u <;> cases f : rnds g hd stub no d n <;> rw [e, f] at this <;> cases this <;> try rfl
    simp only [Option.bind_some, Option.elim_some, call_run, show role "q" = rQ from rfl]
    cases gb g 4 rQ _; rfl
    simp only [Option.bind_some]
    cases g _; rfl
    simp only [Option.bind_some, Q.run, Option.join_some]
    split <;> simp
theorem co_run (T x d) : ((coQ T x).run g).join = (rnds g (x.ty ++ (x.nx ++ x.nr)) x.stub (x.g / 8) d 7).bind fun u => T.coins 0 (u.1.map (·.ans)) := by
  have := congrArg (·.bind (T.coins 0 ·.1)) (rnd_run (g := g) (x.ty ++ (x.nx ++ x.nr)) x.stub (x.g / 8) d 7)
  simp only [Option.bind_map] at this
  rw [coQ, Q.run_bind]
  refine Eq.trans ?_ this
  cases Q.run g _ <;> rfl
theorem ac_run (ty) (x : Stmt) : (acT ty x.m x.g x.as).run g = acOf g ty x := by
  simp only [acT, call_run, ac_apx, apx, arnds, Option.bind_some, Option.map_bind, Option.bind_assoc, Option.map_map, Option.bind_map, Function.comp_def, Option.map_eq_bind]
  rfl
end ByteValidator
