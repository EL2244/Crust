import MaskedHiding.ChainMass
import MaskedHiding.OuterCloseness
import MaskedHiding.FailingTestShare
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {W Ω Msg Val Co Nn Sn Sn' St Wd J A V Z Rc Sp : Type} [LinearOrder Nn]

theorem first_iff {p : Nn → Prop} {ν} : first p = some ν ↔ p ν ∧ ∀ ν' < ν, ¬ p ν' := by
  unfold first
  split_ifs with h
  · have s := h.choose_spec
    refine ⟨fun e => Option.some.inj e ▸ s, fun k => congrArg some ?_⟩
    rcases lt_trichotomy h.choose ν with l | l | l
    exacts [(k.2 _ l s.1).elim, l, (s.2 _ l k.1).elim]
  · exact ⟨fun e => (by cases e), fun k => h ⟨ν, k⟩⟩

theorem E_upd' {X Y : Type} [Finite X] [Finite Y] [Nonempty Y] (x : X) : ∃ u : (X → Y) → Y → X → Y,
    (∀ O y, u O y x = y) ∧ (∀ O y z, z ≠ x → u O y z = O z) ∧
    ∀ F, (unif (X → Y)).E F = (unif Y).E fun y => (unif (X → Y)).E fun O => F (u O y) :=
  ⟨_, by simp, fun _ _ _ h => Function.update_of_ne h _ _, E_upd x⟩

theorem search_line [Finite Nn] [Finite Val] [Nonempty Val] (Q : Val → Prop) (S : Finset Nn) (f : Option Val → ℝ) :
    ((unif (Nn → Val)).E fun l => f ((first fun ν => ν ∈ S ∧ Q (l ν)).map l))
      = (search (unif Val) Q S.card).E f := by
  induction S using Finset.induction_on_min with
  | empty => simp [first, search]
  | insert a S ha ih =>
    have na : a ∉ S := fun m => lt_irrefl _ (ha a m)
    obtain ⟨u, u1, u2, u3⟩ := E_upd' (Y := Val) a
    rw [card_insert_of_notMem na, search, E_bind, u3]
    refine E_congr _ fun y => ?_
    split_ifs with q
    · rw [E_ret, ← E_const (unif (Nn → Val)) (f _)]
      refine E_congr _ fun l => ?_
      rw [first_iff.mpr (show _ ∧ ∀ ν' < a, _ from ⟨⟨mem_insert_self _ _, by rwa [u1]⟩, fun b l m =>
        (mem_insert.mp m.1).elim l.ne fun m => l.not_gt (ha b m)⟩)]
      simp [u1]
    · rw [← ih]
      refine E_congr _ fun l => ?_
      have : (fun ν => ν ∈ insert a S ∧ Q (u l y ν)) = fun ν => ν ∈ S ∧ Q (l ν) := by
        funext ν; by_cases e : ν = a
        · subst e; simp [q, na, u1]
        · simp [e, u2]
      rw [this]
      rcases e : (first fun ν => ν ∈ S ∧ Q (l ν)) with _ | ν
      · rfl
      · have : ν ≠ a := fun k => na (k ▸ (first_iff.mp e).1.1)
        simp [this, u2]

theorem search_map (μ : Law Val) (g : Val → Co) (Q : Co → Prop) (f : Option Co → ℝ) : ∀ n,
    ((search μ (fun y => Q (g y)) n).E fun o => f (o.map g)) = (search (μ.map g) Q n).E f
  | 0 => by simp [search]
  | n + 1 => by
    simp only [search, E_bind, E_map]
    refine E_congr _ fun y => ?_
    split_ifs
    · simp
    · exact search_map μ g Q f n

theorem loop_late {τ An : Type} {F F' : τ → List An → τ × Option An} (ok) : ∀ k t as,
    (∀ t l, as.length ≤ l.length → l.length < as.length + k → F t l = F' t l) → loop F ok k t as = loop F' ok k t as
  | 0, _, _, _ => rfl
  | k + 1, t, as, h => by
    simp only [loop, h t as le_rfl (by omega)]
    congr 1; funext a
    rw [loop_late ok k _ (a :: as) fun t l a b => h t l (by simp at a; omega) (by simp at b; omega)]

variable [AddCommGroup A] [AddCommGroup V] [Fintype Nn]
/-- chance of a stop in the next k steps when answers are independent of law μ -/
def stopP (μ : Law Val) (I : Iop W Ω Msg Val Nn Sn St J A V) : ℕ → List Val → ℝ
  | 0, _ => 0
  | k + 1, cs => (search μ (I.pass cs) #{ν | I.cap cs.length ν}).E fun o =>
      o.elim 1 fun y => if I.go (y :: cs) then stopP μ I k (y :: cs) else 1

theorem loop_stop [Finite Val] [Nonempty Val] [Finite St] [Finite Wd] [Finite Sn]
    (I : Iop W Ω Msg Val Nn Sn St J A V) (num : ∀ i < I.n, ∀ j < I.n, I.num i = I.num j → i = j)
    (p : List (Nn × Val) → St × Wd × Sn) (hp : ∀ as, (p as).2.2 = I.num as.length) : ∀ k as, as.length + k = I.n →
    ((unif (St × Wd × Sn → Nn → Val)).E fun O => if (loop (fun (t : Unit) as => (t, I.search as (O (p as))))
      (fun as => I.go (as.map Prod.snd)) k () as).2.1.length < I.n then 1 else 0)
      = stopP (unif Val) I k (as.map Prod.snd)
  | 0, as, e => by simp [loop, stopP, ← e]
  | k + 1, as, e => by
    obtain ⟨u, u1, u2, u3⟩ := E_upd' (Y := Nn → Val) (p as)
    rw [stopP, ← search_line, u3]
    refine E_congr _ fun l => ?_
    simp only [loop, u1, Iop.search.eq_1 I as, mem_filter, mem_univ, true_and, List.length_map]
    rcases (first fun ν => I.cap as.length ν ∧ I.pass (as.map Prod.snd) (l ν)) with _ | ν
    · simp [show as.length < I.n by omega]
    · simp only [Option.map_some, Option.elim_some, List.map_cons]
      split_ifs
      · rw [← List.map_cons (f := Prod.snd) (a := (ν, l ν)), ← loop_stop I num p hp k _ (by simp; omega)]
        refine E_congr _ fun O => ?_
        rw [loop_late _ k () _ fun t l' a b => ?_]
        rw [u2 _ _ _ fun q => ?_]
        have := num _ (by simp at b; omega) _ (by omega) ((hp l').symm.trans (q ▸ hp as))
        simp at a; omega
      · simp
      · rename_i k; exact (k (show as.length < I.n by omega)).elim

theorem Chunk.stop (c : Chunk Val Co Nn Sn St Sp) (I : Iop W Ω Msg Co Nn Sn' St J A V) (μ : Law Val)
    (hc : ∀ j, ∃ ν, c.cap j ν) : ∀ k cs,
    stopP μ (c.iop I) k cs = stopP (μ.map c.dec) I (c.cnt (cs.length + k) - c.cnt cs.length) (c.coins cs)
  | 0, cs => by simp [stopP]
  | k + 1, cs => by
    have ih := fun y => Chunk.stop c I μ hc k (y :: cs)
    have m := c.cnt_mono (show cs.length + 1 ≤ cs.length + (k + 1) by omega)
    have g : ∀ y, (c.iop I).go (y :: cs) ↔ (c.last cs.length → I.go (c.coins (y :: cs))) := fun y =>
      imp_congr_left ⟨fun f => f _ rfl, fun f i e => Nat.succ.inj e ▸ f⟩
    have a : (c.iop I).cap cs.length = if c.last cs.length then I.cap (c.cnt cs.length) else c.cap cs.length := rfl
    have b : (c.iop I).pass cs = fun y => c.last cs.length → I.pass (c.coins cs) (c.dec y) := rfl
    simp only [List.length_cons, add_assoc, add_comm 1 k] at ih
    rw [c.cnt_succ cs.length] at ih m
    simp only [stopP, ih, g, a, b, coins_cons]
    by_cases l : c.last cs.length
    · simp only [l, if_true, true_imp_iff] at m ⊢
      rw [show c.cnt (cs.length + (k + 1)) - c.cnt cs.length
        = c.cnt (cs.length + (k + 1)) - (c.cnt cs.length + 1) + 1 by omega, stopP, ← search_map, coins_len]
      exact E_congr _ fun o => by cases o <;> rfl
    · obtain ⟨ν, h⟩ := hc cs.length
      obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr
        (⟨ν, by simpa⟩ : (univ.filter (c.cap cs.length)).Nonempty))
      simp [l, e, search]

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra (ZMod 2) K] [Finite K] (P : Leaf F K)
def Leaf.rest : ℕ → ℕ → (ℕ → Ans K) → ℝ
  | 0, _, _ => 0
  | k + 1, i, h => (search (unif ((Fin (P.κ i) → Bool) × Ans K)) (fun x => (x.1 = fun _ => false) ∧ P.Ok i h x.2)
      (P.cap i)).E fun o => o.elim 1 fun x => Leaf.rest k (i + 1) (Function.update h i x.2)
theorem Leaf.run_rest : ∀ k i, ((P.run (i + k)).Pr fun o => o = none) = (P.run i).E fun o => o.elim 1 (P.rest k i)
  | 0, i => E_congr _ fun o => by cases o <;> simp [Leaf.rest]
  | k + 1, i => by
    rw [show i + (k + 1) = i + 1 + k by omega, Leaf.run_rest k, Leaf.run, E_bind]
    refine E_congr _ fun o => ?_
    cases o
    · simp
    · simp only [Option.elim_some, E_map, Leaf.rest]
      exact E_congr _ fun o => by cases o <;> rfl
end MaskedHiding
