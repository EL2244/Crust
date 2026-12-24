import Join.SealClosing
import PayingToy.TableProgramLogic
/-! The seal's completeness as a program with a chance and a count of calls: one word a round, counters for fresh nonces. -/
open Finset Module Classical Polynomial
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems Seal BlockRowFolds PolyMultLevels PolyMultLevels.Iop Wp
section
variable {O O' Bk Wd X A An Lb Lab Str : Type} {N : ℕ∞}
theorem Closes.pre {good} (p : Iop ℕ (List Bk) O) : ∀ {Us b}, Closes N good p Us b → ∃ o Us', good o Us' ∧ Us <+: Us' := by
  induction p with
  | done o => exact fun h => ⟨o, _, h.2, List.prefix_rfl⟩
  | send _ _ ih => exact fun ⟨m, h⟩ => ih m h
  | coin _ _ _ ih => exact fun h => ih h.1.1.some (h.2 _)
  | commit _ ih => exact fun ⟨_, _, _, h⟩ => (ih h).imp fun _ => .imp fun _ => .imp_right (List.prefix_append _ _).trans
  | read _ _ _ ih => exact fun ⟨_, _, _, h⟩ => ih _ h
/-- At most n coins on any path. -/
def Rnds : Iop ℕ (List Bk) O → ℕ → Prop
  | .done _, _ => True
  | .send _ k, n => ∀ m, Rnds (k m) n
  | @Iop.coin _ _ _ _ _ _ k, n => 0 < n ∧ ∀ c, Rnds (k c) (n - 1)
  | .commit k, n => Rnds k n
  | .read _ _ k, n => ∀ c, Rnds (k c) n
theorem Like.rnds {lam} {p p' : Iop ℕ (List Bk) O} (h : Like p p') : ∀ bs, IGr lam p bs → Rnds p' bs.length := by
  induction h with
  | done => exact fun _ _ => trivial
  | send _ ih => exact fun bs g m => ih m bs (g m)
  | coin _ ih => rintro _ ⟨b, bs, rfl, -, g⟩; exact ⟨Nat.succ_pos _, fun c => ih c bs (g c)⟩
  | commit _ ih => exact ih
  | read _ ih => exact fun bs g c => ih c bs (g c)
variable [Fintype A] (ν : Law A) (N) in
/-- Fair, with words in lists and a coin at chance 2^-(b+1). -/
def Fast (b : ℕ) : (π : Iop ℕ (List Bk) O) → π.Format (X × List (List Wd)) A → List Wd → Prop
  | .done _, _, _ => True
  | .send _ k, f, pre => ∀ m, ∃ ws, (∀ s, pre ++ ws <+: s.2.flatten → f.1 s = some m) ∧ Fast b (k m) (f.2 m) (pre ++ ws)
  | @Iop.coin _ _ _ _ C _ k, f, _ => (Nonempty C ∧ Fintype.card C ≤ N → 1 / 2 ^ (b + 1) ≤ ν.P (f.1 · ≠ none)) ∧ ∀ c, Fast b (k c) (f.2 c) []
  | .commit k, f, pre => Fast b k f pre
  | .read _ _ k, f, pre => ∀ c, Fast b (k c) (f c) pre
theorem exists_fast [Fintype A] [Fintype An] [Nonempty An] {ν : Law A} {u : A → An} (hu : ∀ E, ν.P (fun a => E (u a)) = Pr E)
    (π : Iop ℕ (List Bk) O) : ∀ (_ : Msgs π ↪ Wd) bs pre, ∃ f : π.Format (X × List (List Wd)) A,
      Grinds ν π f bs ∧ ∀ b n : ℕ, (∀ i ∈ bs, i ≤ b) → 2 ^ (b + 1) * n ≤ Fintype.card An → Fast n ν b π f pre := by
  induction π with
  | done => exact fun _ _ _ => ⟨(), trivial, fun _ _ _ _ => trivial⟩
  | commit _ ih => exact ih
  | read _ _ _ ih =>
    intro ι bs pre
    choose f a b using fun c => ih c ((Function.Embedding.sigmaMk c).trans ι) bs pre
    exact ⟨f, a, fun i n g h c => b c i n g h⟩
  | send _ _ ih =>
    intro ι bs pre
    choose f a b using fun m => ih m (((Function.Embedding.sigmaMk m).trans .inr).trans ι) bs (pre ++ [ι (.inl m)])
    refine ⟨(fun s => s.2.flatten[pre.length]?.bind (Function.partialInv (ι ∘ .inl)), f), a, fun i n g h m => ⟨_, ?_, b m i n g h⟩⟩
    rintro ⟨_, _⟩ ⟨t, e⟩
    exact (congrArg (Option.bind · _) (by rw [← e]; simp : _ = some (ι (.inl m)))).trans
      (Function.partialInv_left (ι.injective.comp Sum.inl_injective) m)
  | coin _ C _ ih =>
    intro ι bs pre
    choose f a b using fun c => ih c ((Function.Embedding.sigmaMk c).trans ι) bs.tail []
    obtain ⟨g, hg⟩ := exists_coin (Ans := An) C (bs.headD 0)
    refine ⟨(g ∘ u, f), fun c => ⟨(hu (g · = some c)).trans_le (hg c).2, a c⟩, fun i n q h => ⟨fun ⟨ne, le⟩ => ?_, fun c => b c i n
      (fun j m => q j (List.mem_of_mem_tail m)) h⟩⟩
    have s : bs.headD 0 ≤ i := by cases bs; exacts [Nat.zero_le _, q _ (.head _)]
    have e : ν.P (fun a => (g ∘ u) a ≠ none) = ∑ c, ν.P fun a => g (u a) = some c := by
      rw [Law.P, show (fun c => ν.P fun a => g (u a) = some c) = fun c => ν.E fun a => ind (g (u a) = some c) from rfl, ← Law.E_sum]
      refine Law.E_congr _ fun a => ?_
      rw [Function.comp_apply]
      cases g (u a) <;> simp [ind]
    refine le_trans ?_ (e.symm ▸ sum_le_sum fun c _ => (hg c).1.trans (hu (g · = some c)).ge)
    have c0 : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
    have a0 : (0 : ℝ) < Fintype.card An := by exact_mod_cast Fintype.card_pos
    have l1 : (2 : ℝ) ^ (i + 1) * Fintype.card C ≤ Fintype.card An := by
      exact_mod_cast (Nat.mul_le_mul_left _ (Nat.cast_le.1 le)).trans h
    have l2 : (1 : ℝ) / 2 ^ i ≤ 1 / 2 ^ bs.headD 0 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two s)
    have l3 : (Fintype.card C : ℝ) * (1 / Fintype.card An) ≤ 1 / 2 ^ (i + 1) := by
      rw [mul_one_div, div_le_div_iff₀ a0 (by positivity)]; linarith
    rw [sum_const, card_univ, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ c0.ne']
    have : (1 : ℝ) / 2 ^ i = 1 / 2 ^ (i + 1) + 1 / 2 ^ (i + 1) := by rw [pow_succ]; field_simp; norm_num
    linarith
theorem step_mono {op op' : Lab → ℕ → List Bk → Prop} (h : ∀ k x c, op k x c → op' k x c) {s : Str} {rt} {a : A} {p} (π : Iop ℕ (List Bk) O) :
    ∀ {f rs}, Step op s rt a p π f rs → Step op' s rt a p π f rs := by
  induction π with
  | done => exact id
  | send _ _ ih => exact fun ⟨m, x, y⟩ => ⟨m, x, ih m y⟩
  | coin => exact id
  | commit _ ih => exact ih
  | read _ _ _ ih => exact fun ⟨l, c, x, y, z⟩ => ⟨l, c, x, h _ _ _ y, ih c z⟩
variable [Fintype A]
section
variable {V : Wires A ℕ (List Bk) Str} {tr tb : V.Tab} {S} (e : Ext S tr tb)
include e
theorem Wires.gr_le (w k) (h : V.gr tr w k) (_ : True) : V.gr tb w k ∧ ∀ k' ∈ V.flds w, True := ⟨h.imp fun _ x => ⟨e.1 _ _ x.1, x.2⟩, fun _ _ => trivial⟩
theorem Wires.op_le (k x c) : V.Opens (V.gr tr) k x c → V.Opens (V.gr tb) k x c := V.reachO _ _ (fun _ => True) (V.gr_le e) _ _ _ trivial
theorem Wires.Chain.grow {π : Iop ℕ (List Bk) O} {f l p} (h : V.Chain π f tr (V.Opens (V.gr tr)) l p) : V.Chain π f tb (V.Opens (V.gr tb)) l p := by
  induction h with
  | init => exact .init
  | step _ a b c ih => exact ih.step (V.reachS _ _ (fun _ => True) (V.gr_le e) _ _ _ _ (fun _ _ => trivial) a).1 (e.1 _ _ b) (step_mono (V.op_le e) _ c)
end
def Sq.Quiet (w : Sq Lb Wd Bk Lab) : Prop := ∀ i b st d n, w ≠ .round i b st d n
variable [Fintype Lab] {tm : X → Tm3 Lb} {it : Function.Injective tm} {ν : Law A} {lab : A → Lab} {unif}
theorem Sq.column (z : Lab) (c : List Bk) : let V := Sq.wires Wd Bk it ν lab unif
    c ≠ [] → ∀ tr : V.Tab, Wp.Reach (fun _ => ν) Sq.Quiet tr c.length 0 fun tb => ∃ k, ∀ q, V.Opens (V.gr tb) k q c := by
  intro V
  induction c using List.reverseRecOn with
  | nil => exact fun n => absurd rfl n
  | append_singleton c b ih =>
    intro _ tr
    by_cases e : c = []
    · subst e
      exact Wp.Reach.ask (.col 0 0 0 true z b) nofun le_rfl fun tb a _ y => .here ⟨_, fun _ => .first ⟨a, y, rfl⟩⟩
    · exact ((ih e tr).bind (fun _ => id) le_rfl fun tb _ ⟨k, x⟩ => Wp.Reach.ask (.col 0 0 0 false k b) nofun le_rfl fun tb' a u y =>
        .here ⟨_, fun q => .next ⟨a, y, rfl⟩ (V.op_le u _ _ _ (x q))⟩).le (by simp) (by simp)
theorem Sq.grown (z : Lab) {U : ℕ → List Bk} {L} (ne : ∀ q, U q ≠ [] ∧ (U q).length ≤ L) (h) : let V := Sq.wires Wd Bk it ν lab unif
    ∀ i (tr : V.Tab), Wp.Reach (fun _ => ν) Sq.Quiet tr (2 ^ h * (L + 1) - 1) 0 fun tb => ∃ k, ∀ q, q / 2 ^ h = i → V.Opens (V.gr tb) k q (U q) := by
  intro V
  induction h with
  | zero =>
    exact fun i tr => (Sq.column z _ (ne i).1 tr).mono (fun _ => id) (by simpa using (ne i).2) le_rfl fun _ _ ⟨k, x⟩ => ⟨k, fun q e => by
      obtain rfl : q = i := by simpa using e
      exact x q⟩
  | succ h ih =>
    intro i tr
    refine ((ih (2 * i) tr).bind (fun _ => id) (by simp) fun t1 _ ⟨l, a⟩ => (ih (2 * i + 1) t1).bind (fun _ => id) le_rfl fun t2 u ⟨r, b⟩ =>
      Wp.Reach.ask (.node 0 (h + 1) 0 z l r) nofun le_rfl fun t3 x v y => .here ⟨_, fun q e => .node ⟨x, y, rfl⟩ ?_⟩).le ?_ (by simp)
    · have : 0 < 2 ^ h * (L + 1) := by positivity
      rw [pow_succ, Nat.mul_right_comm]; omega
    · rw [pow_succ, ← Nat.div_div_eq_div_mul] at e
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases c : q / 2 ^ h % 2 = 1
      · rw [decide_eq_true c]; exact V.op_le v _ _ _ (b q (by omega))
      · rw [decide_eq_false c]; exact V.op_le v _ _ _ (V.op_le u _ _ _ (a q (by omega)))
end
section
variable {O Bk Wd X A Lb Lab : Type} {N : ℕ∞} [Fintype A] [Fintype Lab] {tm : X → Tm3 Lb} {it : Function.Injective tm} {ν : Law A} {lab : A → Lab} {unif}
  {π0 : Iop ℕ (List Bk) O} {f0} {good : O → List (ℕ → List Bk) → Prop} {L b j : ℕ} (bd : ∀ o Us, good o Us → ∀ U ∈ Us, ∀ q, (U q).length ≤ L)
  {Tc : ℕ} (hc : 2 ^ 32 * (L + 1) - 1 ≤ Tc)
include bd hc
theorem Closes.reach (π : Iop ℕ (List Bk) O) : let V := Sq.wires (List Wd) Bk it ν lab unif; let op := fun tb => V.Opens (V.gr tb)
    ∀ f Us rs pre (r : Option Lab) l p st x n (tr : V.Tab), Closes N good π Us r.isSome → Fast N ν b π f pre → Rnds π n →
    List.Forall₂ (fun k U => ∀ q < 2 ^ 32, op tr k q (U q)) rs Us → V.Chain π0 f0 tr (op tr) l p → Sq.Back tm (V.gr tr) st l [] (x, []) →
    (∀ i < n, ∀ g st d m, tr (.round i g st d m) = none) →
    (∀ tb, Ext (fun _ => True) tr tb → ∀ s, s.1 = x → pre <+: s.2.flatten →
      (∀ a p' rt, (∀ k ∈ r, rt = k) → Step (op tb) s rt a p' π f rs → Step (op tb) s rt a p' p.1 p.2.1 p.2.2) ∧
      (r = none → ∀ o, Ends (op tb) s rs o π f → Ends (op tb) s p.2.2 o p.1 p.2.1)) →
    Wp.Reach (fun _ => ν) (fun _ => True) tr (n * (Tc + 1 + 2 ^ (b + 1 + j)) + bif r.isSome then 0 else Tc) (n / 2 ^ j)
      fun tb => ∃ o rs Us, V.Holds π0 f0 tb o rs ∧ good o Us := by
  intro V op
  induction π with
  | done o => exact fun _ _ _ pre r _ _ _ x _ tr w _ _ _ c _ _ k => (Wp.Reach.here ⟨o, _, _, ⟨_, _, (x, [pre]), c,
      (k _ (.refl _) _ rfl (by simp)).2 (by simpa using w.1) o rfl, rfl⟩, w.2⟩).le (Nat.zero_le _) (by positivity)
  | send _ _ ih =>
    rintro f Us rs pre r l p st x n tr ⟨m, w⟩ y rn t c bk fr k
    obtain ⟨ws, u, y⟩ := y m
    exact ih m _ _ _ _ _ _ _ _ _ _ _ w y (rn m) t c bk fr fun tb g s e v => (k tb g s e ((List.prefix_append _ _).trans v)).imp
      (fun k a p' rt e z => k a p' rt e ⟨m, u s v, z⟩) fun k e o z => k e o ⟨m, u s v, z⟩
  | commit _ ih =>
    rintro f Us rs pre (_ | r) l p st x n tr ⟨ng, U, ne, w⟩ y rn t c bk fr k <;> cases ng
    obtain ⟨o, Us', g1, g2⟩ := w.pre
    refine (((Sq.grown (it := it) (lab := lab) (unif := unif) st (fun q => ⟨ne q, bd _ _ g1 U (g2.subset (by simp)) q⟩) 32 0 tr).le hc le_rfl).bind (fun _ _ => trivial)
      (by positivity) fun tb g ⟨rt, o⟩ => ih _ _ _ _ (some rt) _ _ _ _ _ tb w y rn (List.rel_append (t.imp fun _ _ z q h => V.op_le g _ _ _ (z q h))
        (.cons (fun q h => o q (Nat.div_eq_of_lt h)) .nil)) (c.grow g) (bk.reach (t := fun _ => True) (V.gr_le g) trivial).1
        (fun i h _ _ _ _ => (g.2 _ fun z => z _ _ _ _ _ rfl).trans (fr i h _ _ _ _)) fun tb' g' s e v =>
      ⟨fun a p' _ h z => (k tb' ((g.mono fun _ _ => trivial).trans g') s e v).1 a p' _ nofun (h rt rfl ▸ z), nofun⟩).le (Nat.add_comm _ _).le (zero_add _).le
  | read i q _ ih =>
    rintro f Us rs pre r l p st x n tr ⟨lt, U, e, w⟩ y rn t c bk fr k
    obtain ⟨jl, rfl⟩ := List.getElem?_eq_some_iff.1 e
    have jr := t.length_eq ▸ jl
    have o := t.get jr jl q lt
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ w (y _) (rn _) t c bk fr fun tb g s e v => (k tb g s e v).imp
      (fun k a p' rt e z => k a p' rt e ⟨_, _, List.getElem?_eq_getElem jr, V.op_le g _ _ _ o, z⟩)
      fun k e o' z => k e o' ⟨_, _, List.getElem?_eq_getElem jr, V.op_le g _ _ _ o, z⟩
  | coin _ _ nx ih =>
    rintro f Us rs pre r l p st x (_ | n) tr w y rn t c bk fr k
    · exact absurd rn.1 (lt_irrefl _)
    have s1 : Wp.Reach (fun _ => ν) Sq.Quiet tr 1 0 fun tb => ∃ st, Sq.Back tm (V.gr tb) st l r.toList (x, []) := by
      cases r with
      | none => exact (Wp.Reach.here ⟨_, bk⟩).le zero_le_one le_rfl
      | some rt =>
        exact Wp.Reach.ask (.root 0 st rt 0) nofun le_rfl fun tb a g z => Wp.Reach.here ⟨_, .root ⟨a, z, rfl⟩ (bk.reach (t := fun _ => True) (V.gr_le g) trivial).1⟩
    refine (s1.bind (fun _ _ => trivial) (by positivity) fun t1 g1 ⟨st, bk⟩ => (Wp.Reach.grind (b + 1) j (Sq.round n 0 st pre) (fun _ a => f.1 a ≠ none)
      (fun _ _ _ _ e => (Sq.round.inj e).2.2.2.2) (fun _ _ => (g1.2 _ fun z => z _ _ _ _ _ rfl).trans (fr n n.lt_succ_self _ _ _ _))
      fun _ _ => y.1 w.1).bind (fun _ _ => trivial) (by positivity : (0 : ℝ) ≤ n / 2 ^ j) fun t2 g2 ⟨m, _, a, z, e⟩ => ?_).le
      (n := 1 + (2 ^ (b + 1 + j) + (n * (Tc + 1 + 2 ^ (b + 1 + j)) + Tc))) (by rw [Nat.succ_mul]; omega)
      (by push_cast; rw [add_div]; linarith)
    obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 e
    have g : Ext (fun _ => True) tr t2 := (g1.mono fun _ _ => trivial).trans (g2.mono fun _ _ => trivial)
    refine ih d _ _ _ _ none _ ⟨nx d, f.2 d, rs⟩ _ none n t2 (w.2 d) (y.2 d) (rn.2 d) (t.imp fun _ _ z q h => V.op_le g _ _ _ (z q h))
      ((c.grow g).step (.mk (bk.reach (t := fun _ => True) (V.gr_le g2) trivial).1) z ((k t2 g _ rfl (by simp)).1 _ _ _
      (by rintro _ rfl; rfl) ⟨d, e, rfl⟩)) (.rnd ⟨_, z, rfl⟩) (fun i h _ _ _ _ => (g2.2 _ ?_).trans ((g1.2 _ fun z => z _ _ _ _ _ rfl).trans
        (fr i (by omega) _ _ _ _))) fun _ _ _ _ _ => ⟨fun _ _ _ _ => id, fun _ _ => id⟩
    rintro ⟨_, -, e⟩
    exact h.ne (Sq.round.inj e).1
end
end LoggedLedger
