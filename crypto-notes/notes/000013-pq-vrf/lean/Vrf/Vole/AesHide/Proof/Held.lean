import Vrf.Vole.AesHide.Proof.Given
import Vrf.Vole.AesHide.Proof.Fill
/-! # On tables that hold the hidden cells, the prover sends the simulated proof -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {P : Params} (ω : Ω P) (s : P.St) (w : Bits P.S.Wit)

@[simp] theorem val_hash (z : Pt P) : val (tab ω) (hash z) = ω.1 z := rfl
@[simp] theorem val_aes256 (k x) : val (tab ω) (aes256 k x) = ω.2.2 k (num x) := rfl
@[simp] theorem val_under (σ a x) : val (tab ω) (under σ a x) = ω.2.1 (ω.2.2 σ (num a)) x := rfl
/-- The seeds that an opening gives, and the simulated proof on tables. -/
def seeds (σ : Dg) (c : P.G.Chal) (o : Open P) : P.G.Leaves Blk :=
  fun i => val (tab ω) (regrowTree (node P σ i) (P.G.n i) (part c i) fun t => o ⟨i, t⟩)
def made (x : Drawn P) (i : Fin (2 ^ 32)) (c : P.G.Chal) : Made P :=
  let σ := ω.1 (.salt s); let v := val (tab ω) ((ops P).look (say s) σ c (seeds ω σ c x.2.1) x.2.2)
  ⟨s, w, σ, i, c, x.1, x.2.1, x.2.2, v, val (tab ω) ((faker P).note σ ((ops P).shown x.2.2 v () i x.2.1))⟩
theorem val_rest (x i c) : val (tab ω) (rest s w x i c) = made ω s w x i c := by
  simp only [rest, val_bind, val_pure, val_allD]; rfl
theorem made_key (x i c j) : (made ω s w x i c).key j = ω.2.2 (ω.1 (.salt s)) (num (addr P j)) := by
  rcases j with p | p | e <;> simp only [made, Made.key, faker, val_bind, val_pure, val_allD, val_all, val_aes256, addr]
theorem made_later (x i c) : let l := (made ω s w x i c).π.later
    l.α = x.2.2.2.2.2.1 ∧ l.a = x.2.2.2.2.2.2.1 ∧ l.c = c ∧ l.ctr = i := by
  obtain ⟨p, o, fix, gb, hd, α, a, pads⟩ := x
  simp only [made, Made.π, Ops.shown, Ops.look, val_bind, val_pure, true_and]; rfl
theorem cells_hold {m : Made P} {k r} : (∀ a ∈ m.cells k r, a.Holds ω) ↔ ω.1 (.coins m.σ m.δ) = k ∧ ω.2.2 m.h = m.plan.1 ∧
    (∀ j, ω.2.2 k (num (caddr P j)) = m.coin r j) ∧ (∀ j, ω.2.1 (m.key j) (m.arg j) = m.ans r j) ∧
    ∀ i, ω.1 (.delta m.h i) = m.plan.2 i := by
  simp only [Made.cells, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, mem_toList, mem_univ,
    forall_const, Cell.Holds, and_assoc]
theorem val_search {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (g) (h : O.C.D) (rv)
    (o : S.Chal → O.T.Open) (hr : ∀ c, val g (rv c) = some (o c)) (a : Fin O.C.counters → Prop) [DecidablePred a] (y : Fin O.C.counters → S.Chal)
    (e : ∀ i, val g (O.C.last h i) = if a i then some (y i) else none) (p : _ → Bool) (hp : ∀ i, p i = true ↔ a i ∧ y i ≠ 0) (l) :
    val g (O.search h rv l) = (l.find? p).map fun i => (i, y i, o (y i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [Ops.search, val_bind, e, List.find?_cons]
    by_cases ha : a i
    · by_cases b : y i = 0
      · rw [if_pos ha, Bool.eq_false_iff.2 fun x => ((hp i).1 x).2 b]; exact (congrArg _ (if_pos b)).trans ih
      · rw [if_pos ha, (hp i).2 ⟨ha, b⟩]
        refine (congrArg _ (if_neg b)).trans ?_
        rw [val_bind, hr]; rfl
    · rw [if_neg ha, Bool.eq_false_iff.2 fun x => ha ((hp i).1 x).1]; exact ih
theorem val_prove {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} (pa : O.Parts) (g) {x w sent σ k h i c o}
    (h1 : val g O.nonce = sent) (h2 : val g (O.salt x.1 sent) = σ) (h3 : val g (O.coins x.1 σ w) = k)
    (h4 : (val g (O.upto x w σ (val g (O.T.grow σ k.1 (w ∘ .inl))) k.2)).1 = h)
    (h5 : val g (O.search h (O.T.reveal σ k.1 (w ∘ .inl)) (List.finRange _)) = some (i, c, o)) :
    val g (O.prove x w) = some ((val g (O.upto x w σ (val g (O.T.grow σ k.1 (w ∘ .inl))) k.2)).2 c sent i o) := by
  rw [pa.1]; simp only [val_bind, val_map, h1, h2, h3, h4, h5, Option.map_some]
theorem find_map {ι β : Type} {l : List ι} {p : ι → Bool} {f : ι → β} {b} (h : (l.find? p).map f = some b) :
    ∃ j, l.find? p = some j ∧ p j = true ∧ f j = b :=
  (Option.map_eq_some_iff.1 h).imp fun _ x => ⟨x.1, List.find?_some x.1, x.2⟩
theorem found_spec {p : Plan P} {i c} (h : (faker P).found p = some (i, c)) : c = p.2 i ∧ c ≠ 0 ∧
    ((List.finRange (2 ^ 32)).find? fun i => decide (low (p.1 (num i.val)) < P.thr ∧ p.2 i ≠ 0)) = some i := by
  simp only [faker] at h
  generalize List.finRange (2 ^ 32) = l at h ⊢
  obtain ⟨j, hj, hp, e⟩ := find_map h
  have e1 : j = i := congrArg Prod.fst e
  have e2 : p.2 j = c := congrArg Prod.snd e
  exact ⟨e1 ▸ e2.symm, e2 ▸ (of_decide_eq_true hp).2, e1 ▸ hj⟩
variable {ω s w}
theorem held' (St : Steps) (ok : P.Ok) (ex : P.G.Exact) (gr : P.R.Graded (P.dm + 1)) (rel : P.R.Holds (say s) w) {x : Drawn P}
    {i : Fin (2 ^ 32)} {c : P.G.Chal} {k r}
    (f : (faker P).found x.1 = some (i, c))
    (h : ∀ a ∈ (made ω s w x i c).cells k (fill (made ω s w x i c).unseen r), a.Holds ω) :
    val (tab ω) ((ops P).prove (say s) w) = some (made ω s w x i c).π ∧
      let σ := ω.1 (.salt s); let k := val (tab ω) ((ops P).coins s σ w)
      (val (tab ω) ((ops P).upto (say s) w σ (val (tab ω) ((ops P).T.grow σ k.1 (w ∘ .inl))) k.2)).1 = (made ω s w x i c).h := by
  set m := made ω s w x i c with hm
  obtain ⟨h1, h2, h3, h4, h5⟩ := (cells_hold ω).1 h
  have sq := squeeze_fill ok m.unseen r
  set r' := fill m.unseen r
  have key := made_key ω s w x i c
  have coins : val (tab ω) ((ops P).coins s m.σ w) = ((leanHidden P.G m.δ c m.o).1, m.unseen.2.1) := by
    simp only [ops, val_bind, val_pure, val_all, val_aes256]
    rw [show val (tab ω) (hash (.coins m.σ (LinearMap.funLeft F2 F2 Sum.inl w))) = k from h1, ← sq]
    exact Prod.ext (funext fun i => h3 (.inl i)) (funext fun j => funext fun y => congrFun (h3 (.inr j)) _)
  obtain ⟨rv, ⟨s₀, hs₀, same⟩, hid⟩ := (St.opens P.G (Fin 128) (Fin P.tl) Empty (Bits (Fin P.c)) (Z P) Dg (V P) P.dm 4 (node P)
      m.δ c).2 (tab ω) m.σ m.o fun p => by
    have := h4 (.inl p)
    rw [key] at this
    simp only [node, val_map, val_under]
    refine (congrArg (· + _) this).trans ?_
    exact (add_assoc _ _ _).trans ((congrArg _ (blk_add_self _)).trans (add_zero _))
  obtain rfl : s₀ = seeds ω m.σ c m.o := by
    simp only [leanTrees, val_map, val_allD, Option.mem_def, Option.some.injEq] at hs₀; exact hs₀.symm
  obtain ⟨e1, e2⟩ := St.explains P.S P.R (Z P) (V P) (ops P) (tab ω) (say s) w m.σ c _ _ m.d (fun _ => 0) ex gr rel (found_spec f).2.1
    same (fun i _ => (hid i).2) (fun i => by
      rw [(hid i).1]
      refine .trans ?_ (congrFun (congrArg Prod.fst sq) i)
      have (b : Fin (blocks P i + 1)) : ω.2.1 (ω.2.2 m.σ (num (leafAt i b.val))) (m.δ + above P.G m.o i (P.G.n i + 1) + idx (part c i)) = r'.2.1 ⟨i, b⟩ :=
        (congrArg (ω.2.1 · _) (key (.inr (.inl ⟨i, b⟩))).symm).trans (h4 (.inr (.inl ⟨i, b⟩)))
      simp only [ops, leaf, val_bind, val_pure, val_all, val_under, squeeze, tape, ← this]; rfl)
    (fun e => by
      refine .trans ?_ (congrFun (congrArg (·.2.2) sq) e)
      have (b : Fin 2) : ω.2.1 (ω.2.2 m.σ (num (labelAt (P.eno e) b))) (m.v.lab e + m.δ) = r'.2.2 (e, b) :=
        (congrArg (ω.2.1 · _) (key (.inr (.inr (e, b)))).symm).trans (h4 (.inr (.inr (e, b))))
      simp only [ops, val_bind, val_pure, val_under, squeeze, ← this]; rfl)
  obtain ⟨o, ho⟩ : ∃ o : P.G.Chal → Open P, ∀ c', val (tab ω) ((ops P).T.reveal m.σ (leanHidden P.G m.δ c m.o).1 m.δ c') = some (o c') :=
    ⟨_, fun c' => by simp only [ops, leanTrees, val_map]; rfl⟩
  have oc : o c = m.o := Option.some.inj ((ho c).symm.trans rv)
  obtain ⟨ec, -, fd⟩ := found_spec f
  have sr := val_search (ops P) (tab ω) m.h _ o ho (fun j => low (x.1.1 (num j.val)) < P.thr) x.1.2 (fun j => by
    refine (val_bind ..).trans ?_
    rw [val_aes256, h2]
    exact (val_ite ..).trans (if_congr .rfl (congrArg some (h5 j)) rfl))
    (fun i : Fin (2 ^ 32) => decide (low (x.1.1 (num i.val)) < P.thr ∧ x.1.2 i ≠ 0)) (fun _ => decide_eq_true_iff) (List.finRange (2 ^ 32))
  have sr' := sr.trans (congrArg (Option.map _) fd)
  replace sr' := sr'.trans (show _ = some (i, c, m.o) by rw [← oc, ec]; rfl)
  refine ⟨(val_prove (St.parts P) (tab ω) (x := say s) (sent := ()) rfl rfl coins e1 sr').trans
    (congrArg (fun f => some (f () i m.o)) e2), ?_⟩
  intro σ k
  rw [show k = _ from coins]; exact e1
theorem held (St : Steps) (ok : P.Ok) (ex : P.G.Exact) (gr : P.R.Graded (P.dm + 1)) (rel : P.R.Holds (say s) w) {x : Drawn P}
    {i : Fin (2 ^ 32)} {c : P.G.Chal} {k r}
    (f : (faker P).found x.1 = some (i, c))
    (h : ∀ a ∈ (made ω s w x i c).cells k (fill (made ω s w x i c).unseen r), a.Holds ω) :
    val (tab ω) ((ops P).prove (say s) w) = some (made ω s w x i c).π := (held' St ok ex gr rel f h).1
end Vrf.Vole.Cipher
