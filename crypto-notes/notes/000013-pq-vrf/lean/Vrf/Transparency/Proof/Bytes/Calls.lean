import Vrf.Transparency.Proof.Bytes.Ok
import Vrf.Vole.Sound.Proof.CallsNodes
import Vrf.Vole.Sound.Proof.Ends
import Vrf.Transparency.Proof.SeedHeap
import Vrf.Vole.Proof.ExplainParts
/-! # The tree is well formed, and the calls of one shape -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Vole.Gadget Vrf.Vole.Shape Vrf.Vole.Sound Rounds Function
open Fintype (card)
variable {cap : ℕ}

def nameOf (t : ℕ) : Σ i, Idx (G.n i) := ⟨.ofNat 11 t, bits Fin.val (t / 11)⟩
theorem heap_eq (p) : heap p = Vrf.Batch.AsconBatch.heap 22528 nameOf p := by
  fun_induction heap p with
  | case1 p h a b => rw [Vrf.Batch.AsconBatch.heap, if_pos h, a, b]
  | case2 p h => rw [Vrf.Batch.AsconBatch.heap, if_neg h]; rfl
theorem index_bits (i : Fin 11) (x : ℕ) : index (bits Fin.val x : Idx (G.n i)) = x % 2048 :=
  numb_bits (n := 11) Fin.val_injective (fun k h => ⟨⟨k, by rw [gn]; exact h⟩, rfl⟩) (fun k => k.2.trans_eq (by rw [gn])) x
open Vrf.Batch.AsconBatch in
theorem formed_of {ι : Type} (n : ℕ) (name : ℕ → ι) (h : 1 < n) (inj : ∀ x < n, ∀ y < n, name x = name y → x = y)
    (onto : ∀ x, ∃ t < n, name t = x) : Tr.Formed (Vrf.Batch.AsconBatch.heap n name 2, Vrf.Batch.AsconBatch.heap n name 3) := by
  have e : (Vrf.Batch.AsconBatch.heap n name 2).leaves ++ (Vrf.Batch.AsconBatch.heap n name 3).leaves =
      (Vrf.Batch.AsconBatch.heap n id 1).leaves.map name := by
    rw [← leaves_heap, Vrf.Batch.AsconBatch.heap.eq_1 _ _ 1, if_pos ⟨one_pos, h⟩]; rfl
  obtain ⟨a, b⟩ := heap_facts n 1 one_pos (by omega)
  refine ⟨?_, fun x => ?_, ?_⟩
  · rw [e]; exact a.map_on fun x hx y hy => inj x ((b x).1 hx).1 y ((b y).1 hy).1
  · obtain ⟨t, ht, rfl⟩ := onto x
    rw [e]
    refine List.mem_map_of_mem ((b _).2 ⟨ht, (n + t).log2, ?_⟩)
    have := @Nat.lt_log2_self (n + t); have := Nat.log2_self_le (n := n + t) (by omega)
    exact Nat.div_eq_of_lt_le (by omega) (by rw [pow_succ] at *; omega)
  · have := (heap_nodes n name 1).1
    rw [Vrf.Batch.AsconBatch.heap.eq_1 _ _ 1, if_pos ⟨one_pos, h⟩] at this
    exact (List.nodup_cons.1 this).2
theorem node_name {t} (h : t < 22528) : leafNode (nameOf t).1 (index (nameOf t).2) = 22528 + t := by
  simp only [nameOf, index_bits, leafNode, Fin.val_ofNat]; omega
theorem formed : Tr.Formed (heap 2, heap 3) := by
  rw [heap_eq, heap_eq]
  refine formed_of _ _ (by omega) (fun x hx y hy e => ?_) fun ⟨i, j⟩ => ?_
  · have := node_name hx; rw [e, node_name hy] at this; omega
  · have := index_lt j; have hi : i.val < 11 := i.2
    refine ⟨11 * index j + i, by omega, ?_⟩
    have e₁ : Fin.ofNat 11 (11 * index j + i) = i := Fin.ext (by simp only [Fin.val_ofNat]; omega)
    have e₂ : (11 * index j + i) / 11 = index j := by omega
    rw [nameOf, e₂]
    exact Sigma.ext e₁ (by generalize Fin.ofNat 11 _ = i' at e₁; subst e₁; rw [bits_index])

/-! ## Calls, for any hashes -/
section Any
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type}
/-- The matrix takes a calls and the weights b calls. -/
structure Fair (O : Ops R Z V) (s : R.St) (a b : ℕ) : Prop where
  grow : ∀ σ a δ, Brief (O.T.grow σ a δ) S.width
  reveal : ∀ σ a δ c, Brief (O.T.reveal σ a δ c) S.width
  decides : ∀ σ a δ c, O.T.reveal σ a δ c = pure none ∨ Leaves (· ≠ none) (O.T.reveal σ a δ c)
  regrow : ∀ σ c o, Brief (O.T.regrow σ c o) S.width
  nonce : O.nonce.Calls (fun _ => true) 0
  salt : ∀ r, Brief (O.salt s r) 0
  coins : ∀ σ w, (O.coins s σ w).Calls (fun _ => true) 1
  leaf : ∀ σ i j s, Brief (O.leaf σ i j s) 1
  hash : ∀ σ c e l, Brief (O.hash σ c e l) 1
  first : ∀ σ f m, Brief (O.C.first s σ f m) 3
  one : ∀ h, Brief (O.C.one h) a
  second : ∀ h a b m, Brief (O.C.second h a b m) 2
  ask : ∀ k h, Brief (O.C.ask k h) 0
  next : ∀ k h m, Brief (O.C.next k h m) 1
  chi : ∀ h, Brief (O.C.chi h) b
  third : ∀ h a b, Brief (O.C.third h a b) 1
  last : ∀ h i, Brief (O.C.last h i) 1
namespace Fair
variable {O : Ops R Z V} {s : R.St} {a b : ℕ} (H : Fair O s a b)
include H
theorem tapes (σ) (c : (i : Fin S.τ) → Idx (S.n i)) (d : Fin S.τ → S.Com) (s : S.Leaves S.Seed) :
    Brief (allD fun x : Σ i, Idx (S.n i) => if x.2 = c x.1 then pure (d x.1, 0, 0) else O.leaf σ x.1 x.2 (s x.1 x.2)) S.width :=
  (Brief.allD fun x => .ite (.pure _ 1) (H.leaf ..)).mono (by rw [card_leaves, mul_one]; rfl)
theorem rounds (k m h l) : Brief (O.C.rounds k m h l) k := by
  induction k generalizing h l with
  | zero => exact .pure _ _
  | succ k ih => exact (H.ask ..).bind_le (fun _ => (H.next ..).bind fun _ => ih ..) (by omega)
theorem replay (σ f q π) : Brief (O.C.replay s σ f q π) (a + b + R.more + 6) :=
  (H.first ..).bind_le (fun _ => (H.one _).bind fun _ => (H.second ..).bind fun _ => (H.rounds ..).bind fun _ =>
    (H.chi _).bind fun _ => H.third ..) (by omega)
theorem recover (σ π) : Brief (O.recover σ π) (2 * S.width + card S.E) := by
  refine (H.regrow ..).bind_le (b := S.width + card S.E) (fun s => ?_) (by omega)
  cases s with
  | none => exact .pure _ _
  | some s => exact (H.tapes ..).bind_le (fun _ => (Brief.all fun _ => H.hash ..).bind fun _ => .pure _ 0) (by omega)
theorem labels (σ π) : Brief (O.labels σ π) (2 * S.width) := by
  refine (H.regrow ..).bind_le (b := S.width) (fun s => ?_) (by omega)
  cases s with
  | none => exact .pure _ _
  | some s => exact (H.tapes ..).bind fun _ => .pure _ 0
theorem verify (π) : Brief (O.verify s π) (2 * S.width + card S.E + (a + b + R.more + 7)) := by
  refine (H.salt ..).bind_le (b := 2 * S.width + card S.E + (a + b + R.more + 7)) (fun σ => (H.recover σ π).bind fun y => ?_) (by omega)
  rcases y with _ | ⟨f, q⟩
  · exact .pure _ _
  · exact (H.replay ..).bind_le (fun _ => (H.last ..).bind fun _ => .pure _ 0) (by omega)
theorem search (h) {rv} (hr : ∀ c, Brief (rv c) S.width) (hd : ∀ c, rv c = pure none ∨ Leaves (· ≠ none) (rv c)) (l) :
    Brief (O.search h rv l) (l.length + S.width) := by
  induction l with
  | nil => exact .pure _ _
  | cons i l ih =>
    refine (H.last h i).bind_le (b := l.length + S.width) (fun c => ?_) (by simp; omega)
    rcases c with _ | c
    · exact ih
    · refine .ite ih ?_
      rcases hd c with e | e
      · rw [e]; exact ih
      · refine ((hr c).bind_leaves (b := 0) e fun o ho => ?_).mono (by omega)
        rcases o with _ | o
        exacts [(ho rfl).elim, .pure _ _]
theorem upto (y w σ e k) : Brief (O.upto (s, y) w σ e k) (S.width + 2 * card S.E + (a + b + R.more + 6)) := by
  obtain ⟨m0, tell⟩ := y
  refine ((Brief.allD fun _ => H.leaf ..).bind fun _ => (Brief.all fun _ => H.hash ..).bind fun _ =>
      (Brief.all fun _ => H.hash ..).bind fun _ => (H.first ..).bind fun _ => (H.one _).bind fun _ =>
      (H.second ..).bind fun _ => (H.rounds ..).bind fun _ => (H.chi _).bind fun _ => (H.third ..).bind fun _ => .pure _ 0).mono ?_
  rw [card_leaves]; unfold Shape.width; omega
theorem noDraw_prove (n : NoDraw O.nonce) (k : ∀ σ w, NoDraw (O.coins s σ w)) (y w) : NoDraw (O.prove (s, y) w) := by
  rw [O.parts.1]
  exact noDraw_bind n fun _ => noDraw_bind (H.salt _).1 fun _ => noDraw_bind (k ..) fun _ => noDraw_bind (H.grow ..).1 fun _ =>
    noDraw_bind (H.upto ..).1 fun _ => noDraw_map _ (H.search _ (H.reveal _ _ _) (H.decides _ _ _) _).1
theorem fake (F : Faker O) (hn : ∀ σ π, (F.note σ π).Calls (fun _ => true) (2 * S.width)) (y) :
    (O.fake F (s, y)).Calls (fun _ => true) (4 * S.width + card S.E + (a + b + R.more + 7)) := by
  obtain ⟨m0, tell⟩ := y
  refine H.nonce.bind_le (b := 0 + (4 * S.width + card S.E + (a + b + R.more + 7)))
    (fun _ => (H.salt ..).2.bind fun σ => .sample_bind fun plan => ?_) (by omega)
  rcases F.found plan with _ | ⟨i, c⟩
  · trivial
  · iterate 7 refine .sample_bind fun _ => ?_
    refine (H.recover ..).2.bind_le (b := 2 * S.width + (a + b + R.more + 7)) (fun y => ?_) (by omega)
    rcases y with _ | ⟨f, q⟩
    · trivial
    · exact (H.first ..).2.bind_le (fun _ => (H.one _).2.bind fun _ => (H.second ..).2.bind fun _ => (H.rounds ..).2.bind
        fun _ => (H.chi _).2.bind fun _ => (H.third ..).2.bind fun _ => (hn ..).bind (b := 0) fun _ => trivial) (by omega)
end Fair
/-- No part but the last calls a point that o marks. -/
structure Avoids (O : Ops R Z V) (s : R.St) (o : Z → Bool) : Prop where
  regrow : ∀ σ c op, (O.T.regrow σ c op).Calls o 0
  leaf : ∀ σ i j s, (O.leaf σ i j s).Calls o 0
  hash : ∀ σ c e l, (O.hash σ c e l).Calls o 0
  first : ∀ σ f m, (O.C.first s σ f m).Calls o 0
  one : ∀ h, (O.C.one h).Calls o 0
  second : ∀ h a b m, (O.C.second h a b m).Calls o 0
  ask : ∀ k h, (O.C.ask k h).Calls o 0
  next : ∀ k h m, (O.C.next k h m).Calls o 0
  chi : ∀ h, (O.C.chi h).Calls o 0
  third : ∀ h a b, (O.C.third h a b).Calls o 0
namespace Avoids
variable {O : Ops R Z V} {s : R.St} {o : Z → Bool} (H : Avoids O s o)
include H
theorem recover (σ π) : (O.recover σ π).Calls o 0 := by
  refine zero_bind (H.regrow ..) fun s => ?_
  rcases s with _ | s
  · trivial
  exact zero_bind (calls_zero_allD fun _ => .ite trivial (H.leaf ..)) fun _ => zero_bind (calls_zero_all fun _ => H.hash ..) fun _ => trivial
theorem rounds (k a h l) : (O.C.rounds k a h l).Calls o 0 := by
  induction k generalizing h l with
  | zero => trivial
  | succ k ih => exact zero_bind (H.ask ..) fun _ => zero_bind (H.next ..) fun _ => ih ..
theorem replay (σ f q π) : (O.C.replay s σ f q π).Calls o 0 :=
  zero_bind (H.first ..) fun _ => zero_bind (H.one _) fun _ => zero_bind (H.second ..) fun _ => zero_bind (H.rounds ..) fun _ =>
    zero_bind (H.chi _) fun _ => H.third ..
end Avoids
end Any

theorem brief_H (n z) : Brief (H (cap := cap) n z) 1 := (Brief.call z).map _
theorem zero_H {o : Pt → Bool} {z} (h : o z = false) (n) : (H (cap := cap) n z).Calls o 0 := (Prog.Calls.call_zero h 0).map
def isLast : Pt → Bool | .last .. => true | _ => false
namespace Item
variable (x : Item cap)
abbrev O := x.F.fresh
abbrev cols : ℕ := card (Fin 4 × Rel.Col (S := x.S) x.L.rel) * 1
abbrev reqs : ℕ := card x.L.rel.NH * 1
/-- The digests of a statement take two calls at most. -/
def Plain : Prop := Brief (x.F.stmt x.s) 2 ∧ ∀ o : Pt → Bool, (∀ a b, o (.circuit a b) = false) → (∀ a, o (.rows a) = false) → (x.F.stmt x.s).Calls o 0
theorem width : x.S.width = 22528 := (by decide : ∑ i : Fin 11, 2 ^ (Crt.depth 11 121 i - 1 + 1) = 22528)
theorem brief_children (σ p s) : Brief (Form.children (cap := cap) σ p s) 1 := (brief_H ..).map _
theorem brief_step (k h m) : Brief (Form.step (cap := cap) (z := x.z) k h m) 1 := .ite (.pure _ _) ((brief_H ..).map _)
variable {x}
theorem Plain.ops (pl : x.Plain) (coins) : Fair (x.F.ops coins) x.s x.cols x.reqs :=
  have hw : (heap 2).nodes.length + ((heap 3).nodes.length + 0) ≤ x.S.width := by
    have := formed.nodes_le; rwa [card_leaves] at this
  { grow σ _ _ := (Tr.brief_grow (brief_children σ) ..).bind_le (fun _ => (Tr.brief_grow (brief_children σ) ..).bind fun _ => .pure _ 0) hw
    reveal σ _ _ _ := .ite (.pure _ _)
      ((Tr.brief_reveal (brief_children σ) ..).bind_le (fun _ => (Tr.brief_reveal (brief_children σ) ..).bind fun _ => .pure _ 0) hw)
    decides _ _ _ _ := by
      dsimp only [wholeTree]; split
      exacts [.inl rfl, .inr (leaves_then fun _ => leaves_then fun _ => Option.some_ne_none _)]
    regrow σ _ _ := by
      refine .ite (.pure _ _) ((Tr.brief_regrow (brief_children σ) ..).bind_le (fun y => ?_) hw)
      rcases y with _ | ⟨x, o⟩
      · exact .pure _ _
      · refine (Tr.brief_regrow (brief_children σ) ..).bind fun y => ?_
        rcases y with _ | ⟨x, o⟩ <;> exact .pure _ _
    nonce := trivial
    salt _ := .pure _ _
    coins _ _ := (brief_children ..).2.map
    leaf _ _ _ _ := (brief_H ..).map _
    hash _ _ _ _ := (brief_H ..).map _
    first _ _ _ := pl.1.bind fun _ => (brief_H ..).map _
    one _ := (Brief.all fun _ => (brief_H ..).map _).map _
    second _ _ _ _ := (brief_H ..).bind fun _ => x.brief_step ..
    ask _ _ := .pure _ _
    next _ _ _ := x.brief_step ..
    chi h := Brief.all (f := fun k : x.L.rel.NH => (Gf.ofWord : ℕ → K) <$> H 128 (.weight h.1 (x.F.con k))) fun _ => (brief_H ..).map _
    third _ _ _ := (brief_H ..).map _
    last _ _ := (brief_H ..).map _ }
theorem Plain.fair (pl : x.Plain) : Fair x.O x.s x.cols x.reqs := { pl.ops 0 with nonce := fun _ => trivial }
theorem Plain.find (pl : x.Plain) (σ a h l) : Brief (x.F.find σ a h l) (l.length + x.S.width) := by
  induction l with
  | nil => exact .pure _ _
  | cons i l ih =>
    refine (brief_H ..).bind_le (b := l.length + x.S.width) (fun v => ?_) (by simp; omega)
    rcases Form.pass i v with _ | y
    · exact ih
    rcases pl.fair.decides σ a 0 y.2 with e | e
    · exact (congrArg (fun p => Brief (p >>= _) _) e).mpr ih
    · refine ((pl.fair.reveal σ a 0 y.2).bind_leaves (b := 0) e fun o ho => ?_).mono (by
        have : (shape x.T x.z).width = x.S.width := rfl
        omega)
      rcases o with _ | o
      exacts [(ho rfl).elim, .pure _ _]
theorem Plain.proveTo (pl : x.Plain) (c coins w) : Brief (x.F.proveTo c coins x.s w)
    (1 + (x.S.width + (x.S.width + 2 * card x.S.E + (x.cols + x.reqs + x.more + 6) + (c + x.S.width)))) :=
  ((brief_children ..).map _).bind fun _ => (pl.fair.grow ..).bind fun _ => (pl.fair.upto ..).bind fun _ =>
    ((pl.find ..).mono (by rw [List.length_range])).map _
theorem zero_regrow {o : Pt → Bool} (h : ∀ σ p s, o (.tree σ p s) = false) (σ c op) : (x.O.T.regrow σ c op).Calls o 0 := by
  have hX : ∀ p s, (Form.children (cap := cap) σ p s).Calls o 0 := fun _ _ => (zero_H (h ..) _).map
  refine .ite trivial ((Tr.none_regrow hX ..).bind (b := 0) fun y => ?_)
  rcases y with _ | ⟨x, l⟩
  · trivial
  · refine (Tr.none_regrow hX ..).bind (b := 0) fun y => ?_
    rcases y with _ | ⟨x, l⟩ <;> trivial
theorem Plain.early (pl : x.Plain) : Avoids x.O x.s isLast :=
  have st (k h m) : (Form.step (cap := cap) (z := x.z) k h m).Calls isLast 0 := .ite trivial (zero_H rfl _).map
  { regrow := zero_regrow fun _ _ _ => rfl
    leaf _ _ _ _ := (zero_H rfl _).map
    hash _ _ _ _ := (zero_H rfl _).map
    first _ _ _ := zero_bind (pl.2 _ (fun _ _ => rfl) fun _ => rfl) fun _ => (zero_H rfl _).map
    one _ := (calls_zero_all fun _ => (zero_H rfl _).map).map
    second _ _ _ _ := zero_bind (zero_H rfl _) fun _ => st ..
    ask _ _ := trivial
    next _ _ _ := st ..
    chi h := calls_zero_all (f := fun k : x.L.rel.NH => (Gf.ofWord : ℕ → K) <$> H 128 (.weight h.1 (x.F.con k))) fun _ => (zero_H rfl _).map
    third _ _ _ := (zero_H rfl _).map }
end Item
end Vrf.Transparency.Bytes
