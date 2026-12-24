import Proof.DigestReads
import Proof.TextCheck
import Validator.Validator
/-! Where this test passes, a program meets an accepted item at one cipher and key. Step may count that point among its exceptions (Plants/KeyGate.lean). -/
set_option linter.deprecated false
namespace ReadStatement
open List NodeTexts RecursiveVerifier.NodeText
def asks : List Call → Pg Unit | [] => .done () | u :: l => .ask u fun _ => asks l
theorem asks_log (E) : ∀ l, ((asks l).log E l.length).1 = {u | u ∈ l} | [] => by simp [asks, Pg.log] | u :: l => by ext; simp [asks, Pg.log, asks_log E l]
variable (pk : W) (f : Cf) (x : ByteArray) (Y : Fl) (κ : W) (y : Item)
/-- All that acc reads. -/
def readsN : List Call := let g := fun (s : S) (l : List CompiledCircuits.Tm) ρ => logged (·.v ρ) s ++ ((s.z ++ l).flatMap (cs' ρ)).map ofCu
  if NodeTexts.num y 0 = 2 then let t := txt x Y (NodeTexts.num y 1); g t.2 ((t.1.2.flatMap fun k => blk k.j k.y) ++ t.2.c.flatMap (·.2.a)) (en (cf f) (vals y.toArray (16 + 1536 * t.1.2.length))) else
  let t := text x y; let o := outs (NodeTexts.num y 8) (NodeTexts.num y 7) t; if NodeTexts.num y 0 = 0 then g t.2 o (NodeTexts.root Y f κ y t) ++ (NodeTexts.fill Y f κ y t).c.map ofCu else g t.2 o (en (cf f) (vals y.toArray 16))
def reads : List Call := if y.headD 0 < 3 then readsN f x Y κ y else let a := y.toArray; (txI pk (y.headD 0 = 3)).calls (InnerProofs.sig (a.getD · 0))
def witB (fl : List ByteArray) : Bool := ((mkR pk).acc f κ (x :: fl) y).any fun z => z.ds.head?.all fun d => (reads pk f x (dec fl) κ y).any fun u => d ∈ [u.k, u.p, u.q]
variable {pk f x Y κ y}
theorem onN {z} (a : NodeTexts.acc x Y f κ y = some z) : On f {u | u ∈ readsN f x Y κ y} (NodeTexts.acc x Y · κ y = some z) := fun g s => by
  have q : ∀ {l : List Cu}, (∀ u ∈ l.map ofCu, g u = f u) → ∀ u ∈ l, ap5 (cf g) u = ap5 (cf f) u := fun h u m => congrArg (fun y : Blk => (toD y.1, toD y.2)) (h _ (mem_map_of_mem m))
  have p : ∀ {t σ}, proof Y f κ y t (·.v (en (cf f) σ)) = some z → (∀ u ∈ logged (·.v (en (cf f) σ)) t.2 ++ ((t.2.z ++ outs (NodeTexts.num y 8) (NodeTexts.num y 7) t).flatMap (cs' (en (cf f) σ))).map ofCu, g u = f u) → proof Y g κ y t (·.v (en (cf g) σ)) = some z := fun a s =>
    have s := forall_mem_append.1 s; have k := forall_mem_append.1 (v_cs (q s.2)); proof_cg k.2 (fun u m => (k.1 u m).trans (of_decide_eq_true (all_eq_true.1 (Option.ite_none_right_eq_some.1 a).1.2.1 u m))) s.1 a
  replace s : ∀ u ∈ readsN f x Y κ y, g u = f u := fun _ m => s m
  unfold NodeTexts.acc at a ⊢; unfold readsN at s; dsimp only at a s ⊢; generalize text x y = t at *; generalize txt x Y (NodeTexts.num y 1) = T at *; split_ifs at a s ⊢
  · replace s := forall_mem_append.1 s; have k := forall_mem_append.1 (v_cs (q s.2)); have j := forall_mem_append.1 k.2; obtain ⟨b, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 a
    rw [NodeTexts.fold, map_congr_left j.1, logged_cg j.2, said_cg s.1, if_pos ⟨b.1, b.2.1, b.2.2.1, all_eq_true.2 fun u m => decide_eq_true ((k.1 u m).trans (of_decide_eq_true (all_eq_true.1 b.2.2.2.1 u m))), b.2.2.2.2⟩]
  · replace s := forall_mem_append.1 s; have : NodeTexts.fill Y g κ y t = NodeTexts.fill Y f κ y t := by have := q s.2; simp only [NodeTexts.fill, ← Array.foldl_toList] at this ⊢; exact (fill_cg _ _).2 this
    rw [NodeTexts.root, this]; exact p a s.1
  · exact p a s
attribute [local irreducible] dec NodeTexts.acc readsN On txI okA in
theorem on_reads {fl z} (a : (mkR pk).acc f κ (x :: fl) y = some z) : On f {u | u ∈ reads pk f x (dec fl) κ y} ((mkR pk).acc · κ (x :: fl) y = some z) := by
  by_cases h : y.headD 0 < 3 <;> simp only [mkR, reads, accN, accI, headD_cons, tail_cons, h, if_true, if_false] at a ⊢
  · obtain ⟨o, a⟩ := Option.ite_none_right_eq_some.1 a; simp only [o, if_true]; exact onN a
  · exact InnerProofs.on_iff.2 ⟨a, fun u m => show u ∈ InnerProofs.Tx.calls _ _ by simpa using m⟩
/-- The program that names the files at once and then asks these calls ends with the item accepted on its log. -/
theorem wit {E : Ciph} {fl} (h : witB pk (cmp (E ·)) x κ y fl = true) : let l := reads pk (cmp (E ·)) x (dec fl) κ y; let P : Pg (List ByteArray × (W → Pg Unit)) := .done (x :: fl, fun _ => asks l)
    ∃ o ∈ (P.log E l.length).2, ∃ z, Acc (mkR pk) (cmp (E ·)) ((P.log E l.length).1 ∪ ((o.2 κ).log E l.length).1) κ o.1 y z := by
  intro l P; have e : P.log E l.length = (∅, some (x :: fl, fun _ => asks l)) := by cases l.length <;> rfl
  simp only [witB, Option.any_eq_true, Option.all_eq_true, any_eq_true, decide_eq_true_eq] at h; obtain ⟨z, a, d⟩ := h
  rw [e]; refine ⟨_, rfl, z, ?_⟩; rw [Set.empty_union, asks_log]; refine ⟨?_, d⟩
  exact on_reads a
#print axioms wit
end ReadStatement
