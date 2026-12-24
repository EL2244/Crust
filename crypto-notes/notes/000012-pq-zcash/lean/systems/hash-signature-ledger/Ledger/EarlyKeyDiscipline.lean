import Ledger.DatabaseRules
import PrunedLedger.PairedRelease
/-! Early adversaries keep the key discipline -/
namespace PrunedLedger
open Hide KeyedHops Classical
variable {U : Nat} {P : Params} {S : Scheme Nat} {rs : List Nat} {ω : K Tag Nat → Nat}
  {G G1 G0 G' G1' G0' : Entry U T → Prop} {L : List (T × Nat)} {σ : SFixed}
local notation "ET" => envT (U := U) S rs
local notation "tt" => tm P (envT (U := U) S rs)
def OkFixed (Z : SFixed → Prop) (ω : K Tag Nat → Nat) (L : List (T × Nat)) {α} (m : M α)
    (post : α → List (T × Nat) → Prop) : Prop :=
  ∀ k σ, Z σ → L ⊆ σ.L → (∀ a σ', Z σ' → σ.L ⊆ σ'.L → post a σ'.L → σ'.DB ω (k a)) → σ.DB ω (m k)
local notation "OK" => OkFixed (ZFixed P S rs ω G G1 G0) ω
local notation "US" => Us P S rs G G1 G0
abbrev tru {α} : α → List (T × Nat) → Prop := fun _ _ => True
section
variable {Z : SFixed → Prop} {α β : Type}
theorem OkFixed.pure {a : α} {p} (h : ∀ L', L ⊆ L' → p a L') : OkFixed Z ω L (pure a) p :=
  fun _ σ z s g => g a σ z (fun _ a => a) (h _ s)
theorem OkFixed.bind {m : M α} {f : α → M β} {p q} (h : OkFixed Z ω L m p)
    (g : ∀ a L', L ⊆ L' → p a L' → OkFixed Z ω L' (f a) q) : OkFixed Z ω L (m >>= f) q := fun k σ z s c =>
  h (fun a => f a k) σ z s fun a σ' z' s' w => g a _ (fun _ x => s' (s x)) w k σ' z' (fun _ a => a)
    fun b σ2 z2 s2 => c b σ2 z2 fun _ x => s2 (s' x)
theorem OkFixed.mono {m : M α} {p L'} (h : OkFixed Z ω L m p) (s : L ⊆ L') : OkFixed Z ω L' m p :=
  fun k σ z t => h k σ z fun _ x => t (s x)
theorem OkFixed.weak {m : M α} {p} (h : OkFixed Z ω L m p) : OkFixed Z ω L m tru :=
  fun k σ z t c => h k σ z t fun a σ' z s _ => c a σ' z s trivial
theorem OkFixed.seq {m : M α} {f : α → M β} {p q} (h : OkFixed Z ω L m p) (g : ∀ a, OkFixed Z ω L (f a) q) :
    OkFixed Z ω L (m >>= f) q := h.bind fun a _ s _ => (g a).mono s
theorem OkFixed.each {f : α → M β} {p : α → List (T × Nat) → Prop} (mo : ∀ a L L', L ⊆ L' → p a L → p a L') :
    ∀ l : List α, (∀ a ∈ l, OkFixed Z ω L (f a) fun _ => p a) → OkFixed Z ω L (each f l) fun _ L => ∀ a ∈ l, p a L
  | [], _ => .pure fun _ _ => nofun
  | a :: l, h => (h a (.head _)).bind fun _ _ s1 p1 => ((OkFixed.each mo l fun b m => h b (.tail _ m)).mono s1).bind
      fun _ _ s2 p2 => .pure fun _ s3 => List.forall_mem_cons.2
        ⟨mo _ _ _ (fun _ x => s3 (s2 x)) p1, fun b m => mo _ _ _ s3 (p2 b m)⟩
theorem OkFixed.each' {f : α → M β} (l : List α) (h : ∀ a ∈ l, OkFixed Z ω L (f a) tru) : OkFixed Z ω L (PrunedLedger.each f l) tru :=
  (OkFixed.each (p := tru) (fun _ _ _ _ a => a) l h).weak
theorem OkFixed.done {a : α} : OkFixed Z ω L (Pure.pure a) tru := .pure fun _ _ => trivial
end
theorem Us.mono {x L'} (h : US L x) (s : L ⊆ L') : US L' x := h.imp_left (·.mono s)
theorem Us.w (v) : US L (.w v) := .inl (.w v)
theorem Us.pk {y} (h : PkT (U := U) P S rs y) : US L y :=
  h.elim (fun w => .inl (.isW w)) fun ⟨a, k, e⟩ => .inr (e ▸ ⟨.pk a k, rfl⟩)
theorem Us.ps {e i} (g : G1 e) : US L (tt (psId P e i)) := by
  cases i; exacts [.inr ⟨.A _ _ g, rfl⟩, .inr ⟨.pad _ _ g, rfl⟩]
theorem pkT_get (y : Payee U) : PkT (U := U) P S rs (y.get ET) := by
  cases y; exacts [.inr ⟨_, _, rfl⟩, .inl trivial]
section
variable (hP : P.Ok)
include hP
theorem OkFixed.eqT {x y} (a : US L x) (b : US L y) : OK L (eqT x y) tru := fun _ _ z s c =>
  z.test hP (a.mono s) (b.mono s) fun r σ' z' e => c r σ' z' (e ▸ fun _ a => a) trivial
theorem ZFixed.shw {x} {k : Nat → Play Tag} (z : ZFixed P S rs ω G G1 G0 σ)
    (a : US σ.L x ∨ ∃ e i, x = tt (rcId e i) ∧ G1 e ∧ ¬ G0 e) (c : ∀ v σ', ZFixed P S rs ω G G1 G0 σ' → σ.L ⊆ σ'.L →
      (∀ y, In σ'.L y → In σ.L y ∨ y = x) → (∀ i : Id U, x = tt i → i.Wf G → i.tag ≠ .cm ∧ i.tag ≠ .nf → In σ'.L x) →
      σ'.DB ω (k v)) : σ.DB ω (.shw x k) := by
  have old := fun v (e : σ.n x = .w v) => c v σ z (fun _ a => a) (fun _ => .inl)
    fun i q w t => by subst q; exact z.known w t e
  have d := fun r kd => z.draw hP r (fun _ a => a) z.st.ok z.st.inj (fun _ a => .inl a) kd old
    fun v σ' z' e => c v σ' z' (e ▸ fun _ => .tail _) (fun y ⟨u, m⟩ => (List.mem_cons.1 (e ▸ m)).symm.imp
      (⟨u, ·⟩) (congrArg Prod.fst)) fun _ _ _ _ => ⟨v, e ▸ .head _⟩
  rcases a with (a | a) | ⟨e, i, rfl, a, b⟩
  exacts [⟨old, fun n => absurd (z.kw a) n⟩, d a.1 (.inl a.2), d (.rc e i a) (.inr ⟨e, i, rfl, a, b⟩)]
theorem OkFixed.shw {x} (a : US L x) : OK L (shw x)
    fun _ L => ∀ i : Id U, x = tt i → i.Wf G → i.tag ≠ .cm ∧ i.tag ≠ .nf → In L x := fun _ σ z s c =>
  z.shw hP (.inl (a.mono s)) fun v σ' z' s' _ p => c v σ' z' s' p
theorem OkFixed.shw' {x} (a : US L x) : OK L (PrunedLedger.shw x) tru := (OkFixed.shw hP a).weak
theorem OkFixed.shwPk {y} (h : PkT (U := U) P S rs y) : OK L (PrunedLedger.shw y) fun _ L => Kw L y :=
  fun k σ z s c => OkFixed.shw hP (.pk h) k σ z s fun a σ' z' s' p => c a σ' z' s'
    (h.elim .isW fun ⟨a, k, e⟩ => .mem (p _ e trivial ⟨nofun, nofun⟩))
theorem OkFixed.memT {x l} (a : US L x) (b : ∀ y ∈ l, US L y) : OK L (memT x l) tru :=
  (OkFixed.each' l fun y m => .eqT hP a (b y m)).seq fun _ => .done
theorem OkFixed.memW {x} (l : List Nat) (a : US L x) : OK L (PrunedLedger.memT x (l.map .w)) tru :=
  .memT hP a (List.forall_mem_map.2 fun v _ => .w v)
theorem OkFixed.nodupT : ∀ l, (∀ y ∈ l, US L y) → OK L (nodupT l) tru
  | [], _ => .done
  | x :: l, h => (OkFixed.memT hP (h x (.head _)) fun y m => h y (.tail _ m)).seq fun _ =>
      (OkFixed.nodupT l fun y m => h y (.tail _ m)).seq fun _ => .done
end
theorem NoteT.mk {N} (h : NoteT P S rs G N) : Mk P S rs G N.rcm N.ψ :=
  h.imp (·.2) fun ⟨e, i, g, _, a⟩ => ⟨e, i, g, a⟩
theorem kw_tree (t) : ∀ d (l : List T), (∀ x ∈ l, Kw L x) → Kw L (treeT t d l)
  | d, [], _ => by cases d <;> exact .w 0
  | 0, x :: _, h => h x (.head _)
  | d + 1, x :: l, h => .h _ _ (List.forall_mem_cons.2 ⟨kw_tree t d _ fun y m => h y (List.mem_of_mem_take m),
      List.forall_mem_singleton.2 (kw_tree t d _ fun y m => h y (List.mem_of_mem_drop m))⟩)
theorem kw_anchor (c) : Kw L (anchorT P c) := by
  refine .h _ _ ?_
  simp only [List.forall_mem_cons, forestT]
  refine ⟨.w _, kw_tree _ _ _ ?_, kw_tree _ _ _ ?_, nofun⟩ <;> simp only [List.forall_mem_map] <;> intro b _ <;>
    refine kw_tree _ _ _ (List.forall_mem_map.2 fun g _ => ?_)
  exacts [.w _, .h _ _ (List.forall_mem_cons.2 ⟨.w _, List.forall_mem_singleton.2 (.w _)⟩)]
theorem ZFixed.re (z : ZFixed P S rs ω G G1 G0 σ) (g : ∀ e, G e → ∃ e', G' e' ∧ e'.co ET = e.co ET) (g1 : ∀ e, G1 e → G1' e)
    (g0 : ∀ e, G0 e → G0' e) (s0 : ∀ e, G0' e → G1' e) (s1 : ∀ e, G1' e → G' e) (ok : ∀ e, G' e → EOkFixed P S rs G0' e)
    (inj : ∀ e e', G' e → G' e' → e.z = e'.z → e = e') (zs : ∀ e, G' e → e.z ∈ σ.D)
    (op : ∀ e i, G0' e → In σ.L (tt (rcId e i)) → Opn P S rs σ.L e i) : ZFixed P S rs ω G' G1' G0' σ :=
  have w : ∀ u, Wt P S rs G0 u → Wt P S rs G0' u := fun _ h =>
    h.imp_right (.imp_right fun ⟨e, i, a, b⟩ => ⟨e, i, g0 e a, b⟩)
  ⟨⟨s0, s1, ok, inj, zs, fun x m => (z.st.top x m).mono g g1 g0 (fun _ _ _ a => a) fun _ _ a =>
      ⟨a.1, a.2.imp_right fun ⟨e, i, a, b⟩ => ⟨e, i, g0 e a, b⟩⟩, z.st.vk, fun x m k => w _ (z.st.wk x m k),
      fun x m => w _ (z.st.dw x m), z.st.prs⟩, z.F,
    fun y m => ⟨(z.dr y m).1.mono g g1 g1 nofun fun _ _ a => a, (z.dr y m).2⟩, z.vl, op⟩
theorem Top.k11 {V M x} (h : Top P S rs G G1 G0 V M x) (k : kindT x = 11) : ∃ e i, G1 e ∧ x = tt (rcId e i) := by
  cases h with
  | rc e i g => exact ⟨e, i, g, rfl⟩
  | z i => rw [kind_z] at k; cases k
  | ord e i => have := (kind_co e 0 i).symm.trans k; split_ifs at this <;> omega
  | mask e => have := (kind_co e 7 0).symm.trans k; simp at this
  | _ => cases k
theorem rc_z {e e' : Entry U T} {i i'} (q : tt (rcId e i) = tt (rcId e' i')) : e.z = e'.z := by
  cases i <;> cases i' <;> exact (List.cons.inj (List.cons.inj (Tm.h.inj q).2).2).1

variable {g : Past U} {h : Hon U T}
theorem plain_w {N : NoteName} (q : N.at = none) :
    (N.get P ET h).pk.IsW ∧ (N.get P ET h).rcm.IsW ∧ (N.get P ET h).ψ.IsW := by
  cases N <;> cases q; exact ⟨trivial, trivial, trivial⟩
end PrunedLedger
