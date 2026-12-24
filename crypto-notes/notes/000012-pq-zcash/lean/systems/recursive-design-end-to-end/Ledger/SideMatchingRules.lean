import Ledger.LeakOffBadTerms
import PrunedLedger.HidingMoves
import Mathlib.Tactic.Positivity
/-! Rules for Fix and for matching both sides with one tree -/
namespace Hide
variable {τ : Type} [DecidableEq τ] {ω : K τ Nat → Nat} {L : List (Tm τ × Nat)} {ans : List Nat}
  {n : Tm τ → Tm τ} {x y z : Tm τ}
def Sec (n : Tm τ → Tm τ) (x : Tm τ) : Prop := ¬ (n x).IsW
theorem isW_iff : x.IsW ↔ ∃ v, x = .w v := by cases x <;> simp [Tm.IsW]
theorem Same.rfl' (h : ¬ x.IsW) : Same n x x := by cases x <;> simp_all [Same, Tm.IsW]
theorem Same.symm' (h : Same n x y) : Same n y x := by cases x <;> cases y <;> simp_all [Same]
theorem Same.trans' (h : Same n x y) (g : Same n y z) : Same n x z := by
  cases x <;> cases y <;> cases z <;> simp_all [Same]
theorem opened_vs {a : List (Tm τ)} (h : ∀ x ∈ a, (n x).IsW) : ∃ vs : List Nat, a.map n = vs.map .w := by
  induction a with
  | nil => exact ⟨[], rfl⟩
  | cons x a ih =>
    obtain ⟨vs, e⟩ := ih fun y hy => h y (by simp [hy])
    obtain ⟨v, g⟩ := isW_iff.1 (h x (by simp)); exact ⟨v :: vs, by simp [e, g]⟩
theorem opened_map {t} {a : List (Tm τ)} : Opened n (.h t a) ↔ ∀ y ∈ a.map n, y.IsW := by simp [Opened]
theorem Same.opened (h : Same n x y) (o : Opened n x) : Opened n y := by
  cases x <;> cases y <;> simp only [Same] at h
  · exact o
  · rw [opened_map] at o ⊢; exact h.2 ▸ o
namespace Fix
variable (F : Fix ω L ans n)
include F
theorem sec' (h : ∀ e ∈ L, ¬ Same n x e.1) (o : ¬ Opened n x) (w : ¬ x.IsW) : Sec n x := by
  cases x with
  | w => exact absurd trivial w
  | atom i => simp [Sec, F.atom i h, Tm.IsW]
  | h t a => simp [Sec, F.sec t a h o, Tm.IsW]
theorem isW_of_opened (o : Opened n x) : (n x).IsW := by
  cases x <;> simp only [Opened] at o
  by_cases h : ∃ e ∈ L, Same n (.h ‹_› ‹_›) e.1
  · obtain ⟨e, m, s⟩ := h; rw [F.hit e m _ s]; trivial
  · obtain ⟨vs, e⟩ := opened_vs o
    rw [F.opn _ _ vs (fun e m s => h ⟨e, m, s⟩) e]; trivial
theorem entry {v} (e : n x = .w v) (o : ¬ Opened n x) (w : ¬ x.IsW) : ∃ y, (y, v) ∈ L ∧ Same n x y := by
  by_contra c
  refine F.sec' (fun y m s => c ⟨y.1, ?_, s⟩) o w (e ▸ trivial)
  have := F.hit y m _ s; rw [e] at this; cases this; exact m
theorem form (s : Sec n x) : (∃ i, x = .atom i ∧ n x = .atom i) ∨ ∃ t a, x = .h t a ∧ n x = .h t (a.map n) := by
  have h : ∀ e ∈ L, ¬ Same n x e.1 := fun e m g => s (F.hit e m _ g ▸ trivial)
  cases x with
  | w v => exact absurd (by rw [F.w]; trivial) s
  | atom i => exact .inl ⟨i, rfl, F.atom i h⟩
  | h t a => exact .inr ⟨t, a, rfl, F.sec t a h fun o => s (F.isW_of_opened o)⟩
theorem same_sec (s : Sec n x) (e : n x = n y) : Same n x y := by
  rcases F.form s with ⟨i, rfl, a⟩ | ⟨t, l, rfl, a⟩ <;>
  rcases F.form (x := y) (by rwa [Sec, ← e]) with ⟨j, rfl, b⟩ | ⟨t', l', rfl, b⟩ <;>
  rw [a, b] at e <;> simpa [Same] using e
theorem uniq {v} (a : (x, v) ∈ L) (b : (y, v) ∈ L) : x = y :=
  congrArg Prod.fst (List.inj_on_of_nodup_map (List.nodup_cons.1 F.nodup).2 a b rfl)
theorem same_closed (o : ¬ Opened n x) (w : ¬ x.IsW) (o' : ¬ Opened n y) (w' : ¬ y.IsW)
    (e : n x = n y) : Same n x y := by
  by_cases s : Sec n x
  · exact F.same_sec s e
  obtain ⟨v, g⟩ := isW_iff.1 (not_not.1 s)
  obtain ⟨a, m, h⟩ := F.entry g o w
  obtain ⟨b, m', h'⟩ := F.entry (e ▸ g) o' w'
  exact h.trans' (F.uniq m m' ▸ h'.symm')
theorem congr (s : Same n x y) : n x = n y := by
  by_cases h : ∃ e ∈ L, Same n x e.1
  · obtain ⟨e, m, g⟩ := h; rw [F.hit e m _ g, F.hit e m _ (s.symm'.trans' g)]
  have h1 : ∀ e ∈ L, ¬ Same n x e.1 := fun e m s => h ⟨e, m, s⟩
  have h2 : ∀ e ∈ L, ¬ Same n y e.1 := fun e m g => h ⟨e, m, s.trans' g⟩
  cases x <;> cases y <;> simp only [Same] at s
  · rw [s]
  · obtain ⟨rfl, s⟩ := s
    rename_i t a b
    by_cases o : Opened n (.h t a)
    · obtain ⟨vs, e⟩ := opened_vs o; rw [F.opn _ _ vs h1 e, F.opn _ _ vs h2 (s ▸ e)]
    · rw [F.sec _ _ h1 o, F.sec _ _ h2 (by rwa [opened_map, ← s, ← opened_map]), s]
theorem ws (l : List Nat) : (l.map .w).map n = l.map .w := by simp [Function.comp_def, F.w]
end Fix
theorem avg_nn {N} {f : Nat → ℚ} (h : ∀ v, 0 ≤ f v) : 0 ≤ avg N f :=
  div_nonneg (Finset.sum_nonneg fun v _ => h v) (by positivity)
theorem draws_nn {N} {f : List Nat → ℚ} (h : ∀ c, 0 ≤ f c) : ∀ k c, 0 ≤ draws N k c f
  | 0, c => h c
  | k + 1, c => avg_nn fun v => by split; exacts [le_rfl, draws_nn h k _]
theorem Tr.nn {N s b} : ∀ (t : Tr) π, 0 ≤ t.ev N s b π
  | .ret a, _ => by simp only [Tr.ev]; split <;> simp
  | .coin k, π => avg_nn fun v => (k v).nn π
  | .plan _ _ k, π => draws_nn (fun _ => k.nn _) _ _
  | .place _ _ k, π => (k _).nn π
  | .kinds _ _ k, π => (k _).nn π
end Hide

namespace PrunedLedger
open Hide Classical
/-- a hidden state: side, order coins, the rest, the drawn nodes, the answers -/
structure Hid (η ι : Type) where (s : Bool) (π : List (List Nat)) (h : η) (D : List (ι × Nat)) (ans : List Nat)
variable {η ι : Type} (N : Nat) (ω : K Tag Nat → Nat) (tm : ι → T)
def Hid.L (σ : Hid η ι) : List (T × Nat) := σ.D.map fun y => (tm y.1, y.2)
def Hid.Fix (σ : Hid η ι) (n : T → T) : Prop := Hide.Fix ω (σ.L tm) σ.ans n
def Hid.add (σ : Hid η ι) (x : ι) (v : Nat) : Hid η ι := { σ with D := (x, v) :: σ.D }
def Hid.hear (σ : Hid η ι) (v : Nat) : Hid η ι := { σ with ans := v :: σ.ans }
abbrev Sh := List (Nat × (Bool → Nat))
/-- one tree bounds the chance of the bit !s in the play p s h, from every state in I -/
def Sim (sh o : Sh) (p : Bool → η → Play Tag) (I : Hid η ι → Prop) : Prop := ∃ t : Tr, t.WF sh o ∧
  ∀ σ n, I σ → σ.Fix ω tm n → UB N ω (!σ.s) (p σ.s σ.h) (σ.L tm) σ.ans n (t.ev N σ.s (!σ.s) σ.π)
variable {N ω tm} {sh o : Sh} {p p' : Bool → η → Play Tag} {I I' : Hid η ι → Prop}
theorem Sim.mono (h : Sim N ω tm sh o p' I') (g : ∀ σ n, I σ → σ.Fix ω tm n → I' σ ∧ ∀ b u,
    UB N ω b (p' σ.s σ.h) (σ.L tm) σ.ans n u → UB N ω b (p σ.s σ.h) (σ.L tm) σ.ans n u) :
    Sim N ω tm sh o p I :=
  let ⟨t, w, h⟩ := h; ⟨t, w, fun σ n i F => (g σ n i F).2 _ _ (h σ n (g σ n i F).1 F)⟩
theorem Sim.walk (h : Sim N ω tm sh o p' I') (g : ∀ σ n, I σ → σ.Fix ω tm n → ∀ u, 0 ≤ u →
    (I' σ → UB N ω (!σ.s) (p' σ.s σ.h) (σ.L tm) σ.ans n u) → UB N ω (!σ.s) (p σ.s σ.h) (σ.L tm) σ.ans n u) :
    Sim N ω tm sh o p I :=
  let ⟨t, w, h⟩ := h; ⟨t, w, fun σ n i F => g σ n i F _ (t.nn _) fun i' => h σ n i' F⟩
theorem Sim.weak (h : Sim N ω tm sh o p I') (g : ∀ σ n, I σ → σ.Fix ω tm n → I' σ) : Sim N ω tm sh o p I :=
  h.mono fun σ n i F => ⟨g σ n i F, fun _ _ h => h⟩
theorem Sim.ret (a : Bool) : Sim N ω tm sh o (fun _ _ => .ret a) I := ⟨.ret a, trivial, fun _ _ _ _ => le_rfl⟩
theorem Sim.ask {t a v} {k : Bool → η → Nat → Play Tag}
    (g : ∀ σ n, I σ → σ.Fix ω tm n → n (.h t (a.map .w)) = .w v ∧ I' (σ.hear v))
    (h : Sim N ω tm sh o (fun s h => k s h v) I') : Sim N ω tm sh o (fun s h => .ask t a (k s h)) I :=
  let ⟨T, w, h⟩ := h
  ⟨T, w, fun σ n i F => ⟨T.nn _, fun v' F' e => by
    have := (g σ n i F).1.symm.trans e; cases this
    exact h (σ.hear v) n (g σ n i F).2 F'⟩⟩
theorem Sim.old {v} {x : Bool → η → T} {k : Bool → η → Nat → Play Tag}
    (g : ∀ σ n, I σ → σ.Fix ω tm n → n (x σ.s σ.h) = .w v)
    (h : Sim N ω tm sh o (fun s h => k s h v) I) : Sim N ω tm sh o (fun s h => .shw (x s h) (k s h)) I :=
  h.mono fun σ n i F => ⟨i, fun b u h => ⟨fun v' e => by
    have := (g σ n i F).symm.trans e; cases this; exact h, fun c => absurd (g σ n i F ▸ trivial) c⟩⟩
theorem Sim.new {x : Bool → η → ι} {k : Bool → η → Nat → Play Tag} {J : Nat → Hid η ι → Prop}
    (g : ∀ σ n, I σ → σ.Fix ω tm n → Sec n (tm (x σ.s σ.h)) ∧ ∀ v, J v (σ.add (x σ.s σ.h) v))
    (h : ∀ v, Sim N ω tm sh o (fun s h => k s h v) (J v)) :
    Sim N ω tm sh o (fun s h => .shw (tm (x s h)) (k s h)) I := by
  choose T w h using h
  exact ⟨.coin T, w, fun σ n i F => ⟨fun v e => absurd (e ▸ trivial) (g σ n i F).1, fun _ =>
    ⟨_, le_rfl, fun v _ => ⟨(T v).nn _, fun n' F' => h v (σ.add _ v) n' ((g σ n i F).2 v) F'⟩⟩⟩⟩
theorem Sim.place {q i} (w1 : ∃ x, sh[q]? = some x ∧ ∀ s, x.2 s ≤ i s ∧ i s < x.1)
    (w2 : ∀ y ∈ o, y.1 = q → (y.2 false = i false ↔ y.2 true = i true))
    (h : ∀ v, Sim N ω tm sh ((q, i) :: o) p fun σ => I σ ∧ (perm (σ.π.getD q [])).idxOf (i σ.s) = v) :
    Sim N ω tm sh o p I := by
  choose T w h using h
  exact ⟨.place q i T, ⟨w1, w2, w⟩, fun σ n i F => h _ σ n ⟨i, rfl⟩ F⟩
theorem Sim.kinds {q m} (w1 : ∃ x, sh[q]? = some x ∧ ∀ s, x.2 s = m)
    (h : ∀ v, Sim N ω tm sh o p fun σ => I σ ∧ (perm (σ.π.getD q [])).map (fun i => decide (i < m)) = v) :
    Sim N ω tm sh o p I := by
  choose T w h using h
  exact ⟨.kinds q m T, ⟨w1, w⟩, fun σ n i F => h _ σ n ⟨i, rfl⟩ F⟩

theorem Sim.dec {x : Bool → η → T} {k : Bool → η → Nat → Play Tag}
    (h : Sim N ω tm sh o (fun s h => .shw (x s h) (k s h)) I) :
    Sim N ω tm sh o (fun s h => .dec (x s h) (k s h)) I := h.mono fun _ _ i _ => ⟨i, fun _ _ g => g⟩
def ext (x : Nat → ι) (c : List Nat) : List (ι × Nat) := (c.zipIdx.map fun y => (x y.2, y.1)).reverse
theorem Sim.plan {k m} {x : Bool → η → Nat → ι} {upd : Bool → η → List Nat → η}
    (g : ∀ σ c n, I σ → c.length < k → Hid.Fix ω tm { σ with D := ext (x σ.s σ.h) c ++ σ.D } n →
      Sec n (tm (x σ.s σ.h c.length)))
    (g' : ∀ σ c, I σ → c.length = k →
      I' { σ with π := σ.π ++ [c], h := upd σ.s σ.h c, D := ext (x σ.s σ.h) c ++ σ.D })
    (h : Sim N ω tm (sh ++ [(k, m)]) o p I') : Sim N ω tm sh o
      (fun s h => each (fun i => PrunedLedger.dec (tm (x s h i))) (List.range k) fun c => p s (upd s h c)) I := by
  obtain ⟨t, w, h⟩ := h
  refine ⟨.plan k m t, w, fun σ n i F => ?_⟩
  have key : ∀ r c n, c.length + r = k → Hid.Fix ω tm { σ with D := ext (x σ.s σ.h) c ++ σ.D } n →
      UB N ω (!σ.s) (each (fun i => PrunedLedger.dec (tm (x σ.s σ.h i))) (List.range' c.length r)
        fun c' => p σ.s (upd σ.s σ.h (c ++ c'))) (Hid.L tm { σ with D := ext (x σ.s σ.h) c ++ σ.D }) σ.ans n
        (draws N r c fun c => t.ev N σ.s (!σ.s) (σ.π ++ [c])) := by
    intro r
    induction r with
    | zero => intro c n e F; have := h _ n (g' σ c i e) F; simpa [each, pure, draws, Hid.L] using this
    | succ r ih =>
      intro c n e F
      refine ⟨fun v a => absurd (a ▸ trivial) (g σ c n i (by omega) F), fun _ => ⟨_, le_rfl, fun v _ =>
        ⟨by split; exacts [le_rfl, draws_nn (fun _ => t.nn _) _ _], fun n' F' => ?_⟩⟩⟩
      have nv : v ∉ c := fun m => by
        have := (List.nodup_cons.1 (List.nodup_cons.1 F'.nodup).2).1
        apply this; simp [Hid.L, ext, Function.comp_def, m]
      have e2 : ext (x σ.s σ.h) (c ++ [v]) = (x σ.s σ.h c.length, v) :: ext (x σ.s σ.h) c := by
        simp [ext, List.zipIdx_append]
      have := ih (c ++ [v]) n' (by simp; omega) (by rw [e2]; exact F')
      rw [e2] at this
      simp only [if_neg nv, List.length_append, List.length_singleton, List.append_assoc] at this ⊢
      exact this
  rw [List.range_eq_range']; exact key k [] n (by simp) F

/-- a block of tests has the value a under n -/
def Det (n : T → T) {α} (m : M α) (a : α) : Prop :=
  ∀ N ω b k L ans u, UB N ω b (k a) L ans n u → UB N ω b (m k) L ans n u
variable {n : T → T}
theorem Det.pure {α} {a b : α} (h : a = b) : Det n (pure a : M α) b := fun _ _ _ _ _ _ _ g => h ▸ g
theorem Det.bind {α β} {m : M α} {f : α → M β} {a b} (h : Det n m a) (h' : Det n (f a) b) :
    Det n (m >>= f) b := fun _ _ _ k _ _ _ g => h _ _ _ (fun a => f a k) _ _ _ (h' _ _ _ _ _ _ _ g)
theorem Det.each {α β} {f : α → M β} (g : α → β) : ∀ l : List α, (∀ a ∈ l, Det n (f a) (g a)) →
    Det n (each f l) (l.map g)
  | [], _ => .pure rfl
  | a :: l, h => (h a (by simp)).bind ((Det.each g l fun b m => h b (by simp [m])).bind (.pure rfl))
theorem Det.eqT (x y) : Det n (eqT x y) (decide (n x = n y)) := fun _ _ _ _ _ _ _ g => g

theorem Det.allEq (w : ∀ v, n (.w v) = .w v) : ∀ l l', Det n (allEq l l') (decide (l.map n = l'.map .w))
  | [], [] => .pure (by simp)
  | [], _ :: _ => .pure (by simp)
  | _ :: _, [] => .pure (by simp)
  | x :: l, v :: l' => (Det.eqT x (.w v)).bind (by
      by_cases e : n x = .w v
      · simpa [w, e] using Det.allEq w l l'
      · simpa [w, e] using Det.pure rfl)

/-- Showing the nodes x k for keys k. old k is the word if it is known on both sides. -/
structure Shows (ω) (tm : ι → T) (I : Hid η ι → Prop) {κ} (ks : κ → Prop) (x : Bool → η → κ → ι)
    (old : κ → Option Nat) : Prop where
  known : ∀ σ (d : List (κ × Nat)) n, I σ → (∀ y ∈ d, ks y.1 ∧ old y.1 = none) →
    Hid.Fix ω tm { σ with D := d.map (fun y => (x σ.s σ.h y.1, y.2)) ++ σ.D } n →
    ∀ k, ks k → (∀ v, old k = some v → n (tm (x σ.s σ.h k)) = .w v) ∧
      (old k = none → k ∉ d.map (·.1) → Sec n (tm (x σ.s σ.h k)))
def After (I : Hid η ι → Prop) {κ} (ks : κ → Prop) (x : Bool → η → κ → ι) (old : κ → Option Nat)
    (d : List (κ × Nat)) (σ' : Hid η ι) : Prop := (∀ y ∈ d, ks y.1 ∧ ∀ v, old y.1 = some v → v = y.2) ∧
  ∃ σ, I σ ∧ σ' = { σ with D := (d.filter (old ·.1 = none)).map (fun y => (x σ.s σ.h y.1, y.2)) ++ σ.D }
variable {κ : Type} {ks : κ → Prop} {x : Bool → η → κ → ι} {old : κ → Option Nat}
theorem Shows.one (S : Shows ω tm I ks x old) {d k} (hk : ks k) (nk : k ∉ d.map (·.1))
    {K : Bool → η → Nat → Play Tag}
    (h : ∀ v, Sim N ω tm sh o (fun s h => K s h v) (After I ks x old ((k, v) :: d))) :
    Sim N ω tm sh o (fun s h => .shw (tm (x s h k)) (K s h)) (After I ks x old d) := by
  have f : ∀ {σ'}, After I ks x old d σ' → ∀ y ∈ d.filter (old ·.1 = none), ks y.1 ∧ old y.1 = none :=
    fun a y m => by rw [List.mem_filter] at m; exact ⟨(a.1 y m.1).1, by simpa using m.2⟩
  cases e : old k with
  | some v =>
    refine Sim.old (v := v) ?_ ((h v).weak ?_)
    · intro σ' n a F; obtain ⟨σ, i, rfl⟩ := a.2; exact (S.known σ _ n i (f a) F k hk).1 v e
    · intro σ' n a _; obtain ⟨σ, i, rfl⟩ := a.2
      exact ⟨List.forall_mem_cons.2 ⟨⟨hk, by simp [e]⟩, a.1⟩, σ, i, by simp [e]⟩
  | none =>
    refine Sim.new (x := fun s h => x s h k) ?_ h
    intro σ' n a F; obtain ⟨σ, i, rfl⟩ := a.2
    refine ⟨(S.known σ _ n i (f a) F k hk).2 e fun m => nk ?_, fun v =>
      ⟨List.forall_mem_cons.2 ⟨⟨hk, by simp [e]⟩, a.1⟩, σ, i, by simp [e, Hid.add]⟩⟩
    exact (List.filter_sublist.map _).subset m
theorem Shows.all (S : Shows ω tm I ks x old) : ∀ (l : List κ) {d} {K : Bool → η → List Nat → Play Tag},
    (∀ k ∈ l, ks k ∧ k ∉ d.map (·.1)) → l.Nodup →
    (∀ vs, vs.length = l.length →
      Sim N ω tm sh o (fun s h => K s h vs) (After I ks x old ((l.zip vs).reverse ++ d))) →
    Sim N ω tm sh o (fun s h => each shw (l.map fun k => tm (x s h k)) (K s h)) (After I ks x old d)
  | [], _, _, _, _, h => h [] rfl
  | k :: l, d, K, a, nd, h => by
    refine S.one (a k (by simp)).1 (a k (by simp)).2 fun v => ?_
    refine S.all l (K := fun s h vs => K s h (v :: vs)) (fun j m => ⟨(a j (by simp [m])).1, ?_⟩)
      (List.nodup_cons.1 nd).2 fun vs e => by simpa using h (v :: vs) (by simp [e])
    rw [List.map_cons, List.mem_cons, not_or]
    exact ⟨fun e => (List.nodup_cons.1 nd).1 ((show j = k from e) ▸ m), (a j (by simp [m])).2⟩
theorem After.nil {σ} (i : I σ) : After I ks x old [] σ := ⟨by simp, σ, i, rfl⟩
end PrunedLedger
