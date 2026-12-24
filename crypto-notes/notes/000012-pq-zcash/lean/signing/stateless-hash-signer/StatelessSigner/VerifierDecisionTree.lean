import StatelessSigner.Correctness
/-! Vf is a decision tree: each evaluation is named by the answers before it. -/
namespace HashSigs
inductive Tree (X Y α : Type) where
  | ret (a : α)
  | ask (x : X) (k : Y → Tree X Y α)
namespace Tree
variable {X Y α β : Type}
def val (h : X → Y) : Tree X Y α → α
  | ret a => a
  | ask x k => (k (h x)).val h
def tr (h : X → Y) : Tree X Y α → List X
  | ret _ => []
  | ask x k => x :: (k (h x)).tr h
def bind : Tree X Y α → (α → Tree X Y β) → Tree X Y β
  | ret a, f => f a
  | ask x k, f => ask x fun y => (k y).bind f
theorem bind_spec (h : X → Y) (t : Tree X Y α) (f : α → Tree X Y β) :
    (t.bind f).tr h = t.tr h ++ (f (t.val h)).tr h ∧ (t.bind f).val h = (f (t.val h)).val h := by
  induction t with
  | ret a => exact ⟨rfl, rfl⟩
  | ask x k ih => exact ⟨by simp only [bind, tr, val, (ih _).1, List.cons_append], (ih _).2⟩
end Tree
variable {X Y α β ι : Type}
def Cmp (T : (X → Y) → List X) (v : (X → Y) → α) : Prop := ∃ t : Tree X Y α, ∀ h, t.tr h = T h ∧ t.val h = v h
theorem Cmp.pure (a : α) : Cmp (X := X) (Y := Y) (fun _ => []) (fun _ => a) := ⟨.ret a, fun _ => ⟨rfl, rfl⟩⟩
theorem Cmp.one (x : X) : Cmp (Y := Y) (fun _ => [x]) (fun h => h x) := ⟨.ask x .ret, fun _ => ⟨rfl, rfl⟩⟩
theorem Cmp.bind {T : (X → Y) → List X} {v : (X → Y) → α} {T' : α → (X → Y) → List X} {v' : α → (X → Y) → β}
    (a : Cmp T v) (b : ∀ x, Cmp (T' x) (v' x)) : Cmp (fun h => T h ++ T' (v h) h) (fun h => v' (v h) h) := by
  obtain ⟨t, ht⟩ := a
  choose f hf using b
  refine ⟨t.bind f, fun h => ?_⟩
  rw [(t.bind_spec h f).1, (t.bind_spec h f).2, (ht h).1, (ht h).2, (hf _ h).1, (hf _ h).2]
  exact ⟨rfl, rfl⟩
theorem Cmp.of {T T' : (X → Y) → List X} {v v' : (X → Y) → α} (a : Cmp T v) (e : ∀ h, T h = T' h ∧ v h = v' h) :
    Cmp T' v' := a.imp fun _ ht h => ⟨(ht h).1.trans (e h).1, (ht h).2.trans (e h).2⟩
theorem Cmp.list {T : ι → (X → Y) → List X} {v : ι → (X → Y) → α} (a : ∀ i, Cmp (T i) (v i)) (l : List ι) :
    Cmp (fun h => l.flatMap fun i => T i h) (fun h => l.map fun i => v i h) := by
  induction l with
  | nil => exact Cmp.pure []
  | cons i l ih =>
    exact ((a i).bind fun x => ih.bind fun y => Cmp.pure (x :: y)).of fun h => by simp

namespace Par
variable {Γ Val Out Y : Type} (π : Par Γ Val Out Y) (σ : Raw Γ Val)
abbrev cu (h : Addr Γ × List Val → Out) : Addr Γ → List Val → Out := fun T x => h (T, x)
theorem cmp_walk (l α i p z) : Cmp (fun h => π.walkT (cu h) l α i p z) (fun h => π.walk (cu h) l α i p z) := by
  induction p generalizing z with
  | zero => exact Cmp.pure z
  | succ p ih => exact ((Cmp.one (Addr.chain l α i p, [z])).bind fun o => ih (π.tr o)).of fun h => ⟨rfl, rfl⟩
theorem cmp_climb (ad : ℕ → ℕ → Addr Γ) (path x o n) :
    Cmp (fun h => π.climbT (cu h) ad path x o n) (fun h => π.climb (cu h) ad path x o n) := by
  induction n with
  | zero => exact Cmp.pure o
  | succ n ih =>
    exact (ih.bind fun y => Cmp.one (ad (n + 1) (x / 2 ^ (n + 1)), pair (x / 2 ^ n) (π.tr y) (path n))).of
      fun h => ⟨by simp [climbT, List.range_succ], rfl⟩
theorem cmp_layer (l α o) : Cmp (fun h => π.layerT (cu h) σ l α o) (fun h => π.layer (cu h) σ l α o) :=
  ((Cmp.one (Addr.dg l α (σ.ctr l), [π.tr o])).bind fun y =>
    (Cmp.list (fun i => π.cmp_walk l α i (π.digit (π.dig y) i) (σ.xs l i)) (List.range π.v)).bind fun e =>
    (Cmp.one (Addr.leaf0 l α, e.take π.sp)).bind fun a =>
    (Cmp.one (Addr.node l 0 α, π.tr a :: e.drop π.sp)).bind fun b =>
    π.cmp_climb (.node l) (σ.path l) α b (π.hs l)).of fun h => ⟨rfl, rfl⟩
theorem cmp_up (l α o) : Cmp (fun h => π.upT (cu h) σ l α o) (fun _ => ()) := by
  induction l generalizing α o with
  | zero => exact Cmp.pure ()
  | succ l ih => exact ((π.cmp_layer σ l α o).bind fun y => ih (α / 2 ^ π.hs l) y).of fun h => ⟨rfl, rfl⟩
theorem cmp_trace (D) : Cmp (fun h => π.trace (cu h) σ D) (fun _ => ()) :=
  ((Cmp.list (fun i => (Cmp.one (Addr.fnode (π.idx D) i 0 (π.lf D i), [σ.fs i])).bind fun o =>
      π.cmp_climb (.fnode (π.idx D) i) (σ.fp i) (π.lf D i) o π.a) (List.range π.k)).bind fun r =>
    (Cmp.one (Addr.fkey (π.idx D), r.map π.tr)).bind fun o => π.cmp_up σ π.L (π.idx D) o).of fun h =>
    ⟨by simp [trace, forsT, froots, fleafO, Function.comp_def], rfl⟩
end Par
end HashSigs
