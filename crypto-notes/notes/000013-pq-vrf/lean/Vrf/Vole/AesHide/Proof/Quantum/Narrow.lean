import Vrf.Vole.AesHide.Proof.Quantum.Desk
import Vrf.Vole.AesHide.Proof.Counts
import Vrf.Vole.AesHide.Proof.Traces
/-! # Functions that read few entries of a table, and rules for Moves -/
noncomputable section
namespace Vrf.Vole.Moves
open Classical Common Nizk Qrom Cipher
variable {Z A A' Ω β γ ι : Type} {V : Z → Type} (tab : Ω → Table V)

/-- f reads r entries at most. -/
def Narrow (r : ℕ) (f : Ω → β) : Prop := ∃ p : Prog Z V β, Cost Qrom.all p r ∧ ∀ u, val (tab u) p = f u
variable {tab} {r r' : ℕ}
theorem lawCalls_via {h : (z : Z) → Prog Z V (V z)} (hh : ∀ z, Law.Calls Qrom.all (h z) 1) {p : Prog Z V β}
    (hp : Law.Calls Qrom.all p r) : Law.Calls Qrom.all (p.via h) r := by
  induction p generalizing r with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (hp b hb)
  | ask z k ih =>
    have h1 : 1 ≤ r := hp.1
    exact lawCalls_mono (lawCalls_bind (hh z) fun x => ih x (hp.2 x)) (by simp; omega)
theorem cost_of_reads {a o : Z → Bool} {p : Prog Z V β} (h : Reads a o p r) : Cost o p r := by
  induction p generalizing r with
  | ret a => exact ⟨trivial, trivial⟩
  | draw l k ih => exact h.elim
  | ask z k ih => exact ⟨fun x => (ih x (h.2.2 x)).1, h.2.1, fun x => (ih x (h.2.2 x)).2⟩
theorem cost_of_law {o : Z → Bool} {p : Prog Z V β} (n : NoDraw p) (h : Law.Calls o p r) : Cost o p r := by
  induction p generalizing r with
  | ret a => exact ⟨trivial, trivial⟩
  | draw l k ih => exact n.elim
  | ask z k ih => exact ⟨n, h.1, fun x => (ih x (n x) (h.2 x)).2⟩
namespace Narrow
variable {f f' : Ω → β}
theorem const (b : β) : Narrow tab r fun _ => b := ⟨pure b, .pure _ _, fun _ => rfl⟩
theorem mono (h : Narrow tab r f) (l : r ≤ r') : Narrow tab r' f := h.imp fun _ h => ⟨h.1.mono l, h.2⟩
theorem congr (h : Narrow tab r f) (e : ∀ u, f u = f' u) : Narrow tab r f' := funext e ▸ h
theorem prog {p : Prog Z V β} (h : Cost Qrom.all p r) : Narrow tab r fun u => val (tab u) p := ⟨p, h, fun _ => rfl⟩
theorem read (z : Z) : Narrow tab 1 fun u => tab u z := ⟨call z, .call _ le_rfl, fun _ => rfl⟩
theorem bind {g : β → Ω → γ} (h : Narrow tab r f) (h' : ∀ b, Narrow tab r' (g b)) : Narrow tab (r + r') fun u => g (f u) u := by
  obtain ⟨p, c, e⟩ := h; choose q c' e' using h'
  exact ⟨p >>= q, c.bind c', fun u => by beta_reduce; rw [val_bind, e, e']⟩
theorem map (g : β → γ) (h : Narrow tab r f) : Narrow tab r fun u => g (f u) := h.bind (r' := 0) fun b => const (g b)
theorem prod {g : Ω → γ} (h : Narrow tab r f) (h' : Narrow tab r' g) : Narrow tab (r + r') fun u => (f u, g u) :=
  h.bind fun b => h'.map (b, ·)
theorem pi [Fintype ι] {f : ι → Ω → β} (h : ∀ i, Narrow tab r (f i)) : Narrow tab (Fintype.card ι * r) fun u i => f i u := by
  choose p c e using h
  exact ⟨Vole.all p, .all c, fun u => by simp [e]⟩
theorem ite (c : Prop) [Decidable c] (h : Narrow tab r f) (h' : Narrow tab r f') : Narrow tab r fun u => if c then f u else f' u := by
  split <;> assumption
/-- Through a map of tables whose entries cost one call each. -/
theorem through {c : Ω → Ω} (hc : ∀ z, Narrow tab 1 fun u => tab (c u) z) (h : Narrow tab r f) : Narrow tab r fun u => f (c u) := by
  obtain ⟨p, k, e⟩ := h; choose q k' e' using hc
  exact ⟨p.via q, cost_of_law (noDraw_via (fun z => (k' z).1) k.1) (lawCalls_via (fun z => (k' z).2.law) k.2.law),
    fun u => by beta_reduce; rw [val_via, ← e]; simp only [e']⟩
/-- The calls of a program, with their answers. -/
theorem traced {p : Prog Z V β} (h : Cost Qrom.all p r) : Narrow tab r fun u => (val (tab u) p, trace (tab u) p) := by
  induction p generalizing r with
  | ret a => exact const (a, [])
  | draw l k ih => exact h.1.elim
  | ask z k ih =>
    have h1 : 1 ≤ r := h.2.1
    refine ((read z).bind fun v => (ih v ⟨h.1 v, h.2.2 v⟩).map fun y => (y.1, y.2 ++ [⟨z, v⟩])).mono ?_
    simp; omega
/-- One read for each member of a list. -/
theorem list {f : ι → Ω → β} (h : ∀ i, Narrow tab r (f i)) : ∀ l : List ι, Narrow tab (l.length * r) fun u => l.map (f · u)
  | [] => const _
  | i :: l => (((h i).prod (list h l)).map fun y => y.1 :: y.2).mono (by simp [Nat.succ_mul, Nat.add_comm])
end Narrow

variable [Group Ω] (loc : Local tab) {F F' : Ω → PMF (A × Ω)}
include loc in
theorem Local.narrow (ρ : Ω) (z : Z) : Narrow tab 1 fun u => tab (ρ * u) z :=
  (loc ρ z).imp fun _ h => ⟨cost_of_reads h.1, h.2⟩
include loc in
theorem Narrow.shift {f : Ω → β} (h : Narrow tab r f) (ρ : Ω) : Narrow tab r fun u => f (ρ * u) := h.through (loc.narrow ρ)
/-- The change of the table reads r entries at most. -/
def Det (tab : Ω → Table V) (r : ℕ) (t : Ω → Ω) : Prop := Narrow tab r fun u => t u * u⁻¹
theorem Det.id : Det tab r fun u => u := (Narrow.const 1).congr fun _ => by simp
theorem Det.left (ρ : Ω) : Det tab r fun u => ρ * u := (Narrow.const ρ).congr fun _ => by simp
theorem Det.mono {t} (h : Det tab r t) (l : r ≤ r') : Det tab r' t := Narrow.mono h l
theorem Det.look {f : Ω → β} {t : β → Ω → Ω} (h : Narrow tab r f) (h' : ∀ b, Det tab r' (t b)) :
    Det tab (r + r') fun u => t (f u) u := h.bind (g := fun b u => t b u * u⁻¹) h'
theorem Det.ite (c : Prop) [Decidable c] {t t'} (h : Det tab r t) (h' : Det tab r t') : Det tab r fun u => if c then t u else t' u := by
  split <;> assumption
include loc in
theorem Narrow.after {t} {f : Ω → β} (h : Det tab r t) (h' : Narrow tab r' f) : Narrow tab (r + r') fun u => f (t u) :=
  (Narrow.bind h fun ρ => h'.shift loc ρ).congr fun u => by simp
include loc in
theorem Det.comp {t t'} (h : Det tab r t) (h' : Det tab r' t') : Det tab (r + r') fun u => t' (t u) :=
  (Narrow.bind h fun ρ => (Narrow.shift loc h' ρ).map (· * ρ)).congr fun u => by simp [mul_assoc]
namespace Moves
theorem mono (h : Moves tab r F) (l : r ≤ r') : Moves tab r' F := h.imp fun _ h => ⟨lawCalls_mono h.1 l, h.2⟩
theorem congr (h : Moves tab r F) (e : ∀ u, F u = F' u) : Moves tab r F' := funext e ▸ h
theorem det {f : Ω → A × Ω} (h : Narrow tab r fun u => ((f u).1, (f u).2 * u⁻¹)) : Moves tab r fun u => .pure (f u) := by
  obtain ⟨p, c, e⟩ := h
  exact ⟨p, c.2.law, fun u => by beta_reduce; rw [fixed_eq_val _ c.1, e, PMF.pure_map]; simp⟩
theorem pure (a : A) {t} (h : Det tab r t) : Moves tab r fun u => .pure (a, t u) := det (Narrow.map (a, ·) h)
theorem draw (μ : PMF β) {F : β → Ω → PMF (A × Ω)} (h : ∀ x, Moves tab r (F x)) : Moves tab r fun u => μ.bind (F · u) := by
  choose L c e using h
  exact ⟨.draw μ L, fun b _ => c b, fun u => by simp only [e]; exact (PMF.map_bind ..).symm⟩
theorem drawMap (μ : PMF β) {f : β → Ω → A × Ω} (h : ∀ x, Moves tab r fun u => .pure (f x u)) :
    Moves tab r fun u => μ.map (f · u) := draw μ h
theorem look {f : Ω → β} {F : β → Ω → PMF (A × Ω)} (h : Narrow tab r f) (h' : ∀ b, Moves tab r' (F b)) :
    Moves tab (r + r') fun u => F (f u) u := by
  obtain ⟨p, c, e⟩ := h; choose L c' e' using h'
  exact ⟨p >>= L, lawCalls_bind c.2.law c', fun u => by beta_reduce; rw [fixed_bind_val _ c.1, e, e']⟩
theorem ite (c : Prop) [Decidable c] (h : Moves tab r F) (h' : Moves tab r F') : Moves tab r fun u => if c then F u else F' u := by
  split <;> assumption
theorem map (f : A → A') (h : Moves tab r F) : Moves tab r fun u => (F u).map fun y => (f y.1, y.2) := by
  obtain ⟨L, c, e⟩ := h
  exact ⟨Prod.map f id <$> L, lawCalls_map _ c, fun u => by beta_reduce; rw [e, fixed_map, PMF.map_comp, PMF.map_comp]; rfl⟩
include loc
theorem shift (h : Moves tab r F) (ρ : Ω) : Moves tab r fun u => F (ρ * u) := by
  obtain ⟨L, c, e⟩ := h; choose q k e' using loc.narrow ρ
  refine ⟨(fun y => (y.1, y.2 * ρ)) <$> L.via q, lawCalls_map _ (lawCalls_via (fun z => (k z).2.law) c), fun u => ?_⟩
  beta_reduce
  rw [e, fixed_map, Math.fixed_via (tab u) q (tab (ρ * u)) fun z => by rw [fixed_eq_val _ (k z).1, e'], PMF.map_comp]
  simp only [Function.comp_def, mul_assoc]
theorem after {t} (h : Det tab r t) (h' : Moves tab r' F) : Moves tab (r + r') fun u => F (t u) :=
  (look h fun ρ => h'.shift loc ρ).congr fun u => by simp
theorem bind {H : A → Ω → PMF (A' × Ω)} (h : Moves tab r F) (h' : ∀ a, Moves tab r' (H a)) :
    Moves tab (r + r') fun u => (F u).bind fun y => H y.1 y.2 := by
  obtain ⟨L, c, e⟩ := h; choose L' c' e' using fun y : A × Ω => (h' y.1).shift loc y.2
  refine ⟨L >>= L', lawCalls_bind c c', fun u => ?_⟩
  beta_reduce
  rw [e, fixed_bind, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun y => e' y u)
end Moves
end Vrf.Vole.Moves
