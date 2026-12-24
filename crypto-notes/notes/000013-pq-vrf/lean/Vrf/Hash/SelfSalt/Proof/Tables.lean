import Vrf.Hash.SelfSalt.Proof.Unique
import Common.Tools.OracleTable
import Common.Hops.Proof.Table
/-! Runs from a table of earlier answers. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Vrf.Hash.Bias Function
open Quantum.Textbook (Calls Queries Alg random pr)
open scoped ENNReal
variable {X F α β γ : Type}
abbrev Tb (X : Type) := X → Option Node
local notation "ν" => fun _ : X => unif Node

theorem lazyT_eq (p : Code X α) (T : Tb X) : lazyT ν p T = lawWith (ro ν) p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b T)
  | ask x k ih =>
    show _ = (ro ν x T).bind _
    cases h : T x with
    | some v => rw [lazyT_ask_some (V := fun _ => Node) k h, ro_some (V := fun _ => Node) _ h, PMF.pure_bind, ih]
    | none => rw [lazyT_ask_none (V := fun _ => Node) k h, ro_none (V := fun _ => Node) _ h, PMF.bind_map]; simp only [ih]; rfl
theorem agrees_cover (T : Tb X) (g : X → Node) : Agrees (V := fun _ => Node) T fun x => (T x).getD (g x) :=
  fun z v h => by simp [h]
theorem lazy_le_add {p : Code X α} {p₁ : Code X β} {p₂ : Code X γ} {φ φ₁ φ₂} (T : Tb X)
    (h : ∀ g, Agrees (V := fun _ => Node) T g → mean (fixed g p) φ ≤ mean (fixed g p₁) φ₁ + mean (fixed g p₂) φ₂) :
    mean (lazy ν p T) φ ≤ mean (lazy ν p₁ T) φ₁ + mean (lazy ν p₂ T) φ₂ := by
  simp only [← lazy_reads]
  exact random_le_add fun g => by simp only [fixed_reads]; exact h _ (agrees_cover T g)
/-- The host that notes each answer. -/
def note (x : X) (L : Tb X) : Code X (Node × Tb X) := .ask x fun y => .ret (y, update L x (some y))
theorem lazy_note (p : Code X α) (T : Tb X) : lazy ν (p.serve note T) T = lazyT ν p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b T)
  | ask x k ih =>
    show lazy ν (.ask x fun y => (k y).serve note (update T x (some y))) T = _
    cases h : T x with
    | some v =>
      rw [lazyT_ask_some (V := fun _ => Node) k h, lazy_ask_some (V := fun _ => Node) _ h, ← h, update_eq_self, ih]
    | none => rw [lazyT_ask_none (V := fun _ => Node) k h, lazy_ask_none (V := fun _ => Node) _ h]; simp only [ih]
theorem calls_note {p : Code X α} {n} (h : Calls p n) (T : Tb X) : Calls (p.serve note T) n := by
  induction p generalizing n T with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb) T
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) _⟩
theorem agrees_note {g : X → Node} (p : Code X α) {T : Tb X} (h : Agrees (V := fun _ => Node) T g) :
    ∀ r ∈ (fixed g (p.serve note T)).support, Agrees (V := fun _ => Node) r.2 g := by
  induction p generalizing T with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | draw q k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b h r hb
  | ask x k ih =>
    refine ih (g x) (T := update T x (some (g x))) fun z v c => ?_
    by_cases e : z = x
    · subst e; simpa using c
    · exact h z v (by simpa [e] using c)
theorem fixed_each {g : X → Node} {n} {f : Fin n → Code X α} {v : Fin n → α} (h : ∀ i, fixed g (f i) = .pure (v i)) :
    fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ v)
  | succ n ih => simp only [each, fixed_seq, h, ih fun i => h i.succ, PMF.pure_bind, fixed_pure]; congr 1; exact Fin.cons_self_tail v
/-- Reads a finite family of points. -/
def readAll [Fintype F] (pt : F → X) : Code X (F → Node) :=
  (fun v c => v (Fintype.equivFin F c)) <$> each _ fun n => call (pt ((Fintype.equivFin F).symm n))
theorem fixed_readAll [Fintype F] (pt : F → X) (g) : fixed g (readAll pt) = .pure fun c => g (pt c) := by
  rw [readAll, Bias.fixed_map, fixed_each (v := fun n => g (pt ((Fintype.equivFin F).symm n))) fun _ => rfl, PMF.pure_map]; simp
theorem lazy_readAll [Fintype F] {_ : Fintype (F → Node)} {pt : F → X} (i : Injective pt) {T : Tb X} (h : ∀ c, T (pt c) = none) (φ) :
    mean (lazy ν (readAll pt) T) φ ≤ mean (unif (F → Node)) φ := by
  let T' (R : F → Node) (z : X) : Option Node := if h : ∃ f, pt f = z then some (R h.choose) else T z
  have y (R f) : T' R (pt f) = some (R f) := by
    have h : ∃ f', pt f' = pt f := ⟨f, rfl⟩
    simp only [T', dif_pos h, i h.choose_spec]
  rw [← Hop.Moment.fill_all (V := fun _ => Node) i (fun _ => rfl) h T' y (fun _ _ c => dif_neg (not_exists.2 c)), mean_bind]
  refine mean_mono _ fun R _ => ?_
  rw [← lazy_reads]
  refine (random_le (p' := pure R) (φ' := φ) fun g => ?_).trans_eq (mean_pure ..)
  simp [fixed_reads, fixed_readAll, y, fixed_pure]
/-- A program with n calls names a new point whose answer lies in a rare set. -/
theorem lazy_hit {p : Code X X} {n} (h : Calls p n) (T : Tb X) (B : X → Set Node) {ε : ℝ≥0∞}
    (hB : ∀ x, mean (unif Node) (fun y => ind (y ∈ B x)) ≤ ε) :
    mean (lazy ν (p >>= fun x => (x, ·) <$> call x) T) (fun r => ind (T r.1 = none ∧ r.2 ∈ B r.1)) ≤ (n + 1 : ℕ) * ε := by
  have c : Calls (p >>= fun x => (x, ·) <$> (call x : Code X Node)) (n + 1) := calls_seq h fun _ => ⟨le_rfl, fun _ => trivial⟩
  have k := ro_rare ν (W := fun z v => T z = none ∧ v ∈ B z)
    (fun z => (mean_ind_mono _ fun _ _ h => h.2).trans (hB z)) _ c T
  rw [ind_neg (fun ⟨z, v, a, b, _⟩ => by rw [a] at b; cases b), zero_add, ← lazyT_eq] at k
  rw [lazy_eq_map, mean_map]
  refine (mean_ind_mono _ fun r hr u => ⟨r.1.1, r.1.2, ?_, u⟩).trans k
  rw [lazyT_bind] at hr
  obtain ⟨a, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨v, T₁, x, -, y⟩ := path_ask (k := fun y => .ret (a.1, y)) hr
  cases (PMF.mem_support_pure_iff ..).1 y
  exact x
end Vrf.Hash.SelfSalt
