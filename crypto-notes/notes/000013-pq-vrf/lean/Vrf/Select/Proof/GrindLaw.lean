import Vrf.Select.Statement.Grind
import Vrf.Select.Proof.Chernoff
import Vrf.Qrom.Proof.Plant.Lucky
import Vrf.Qrom.Proof.Counted.Closed
/-! # The cipher from π and F: laws and counts -/
noncomputable section
namespace Vrf.Select
open Classical Common Quantum Function Vrf.Qrom
open scoped ENNReal
variable {Z G H I R α : Type} {V : Z → Type} {RG : G → Type} [AddCommGroup R]

/-- The program with F read from a table. -/
def fillF (F : H × I → R) : Prog ((Z ⊕ H × I) ⊕ G) (Two (WithF V H I R) RG) α → Prog (Z ⊕ G) (Two V RG) α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => fillF F (k b)
  | .ask (.inl (.inl z)) k => .ask (.inl z) fun v => fillF F (k v)
  | .ask (.inl (.inr u)) k => fillF F (k (F u))
  | .ask (.inr x) k => .ask (.inr x) fun v => fillF F (k v)
theorem fillF_route (π : H → Equiv.Perm (I × R)) (F) (p : Prog _ (WithCipher V RG H I R) α) :
    fillF F (p.via (route π)) = fixSide (fun c => Core.both (shifted π F c.1) c.2) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask c k ih =>
    rcases c with (z | x) | ⟨h, _ | _, i, r⟩
    · exact congrArg (Prog.ask _) (funext ih)
    · exact congrArg (Prog.ask _) (funext ih)
    · refine (ih _).trans (congrArg (fun y => fixSide _ (k y)) ?_)
      simp [Core.both, shifted, sub_eq_add_neg, Equiv.prodCongrRight]
    · exact ih _

section Steps
variable (ν : (z : Z) → PMF (V z)) (E : Env G RG) (T : (z : Z) → Option (V z)) (s : E.σ) (φ : α → ℝ≥0∞)
/-- The mean of φ from a state of both environments. -/
def runFrom (p : Prog (Z ⊕ G) (Two V RG) α) : ℝ≥0∞ :=
  mean (lawWith (Core.beside (.random ν) E).answer p (T, s)) fun r => φ r.1
theorem run_some {z v} (e : T z = some v) (k) : runFrom ν E T s φ (.ask (.inl z) k) = runFrom ν E T s φ (k v) := by
  simp only [runFrom, lawWith, Core.beside, Env.random, e, PMF.pure_map, PMF.pure_bind]
theorem run_none {z} (e : T z = none) (k) : runFrom ν E T s φ (.ask (.inl z) k) =
    mean (ν z) fun v => runFrom ν E (update T z (some v)) s φ (k v) := by
  simp only [runFrom, lawWith, Core.beside, Env.random, e, Common.mean_bind, Common.mean_map]
theorem run_side (x k) : runFrom ν E T s φ (.ask (.inr x) k) = mean (E.answer x s) fun r => runFrom ν E T r.2 φ (k r.1) := by
  simp only [runFrom, lawWith, Core.beside, Common.mean_bind, Common.mean_map]
theorem run_draw {β : Type} (p : PMF β) (k) : runFrom ν E T s φ (.draw p k) = mean p fun b => runFrom ν E T s φ (k b) := by
  simp only [runFrom, lawWith, Common.mean_bind]
theorem run_law (p) : mean ((Core.beside (.random ν) E).law p) φ = mean E.start fun s => runFrom ν E (fun _ => none) s φ p := by
  simp only [Env.law, Common.mean_bind, Common.mean_map]
  exact (Common.mean_bind ..).trans ((mean_pure ..).trans (Common.mean_map ..))
end Steps
variable [Fintype H] [Fintype I] [Fintype R] (ν : (z : Z) → PMF (V z)) (E : Env G RG)
attribute [-instance] instDecidableEqSum in
theorem fill_mean (p : Prog ((Z ⊕ H × I) ⊕ G) (Two (WithF V H I R) RG) α) (φ : α → ℝ≥0∞)
    (T : (c : Z ⊕ H × I) → Option (WithF V H I R c)) (s) : runFrom (lawF ν) E T s φ p = mean (unif (H × I → R)) fun F =>
      runFrom ν E (fun z => T (.inl z)) s φ (fillF (fun u => (T (.inr u)).getD (F u)) p) := by
  induction p generalizing T s with
  | ret a => simp [runFrom, lawWith, fillF]
  | draw p k ih => simp only [fillF, run_draw, ih]; exact mean_comm ..
  | ask c k ih =>
    rcases c with (z | u) | x
    · cases e : T (.inl z) with
      | some v => simp only [fillF, run_some _ _ _ _ _ e, run_some ν E (fun z => T (.inl z)) _ _ e, ih]
      | none =>
        simp only [fillF, run_none _ _ _ _ _ e, run_none ν E (fun z => T (.inl z)) _ _ e, ih]
        have a (v) (F : H × I → R) : (fun u => (update T (.inl z) (some v) (.inr u)).getD (F u)) = fun u => (T (.inr u)).getD (F u) :=
          funext fun u => by rw [update_of_ne (by simp)]
        have b (v) : (fun y => update T (.inl z) (some v) (.inl y)) = update (fun y => T (.inl y)) z (some v) := funext fun y => by
          by_cases h : y = z
          · subst h; simp
          · rw [update_of_ne (by simpa using h), update_of_ne h]
        refine Eq.trans (congrArg _ (funext fun v => congrArg _ (funext fun F => ?_))) (mean_comm ..)
        exact congrArg₂ (fun T F => runFrom ν E T s φ (fillF F (k v))) (b v) (a v F)
    · cases e : T (.inr u) with
      | some v => simp only [fillF, run_some _ _ _ _ _ e, e, Option.getD_some, ih]
      | none =>
        simp only [fillF, run_none _ _ _ _ _ e, e, Option.getD_none, ih]
        rw [Ideal.mean_table_update u]
        refine congrArg _ (funext fun v => congrArg _ (funext fun F => ?_))
        have a : (fun w => (update T (.inr u) (some v) (.inr w)).getD (F w)) = fun w => (T (.inr w)).getD (update F u v w) :=
          funext fun w => by
            by_cases h : w = u
            · subst h; simp [e]
            · rw [update_of_ne (by simpa using h), update_of_ne h]
        have b : (fun y => update T (.inr u) (some v) (.inl y)) = fun y => T (.inl y) :=
          funext fun y => by rw [update_of_ne (by simp)]
        rw [update_self]
        exact congrArg₂ (fun T F => runFrom ν E T s φ (fillF F (k v))) b a
    · simp only [fillF, run_side, ih]; exact mean_comm ..
theorem fill_law (p : Prog ((Z ⊕ H × I) ⊕ G) (Two (WithF V H I R) RG) α) : (Core.beside (.random (lawF ν)) E).law p =
    (unif (H × I → R)).bind fun F => (Core.beside (.random ν) E).law (fillF F p) := ext_mean fun φ => by
  simp only [Common.mean_bind, run_law, fill_mean]
  exact mean_comm ..
/-- For each F, shifting is one to one on ciphers. -/
def shiftEquiv (F : H × I → R) : (H → Equiv.Perm (I × R)) ≃ (H → Equiv.Perm (I × R)) :=
  Equiv.piCongrRight fun h => Equiv.mulRight (Equiv.prodCongrRight fun i => Equiv.addRight (F (h, i)))
theorem mean_equiv {A : Type} [Nonempty A] (i j : Fintype A) (e : A ≃ A) (φ : A → ℝ≥0∞) :
    mean (@unif A i _) φ = mean (@unif A j _) fun a => φ (e a) := by
  obtain rfl := Subsingleton.elim i j; exact (mean_unif_equiv e φ).symm
theorem grindLaw : GrindLaw := by
  intro Z G H I R α V RG _ _ _ _
  refine ⟨fun π g c => ?_, fun ν E p => ?_⟩
  · rcases c with ⟨h, _ | _, i, r⟩
    · refine congrArg PMF.pure ?_
      simp [Core.both, shifted, sub_eq_add_neg, Equiv.prodCongrRight]
    · rfl
  · rw [Core.idealCipher, beside_law]
    simp only [fill_law, fillF_route]
    rw [PMF.bind_comm]
    refine ext_mean fun φ => ?_
    simp only [Common.mean_bind]
    refine (Common.mean_const (unif (H × I → R)) _).symm.trans (congrArg _ (funext fun F => ?_))
    exact mean_equiv _ _ (shiftEquiv F) _

theorem grindCounts : GrindCounts := by
  rintro Z G H I R α V RG _ a o q d h π p ⟨B, m, e⟩
  have hf c : Law.Calls (Sum.elim (Sum.elim o all) fun _ => false) (route (V := V) (RG := RG) π c)
      (Sum.elim (Sum.elim o fun _ => false) all c).toNat ∧ (Sum.elim (Sum.elim all a) all c = true → Reads (Sum.elim all a)
      (Sum.elim (Sum.elim o all) fun _ => false) (route (V := V) (RG := RG) π c) (if Sum.elim (Sum.elim o fun _ => false) all c = true then 1 else 0)) := by
    rcases c with (z | x) | ⟨h, _ | _, i, r⟩
    · exact ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨rfl, by cases e : o z <;> simp [e], fun _ => trivial⟩⟩
    · exact ⟨⟨le_rfl, fun _ => trivial⟩, fun u => ⟨u, by simp, fun _ => trivial⟩⟩
    · exact ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    · exact ⟨⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  have caps {t : Tree B.S _ (WithCipher V RG H I R) α} {q d h} (ht : t.Caps (Sum.elim (Sum.elim o fun _ => false) all)
      (Reads (Sum.elim (Sum.elim all a) all) (Sum.elim (Sum.elim o fun _ => false) all) · 1) q d h) :
      (t.serve (fun x (s : Unit) => (·, s) <$> route π x) (fun y _ => .ret y) ()).Caps (Sum.elim (Sum.elim o all) fun _ => false)
        (Reads (Sum.elim all a) (Sum.elim (Sum.elim o all) fun _ => false) · 1) q d h := by
    induction t generalizing q d h with
    | ret b => trivial
    | draw p g ih => exact fun b hb => ih b (ht b hb)
    | ask x g ih =>
      exact caps_after.2 (Law.spends_map.2 (Law.spends_of_calls (hf x).1 ht.1 fun r m hm =>
        (ih r (ht.2 r)).mono (fun _ u => u) le_rfl le_rfl (by have := ht.1; omega)))
    | act m op g ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
    | layer l g t ih =>
      exact ⟨fun x => (Reads.served (k := 1) (fun x s u => ⟨_, (hf x).2 u, rfl⟩) (ht.1 x)).2 (), ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
  refine counted_tree m.1 (caps (m.2 ())) (.trans (Prog.Same.via e _) (same_of_alike ?_))
  refine .trans ?_ (shadow_serve _ (m.2 ()) (fun g _ => stays_unit g) _ _)
  rw [serve_still, Law.map_bind]
  exact (congrArg (Alike _) (bind_ret _)).mpr (.refl _)
end Vrf.Select
