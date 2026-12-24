import Vrf.Nizk.Proof.Basic
import Common.Tools.OracleTable
/-! # Potentials for the simulated game -/
noncomputable section
namespace Vrf.Nizk
open Classical Common Function
open scoped ENNReal
variable {G S W Z P K α : Type} {RG : G → Type} {V : Z → Type} {rel : S → W → Prop} (ν : (z : Z) → PMF (V z))

/-- The log lists the table. -/
def Mirror (L : Log V) (T : Tab V) : Prop := (∀ y ∈ L, T y.1 = some y.2) ∧ ∀ z, T z ≠ none → ∃ y ∈ L, y.1 = z
theorem Mirror.step {L : Log V} {T : Tab V} (h : Mirror L T) {z} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) :
    Mirror (⟨z, r.1⟩ :: L) r.2 := by
  obtain ⟨e, e'⟩ := mem_ro ν hr
  rw [e]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact update_self ..
    · by_cases c : y.1 = z
      · have := h.1 y hy
        obtain ⟨y, v⟩ := y
        subst c; rw [update_self, e' v this]
      · rw [update_of_ne c, h.1 y hy]
  · by_cases c : y = z
    · exact ⟨_, List.mem_cons_self, c.symm⟩
    · rw [update_of_ne c] at hy
      exact (h.2 y hy).imp fun _ a => ⟨List.mem_cons_of_mem _ a.1, a.2⟩
theorem Mirror.record {p : Prog Z V α} {L : Log V} {T : Tab V} (h : Mirror L T) :
    ∀ r ∈ (lawWith (ro ν) (record p L) T).support, Mirror r.1.2 r.2 :=
  lawWith_serve_inv (Inv := Mirror) (fun z L T h r hr => by
    obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    rw [lawWith_call] at hy; exact h.step ν hy) p h
theorem record_length {p : Prog Z V α} {n} (hp : Law.Calls (fun _ => true) p n) (L : Log V) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) (record p L) T).support, r.1.2.length ≤ L.length + n := by
  induction p generalizing L T n with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact Nat.le_add_right ..
  | draw l k ih => intro r hr; obtain ⟨b, hl, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b hl) L T r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have := ih y.1 (hp.2 y.1) (⟨x, y.1⟩ :: L) y.2 r hb
    have := hp.1
    simp only [List.length_cons, Bool.toNat_true] at *; omega
theorem Mirror.size {L : Log V} {T : Tab V} (h : Mirror L T) : Tab.size T ≤ L.length := by
  have : Tab.dom T ⊆ ((L.map Sigma.fst).toFinset : Set Z) := fun z hz => by simpa using h.2 z hz
  refine (Set.encard_le_encard this).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (List.toFinset_card_le _).trans (List.length_map _).le
theorem mean_record (p : Prog Z V α) (L : Log V) (T : Tab V) (φ : α × Tab V → ℝ≥0∞) :
    mean (lawWith (ro ν) (record p L) T) (fun r => φ (r.1.1, r.2)) = mean (lawWith (ro ν) p T) φ := by
  conv_rhs => rw [← record_fst p L, mean_lawWith_map]

namespace System
variable (Γ : System rel V P K)
/-- The log lists the table, and has room for q queries and n simulated proofs. -/
def Fine (ns N q n : ℕ) (t : Γ.State) (T : Tab V) : Prop := Mirror t.log T ∧
  ((∀ s u, Law.Calls (fun _ => true) (Γ.simulate s u) ns) → t.log.length + q + n * ns ≤ N)
def afterSim (t : Γ.State) (s : S) (r : (Option P × Γ.σ) × Log V) : Γ.State :=
  { t with sim := r.1.2, simulated := s :: t.simulated, log := r.2 }
theorem mem_query {z t T r} (hr : r ∈ (lawWith (ro ν) (Γ.query true z t) T).support) : r.1.2.sim = t.sim ∧
    (Γ.set t.sim z ≠ none ∧ r.1.2.log = t.log ∧ r.2 = T ∨
      Γ.set t.sim z = none ∧ r.1.2.log = ⟨z, r.1.1⟩ :: t.log ∧ (r.1.1, r.2) ∈ (ro ν z T).support) := by
  unfold query at hr
  rcases e : Γ.set t.sim z with _ | v <;> simp only [e] at hr
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
    rw [lawWith_call] at hy; exact ⟨rfl, .inr ⟨rfl, rfl, hy⟩⟩
  · rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, .inl ⟨by simp, rfl, rfl⟩⟩
theorem mean_own_seq {β} (E : Env G RG) (p : Prog Z V α) (k : α → World RG V β) (e : E.σ) (T : Tab V) (φ) :
    mean (lawWith (rom E ν).answer (own p >>= k) (e, T)) φ =
      mean (lawWith (ro ν) p T) fun r => mean (lawWith (rom E ν).answer (k r.1) (e, r.2)) φ := by
  induction p generalizing T with
  | ret a => exact (mean_pure (a, T) fun r => mean (lawWith (rom E ν).answer (k r.1) (e, r.2)) φ).symm
  | draw l k ih => exact (mean_bind ..).trans ((congrArg _ (funext fun b => ih b T)).trans (mean_bind ..).symm)
  | ask z k ih =>
    refine (mean_bind ..).trans (.trans ?_ (mean_bind ..).symm)
    exact (mean_map ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem mean_other_seq {β} (E : Env G RG) (g : G) (k : RG g → World RG V β) (e : E.σ) (T : Tab V) (φ) :
    mean (lawWith (rom E ν).answer (call (R := Two RG V) (Sum.inl g) >>= k) (e, T)) φ =
      mean (E.answer g e) fun r => mean (lawWith (rom E ν).answer (k r.1) (r.2, T)) φ :=
  (mean_bind ..).trans (mean_map ..)
/-- A potential that no step raises in the mean bounds the mean of f at the end. -/
theorem potential (ns N : ℕ) {Inv : ℕ → List (S × W) → Γ.σ → Prop} {Ψ : ℕ → ℕ → List (S × W) → Γ.State → Tab V → ℝ≥0∞}
    {f : List (S × W) → Γ.State → ℝ≥0∞}
    (hash : ∀ q n L t T z, Γ.Fine ns N (q + 1) n t T → Inv n L t.sim →
      mean (lawWith (ro ν) (Γ.query true z t) T) (fun r => Ψ q n L r.1.2 r.2) ≤ Ψ (q + 1) n L t T)
    (prove : ∀ q n L t T s w, Γ.Fine ns N q (n + 1) t T → Inv (n + 1) L t.sim → Γ.Admits L s w →
      mean (lawWith (ro ν) (record (Γ.simulate s t.sim) t.log) T) (fun r => Ψ q n ((s, w) :: L) (Γ.afterSim t s r.1) r.2) ≤
        Ψ q (n + 1) L t T)
    (keep : ∀ n L u s w, Inv (n + 1) L u → Γ.Admits L s w → Leaves (fun r => Inv n ((s, w) :: L) r.2) (Γ.simulate s u))
    (skip : ∀ n L u, Inv (n + 1) L u → Inv n L u) (mono : ∀ q n L t T, Ψ q n L t T ≤ Ψ q (n + 1) L t T)
    (fin : ∀ q n L t T, Γ.Fine ns N q n t T → Inv n L t.sim → f L t ≤ Ψ q n L t T)
    (E : Env G RG) (B : Asker RG V S W P α) {q n} (hB : B.Fits q n) (hN : q + n * ns ≤ N) (h0 : Inv n [] Γ.start) :
    mean ((rom E ν).law (Γ.ideal true (Γ.forget B))) (fun r => f r.1.2 r.2) ≤
      Ψ q n [] ⟨Γ.start, [], [], [], False, False⟩ fun _ => none := by
  have key (B : Asker RG V S W P α) : ∀ q n L t T e, B.Fits q n → Γ.Fine ns N q n t T → Inv n L t.sim →
      mean (lawWith (rom E ν).answer ((B.serve Γ.forgetHost L).serve (Γ.idealHost true) t) (e, T)) (fun r => f r.1.1.2 r.1.2) ≤
        Ψ q n L t T := by
    induction B using Prog.induction_do with
    | hp a => intro q n L t T e _ h i; exact (mean_pure _ _).le.trans (fin q n L t T h i)
    | hs β l k ih =>
      intro q n L t T e hB h i
      exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b q n L t T e ⟨hB.1 b hb, hB.2 b hb⟩ h i)
    | hc x k ih =>
      intro q n L t T e hB h i
      simp only [serve_seq, serve_call]
      cases x with
      | other g =>
        simp only [forgetHost, serve_map, serve_call, idealHost, Functor.map_map, bind_map_left]
        exact (mean_other_seq ν E ..).trans_le <| mean_le _ fun r _ => ih _ q n L t T _ ⟨hB.1.2 _, hB.2.2 _⟩ h i
      | hash z =>
        obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have : 1 ≤ q := hB.1.1; omega⟩
        simp only [forgetHost, serve_map, serve_call, idealHost, bind_map_left]
        refine (mean_own_seq ν E ..).trans_le <| le_trans (mean_mono _ fun r hr => ?_) (hash q n L t T z h i)
        obtain ⟨e1, e2⟩ := Γ.mem_query ν hr
        refine ih _ q n L _ _ _ ⟨hB.1.2 _, hB.2.2 _⟩ ?_ (e1 ▸ i)
        rcases e2 with ⟨-, a, b⟩ | ⟨-, a, b⟩
        · exact ⟨by rw [a, b]; exact h.1, fun s => by have := h.2 s; rw [a]; omega⟩
        · exact ⟨by rw [a]; exact h.1.step ν b, fun s => by have := h.2 s; rw [a, List.length_cons]; omega⟩
      | prove s w =>
        obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have : 1 ≤ n := hB.2.1; omega⟩
        simp only [forgetHost]
        split
        · next a =>
          simp only [serve_map, serve_call, idealHost, Functor.map_map, bind_map_left]
          refine (mean_own_seq ν E ..).trans_le <| le_trans (mean_mono _ fun r hr => ?_) (prove q n L t T s w h i a)
          refine ih _ q n _ (Γ.afterSim t s r.1) _ _ ⟨hB.1.2 _, hB.2.2 _⟩ ⟨h.1.record ν r hr, fun c => ?_⟩ ?_
          · have := h.2 c
            have := record_length ν (c s t.sim) _ _ r hr
            simp only [afterSim]; rw [Nat.add_mul] at *; omega
          · exact lawWith_leaves (leaves_served (keep n L _ s w i a) _ _) _ r hr
        · simp only [serve_pure, pure_bind]
          exact (ih _ q n L t T e ⟨hB.1.2 _, hB.2.2 _⟩ ⟨h.1, fun c => by have := h.2 c; rw [Nat.add_mul] at this; omega⟩
            (skip _ _ _ i)).trans (mono ..)
  rw [Env.mean_law]
  refine mean_le _ fun u hu => ?_
  obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  exact key B q n [] _ _ e hB ⟨⟨by simp, by simp⟩, fun _ => by simpa using hN⟩ h0
end System
end Vrf.Nizk
