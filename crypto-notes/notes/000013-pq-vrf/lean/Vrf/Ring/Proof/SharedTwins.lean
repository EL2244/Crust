import Vrf.Ring.Statement.SharedAscon
import Vrf.Ring.Proof.Tree.Table
import Vrf.Ring.Proof.HonestBase
import Vrf.Ring.Proof.Calls
import Vrf.Math.TableClash
/-! # Two lists with one root, and the simulator under superposed calls -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
open scoped ENNReal
section
variable {W : Ideal.World} {V : Type}
theorem twins_mean (T : Members W V) (ring B) : T.twins ring B = (mean W.μ fun ω => mean (fixed (W.g ω) B) fun r =>
    ind (∃ l ∈ r.2, l ≠ r.1 ∧ ∃ g ∈ ring r.1, ∃ g' ∈ ring l, (T.root g).val ω = (T.root g').val ω)).toReal := by
  unfold Members.twins
  rw [pr_world]
  exact congrArg _ (congrArg _ (funext fun ω => mean_fixed_map (W.g ω) B _ _))
theorem Members.spelled_keys {T : Members W V} {l g} (e : g ∈ T.spelled l) : T.keys g = l := by
  rw [spelled] at e; split at e
  · next c => cases e; exact c.choose_spec
  · cases e
theorem Members.spelled_one (T : Members W V) : OneName T.spelled := fun _ _ _ e e' => (spelled_keys e).symm.trans (spelled_keys e')
theorem table_twins (N : ℕ) (B) : (table W V N).twins (table W V N).spelled B = 0 := by
  rw [twins_mean, mean_congr _ (g' := fun _ => 0) fun ω _ => (mean_congr _ fun r _ => ind_neg ?_).trans (mean_const ..)]
  · simp
  rintro ⟨l, -, n, g, e, g', e', rfl⟩
  exact n ((Members.spelled_keys e').symm.trans (Members.spelled_keys e))
end

theorem leaves_log {Q σ α : Type} {R : Q → Type} {o : Q → Bool} {Q' : Type} {R' : Q' → Type} {k : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (len : σ → ℕ) (hk : ∀ x s, Leaves (fun r => len r.2 ≤ len s + (o x).toNat) (k x s)) {p : Prog Q R α} {n} (c : p.Calls o n) (s : σ) :
    Leaves (fun r => len r.2 ≤ len s + n) (p.serve k s) := by
  induction p generalizing n s with
  | ret a => exact Nat.le_add_right ..
  | draw d f ih => exact fun b => ih b (c b) s
  | ask x f ih => exact leaves_bind (hk x s) fun r h => leaves_mono (ih _ (c.2 _) _) fun _ h' => by have := c.1; omega
theorem leaves_aside {Q Z α : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {P : α → Prop} {p : Prog _ (Two R V) α}
    (h : Leaves P p) : Leaves P (aside ν p) := leaves_map (leaves_serve h _ _) fun _ h => h
theorem twins : Twins := by
  refine ⟨fun _ _ => table_twins,
    fun W K X M V Y α _ _ _ _ S L => ⟨fun _ => rfl, fun U n A list c => ?_⟩⟩
  refine leaves_map (P := fun r : α × ((L.vrf Y).system U false).State => r.2.2.2.length ≤ n) (leaves_aside (leaves_aside (leaves_bind (P := fun y => y.2.2.2 = [])
    (leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => rfl) fun y e => leaves_bind
      (leaves_log (fun s => s.2.2.length) (fun x s => ?_) (c y.1) y.2) fun r h => show r.2.2.2.length ≤ n by simpa [e] using h)))
    fun r h => (List.length_filterMap_le ..).trans ((List.length_filterMap_le ..).trans h)
  rcases x with x | x | x | x <;> exact leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => by simp
theorem blindStill : BlindStill := fun W K X M V Y _ _ _ _ _ _ S L U x s hx => by
  have one {Q : Type} {R : Q → Type} (z : Q) : Law.Plain (fun _ => true) (call (R := R) z) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
  rcases x with ((z | z) | a) | x
  · exact ⟨_, one (Sum.inl (Sum.inl (Sum.inl z))), rfl⟩
  · simp only [Core.Ring.Blind.game, Scheme.Listed.blind]
    cases S.Γ.set s.2.1 z
    exacts [⟨_, one (Sum.inl (Sum.inl (Sum.inr z))), rfl⟩, ⟨pure _, trivial, rfl⟩]
  · simp only [Core.Ring.Blind.game, Scheme.Listed.blind]
    cases s.2.2.find? _
    exacts [⟨_, one (Sum.inl (Sum.inr a)), rfl⟩, ⟨pure _, trivial, rfl⟩]
  · cases hx
end Vrf.Ring
