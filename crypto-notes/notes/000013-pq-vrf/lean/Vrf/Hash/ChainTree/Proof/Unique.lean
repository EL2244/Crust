import Vrf.Hash.ChainTree.Statement
import Vrf.Hash.Proof.Honest
/-! Correctness and uniqueness. -/
noncomputable section
namespace Vrf.Hash
open Classical Common Quantum Vrf.Core
variable {X Msg : Type}
theorem getD_collides {P N : Type} {g : P → N} {o : Option (P × P)} {u d} (h : o = some u) (c : Collides g u) :
    Collides g (o.getD d) := by rwa [h]

namespace ChainTree
variable (e : Point Node Node Msg ↪ X) (s : Shape)
theorem correct : Correct := fun X Msg e s E hE => by
  have := correct_of (scheme e s) hE fun g k hk x a => by
    have H := sim_oracle e g
    simp only [fixed_bind, fixed_sample, show ∀ seed, fixed g _ = _ from sim_key _ H s, PMF.pure_bind, fixed_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
    obtain ⟨seed, -, rfl⟩ := hk
    simp only [Scheme.fails, fixed_bind, fixed_map, show ∀ seed p, fixed g _ = _ from sim_prove _ H s,
      show ∀ a b c d, fixed g _ = _ from sim_eval _ H s, show ∀ a b c d, fixed g _ = _ from sim_verify _ H s,
      PMF.pure_map, PMF.pure_bind, Option.elim, verify_prove]
    simp
  exact ⟨fun x => this.1 x (), this.2⟩
theorem clash_spec {g : Point Node Node Msg → Node} {pk p π π'} (h : opens (M := Id) g s pk p π = true)
    (h' : opens (M := Id) g s pk p π' = true) (n : π ≠ π') : ∃ u ∈ clash s g p π π', Collides g u := by
  rw [opens_iff] at h h'
  obtain ⟨w, a, b, -⟩ := (meet_root g s p (h.1.trans h'.1.symm)).collides
    (by rw [root_noted, root_noted, h.2, h'.2]) n
  exact ⟨w, a, b⟩
theorem opens_of {g : Point Node Node Msg → Node} {pk p m π} (h : verify (M := Id) g s pk p m π ≠ none) :
    opens (M := Id) g s pk p π = true := by
  rw [verify_eq] at h; by_contra n; exact h (if_neg n)
theorem extracts : Extracts := fun _ _ s _ _ _ _ _ _ h h' n => clash_spec s (opens_of s h) (opens_of s h') n
theorem cost_root (p : s.Pos) (π : Proof) : (Cost.state _ _ All).le (root (logged e) s p (π.1, π.2.take s.h)) (s.L + s.h) :=
  (Cost.state ..).mono ((Cost.state ..).bind ((Cost.state ..).walk (fun _ _ => cost_logged e _) _ _) fun _ =>
    (Cost.state ..).climb (fun _ _ _ _ => cost_logged e _) _ _ _ _) (by have := p.2.2; simp; omega)
theorem reopens_le (E) (A) (hE : Tabled E All) : reopens e s E A ≤ collision E (oracle e) ((finder e s).run A ()) :=
  tabled_le hE fun g => by
    rw [fixed_collision, finder, run_finally, fixed_bind, fixed_bind, PMF.bind_bind]
    refine bind_true_le _ fun ⟨c, π⟩ _ => ?_
    have H := sim_oracle e g
    simp only [fixed_bind, show ∀ a b c, fixed g _ = _ from sim_opens _ H s, PMF.pure_bind, fixed_pure]
    rw [fixed_compare _ (sim_root _ (sim_logged e g) _ _ _) (sim_root _ (sim_logged e g) _ _ _), PMF.pure_bind]
    refine pure_true_le fun ⟨a, b, n⟩ => ?_
    obtain ⟨u, hu, hc⟩ := clash_spec s a b n
    rw [List.take_of_length_le ((opens_iff ..).1 a).1.le, List.take_of_length_le ((opens_iff ..).1 b).1.le]
    rw [clash, Option.mem_def] at hu
    exact getD_collides (by convert hu) hc
theorem unique : Unique := fun X Msg e s => by
  have a : Adds (finder e s) All All (2 * (s.L + s.h)) :=
    adds_finally fun ⟨c, π⟩ => Law.calls_mono (calls_compare _ (cost_root e s _ _) (cost_root e s _ _)) (by omega)
  refine ⟨fun E A hE => ⟨tabled_le hE fun g => ?_, reopens_le e s E A hE⟩, a,
    rare_of e (fun A => reopens_le e s _ A (tabled_rom X)) a⟩
  rw [fixed_bind, fixed_bind]
  refine bind_true_le _ fun ⟨c, π⟩ _ => ?_
  have H := sim_oracle e g
  simp only [fixed_bind, show ∀ a b c, fixed g _ = _ from sim_opens _ H s,
    show ∀ a b c d, fixed g _ = _ from sim_verify _ H s, PMF.pure_bind, fixed_pure]
  exact pure_true_le fun ⟨a, b, n⟩ => ⟨opens_of s a, opens_of s b, fun h => n (by rw [h])⟩
end ChainTree

namespace Table
variable (e : Point Key Half Msg ↪ X) (h : ℕ)
theorem correct : Correct := fun X Msg e s E hE => by
  have := correct_of (scheme e s) hE fun g k hk x a => by
    have H := sim_oracle e g
    simp only [fixed_bind, fixed_sample, show ∀ seed, fixed g _ = _ from sim_key _ H s, PMF.pure_bind, fixed_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
    obtain ⟨seed, -, rfl⟩ := hk
    simp only [Scheme.fails, fixed_bind, fixed_map, show ∀ seed p c, fixed g _ = _ from sim_prove _ H s,
      show ∀ a b c d, fixed g _ = _ from sim_eval _ H s, show ∀ a b c d, fixed g _ = _ from sim_verify _ H s,
      PMF.pure_map, PMF.pure_bind, Option.elim, verify_prove]
    simp
  exact ⟨fun x => this.1 x (), this.2⟩
theorem clash_spec {g : Point Key Half Msg → Node} {pk p π π'} (a : opens (M := Id) g h pk p π = true)
    (a' : opens (M := Id) g h pk p π' = true) (n : π ≠ π') : ∃ u ∈ clash h g pk p π π', Collides g u := by
  rw [opens_iff] at a a'
  obtain ⟨w, c, b, -⟩ := (meet_root g h pk p (a.1.trans a'.1.symm)).collides
    (by rw [root_noted, root_noted, a.2, a'.2]) n
  exact ⟨w, c, b⟩
theorem opens_of {g : Point Key Half Msg → Node} {pk p m π} (a : verify (M := Id) g h pk p m π ≠ none) :
    opens (M := Id) g h pk p π = true := by
  rw [verify_eq] at a; by_contra n; exact a (if_neg n)
theorem extracts : Extracts := fun _ _ s _ _ _ _ _ _ h h' n => clash_spec s (opens_of s h) (opens_of s h') n
theorem cost_root (pk p) (π : Proof) : (Cost.state _ _ All).le (root (logged e) h pk p (π.1, π.2.take h)) (1 + h) :=
  (Cost.state ..).mono ((Cost.state ..).bind (cost_logged e _) fun _ =>
    (Cost.state ..).climb (fun _ _ _ _ => cost_logged e _) _ _ _ _) (by simp)
theorem reopens_le (E) (A) (hE : Tabled E All) : reopens e h E A ≤ collision E (oracle e) ((finder e h).run A ()) :=
  tabled_le hE fun g => by
    rw [fixed_collision, finder, run_finally, fixed_bind, fixed_bind, PMF.bind_bind]
    refine bind_true_le _ fun ⟨c, π⟩ _ => ?_
    have H := sim_oracle e g
    simp only [fixed_bind, show ∀ a b c, fixed g _ = _ from sim_opens _ H h, PMF.pure_bind, fixed_pure]
    rw [fixed_compare _ (sim_root _ (sim_logged e g) _ _ _ _) (sim_root _ (sim_logged e g) _ _ _ _), PMF.pure_bind]
    refine pure_true_le fun ⟨a, b, n⟩ => ?_
    obtain ⟨u, hu, hc⟩ := clash_spec h a b n
    rw [List.take_of_length_le ((opens_iff ..).1 a).1.le, List.take_of_length_le ((opens_iff ..).1 b).1.le]
    rw [clash, Option.mem_def] at hu
    exact getD_collides (by convert hu) hc
theorem unique : Unique := fun X Msg e s => by
  have a : Adds (finder e s) All All (2 * (1 + s)) :=
    adds_finally fun ⟨c, π⟩ => Law.calls_mono (calls_compare _ (cost_root e s _ _ _) (cost_root e s _ _ _)) (by omega)
  refine ⟨fun E A hE => ⟨tabled_le hE fun g => ?_, reopens_le e s E A hE⟩, a,
    rare_of e (fun A => reopens_le e s _ A (tabled_rom X)) a⟩
  rw [fixed_bind, fixed_bind]
  refine bind_true_le _ fun ⟨c, π⟩ _ => ?_
  have H := sim_oracle e g
  simp only [fixed_bind, show ∀ a b c, fixed g _ = _ from sim_opens _ H s,
    show ∀ a b c d, fixed g _ = _ from sim_verify _ H s, PMF.pure_bind, fixed_pure]
  exact pure_true_le fun ⟨a, b, n⟩ => ⟨opens_of s a, opens_of s b, fun h => n (by rw [h])⟩
end Table
end Vrf.Hash
