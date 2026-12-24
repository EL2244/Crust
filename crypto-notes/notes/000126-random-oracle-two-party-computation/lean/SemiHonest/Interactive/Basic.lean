import SemiHonest.Interactive.Statements
import SemiHonest.Background.Security

/-!
# Simulators that answer queries one by one

They include the simulators of Definition 6.1, they give privacy in the sense of Definition 8.1, and coins do not help to expose
them.
-/

noncomputable section
namespace SemiHonest.Interactive
open Classical Cryptography

variable {Z V σ α β : Type} {T T' : ℕ} {δ δ' : ℝ} {G : σ → Z → Law (V × σ)} {μ : Law ((Z → V) × α)} {ν : Law (σ × α)}

theorem play_fixed (A : QueryAlg Z V α) (H : Z → V) : play (fun H z => .pure (H z, H)) A H = .pure (A.run H) := by
  induction A with
  | ret a => rfl
  | ask z k ih => exact ih _

theorem play_map (A : QueryAlg Z V α) (f : α → β) (s : σ) : play G (A.map f) s = (play G A s).map f := by
  induction A generalizing s with
  | ret a => rfl
  | ask z k ih => exact Law.ext' fun φ => (G s z).ex_congr fun p => congrArg (·.ex φ) (ih p.1 p.2)

/-- The best coins can be fixed. -/
theorem LookAlike.coins (h : LookAlike T δ μ G ν) {A : α → Law (QueryAlg Z V Bool)} (few : ∀ a, ∀ d ∈ (A a).support, d.AtMost T) :
    |(μ.ex fun w => (A w.2).pr (·.run w.1 = true)) - ν.ex fun w => (A w.2).ex fun d => (play G d w.1).pr (· = true)| ≤ δ := by
  let seen := μ.support.image Prod.snd ∪ ν.support.image Prod.snd
  let D (d : seen → QueryAlg Z V Bool) (a : α) : QueryAlg Z V Bool := if h : a ∈ seen then d ⟨a, h⟩ else .ret false
  have average {W : Type} (ρ : Law (W × α)) (sub : ρ.support.image Prod.snd ⊆ seen) (g : W → QueryAlg Z V Bool → ℝ) :
      (ρ.ex fun w => (A w.2).ex (g w.1)) = (Law.pi fun a : seen => A a).ex fun d => ρ.ex fun w => g w.1 (D d w.2) := by
    rw [Law.ex_comm]
    refine ρ.ex_congr_support fun w hw => ?_
    have mem : w.2 ∈ seen := sub (Finset.mem_image_of_mem _ hw)
    simp only [D, dite_eq_left mem]
    exact (Law.ex_pi_apply (fun a : seen => A a) ⟨w.2, mem⟩ (g w.1)).symm
  have real := average μ Finset.subset_union_left fun H d => if d.run H = true then 1 else 0
  simp only [← Law.pr_eq] at real
  rw [real, average ν Finset.subset_union_right fun s d => (play G d s).pr (· = true), ← Law.ex_sub]
  refine (Law.abs_ex_le _ _).trans (Law.ex_le_const_support _ fun d hd => h (D d) fun a => ?_)
  simp only [D]
  split_ifs
  · exact few _ _ (Law.mem_support_pi.1 hd _)
  · trivial

variable {X Y OA OB : Type} {P : Protocol X Y OA OB} {F : Task X Y OA OB} {fA : X → Y → OA} {fB : X → Y → OB}

theorem Secure.of_secure (h : P.Secure F T δ) : Secure P F T δ :=
  let ⟨simA, simB, h⟩ := h
  ⟨_, fun H z => .pure (H z, H), simA, simB, fun x y =>
    ⟨fun D few => by simpa only [play_fixed, Law.pr, Law.ex_pure] using (h x y).1 D few,
      fun D few => by simpa only [play_fixed, Law.pr, Law.ex_pure] using (h x y).2 D few⟩⟩

theorem Secure.mono (h : Secure P F T δ) (fewer : T' ≤ T) (le : δ ≤ δ') : Secure P F T' δ' :=
  let ⟨_, G, simA, simB, h⟩ := h
  ⟨_, G, simA, simB, fun x y => ⟨fun D few => ((h x y).1 D fun a => (few a).mono fewer).trans le,
    fun D few => ((h x y).2 D fun a => (few a).mono fewer).trans le⟩⟩

/-- On a deterministic task the protocol is correct and private, and hence secure in the sense of Definition 6.1. -/
theorem Secure.toSecure (h : Secure P (evaluation fA fB) T δ) : P.Secure (evaluation fA fB) T (3 * δ) := by
  obtain ⟨_, G, simA, simB, h⟩ := h
  have correct : P.Correct .univ fA fB δ := fun x y _ => by
    have := (h x y).1 (fun a => .ret (decide (a.2 ≠ (fA x y, fB x y)))) fun _ => trivial
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans this)
    simp [evaluation, play, Law.pr_pure, Law.pr_map, QueryAlg.run]
  have alike {W : Type} {μ μ' : Law (P.Oracle × W)} {ν : Law (_ × W)} (h : LookAlike T δ μ G ν) (h' : LookAlike T δ μ' G ν) :
      SemiHonest.LookAlike T (δ + δ) μ μ' :=
    fun D few => (abs_sub_le _ _ _).trans (add_le_add (h D few) ((abs_sub_comm _ _).trans_le (h' D few)))
  have alice (x y) : LookAlike T δ ((P.execute x y).map fun e => (e.oracle, e.viewA)) G (simA x (fA x y)) :=
    fun D few => (h x y).1 (fun a => D a.1) fun _ => few _
  have bob (x y) : LookAlike T δ ((P.execute x y).map fun e => (e.oracle, e.viewB)) G (simB y (fB x y)) :=
    fun D few => (h x y).2 (fun a => D a.1) fun _ => few _
  have privacy : P.Private .univ fA fB T (δ + δ) :=
    ⟨fun x y y' _ _ e => alike (e ▸ alice x y) (alice x y'), fun x x' y _ _ e => alike (e ▸ bob x y) (bob x' y)⟩
  exact (privacy.toSecure correct).mono le_rfl (le_of_eq (by ring))

end SemiHonest.Interactive
