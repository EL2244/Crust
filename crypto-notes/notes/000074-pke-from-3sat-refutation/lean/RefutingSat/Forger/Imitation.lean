import Shared.Cryptography.Indist

/-!
# Imitating a distribution

Every object that comes from the forger has the same form: some distribution, which nobody can sample, looks like a
given one although all its outcomes have a useful property. This file has the rules for combining such statements.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography

variable {X Y Ω : Type} [Bits X] [Bits Y] {Good : X → Prop} {ideal : Law X} {S S' : ℕ} {ε δ : ℝ}

/-- Some distribution of good outcomes looks like `ideal`. -/
def Imitates (Good : X → Prop) (ideal : Law X) (S : ℕ) (ε : ℝ) : Prop :=
  ∃ μ : Law X, (∀ x ∈ μ.support, Good x) ∧ μ ≈[S, ε] ideal

namespace Imitates

theorem mono (h : Imitates Good ideal S ε) (size : S' ≤ S) (advantage : ε ≤ δ) : Imitates Good ideal S' δ :=
  Exists.imp (fun _ hμ => ⟨hμ.1, hμ.2.mono size advantage⟩) h

theorem of_forall (h : ∀ x, Good x) : Imitates Good ideal S 0 := ⟨ideal, fun x _ => h x, .refl _⟩

/-- Rare exceptions are removed by conditioning. -/
theorem of_rare {μ : Law X} (looks : μ ≈[S, ε] ideal) (rare : μ.pr (¬Good ·) ≤ δ) (lt : δ < 1) :
    Imitates Good ideal S (δ + ε) :=
  ⟨μ.cond Good, fun _ hx => ((Law.mem_support_cond (by linarith [μ.pr_not Good])).1 hx).2,
    ((close_cond μ Good).symm.mono rare).indist.trans looks⟩

theorem map {Good' : Y → Prop} (h : Imitates Good ideal S ε) {f : X → Y} (proj : IsProj f)
    (good : ∀ x, Good x → Good' (f x)) : Imitates Good' (ideal.map f) S ε := by
  obtain ⟨μ, always, looks⟩ := h
  refine ⟨μ.map f, fun y hy => ?_, looks.map_proj proj⟩
  obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hy
  exact good x (always x hx)

theorem imp {Good' : X → Prop} (h : Imitates Good ideal S ε) (good : ∀ x, Good x → Good' x) :
    Imitates Good' ideal S ε :=
  Exists.imp (fun _ hμ => ⟨fun x hx => good x (hμ.1 x hx), hμ.2⟩) h

/-- What is asked of the second sample may depend on the first. -/
theorem pair {Good' : X → Y → Prop} {ideal' : Law Y} (h : Imitates Good ideal S ε)
    (next : ∀ x, Good x → Imitates (Good' x) ideal' S δ) :
    Imitates (fun p : X × Y => Good' p.1 p.2) (ideal.prod ideal') S (ε + δ) := by
  obtain ⟨μ, always, looks⟩ := h
  obtain ⟨x₀, hx₀⟩ := μ.support_nonempty
  have second (x) : ∃ ν : Law Y, (Good x → ∀ y ∈ ν.support, Good' x y) ∧ ν ≈[S, δ] ideal' := by
    by_cases good : Good x
    · exact Exists.imp (fun _ hν => ⟨fun _ => hν.1, hν.2⟩) (next x good)
    · exact Exists.imp (fun _ hν => ⟨fun g => absurd g good, hν.2⟩) (next x₀ (always x₀ hx₀))
  choose ν always' looks' using second
  refine ⟨_, fun p hp => ?_, Indist.pair μ (X := fun x => x) (by rwa [Law.map_id]) looks'⟩
  obtain ⟨x, hx, hp⟩ := Law.mem_support_bind.1 hp
  obtain ⟨y, hy, rfl⟩ := Law.mem_support_map.1 hp
  exact always' x (always x hx) y hy

/-- A list is drawn from its last entry to its first. -/
theorem snoc {n : ℕ} {Good' : (Fin (n + 1) → X) → Prop} (h : Imitates Good ideal S ε)
    (next : ∀ x, Good x → Imitates (fun l => Good' (Fin.snoc l x)) (ideal.iid (Fin n)) S (n * ε)) :
    Imitates Good' (ideal.iid (Fin (n + 1))) S ((n + 1 : ℕ) * ε) := by
  have list : ideal.iid (Fin (n + 1)) = (ideal.prod (ideal.iid (Fin n))).map fun p => Fin.snoc p.2 p.1 := by
    rw [Law.iid, Law.pi_finSnoc]
    exact Law.ext' fun φ => Law.ex_comm _ _ _
  rw [list]
  exact ((h.pair next).map (IsProj.snoc IsProj.id.snd IsProj.id.fst) fun _ good => good).mono le_rfl
    (by push_cast; linarith)

/-- What can be done for every message can be done for a uniform message that is shown to the attacker. -/
theorem uniform_message [Finite Y] [Nonempty Y] {Good' : X → Y → Prop} (h : ∀ y, Imitates (Good' · y) ideal S ε) :
    Imitates (fun p : X × Y => Good' p.1 p.2) (ideal.prod (unif Y)) S ε := by
  rw [← Law.prod_map_swap]
  exact (((of_forall (ideal := unif Y) fun _ => trivial).pair fun y _ => h y).map (f := Prod.swap)
    (IsProj.id.snd.prodMk IsProj.id.fst) fun _ good => good).mono le_rfl (zero_add ε).le

/-- Each outcome may be drawn together with its secret. -/
theorem exists_law (h : Imitates Good ideal S ε) (view : Ω → X) (P : Ω → Prop)
    (secret : ∀ x, Good x → ∃ ω, P ω ∧ view ω = x) :
    ∃ μ : Law Ω, (∀ ω ∈ μ.support, P ω) ∧ μ.map view ≈[S, ε] ideal := by
  obtain ⟨μ, always, looks⟩ := h
  have := (secret _ (always _ μ.support_nonempty.choose_spec)).nonempty
  choose! ω hω using secret
  refine ⟨μ.map ω, fun _ h => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 h
    exact (hω x (always x hx)).1
  · rwa [Law.map_map, μ.map_congr_support fun x hx => (hω x (always x hx)).2, Law.map_id]

end Imitates

/-- A map whose output bits have size `2 ^ e` costs `e + 2` bits of security. -/
theorem _root_.Cryptography.Indist.map_level {μ ν : Law X} {L e : ℕ} (h : μ ≈[S, ε] ν) {f : X → Y}
    (circ : LocalCirc f (2 ^ e)) (size : 2 ^ (L + e + 2) ≤ S) : μ.map f ≈[2 ^ L, ε] ν.map f := by
  refine h.map_local circ (le_trans ?_ size)
  rw [pow_add, pow_add]
  nlinarith [Nat.two_pow_pos L, Nat.two_pow_pos e]

/-- A factor of at most `2 ^ e` in the advantage costs `e` bits of security. -/
theorem mul_inv_two_pow_le {c : ℝ} {L L' : ℕ} (e : ℕ) (small : c ≤ 2 ^ e) (level : L + e ≤ L') :
    c * (1 / 2 ^ L') ≤ 1 / 2 ^ L :=
  calc _ ≤ (2 : ℝ) ^ e * (1 / 2 ^ (L + e)) := by gcongr; norm_num
    _ = _ := by rw [pow_add]; field_simp

theorem inv_two_pow_le {L L' : ℕ} (level : L ≤ L') : (1 : ℝ) / 2 ^ L' ≤ 1 / 2 ^ L :=
  one_div_pow_le_one_div_pow_of_le one_le_two level

end RefutingSat
