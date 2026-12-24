import EitherKEM.Circuits.Numbers
/-!
# Circuits that search

`DecodesTo` describes the message decoder up to its rule for ties, so the circuit has to satisfy a relation. Here are
the rules for such circuits: they can store what they have computed, look it up, and keep the best of many candidates.
-/
noncomputable section
namespace EitherKEM.Specified
open Complexity Circuits Finset
variable {α β γ ι : Type} [Wired α] [Wired β] [Wired γ] {a b c s t N : ℕ} {R Q : α → β → Prop} {f g : α → ℕ}

/-- On every input `x`, a circuit of `s` gates outputs some `y` with `R x y`. -/
def Finds (R : α → β → Prop) (s : ℕ) : Prop := ∃ f, HasCirc f s ∧ ∀ x, R x (f x)

namespace Finds

theorem weaken (h : Finds R s) (more : s ≤ t) (weaker : ∀ x y, R x y → Q x y) : Finds Q t :=
  h.imp fun _ h => ⟨h.1.mono more, fun x => weaker _ _ (h.2 x)⟩

theorem mono (h : Finds R s) (more : s ≤ t) : Finds R t := h.weaken more fun _ _ => id

/-- Compute `v` once. The rest of the circuit has the input `e x` and its value `v (e x)` on wires. -/
theorem store {v : α → γ} (hv : HasCirc v s)
    (rest : ∀ (X : Type) [Wired X] (e : X → α), IsProj e → IsProj (fun x => v (e x)) → Finds (fun x => R (e x)) t) :
    Finds R (s + t) := by
  let X := {p : α × γ // p.2 = v p.1}
  let _ : Wired X := .comap Subtype.val
  have both : IsProj fun x : X => x.1 := fun j => bit_mem_inputs (α := X) j
  obtain ⟨f, circuit, found⟩ := rest X (·.1.1) both.fst (funext (fun x : X => x.2) ▸ both.snd)
  have first : HasCirc (fun x => (⟨(x, v x), rfl⟩ : X)) (0 + s) := (IsProj.id.hasCirc (s := 0)).prodMk hv
  exact ⟨_, (circuit.comp first).mono (by omega), fun x => found ⟨(x, v x), rfl⟩⟩

/-- The same for a table of at most `N` numbers. -/
theorem storeNumbers [Fintype ι] {f : ι → α → ℕ} (hf : ∀ i, HasNumber b (f i) s) (few : Fintype.card ι ≤ N)
    (rest : ∀ (X : Type) [Wired X] (e : X → α), IsProj e → (∀ i, HasNumber b (fun x => f i (e x)) 0) →
      Finds (fun x => R (e x)) t) : Finds R (N * s + t) :=
  store ((HasCirc.pi_const (f := fun x i => bin b (f i x)) fun i => (hf i).circuit).mono (Nat.mul_le_mul_right s few))
    fun X _ e input table => rest X e input fun i => ⟨fun _ => (hf i).lt _, (isProj_at table i).hasCirc⟩

end Finds

theorem hasCirc_table [Fintype ι] {v : α → ι → β} (h : ∀ i, HasCirc (v · i) s) (few : Fintype.card ι ≤ N) :
    HasCirc v (N * s) := (HasCirc.pi_const h).mono (Nat.mul_le_mul_right s few)

theorem decides_lt (hf : HasNumber b f s) (hg : HasNumber b g t) : Decides (fun x => f x < g x) (4 * b + (s + t)) :=
  ⟨_, (hasCirc_num_lt b).comp (hf.circuit.prodMk hg.circuit), fun x => by
    simp only [hf.num_bin, hg.num_bin, decide_eq_true_eq]⟩

/-- Any function of two small numbers. -/
theorem hasNumber_map₂ (hf : HasNumber a f s) (hg : HasNumber a g t) (F : ℕ → ℕ → ℕ) (small : ∀ u v, F u v < 2 ^ b) :
    HasNumber b (fun x => F (f x) (g x)) (s + t + 2 ^ (a + a) * (a + a + 2 * b)) :=
  ((hf.concat hg).map (fun z => F (z % 2 ^ a) (z / 2 ^ a)) fun _ => small _ _).weaken le_rfl le_rfl fun x => by
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.two_pow_pos a), Nat.mod_eq_of_lt (hf.lt x),
      Nat.div_eq_of_lt (hf.lt x), Nat.zero_add]

theorem card_strings_le {h : ℕ} (short : h ≤ c) : Fintype.card (Fin h → F2) ≤ 2 ^ c := by
  simpa using Nat.pow_le_pow_right two_pos short

/-- A stored number, at an address of at most `c` bits. -/
theorem hasNumber_lookup {h : ℕ} {f : (Fin h → F2) → α → ℕ} (stored : ∀ v, HasNumber b (f v) 0)
    {address : α → Fin h → F2} (computed : HasCirc address t) (short : h ≤ c) :
    HasNumber b (fun x => f (address x) x) (t + 2 ^ c * (c + 2 * b)) where
  lt x := (stored _).lt x
  circuit := (computed.cases fun v => (stored v).circuit).mono
    (Nat.add_le_add_left (Nat.mul_le_mul (card_strings_le short) (by simpa using short)) _)

/-- Among candidates of at most `c` bits, one with the least key. -/
theorem finds_least {T : Finset ι} (nonempty : T.Nonempty) {v : ι → α → β} (each : ∀ i ∈ T, HasCirc (v i) s)
    {key : β → ℕ} (hkey : HasNumber b key 0) (short : len β ≤ c) :
    Finds (fun x y => (∃ i ∈ T, y = v i x) ∧ ∀ i ∈ T, key y ≤ key (v i x)) (T.card * (s + 4 * b + 3 * c)) := by
  induction nonempty using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨v i, (each i (by simp)).mono (by rw [card_singleton]; omega), by simp⟩
  | cons i T new _ ih =>
    obtain ⟨best, circuit, least⟩ := ih fun j old => each j (mem_cons.2 (.inr old))
    have better := (decides_lt (hkey.comp_proj IsProj.id.fst) (hkey.comp_proj IsProj.id.snd)).ite
      (IsProj.id.fst.hasCirc (s := 0)) (IsProj.id.snd.hasCirc (s := 0))
    refine ⟨_, (better.comp ((each i (mem_cons_self ..)).prodMk circuit)).mono
      (by rw [card_cons, Nat.succ_mul T.card]; omega), fun x => ?_⟩
    have := least x
    simp only [mem_cons]
    grind

end EitherKEM.Specified
