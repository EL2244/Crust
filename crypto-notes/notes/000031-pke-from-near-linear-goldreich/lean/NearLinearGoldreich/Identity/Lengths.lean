import NearLinearGoldreich.Identity.Cylinders
import NearLinearGoldreich.Update

/-! # Views and their lengths

Small facts about the spaces `Via v`, and a way to count the bits that it takes to write down a value. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich.Shortening
open Finset Pke Pke.NormalForm

variable {Ω ι α β Y : Type} {m n : ℕ}

/-- The tuple y without its entry i. -/
def without (i : ι) (y : ι → α) : {j // j ≠ i} → α := fun j => y j.1

theorem without_eq {i : ι} {y y' : ι → α} : without i y = without i y' ↔ ∀ j, j ≠ i → y j = y' j :=
  ⟨fun h j hj => congrFun h ⟨j, hj⟩, fun h => funext fun j => h j.1 j.2⟩

theorem eq_of_without {i : ι} {y y' : ι → α} (h : without i y = without i y') (hi : y i = y' i) : y = y' :=
  funext fun j => (Classical.em (j = i)).elim (fun e => e ▸ hi) (without_eq.1 h j)

theorem exists_sum_of_mem_iSup [Fintype ι] {U : ι → Submodule F2 (Ω → F2)} {g : Ω → F2} (h : g ∈ ⨆ i, U i) :
    ∃ c : ι → Ω → F2, (∀ i, c i ∈ U i) ∧ g = ∑ i, c i := by
  obtain ⟨c, mem, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp U g).1 h
  exact ⟨c, mem, c.sum_fintype _ fun _ => rfl⟩

/-- A function of a and b is a sum of products of a function of a and a function of b. -/
theorem via_le_mul [Fintype α] {v : Ω → Y} (a : Ω → α) (b : Ω → β) (h : ∀ ω ω', a ω = a ω' → b ω = b ω' → v ω = v ω') :
    Via v ≤ Via a * Via b := fun g hg => by
  classical
  obtain ⟨Φ, eq⟩ := Via.exists_eq (Via.le_via (v' := fun ω => (a ω, b ω))
    (fun ω ω' e => h ω ω' (congrArg Prod.fst e) (congrArg Prod.snd e)) hg)
  rw [show g = ∑ x, (fun ω => if a ω = x then (1 : F2) else 0) * fun ω => Φ (x, b ω) from
    funext fun ω => by simp [eq ω, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun x _ => Submodule.mul_mem_mul (fun ω ω' e => by simp only [e]) fun ω ω' e => by simp only [e]

theorem card_strings (n : ℕ) : Fintype.card (V n) = 2 ^ n := by simp

theorem card_words (u n : ℕ) : Fintype.card (Fin u → V n) = 2 ^ (u * n) := by
  rw [Fintype.card_pi_const, card_strings, ← pow_mul, mul_comm]

theorem card_pair [Fintype α] [Fintype β] (h : Fintype.card α = 2 ^ m) (h' : Fintype.card β = 2 ^ n) :
    Fintype.card (α × β) = 2 ^ (m + n) := by rw [Fintype.card_prod, h, h', pow_add]

/-- Members of a set of at most 2^n elements can be written with n bits. -/
theorem exists_code (α : Type) [Fintype α] (h : Fintype.card α ≤ 2 ^ n) : ∃ code : α → V n, code.Injective :=
  let ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := V n) (h.trans_eq (card_strings n).symm)
  ⟨e, e.injective⟩

/-- A string can be cut into a piece of any given shape α and a remainder. -/
theorem exists_cut (α : Type) [Fintype α] (h : Fintype.card α = 2 ^ m) (c : Ω → V n) :
    ∃ (piece : Ω → α) (rest : Ω → V (n - m)), ∀ ω ω', piece ω = piece ω' → rest ω = rest ω' → c ω = c ω' := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V n) (β := α × V (n - m)) (by
    rw [Fintype.card_prod, h, card_strings, card_strings, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega))
  exact ⟨fun ω => (e (c ω)).1, fun ω => (e (c ω)).2, fun ω ω' h h' => e.injective (Prod.ext h h')⟩

/-- Given b, the value of g can be written with n bits. -/
def Fits (b : Ω → Y) (n : ℕ) (g : Ω → α) : Prop := ∃ code : Ω → V n, ∀ ω ω', code ω = code ω' → b ω = b ω' → g ω = g ω'

namespace Fits
variable {b : Ω → Y} {g : Ω → α} {g' : Ω → β}

theorem bits (g : Ω → V n) : Fits b n g := ⟨g, fun _ _ h _ => h⟩

theorem words {u : ℕ} (g : Ω → Fin u → V n) : Fits b (u * n) g :=
  let ⟨code, inj⟩ := exists_code _ (card_words u n).le
  ⟨fun ω => code (g ω), fun _ _ h _ => inj h⟩

theorem without {u : ℕ} (i : Fin u) (g : Ω → Fin u → V n) : Fits b (u * n - n) fun ω => without i (g ω) :=
  let ⟨code, inj⟩ := exists_code (n := u * n - n) ({j // j ≠ i} → V n) (by
    rw [Fintype.card_fun, card_strings, ← pow_mul, mul_comm, show Fintype.card {j // j ≠ i} = u - 1 by simp, Nat.sub_one_mul])
  ⟨fun ω => code (Shortening.without i (g ω)), fun _ _ h _ => inj h⟩

theorem pair (h : Fits b m g) (h' : Fits b n g') : Fits b (m + n) fun ω => (g ω, g' ω) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  obtain ⟨code, inj⟩ := exists_code _ (card_pair (card_strings m) (card_strings n)).le
  exact ⟨fun ω => code (c ω, c' ω), fun ω ω' e same =>
    Prod.ext (hc ω ω' (congrArg Prod.fst (inj e)) same) (hc' ω ω' (congrArg Prod.snd (inj e)) same)⟩

theorem pi {u : ℕ} {α : Fin u → Type} {g : Ω → ∀ j, α j} (h : ∀ j, Fits b n (g · j)) : Fits b (u * n) g := by
  choose c hc using h
  obtain ⟨code, inj⟩ := words (b := b) fun ω j => c j ω
  exact ⟨code, fun ω ω' e same => funext fun j => hc j ω ω' (congrFun (inj ω ω' e same) j) same⟩

theorem mono (h : Fits b m g) (le : m ≤ n) : Fits b n g := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨code, inj⟩ := exists_code (n := n) (V m) ((card_strings m).trans_le (Nat.pow_le_pow_right two_pos le))
  exact ⟨fun ω => code (c ω), fun ω ω' e => hc ω ω' (inj e)⟩

theorem imp (h : Fits b n g) (det : ∀ ω ω', g ω = g ω' → b ω = b ω' → g' ω = g' ω') : Fits b n g' :=
  let ⟨c, hc⟩ := h
  ⟨c, fun ω ω' e same => det ω ω' (hc ω ω' e same) same⟩

end Fits

/-- Shows that one tuple of values determines another, by congruence and the hypotheses alone. -/
macro "read_off" : tactic =>
  `(tactic| (intro p q h; simp only [Prod.mk.injEq] at h ⊢; grind -ring -linarith -lia -ac -order only))

end NearLinearGoldreich.Shortening
