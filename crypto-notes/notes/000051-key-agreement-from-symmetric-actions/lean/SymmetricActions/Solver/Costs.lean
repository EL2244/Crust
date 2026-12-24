import SymmetricActions.Circuits
import SymmetricActions.Objects
import Shared.Complexity.PolyTime.Machine.Circuit
import Shared.Complexity.Circuit.Majority

/-! # Sizes up to a polynomial factor

Most of what the solver does costs a polynomial in the number of tuples and tests, and the exponent does not matter. Only the
number of calls to a test, the number of guesses and the last search have to be counted. -/

noncomputable section
namespace SymmetricActions.Solver
open Finset Complexity Cryptography

variable {α α' : Type} {Q : QuantumModel} {e : α → Tree} {R R' : α → ℝ} {X Y Z : α → Type}
  [∀ a, Bits (X a)] [∀ a, Bits (Y a)] [∀ a, Bits (Z a)]

/-- The circuits for `f` have size `R` times a polynomial in the length of the code `e`. They may depend on the parameter in any
way, whether or not the code determines it. -/
def Costs (Q : QuantumModel) (e : α → Tree) (f : ∀ a, X a → Law (Y a)) (R : α → ℝ) : Prop :=
  ∃ s, PBound e s ∧ ∀ a, 1 ≤ R a ∧ Q.Computes (f a) (s a * R a)

/-- The function has Boolean circuits of polynomial size. -/
def Easy (e : α → Tree) (f : ∀ a, X a → Y a) : Prop := ∃ s, PBound e s ∧ ∀ a, HasCirc (f a) (s a)

/-- The elements have polynomially many bits. -/
abbrev Short (e : α → Tree) (X : α → Type) [∀ a, Bits (X a)] : Prop := PBound e fun a => len (X a)

theorem Short.of_pspace [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))] (h : PSpace e X) : Short e X := h.idx.pbound_card

theorem Easy.of_ptime [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))]
    {f : ∀ a, X a → Y a} (h : PTime (ext e X) fun p => f p.1 p.2) (hX : PSpace e X := by ptime)
    (hY : PSpace e Y := by ptime) : Easy e f :=
  h.hasCirc hX hY

theorem Easy.of_isProj {f : ∀ a, X a → Y a} (h : ∀ a, IsProj (f a)) : Easy e f := ⟨_, .const 0, fun a => (h a).hasCirc⟩

theorem Easy.comp {f : ∀ a, X a → Y a} {g : ∀ a, Y a → Z a} (hg : Easy e g) (hf : Easy e f) :
    Easy e fun a x => g a (f a x) :=
  let ⟨_, hs, circ⟩ := hg
  let ⟨_, ht, circ'⟩ := hf
  ⟨_, hs.add ht, fun a => (circ a).comp (circ' a)⟩

namespace Costs
variable {f : ∀ a, X a → Law (Y a)} {s t : α → ℕ}

theorem of_le (hs : PBound e s) (ht : PBound e t) (one : ∀ a, 1 ≤ R a) (h : ∀ a, Q.Computes (f a) (s a * R a + t a)) :
    Costs Q e f R :=
  ⟨_, hs.add ht, fun a => ⟨one a, (h a).mono <| by
    push_cast
    linarith [mul_le_mul_of_nonneg_left (one a) (Nat.cast_nonneg (α := ℝ) (t a))]⟩⟩

theorem mono (h : Costs Q e f R) (le : ∀ a, R a ≤ R' a) : Costs Q e f R' :=
  h.imp fun _ h => ⟨h.1, fun a => ⟨(h.2 a).1.trans (le a), (h.2 a).2.mono (mul_le_mul_of_nonneg_left (le a) (by positivity))⟩⟩

/-- A polynomial factor can be dropped. -/
theorem absorb (h : Costs Q e f R) (ht : PBound e t) (one : ∀ a, 1 ≤ R' a) (le : ∀ a, R a ≤ t a * R' a) : Costs Q e f R' :=
  let ⟨s, hs, h⟩ := h.mono le
  ⟨_, hs.mul ht, fun a => ⟨one a, (h a).2.mono (by push_cast; linarith)⟩⟩

theorem reindex (h : Costs Q e f R) (φ : α' → α) : Costs Q (fun a => e (φ a)) (fun a => f (φ a)) fun a => R (φ a) :=
  let ⟨_, hs, circ⟩ := h
  ⟨_, hs.pull φ .self, fun a => circ (φ a)⟩

/-- A short extra parameter can be wired into the circuit. -/
theorem wire_in {W : α → Type} [∀ a, Coded (W a)] {X Y : (Σ a, W a) → Type} [∀ p, Bits (X p)] [∀ p, Bits (Y p)]
    {f : ∀ p, X p → Law (Y p)} {R : (Σ a, W a) → ℝ} (h : Costs Q (ext e W) f R) (hW : Bounded e W) :
    Costs Q (fun p : Σ a, W a => e p.1) f R :=
  h.imp fun _ h => ⟨h.1.pull_of_size id ((PBound.size.add ((hW.pull Sigma.fst .self).psize Sigma.snd)).add (.const 1)), h.2⟩

theorem bind {g : ∀ a, X a × Y a → Law (Z a)} (hf : Costs Q e f R) (hg : Costs Q e g R) (hX : Short e X) (hY : Short e Y) :
    Costs Q e (fun a x => (f a x).bind fun y => g a (x, y)) R :=
  let ⟨s, hs, hf⟩ := hf
  let ⟨t, ht, hg⟩ := hg
  .of_le (hs.add ht) ((PBound.const 100).mul (hX.add hY)) (fun a => (hf a).1) fun a =>
    ((hf a).2.bind (hg a).2).mono (by push_cast; linarith)

theorem comp {g : ∀ a, Z a → X a} (hf : Costs Q e f R) (hg : Easy e g) (hX : Short e X) :
    Costs Q e (fun a z => f a (g a z)) R :=
  let ⟨s, hs, hf⟩ := hf
  let ⟨t, ht, hg⟩ := hg
  .of_le hs ((PBound.const 200).mul (ht.add hX)) (fun a => (hf a).1) fun a =>
    ((hf a).2.comp (hg a)).mono (by push_cast; linarith)

theorem map {g : ∀ a, X a × Y a → Z a} (hf : Costs Q e f R) (hg : Easy e g) (hX : Short e X) (hY : Short e Y)
    (hZ : Short e Z) : Costs Q e (fun a x => (f a x).map fun y => g a (x, y)) R :=
  let ⟨s, hs, hf⟩ := hf
  let ⟨t, ht, hg⟩ := hg
  .of_le hs ((PBound.const 100).mul (((ht.add hX).add hY).add hZ)) (fun a => (hf a).1) fun a =>
    ((hf a).2.map (hg a)).mono (by push_cast; linarith)

/-- One polynomial serves for all the members of a family. -/
theorem uniformly {ι : α → Type} {f : ∀ a, ι a → X a → Law (Y a)}
    (h : Costs Q (fun p : Σ a, ι a => e p.1) (fun p => f p.1 p.2) fun p => R p.1) :
    ∃ s, PBound e s ∧ ∀ a i, Q.Computes (f a i) (s a * R a) :=
  let ⟨_, ⟨c, le⟩, h⟩ := h
  ⟨_, ⟨c, fun _ => le_rfl⟩, fun a i => (h ⟨a, i⟩).2.mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le ⟨a, i⟩)) (zero_le_one.trans (h ⟨a, i⟩).1))⟩

/-- Polynomially many independent runs. -/
theorem pi {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, Nonempty (Y a)] {f : ∀ a, ι a → X a → Law (Y a)}
    (h : Costs Q (fun p : Σ a, ι a => e p.1) (fun p => f p.1 p.2) fun p => R p.1) (one : ∀ a, 1 ≤ R a)
    (few : PBound e fun a => Fintype.card (ι a)) (hX : Short e X) (hY : Short e Y) :
    Costs Q e (fun a x => Law.pi fun i => f a i x) R :=
  let ⟨s, hs, h⟩ := h.uniformly
  .of_le (few.mul hs) (few.mul ((PBound.const 100).mul (hX.add hY))) one fun a =>
    (QuantumModel.Computes.pi (h a)).mono (by push_cast; linarith)

/-- Running a test `N` times, and computing any function of the number of acceptances, costs about `N` runs. -/
theorem count {f : ∀ a, X a → Law F2} {N β : α → ℕ} (h : Costs Q e f R) (φ : ∀ a, ℕ → Y a) (pos : ∀ a, 0 < N a)
    (hβ : PBound e β) (le : ∀ a, N a ≤ 2 ^ β a) (hX : Short e X) (hY : Short e Y) :
    Costs Q e (fun a x => ((f a x).iid (Fin (N a))).map fun z => φ a #{i | z i = 1}) fun a => N a * R a := by
  obtain ⟨s, hs, h⟩ := h
  -- The count is formed in binary, with `b` digits, and then looked up in a table.
  obtain ⟨b, hb, above, below⟩ : ∃ b, PBound e b ∧ (∀ a, N a < 2 ^ b a) ∧ ∀ a, 2 ^ b a ≤ N a * 2 :=
    ⟨fun a => Nat.log 2 (N a) + 1,
      (hβ.of_le fun a => (Nat.pow_le_pow_iff_right (by decide)).1 ((Nat.pow_log_le_self 2 (pos a).ne').trans (le a))).add (.const 1),
      fun a => Nat.lt_pow_succ_log_self (by decide) _, fun a => Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (pos a).ne')⟩
  obtain ⟨t, ht, counter⟩ : ∃ t, PBound e t ∧ ∀ a, HasCirc (fun p : X a × Str (N a) => φ a #{i | p.2 i = 1}) (N a * t a) := by
    refine ⟨_, (hb.mul (hb.add (.const 2))).add ((PBound.const 2).mul (hb.add ((PBound.const 2).mul hY))), fun a => ?_⟩
    have digits := hasCirc_bin_card (s := 0) (f := fun i (p : X a × Str (N a)) => p.2 i) univ
      (fun i _ => IsProj.hasCirc (by fun_prop)) (b a)
    refine (((HasCirc.table fun d : Str (b a) => φ a (num d)).comp digits).congr fun p => ?_).mono ?_
    · rw [num_bin ((card_finset_fin_le _).trans_lt (above a))]
    · have := Nat.mul_le_mul_right (b a + 2 * len (Y a)) (below a)
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, len_fun, len_F2, card_univ]
      linarith
  refine ⟨_, hs.add ((PBound.const 200).mul (((ht.add hX).add hY).add (.const 1))), fun a => ?_⟩
  have one : (1 : ℝ) ≤ N a := by exact_mod_cast pos a
  refine ⟨one_le_mul_of_one_le_of_one_le one (h a).1,
    ((QuantumModel.Computes.pi fun _ : Fin (N a) => (h a).2).map (counter a)).mono ?_⟩
  have many := mul_le_mul_of_nonneg_left one (by positivity : (0 : ℝ) ≤ len (X a) + len (Y a))
  have large := mul_le_mul_of_nonneg_left (h a).1 (by positivity : (0 : ℝ) ≤ N a * (t a + len (X a) + len (Y a) + 1))
  have slack : (0 : ℝ) ≤ N a * (t a + len (Y a)) := by positivity
  simp only [Fintype.card_fin, len_fun, len_F2]
  push_cast
  linarith

end Costs

/-! ## Trying everything -/

/-- If answers can be checked, then one circuit runs several others and is as good as the best of them. -/
theorem exists_best {X Y ι : Type} [Bits X] [Bits Y] [Nonempty Y] {good : X → Y → Prop} [∀ x y, Decidable (good x y)] {t : ℕ}
    {S : ℝ} (check : HasCirc (fun p : X × Y => if good p.1 p.2 then (1 : F2) else 0) t) {f : ι → X → Law Y}
    (h : ∀ i, Q.Computes (f i) S) (T : Finset ι) :
    ∃ best : X → Law Y, Q.Computes best (#T * (S + 1000 * (t + len X + len Y)) + 100 * len Y) ∧
      ∀ x, ∀ i ∈ T, (f i x).pr (good x) ≤ (best x).pr (good x) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨_, (QuantumModel.Computes.of_hasCirc (s := 0) (IsProj.const (Classical.arbitrary Y)).hasCirc).mono (by simp),
      by simp⟩
  | insert j T new ih =>
    obtain ⟨best, circ, le⟩ := ih
    have pick : HasCirc (fun p : (X × Y) × Y => if good p.1.1 p.1.2 then p.1.2 else p.2) (t + 0 + 0 + 3 * len Y) :=
      ((check.comp_proj IsProj.id.fst).ite IsProj.id.fst.snd.hasCirc IsProj.id.snd.hasCirc).congr fun p => by
        by_cases ok : good p.1.1 p.1.2 <;> simp [ok]
    refine ⟨_, (circ.bind (((h j).comp (s := 0) (IsProj.id (α := X × Y)).fst.hasCirc).map pick)).mono ?_, fun x i hi => ?_⟩
    · rw [card_insert_of_notMem new, len_prod]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) (len X), Nat.cast_nonneg (α := ℝ) (len Y)]
    simp only [Law.pr_bind, Law.pr_map]
    rcases mem_insert.1 hi with rfl | hi
    · exact (Law.ex_const _ _).ge.trans (Law.ex_mono _ fun y => Law.pr_mono _ fun y' ok => by split_ifs <;> assumption)
    · refine (le x i hi).trans (Law.ex_mono _ fun y => ?_)
      by_cases ok : good x y <;> simp [ok, Law.pr_nonneg]

/-- The same for families, where `R'` accounts for the number of circuits that are tried. -/
theorem Costs.best {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, Nonempty (Y a)] {f : ∀ a, ι a → X a → Law (Y a)}
    {good : ∀ a, X a → Y a → Prop} [∀ a x y, Decidable (good a x y)] {u : α → ℕ}
    (h : Costs Q (fun p : Σ a, ι a => e p.1) (fun p => f p.1 p.2) fun p => R p.1)
    (check : Easy e fun a (p : X a × Y a) => if good a p.1 p.2 then (1 : F2) else 0) (hX : Short e X) (hY : Short e Y)
    (hu : PBound e u) (le : ∀ a, 1 ≤ R a ∧ 1 ≤ R' a ∧ Fintype.card (ι a) * R a ≤ u a * R' a) :
    ∃ best : ∀ a, X a → Law (Y a), Costs Q e best R' ∧ ∀ a x i, (f a i x).pr (good a x) ≤ (best a x).pr (good a x) := by
  obtain ⟨s, hs, h⟩ := h.uniformly
  obtain ⟨t, ht, check⟩ := check
  choose best circ good using fun a => exists_best (check a) (h a) univ
  refine ⟨best, .of_le ((hs.add ((PBound.const 1000).mul ((ht.add hX).add hY))).mul hu) ((PBound.const 100).mul hY)
    (fun a => (le a).2.1) fun a => (circ a).mono ?_, fun a x i => good a x i (mem_univ i)⟩
  have each := mul_le_mul_of_nonneg_left (le a).1
    (by positivity : (0 : ℝ) ≤ Fintype.card (ι a) * (t a + len (X a) + len (Y a)))
  have all := mul_le_mul_of_nonneg_left (le a).2.2 (by positivity : (0 : ℝ) ≤ s a + 1000 * (t a + len (X a) + len (Y a)))
  rw [card_univ]
  push_cast
  linarith

end SymmetricActions.Solver
