import Shared.Cryptography.ExtraGates.Wires
import Shared.Complexity.Circuit.Boolean

/-! # The rules for counting gates do not change when there are extra gates

A reduction is built from an attacker, which may use the extra gates, and from ordinary circuits. -/

noncomputable section
namespace Cryptography
open Complexity

variable {G : GateSet} {α β γ : Type} [Bits α] [Bits β] [Bits γ] {s t : ℕ}

/-- An ordinary circuit is a circuit with extra gates. -/
theorem _root_.Complexity.HasCirc.with {f : α → β} (h : HasCirc f s) : HasCircWith G f s :=
  let ⟨n, hn, S, hS, hf⟩ := h; ⟨n, hn, S, hS.with, hf⟩

theorem _root_.Complexity.IsProj.with {f : α → β} (h : IsProj f) : HasCircWith G f s := h.hasCirc.with

@[simp] theorem hasCircWith_noGates {f : α → β} : HasCircWith noGates f s ↔ HasCirc f s := by
  simp only [HasCircWith, HasCirc, addGatesWith_noGates]

theorem hasCircWith_F2 {f : α → F2} : HasCircWith G f s ↔ ∃ n ≤ s, ∃ S, AddGatesWith G (inputs α) n S ∧ f ∈ S :=
  ⟨fun ⟨n, hn, S, hS, h⟩ => ⟨n, hn, S, hS, h ()⟩, fun ⟨n, hn, S, hS, h⟩ => ⟨n, hn, S, hS, fun _ => h⟩⟩

theorem hasCircWith_bits {f : α → β} : HasCircWith G (fun x => bits (f x)) s ↔ HasCircWith G f s :=
  ⟨fun ⟨n, hn, S, hS, h⟩ => ⟨n, hn, S, hS, fun j => h ⟨j, ()⟩⟩, fun ⟨n, hn, S, hS, h⟩ => ⟨n, hn, S, hS, fun j => h j.1⟩⟩

namespace HasCircWith

theorem mono {f : α → β} (h : HasCircWith G f s) (hst : s ≤ t) : HasCircWith G f t :=
  let ⟨n, hn, hS⟩ := h; ⟨n, hn.trans hst, hS⟩

theorem congr {f g : α → β} (h : HasCircWith G f s) (e : ∀ x, g x = f x) : HasCircWith G g s :=
  (funext e : g = f) ▸ h

theorem comp {g : β → γ} {f : α → β} (hg : HasCircWith G g s) (hf : HasCircWith G f t) :
    HasCircWith G (fun x => g (f x)) (s + t) := by
  obtain ⟨m, hm, T, hT, hg⟩ := hg
  obtain ⟨n, hn, S, hS, hf⟩ := hf
  obtain ⟨S', hS', -, h⟩ := hS.append hT f <| by
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    exacts [hf j, hS.subset (const_mem_inputs c)]
  exact ⟨_, by omega, S', hS', fun j => h _ (hg j)⟩

theorem comp_proj {g : β → γ} {f : α → β} (hg : HasCircWith G g s) (hf : IsProj f) :
    HasCircWith G (fun x => g (f x)) s := hg.comp (hf.with (s := 0))

theorem proj_comp {g : β → γ} {f : α → β} (hf : HasCircWith G f s) (hg : IsProj g) :
    HasCircWith G (fun x => g (f x)) s := ((hg.with (s := 0)).comp hf).mono (by omega)

theorem prodMk {f : α → β} {g : α → γ} (hf : HasCircWith G f s) (hg : HasCircWith G g t) :
    HasCircWith G (fun x => (f x, g x)) (s + t) := by
  obtain ⟨n, hn, S, hS, hf⟩ := hf
  obtain ⟨m, hm, T, hT, hg⟩ := hg
  obtain ⟨U, hU, hSU, hTU⟩ := hS.union hT
  refine ⟨_, by omega, U, hU, ?_⟩
  rintro (j | j)
  exacts [hSU (hf j), hTU (hg j)]

/-- The value of `f` is computed once and then used together with the input. -/
theorem share {f : α → β} {g : α × β → γ} (hf : HasCircWith G f s) (hg : HasCircWith G g t) :
    HasCircWith G (fun x => g (x, f x)) (s + t) :=
  (hg.comp ((IsProj.id.with (s := 0)).prodMk hf)).mono (by omega)

theorem pi {ι : Type} [Fintype ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i} {s : ι → ℕ}
    (h : ∀ i, HasCircWith G (fun x => f x i) (s i)) : HasCircWith G f (∑ i, s i) := by
  classical
  have key (T : Finset ι) : ∃ n ≤ ∑ i ∈ T, s i, ∃ S, AddGatesWith G (inputs α) n S ∧
      ∀ i ∈ T, ∀ j, (fun x => bit j (f x i)) ∈ S := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simp, _, .start, by simp⟩
    | insert a T ha ih =>
      obtain ⟨n, hn, S, hS, hT⟩ := ih
      obtain ⟨m, hm, S', hS', ha'⟩ := h a
      obtain ⟨U, hU, h1, h2⟩ := hS.union hS'
      refine ⟨_, by rw [Finset.sum_insert ha]; omega, U, hU, fun i hi j => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      exacts [h2 (ha' j), h1 (hT i hi j)]
  obtain ⟨n, hn, S, hS, hT⟩ := key Finset.univ
  exact ⟨n, hn, S, hS, fun j => hT j.1 (Finset.mem_univ _) j.2⟩

theorem pi_const {ι : Type} [Fintype ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i}
    (h : ∀ i, HasCircWith G (fun x => f x i) s) : HasCircWith G f (Fintype.card ι * s) := by
  simpa using pi h

theorem op (op : F2 → F2 → F2) {f g : α → F2} (hf : HasCircWith G f s) (hg : HasCircWith G g t) :
    HasCircWith G (fun x => op (f x) (g x)) (s + t + 1) :=
  have gate : HasCirc (fun p : F2 × F2 => op p.1 p.2) 1 := IsProj.op op (by fun_prop) (by fun_prop)
  (gate.with.comp (hf.prodMk hg)).mono (by omega)

/-- When the input is shifted, the negations are absorbed into the gates, up to a negation of the output. -/
theorem exists_comp_shift {D : β → F2} {f : α → β} (h : HasCircWith G D s) (hf : IsShift f) :
    ∃ u c, HasCircWith G u s ∧ ∀ x, D (f x) = u x + c := by
  obtain ⟨n, hn, S, hS, hD⟩ := hasCircWith_F2.1 h
  obtain ⟨U, hU, hw⟩ := hS.pull_shift (A := inputs α) f fun _ => hf.wire
  obtain ⟨u, hu, c, e⟩ := hw D hD
  exact ⟨u, c, hasCircWith_F2.2 ⟨n, hn, U, hU, hu⟩, e⟩

/-- A test reads few of its input bits, so only these have to be computed. -/
theorem comp_local {D : β → F2} {f : α → β} (hD : HasCircWith G D s) (hf : LocalCirc f t) :
    HasCircWith G (fun x => D (f x)) (s + (2 * s + 1) * t) := by
  obtain ⟨n, hn, S, hS, hD⟩ := hasCircWith_F2.1 hD
  have := hS.pull_local (A := inputs α) (t := t) f (by
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    exacts [hasCircWith_F2.1 (hf j).with, hasCircWith_F2.1 (IsProj.const c).with]) D hD
  exact (hasCircWith_F2.2 this).mono (Nat.add_le_add hn (Nat.mul_le_mul_right _ (by omega)))

/-- The circuit can be run on any string of bits, whether or not it encodes an element. -/
theorem exists_on_bits {f : α → β} (h : HasCircWith G f s) :
    ∃ F : (Idx α → F2) → Idx β → F2, HasCircWith G F s ∧ ∀ x, F (bits x) = bits (f x) := by
  obtain ⟨n, hn, S, hS, hf⟩ := h
  obtain ⟨T, hT, h⟩ : ∃ T, AddGatesWith G (inputs (Idx α → F2)) n T ∧ ∀ u ∈ S, ∃ v ∈ T, ∀ x, u x = v (bits x) := by
    clear hf hn
    induction hS with
    | start =>
      refine ⟨_, .start, ?_⟩
      rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
      exacts [⟨_, bit_mem_inputs (α := Idx α → F2) (Sigma.mk i ()), fun _ => rfl⟩, ⟨_, const_mem_inputs c, fun _ => rfl⟩]
    | gate op _ ha hb ih =>
      obtain ⟨T, hT, h⟩ := ih
      obtain ⟨a, ha, ea⟩ := h _ ha
      obtain ⟨b, hb, eb⟩ := h _ hb
      refine ⟨_, hT.gate op ha hb, ?_⟩
      rintro u (rfl | hu)
      · exact ⟨_, Set.mem_insert _ _, fun x => congrArg₂ op (ea x) (eb x)⟩
      · exact (h u hu).imp fun _ => .imp_left (Set.mem_insert_of_mem _)
    | extra w k g a neg _ hg ha ih =>
      obtain ⟨T, hT, h⟩ := ih
      choose v hv e using fun i => h _ (ha i)
      refine ⟨_, hT.extra w k g v neg hg hv, ?_⟩
      rintro u (rfl | hu)
      · exact ⟨_, Set.mem_insert _ _, fun x => by simp only [e]⟩
      · exact (h u hu).imp fun _ => .imp_left (Set.mem_insert_of_mem _)
  choose v hv e using fun j => h _ (hf j)
  exact ⟨fun y j => v j y, ⟨n, hn, T, hT, fun j => hv j.1⟩, fun x => funext fun j => (e j x).symm⟩

end HasCircWith
end Cryptography
