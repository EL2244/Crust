import Shared.Complexity.Circuit.Boolean
import Shared.Cryptography.Definitions.Attackers

/-!
# Building circuits with an oracle

Sizes add under composition and pairing. An oracle may be answered by a circuit, or by a circuit with another oracle, and
then each gate is replaced by one copy of that circuit.
-/

noncomputable section
namespace Cryptography
open Complexity

variable {Q R Q' R' X Y Z Γ : Type} [Bits Q] [Bits R] [Bits Q'] [Bits R'] [Bits X] [Bits Y] [Bits Z] [Bits Γ] {S T c : ℕ}

theorem OracleWires.input_mem {W : Set ((Q → R) → X → F2)} (h : OracleWires S W) {w : X → F2} (hw : w ∈ inputs X) :
    (fun _ => w) ∈ W := by
  induction h with
  | start => exact ⟨w, hw, rfl⟩
  | gate _ _ _ _ ih => exact .inr ih
  | query _ _ _ _ ih => exact .inr ih

/-- If the bits of `A` are wires, then so is every input wire of a circuit that reads `A`. -/
theorem OracleWires.comp_mem {W : Set ((Q → R) → X → F2)} (h : OracleWires S W) {A : (Q → R) → X → Y}
    (hA : ∀ j, (fun O x => bit j (A O x)) ∈ W) {w : Y → F2} (hw : w ∈ inputs Y) : (fun O x => w (A O x)) ∈ W := by
  rcases hw with ⟨j, rfl⟩ | ⟨b, rfl⟩
  exacts [hA j, h.input_mem (const_mem_inputs b)]

/-- Placing one circuit on top of another. -/
theorem OracleWires.stack {W : Set ((Q → R) → X → F2)} {U : Set ((Q → R) → Y → F2)} (h : OracleWires S W)
    (top : OracleWires T U) {A : (Q → R) → X → Y} (hA : ∀ j, (fun O x => bit j (A O x)) ∈ W) :
    ∃ W', OracleWires (S + T) W' ∧ W ⊆ W' ∧ ∀ u ∈ U, (fun O x => u O (A O x)) ∈ W' := by
  induction top with
  | start => exact ⟨W, h, fun _ m => m, by rintro _ ⟨w, hw, rfl⟩; exact h.comp_mem hA hw⟩
  | gate op _ ha hb ih =>
    obtain ⟨W', h', sub, mem⟩ := ih
    refine ⟨_, .gate op h' (mem _ ha) (mem _ hb), fun _ m => .inr (sub m), ?_⟩
    rintro u (rfl | m)
    exacts [.inl rfl, .inr (mem u m)]
  | query q j _ hq ih =>
    obtain ⟨W', h', sub, mem⟩ := ih
    refine ⟨_, .query (fun O x => q O (A O x)) j h' fun i => mem _ (hq i), fun _ m => .inr (sub m), ?_⟩
    rintro u (rfl | m)
    exacts [.inl rfl, .inr (mem u m)]

/-- A circuit is an oracle circuit that asks nothing. -/
theorem _root_.Complexity.HasCirc.hasOracleCirc {f : X → Y} (h : HasCirc f S) : HasOracleCirc (fun _ : Q → R => f) S := by
  obtain ⟨s, le, U, gates, out⟩ := h
  suffices ∃ W : Set ((Q → R) → X → F2), OracleWires s W ∧ ∀ u ∈ U, (fun _ => u) ∈ W from
    let ⟨W, hW, mem⟩ := this
    ⟨s, le, W, hW, fun j => mem _ (out j)⟩
  clear out le
  induction gates with
  | start => exact ⟨_, .start, fun u m => ⟨u, m, rfl⟩⟩
  | gate op _ ha hb ih =>
    obtain ⟨W, hW, mem⟩ := ih
    refine ⟨_, .gate op hW (mem _ ha) (mem _ hb), ?_⟩
    rintro u (rfl | m)
    exacts [.inl rfl, .inr (mem u m)]

/-- Every bit of `B` is a bit of `A` or a constant. -/
def ReadsOff (B : (Q → R) → X → Z) (A : (Q → R) → X → Y) : Prop :=
  ∀ j, ∃ w ∈ inputs Y, ∀ O x, bit j (B O x) = w (A O x)

namespace HasOracleCirc
variable {A : (Q → R) → X → Y}

theorem mono (h : HasOracleCirc A S) (le : S ≤ T) : HasOracleCirc A T :=
  let ⟨s, hs, rest⟩ := h
  ⟨s, hs.trans le, rest⟩

theorem congr {B : (Q → R) → X → Y} (h : HasOracleCirc A S) (e : ∀ O x, B O x = A O x) : HasOracleCirc B S :=
  (funext fun O => funext (e O) : B = A) ▸ h

theorem of_readsOff {B : (Q → R) → X → Z} (h : HasOracleCirc A S) (reads : ReadsOff B A) : HasOracleCirc B S := by
  obtain ⟨s, le, W, hW, out⟩ := h
  refine ⟨s, le, W, hW, fun j => ?_⟩
  obtain ⟨w, hw, e⟩ := reads j
  simpa only [e] using hW.comp_mem out hw

/-- Rearranging the output costs nothing. -/
theorem proj (h : HasOracleCirc A S) {f : Y → Z} (hf : IsProj f) : HasOracleCirc (fun O x => f (A O x)) S :=
  h.of_readsOff fun j => ⟨_, hf j, fun _ _ => rfl⟩

/-- Running `B` on the output of `A`, and keeping both outputs. -/
theorem andThen {B : (Q → R) → Y → Z} (h : HasOracleCirc A S) (hB : HasOracleCirc B T) :
    HasOracleCirc (fun O x => (A O x, B O (A O x))) (S + T) := by
  obtain ⟨s, hs, W, hW, out⟩ := h
  obtain ⟨t, ht, U, hU, out'⟩ := hB
  obtain ⟨W', h', sub, mem⟩ := hW.stack hU out
  refine ⟨s + t, Nat.add_le_add hs ht, W', h', ?_⟩
  rintro (j | j)
  exacts [sub (out j), mem _ (out' j)]

theorem comp {B : (Q → R) → Y → Z} (hB : HasOracleCirc B T) (h : HasOracleCirc A S) :
    HasOracleCirc (fun O x => B O (A O x)) (T + S) :=
  ((h.andThen hB).proj IsProj.id.snd).mono (Nat.add_comm S T).le

/-- Rearranging the input costs nothing. -/
theorem comp_proj (h : HasOracleCirc A S) {f : Z → X} (hf : IsProj f) : HasOracleCirc (fun O z => A O (f z)) S :=
  h.comp (hf.hasCirc (s := 0)).hasOracleCirc

/-- Running `B` on the input together with the output of `A`. -/
theorem share {B : (Q → R) → X × Y → Z} (h : HasOracleCirc A S) (hB : HasOracleCirc B T) :
    HasOracleCirc (fun O x => B O (x, A O x)) (S + T) :=
  (hB.comp ((IsProj.id.hasCirc (s := 0)).hasOracleCirc.andThen h)).mono (by omega)

theorem prodMk {B : (Q → R) → X → Z} (h : HasOracleCirc A S) (hB : HasOracleCirc B T) :
    HasOracleCirc (fun O x => (A O x, B O x)) (S + T) :=
  h.share ((hB.comp_proj IsProj.id.fst).share
    ((IsProj.id.fst.snd.prodMk IsProj.id.snd).hasCirc (s := 0)).hasOracleCirc)

/-- One bit of an answer costs one gate. -/
theorem queryBit (j : Idx R) : HasOracleCirc (fun (O : Q → R) q => bit j (O q)) 1 :=
  ⟨1, le_rfl, _, .query (fun _ q => q) j .start fun i => ⟨_, bit_mem_inputs i, rfl⟩, fun _ => .inl rfl⟩

theorem pi {ι : Type} [Fintype ι] {δ : ι → Type} [∀ i, Bits (δ i)] {A : (Q → R) → X → ∀ i, δ i}
    (h : ∀ i, HasOracleCirc (fun O x => A O x i) S) : HasOracleCirc A (Fintype.card ι * S) := by
  classical
  suffices ∀ I : Finset ι, HasOracleCirc (fun O x (i : I) => A O x i) (I.card * S) from
    (this .univ).of_readsOff fun j =>
      ⟨_, IsProj.pi (fun i => IsProj.apply (δ := fun i : (Finset.univ : Finset ι) => δ i) ⟨i, Finset.mem_univ i⟩) j,
        fun _ _ => rfl⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨0, Nat.zero_le _, _, .start, fun j => absurd j.1.2 (Finset.notMem_empty _)⟩
  | insert a I ha ih =>
    rw [Finset.card_insert_of_notMem ha, add_one_mul]
    refine (ih.prodMk (h a)).of_readsOff ?_
    rintro ⟨⟨i, hi⟩, j⟩
    rcases Finset.mem_insert.1 hi with rfl | m
    exacts [⟨_, IsProj.id.snd j, fun _ _ => rfl⟩,
      ⟨_, (IsProj.apply (δ := fun i : I => δ i) ⟨i, m⟩).comp IsProj.id.fst j, fun _ _ => rfl⟩]

theorem of_bits (h : ∀ j, HasOracleCirc (fun O x => bit j (A O x)) S) : HasOracleCirc A (len Y * S) :=
  card_idx (α := Y) ▸ (pi (A := fun O x j => bit j (A O x)) h).of_readsOff fun j =>
    ⟨_, IsProj.apply (δ := fun _ : Idx Y => F2) j (), fun _ _ => rfl⟩

/-- A whole answer costs one gate for each of its bits. -/
theorem query : HasOracleCirc (fun (O : Q → R) q => O q) (len R) := (of_bits queryBit).mono (Nat.mul_one _).le

/-- Induction over an oracle circuit, with its wires gathered into one value. -/
theorem induction {P : ∀ (Y : Type) [Bits Y], ((Q → R) → X → Y) → ℕ → Prop} (h : HasOracleCirc A S)
    (start : P X (fun _ x => x) 0)
    (reads : ∀ {Y Z : Type} [Bits Y] [Bits Z] {A B s}, P Y A s → ReadsOff B A → P Z B s)
    (gate : ∀ {Y : Type} [Bits Y] {A s} (op : F2 → F2 → F2), P (Y × F2 × F2) A s →
      P (Y × F2) (fun O x => ((A O x).1, op (A O x).2.1 (A O x).2.2)) (s + 1))
    (query : ∀ {Y : Type} [Bits Y] {A s} (j : Idx R), P (Y × Q) A s →
      P (Y × F2) (fun O x => ((A O x).1, bit j (O (A O x).2))) (s + 1)) : ∃ s ≤ S, P Y A s := by
  obtain ⟨s, le, W, hW, out⟩ := h
  suffices ∀ (Y : Type) [Bits Y] (A : (Q → R) → X → Y), (∀ j, (fun O x => bit j (A O x)) ∈ W) → P Y A s from
    ⟨s, le, this Y A out⟩
  clear out le
  -- A value on the wires `insert w W` is read off from `w` and a value on the wires `W`.
  have split {s W} (hW : OracleWires s W) (w : (Q → R) → X → F2) {Y : Type} [Bits Y] {A : (Q → R) → X → Y}
      (out : ∀ j, (fun O x => bit j (A O x)) ∈ insert w W) : ∃ B : (Q → R) → X → Idx Y → F2,
        (∀ j, (fun O x => B O x j) ∈ W) ∧ ReadsOff A fun O x => (B O x, w O x) := by
    classical
    refine ⟨fun O x j => if (fun O x => bit j (A O x)) ∈ W then bit j (A O x) else 0, fun j => ?_, fun j => ?_⟩
    · dsimp only
      split_ifs with m
      exacts [m, hW.input_mem (const_mem_inputs 0)]
    · rcases out j with e | m
      · exact ⟨_, bit_mem_inputs (α := (Idx Y → F2) × F2) (Sum.inr ()), fun O x => congrFun (congrFun e O) x⟩
      · exact ⟨_, bit_mem_inputs (α := (Idx Y → F2) × F2) (Sum.inl (Sigma.mk j ())), fun O x => (ite_eq_left m).symm⟩
  induction hW with
  | start =>
    refine fun Y _ A out => reads start fun j => ?_
    obtain ⟨w, hw, e⟩ := out j
    exact ⟨w, hw, fun O x => (congrFun (congrFun e O) x).symm⟩
  | @gate s W a b op hW ha hb ih =>
    intro Y _ A out
    obtain ⟨B, old, off⟩ := split hW _ out
    refine reads (gate op (ih _ (fun O x => (B O x, a O x, b O x)) ?_)) off
    rintro (j | _ | _)
    exacts [old j.1, ha, hb]
  | query q j hW hq ih =>
    intro Y _ A out
    obtain ⟨B, old, off⟩ := split hW _ out
    refine reads (query j (ih _ (fun O x => (B O x, q O x)) ?_)) off
    rintro (j | i)
    exacts [old j.1, hq i]

/-- Answering the oracle by a circuit with another oracle. That circuit may read further inputs `γ`, and each bit of its
answer costs `c`. -/
theorem subst_local (h : HasOracleCirc A S) {sim : (Q' → R') → Γ → Q → R}
    (hsim : ∀ j, HasOracleCirc (fun O (p : Γ × Q) => bit j (sim O p.1 p.2)) c) (pos : 0 < c) :
    HasOracleCirc (fun O (p : Γ × X) => A (sim O p.1) p.2) (S * c) := by
  refine (h.induction (P := fun Y _ A s => HasOracleCirc (fun O (p : Γ × X) => A (sim O p.1) p.2) (s * c))
    ?_ ?_ ?_ ?_).elim fun s hs => hs.2.mono (Nat.mul_le_mul_right c hs.1)
  · exact IsProj.id.snd.hasCirc.hasOracleCirc
  · exact fun hA off => hA.of_readsOff fun j => (off j).imp fun w hw => ⟨hw.1, fun _ _ => hw.2 _ _⟩
  · intro Y _ A s op hA
    have top : HasCirc (fun v : Y × F2 × F2 => (v.1, op v.2.1 v.2.2)) (0 + 1) :=
      IsProj.id.fst.hasCirc.prodMk (IsProj.op op IsProj.id.snd.fst IsProj.id.snd.snd)
    exact (top.hasOracleCirc.comp hA).mono (by rw [add_one_mul]; omega)
  · intro Y _ A s j hA
    have ask := (hsim j).comp_proj (f := fun v : (Γ × X) × Y × Q => (v.1.1, v.2.2)) (by fun_prop)
    exact (hA.share ((IsProj.id.snd.fst.hasCirc (s := 0)).hasOracleCirc.prodMk ask)).mono (by rw [add_one_mul]; omega)

/-- Answering the oracle by a circuit of size `c` with another oracle. -/
theorem subst (h : HasOracleCirc A S) {sim : (Q' → R') → Γ → Q → R}
    (hsim : HasOracleCirc (fun O (p : Γ × Q) => sim O p.1 p.2) c) :
    HasOracleCirc (fun O (p : Γ × X) => A (sim O p.1) p.2) (S * (c + 1)) :=
  h.subst_local (fun j => (hsim.proj (IsProj.id.bit j)).mono c.le_succ) c.succ_pos

/-- The same with no further inputs. -/
theorem comp_oracle (h : HasOracleCirc A S) {sim : (Q' → R') → Q → R} (hsim : HasOracleCirc sim c) :
    HasOracleCirc (fun O => A (sim O)) (S * (c + 1)) :=
  (h.subst (Γ := Unit) (sim := fun O _ => sim O) (hsim.comp_proj IsProj.id.snd)).comp_proj
    ((IsProj.const ()).prodMk IsProj.id)

/-- Answering the oracle by a circuit in which each bit of the answer costs `c`. -/
theorem hasCirc_local (h : HasOracleCirc A S) {O : Γ → Q → R} (hO : LocalCirc (fun p : Γ × Q => O p.1 p.2) c) :
    HasCirc (fun p : Γ × X => A (O p.1) p.2) (S * (c + 1)) := by
  refine (h.induction (P := fun Y _ A s => HasCirc (fun p : Γ × X => A (O p.1) p.2) (s * (c + 1)))
    ?_ ?_ ?_ ?_).elim fun s hs => hs.2.mono (Nat.mul_le_mul_right _ hs.1)
  · exact IsProj.id.snd.hasCirc
  · intro Y Z _ _ A B s hA off
    choose w hw e using off
    have read : IsProj fun y (j : Idx Z) => w j y := fun j => hw j.1
    exact hasCirc_bits.1 ((read.comp_circ hA).congr fun _ => funext fun j => e j _ _)
  · intro Y _ A s op hA
    have top : HasCirc (fun v : Y × F2 × F2 => (v.1, op v.2.1 v.2.2)) (0 + 1) :=
      IsProj.id.fst.hasCirc.prodMk (IsProj.op op IsProj.id.snd.fst IsProj.id.snd.snd)
    exact (top.comp hA).mono (by rw [add_one_mul]; omega)
  · intro Y _ A s j hA
    have ask := (hO j).comp_proj (f := fun v : (Γ × X) × Y × Q => (v.1.1, v.2.2)) (by fun_prop)
    exact (hA.share ((IsProj.id.snd.fst.hasCirc (s := 0)).prodMk ask)).mono (by rw [add_one_mul]; omega)

/-- **Answering the oracle by a circuit** of size `c`, which may read further inputs of type `Γ`. -/
theorem hasCirc (h : HasOracleCirc A S) {O : Γ → Q → R} (hO : HasCirc (fun p : Γ × Q => O p.1 p.2) c) :
    HasCirc (fun p : Γ × X => A (O p.1) p.2) (S * (c + 1)) := h.hasCirc_local hO.localCirc

/-- The same with no further inputs. -/
theorem hasCirc_fixed (h : HasOracleCirc A S) {O : Q → R} (hO : HasCirc O c) : HasCirc (A O) (S * (c + 1)) :=
  (h.hasCirc (Γ := Unit) (O := fun _ => O) (hO.comp_proj IsProj.id.snd)).comp_proj ((IsProj.const ()).prodMk IsProj.id)

end HasOracleCirc
end Cryptography
