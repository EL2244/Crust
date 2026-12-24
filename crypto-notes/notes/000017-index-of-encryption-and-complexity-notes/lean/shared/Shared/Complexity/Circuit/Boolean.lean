import Shared.Complexity.Bits.Affine
import Shared.Complexity.Bits.Shift
import Shared.Complexity.Circuit.Wires

/-! Operations under which Boolean circuits are closed. -/

noncomputable section

namespace Complexity

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {s t : ℕ}

theorem HasCirc.mono {f : α → β} (h : HasCirc f s) (hst : s ≤ t) : HasCirc f t :=
  let ⟨n, hn, hS⟩ := h; ⟨n, hn.trans hst, hS⟩
theorem HasCirc.congr {f g : α → β} (h : HasCirc f s) (e : ∀ x, g x = f x) : HasCirc g s :=
  (funext e : g = f) ▸ h
theorem IsProj.hasCirc {f : α → β} (h : IsProj f) : HasCirc f s := ⟨0, s.zero_le, _, .start, h⟩
theorem hasCirc_F2 {f : α → F2} : HasCirc f s ↔ ∃ n ≤ s, ∃ S, AddGates (inputs α) n S ∧ f ∈ S :=
  ⟨fun ⟨n, hn, S, hS, h⟩ => ⟨n, hn, S, hS, h ()⟩, fun ⟨n, hn, S, hS, h⟩ => ⟨n, hn, S, hS, fun _ => h⟩⟩
theorem hasCirc_bits {f : α → β} : HasCirc (fun x => bits (f x)) s ↔ HasCirc f s :=
  ⟨fun ⟨n, hn, S, hS, h⟩ => ⟨n, hn, S, hS, fun j => h ⟨j, ()⟩⟩, fun ⟨n, hn, S, hS, h⟩ => ⟨n, hn, S, hS, fun j => h j.1⟩⟩
theorem HasCirc.comp {g : β → γ} {f : α → β} (hg : HasCirc g s) (hf : HasCirc f t) :
    HasCirc (fun x => g (f x)) (s + t) := by
  obtain ⟨m, hm, T, hT, hg⟩ := hg
  obtain ⟨n, hn, S, hS, hf⟩ := hf
  obtain ⟨S', hS', -, h⟩ := hS.append hT f <| by
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    exacts [hf j, hS.subset (const_mem_inputs c)]
  exact ⟨_, by omega, S', hS', fun j => h _ (hg j)⟩
theorem HasCirc.comp_proj {g : β → γ} {f : α → β} (hg : HasCirc g s) (hf : IsProj f) :
    HasCirc (fun x => g (f x)) s := hg.comp (hf.hasCirc (s := 0))
theorem IsProj.comp_circ {g : β → γ} {f : α → β} (hg : IsProj g) (hf : HasCirc f s) :
    HasCirc (fun x => g (f x)) s := ((hg.hasCirc (s := 0)).comp hf).mono (by omega)
theorem HasCirc.prodMk {f : α → β} {g : α → γ} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => (f x, g x)) (s + t) := by
  obtain ⟨n, hn, S, hS, hf⟩ := hf
  obtain ⟨m, hm, T, hT, hg⟩ := hg
  obtain ⟨U, hU, hSU, hTU⟩ := hS.union hT
  refine ⟨_, by omega, U, hU, ?_⟩
  rintro (j | j)
  exacts [hSU (hf j), hTU (hg j)]
/-- The value of `f` is computed a single time and then used together with the input. -/
theorem HasCirc.share {f : α → β} {g : α × β → γ} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => g (x, f x)) (s + t) :=
  (hg.comp ((IsProj.id.hasCirc (s := 0)).prodMk hf)).mono (by omega)
theorem HasCirc.pi {ι : Type} [Fintype ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i} {s : ι → ℕ}
    (h : ∀ i, HasCirc (fun x => f x i) (s i)) : HasCirc f (∑ i, s i) := by
  classical
  have key : ∀ T : Finset ι, ∃ n ≤ ∑ i ∈ T, s i, ∃ S, AddGates (inputs α) n S ∧
      ∀ i ∈ T, ∀ j, (fun x => bit j (f x i)) ∈ S := by
    intro T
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
theorem HasCirc.pi_const {ι : Type} [Fintype ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i}
    (h : ∀ i, HasCirc (fun x => f x i) s) : HasCirc f (Fintype.card ι * s) := by
  simpa using HasCirc.pi h
theorem HasCirc.of_bits {f : α → β} (h : ∀ j, HasCirc (fun x => bit j (f x)) s) : HasCirc f (len β * s) :=
  card_idx (α := β) ▸ hasCirc_bits.1 (HasCirc.pi_const h)
theorem HasCirc.op (op : F2 → F2 → F2) {f g : α → F2} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => op (f x) (g x)) (s + t + 1) := by
  obtain ⟨n, hn, S, hS, h⟩ := hf.prodMk hg
  exact hasCirc_F2.2 ⟨n + 1, by omega, _, hS.gate op (h (.inl ())) (h (.inr ())), Set.mem_insert _ _⟩
/-- A binary operation applied to two projections takes a single gate. -/
theorem IsProj.op (op : F2 → F2 → F2) {f g : α → F2} (hf : IsProj f) (hg : IsProj g) :
    HasCirc (fun x => op (f x) (g x)) 1 := (hf.hasCirc (s := 0)).op op (hg.hasCirc (s := 0))
/-- Applying a function of two arguments to two computed values. -/
theorem HasCirc.comp₂ {δ : Type} [Bits δ] {u : ℕ} {φ : β → γ → δ} {f : α → β} {g : α → γ}
    (h : HasCirc (fun p : β × γ => φ p.1 p.2) u) (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => φ (f x) (g x)) (s + t + u) := (h.comp (hf.prodMk hg)).mono (by omega)
theorem HasCirc.mul {f g : α → F2} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x * g x) (s + t + 1) := hf.op (· * ·) hg
theorem HasCirc.add [AddCommGroup β] [LinearBits β] {f g : α → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => f x + g x) (s + t + len β) := by
  refine HasCirc.comp₂ (φ := (· + ·)) ((HasCirc.of_bits fun j => ?_).mono (Nat.mul_one _).le) hf hg
  exact (IsProj.op (· + ·) (IsProj.id.fst.bit j) (IsProj.id.snd.bit j)).congr fun p => LinearBits.bit_add j _ _
theorem HasCirc.smul [AddCommGroup β] [Module F2 β] [LinearBits β] {f : α → F2} {g : α → β} (hf : HasCirc f s)
    (hg : HasCirc g t) : HasCirc (fun x => f x • g x) (s + t + len β) := by
  refine HasCirc.comp₂ (φ := (· • ·)) ((HasCirc.of_bits fun j => ?_).mono (Nat.mul_one _).le) hf hg
  exact (IsProj.op (· * ·) IsProj.id.fst (IsProj.id.snd.bit j)).congr fun p => bit_smul j _ _
theorem HasCirc.sum [AddCommGroup β] [LinearBits β] {ι : Type} (T : Finset ι) {f : ι → α → β}
    (h : ∀ i ∈ T, HasCirc (f i) s) : HasCirc (fun x => ∑ i ∈ T, f i x) (T.card * (s + len β)) := by
  induction T using Finset.cons_induction with
  | empty => exact (IsProj.const 0).hasCirc
  | cons a T ha ih =>
    have := (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))
    exact (this.congr fun x => Finset.sum_cons ha).mono (by rw [Finset.card_cons, Nat.succ_mul]; omega)
/-- A product of literals: a unary operation applied to each factor is absorbed into the gates. -/
theorem HasCirc.prod_unary {ι : Type} (T : Finset ι) (φ : ι → F2 → F2) {f : ι → α → F2}
    (h : ∀ i ∈ T, HasCirc (f i) s) : HasCirc (fun x => ∏ i ∈ T, φ i (f i x)) (T.card * (s + 1)) := by
  induction T using Finset.cons_induction with
  | empty => exact (IsProj.const 1).hasCirc
  | cons a T ha ih =>
    have := (h a (by simp)).op (fun y z => φ a y * z) (ih fun i hi => h i (by simp [hi]))
    exact (this.congr fun x => Finset.prod_cons ha).mono (by rw [Finset.card_cons, Nat.succ_mul]; omega)
theorem HasCirc.prod {ι : Type} (T : Finset ι) {f : ι → α → F2} (h : ∀ i ∈ T, HasCirc (f i) s) :
    HasCirc (fun x => ∏ i ∈ T, f i x) (T.card * (s + 1)) := HasCirc.prod_unary T (fun _ y => y) h
theorem IsAffine.hasCirc {f : α → β} (h : IsAffine f) : HasCirc f (len β * (len α + 1)) := by
  refine HasCirc.of_bits fun j => ?_
  obtain ⟨c, a, e⟩ := isAffine_iff.1 (fun _ => h j : IsAffine fun x => bit j (f x))
  have := ((IsProj.const c).hasCirc (s := 0)).add
    (HasCirc.sum Finset.univ fun i _ => ((IsProj.id.bit i).const_mul (a i)).hasCirc (s := 0))
  exact (this.congr e).mono (by simp [card_idx])
/-- Choosing between two values according to a bit. -/
theorem HasCirc.ite {c : α → F2} {f g : α → β} {u : ℕ} (hc : HasCirc c u) (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => if c x = 1 then f x else g x) (u + s + t + 3 * len β) := by
  have sel : HasCirc (fun p : F2 × β × β => if p.1 = 1 then p.2.1 else p.2.2) (len β * 3) := by
    refine HasCirc.of_bits fun j => ?_
    refine ((IsProj.op (fun y z => if y = 1 then z else 0) IsProj.id.fst (IsProj.id.snd.fst.bit j)).op (· + ·)
      (IsProj.op (fun y z => if y = 1 then 0 else z) IsProj.id.fst (IsProj.id.snd.snd.bit j))).congr fun p => ?_
    split_ifs <;> simp
  exact (sel.comp (hc.prodMk (hf.prodMk hg))).mono (by omega)
/-- Testing whether two computed values are equal. -/
theorem HasCirc.eqTest [Faithful β] [DecidableEq β] {f g : α → β} (hf : HasCirc f s) (hg : HasCirc g t) :
    HasCirc (fun x => if f x = g x then (1 : F2) else 0) (s + t + 2 * len β) := by
  refine HasCirc.comp₂ (φ := fun a b => if a = b then (1 : F2) else 0) ?_ hf hg
  have := HasCirc.prod Finset.univ fun (j : Idx β) _ =>
    IsProj.op (· + · + 1) ((IsProj.id (α := β × β)).fst.bit j) (IsProj.id.snd.bit j)
  exact (this.congr fun p => ite_eq_prod_bits _ _).mono (by simp [card_idx, Nat.mul_comm])
/-- Testing whether the input equals a given constant. -/
theorem hasCirc_eq_const [Faithful β] [DecidableEq β] (b : β) :
    HasCirc (fun a => if a = b then (1 : F2) else 0) (len β) := by
  have := HasCirc.prod_unary Finset.univ (fun j y => y + bit j b + 1) fun (j : Idx β) _ =>
    ((IsProj.id (α := β)).bit j).hasCirc (s := 0)
  exact (this.congr fun a => ite_eq_prod_bits _ _).mono (by simp [card_idx])
/-- Branching on a value that ranges over a finite type. -/
theorem HasCirc.cases {ν : Type} [Bits ν] [Faithful ν] [Fintype ν] {f : ν → α → β} {a : α → ν}
    (ha : HasCirc a t) (h : ∀ v, HasCirc (f v) s) :
    HasCirc (fun x => f (a x) x) (t + Fintype.card ν * (s + len ν + 2 * len β)) := by
  classical
  have := HasCirc.sum Finset.univ fun (v : ν) _ =>
    ((hasCirc_eq_const v).comp_proj (IsProj.id (α := α × ν)).snd).smul
      (hasCirc_bits.2 ((h v).comp_proj IsProj.id.fst))
  refine hasCirc_bits.1 (((ha.share this).congr fun x => by simp).mono (le_of_eq ?_))
  simp only [Finset.card_univ, len_fun, card_idx, len_F2]
  congr 2
  omega
/-- An arbitrary function, computed from its table of values. -/
theorem HasCirc.table [Faithful α] [Fintype α] (f : α → β) : HasCirc f (Fintype.card α * (len α + 2 * len β)) := by
  simpa using HasCirc.cases (f := fun v _ => f v) (IsProj.id.hasCirc (s := 0)) fun v =>
    (IsProj.const (f v)).hasCirc (s := 0)
/-- Table lookup where both the table and the address come from the input. -/
theorem HasCirc.lookup {ν : Type} [Bits ν] [Faithful ν] [Fintype ν] {T : α → ν → β} {a : α → ν}
    (hT : HasCirc T s) (ha : HasCirc a t) :
    HasCirc (fun x => T x (a x)) (s + t + Fintype.card ν * (len ν + 2 * len β)) := by
  refine HasCirc.comp₂ (φ := fun T a => T a) ?_ hT ha
  simpa using HasCirc.cases (f := fun v (p : (ν → β) × ν) => p.1 v) (IsProj.id.snd.hasCirc (s := 0)) fun v =>
    ((IsProj.apply v).comp IsProj.id.fst).hasCirc (s := 0)
/-- A state that is updated in `n` successive steps. -/
theorem HasCirc.iterate {st : ℕ → α → β} {step : ℕ → α × β → β} {n : ℕ} (h0 : HasCirc (st 0) t)
    (hs : ∀ i < n, HasCirc (step i) s) (e : ∀ i < n, ∀ x, st (i + 1) x = step i (x, st i x)) :
    HasCirc (st n) (t + n * s) := by
  induction n with
  | zero => exact h0.mono (by omega)
  | succ n ih =>
    have := (ih (fun i hi => hs i (by omega)) fun i hi => e i (by omega)).share (hs n (by omega))
    exact (this.congr (e n (by omega))).mono (by rw [Nat.succ_mul]; omega)
/-- Values computed in order of rank, each one from the input and the values of smaller rank. -/
theorem HasCirc.rank {ι : Type} [Fintype ι] {δ : ι → Type} [∀ i, Bits (δ i)] (rk : ι → ℕ) {v : α → ∀ i, δ i}
    {step : ∀ i, α × (∀ i, δ i) → δ i} (hs : ∀ i, HasCirc (step i) s)
    (hloc : ∀ i x w w', (∀ j, rk j < rk i → w j = w' j) → step i (x, w) = step i (x, w'))
    (e : ∀ x i, v x i = step i (x, v x)) : HasCirc v (Fintype.card ι * s) := by
  classical
  rcases isEmpty_or_nonempty α with _ | ⟨⟨x₀⟩⟩
  · exact IsProj.hasCirc fun j => .inr ⟨0, Subsingleton.elim _ _⟩
  have key : ∃ w : α → ∀ i, δ i, HasCirc w (Fintype.card ι * s) ∧ ∀ i ∈ Finset.univ, ∀ x, w x i = v x i := by
    refine rank_induction rk (P := fun T => ∃ w : α → ∀ i, δ i, HasCirc w (T.card * s) ∧ ∀ i ∈ T, ∀ x, w x i = v x i)
      ⟨fun _ => v x₀, (IsProj.const _).hasCirc, by simp⟩ ?_
    rintro a T ha hlow ⟨w, hw, hv⟩
    have upd : IsProj fun q : (α × ∀ i, δ i) × δ a => Function.update q.1.2 a q.2 :=
      IsProj.id.fst.snd.update a IsProj.id.snd
    refine ⟨_, (hw.share ((hs a).share (upd.hasCirc (s := 0)))).mono ?_, fun i hi x => ?_⟩
    · rw [Finset.card_insert_of_notMem ha, Nat.succ_mul]; omega
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [Function.update_self, e x i]
        exact hloc i x _ _ fun j hj => hv j (hlow j hj) x
      · exact (Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _).trans (hv i hi x)
  obtain ⟨w, hw, hv⟩ := key
  exact hw.congr fun x => funext fun i => (hv i (Finset.mem_univ i) x).symm

/-- When the input is shifted, the negations are absorbed into the gates, up to a possible negation of the output. -/
theorem HasCirc.exists_comp_shift {D : β → F2} {f : α → β} (h : HasCirc D s) (hf : IsShift f) :
    ∃ u c, HasCirc u s ∧ ∀ x, D (f x) = u x + c := by
  obtain ⟨n, hn, S, hS, hD⟩ := hasCirc_F2.1 h
  obtain ⟨U, hU, hw⟩ := hS.pull_shift (A := inputs α) f fun _ => hf.wire
  obtain ⟨u, hu, c, e⟩ := hw D hD
  exact ⟨u, c, hasCirc_F2.2 ⟨n, hn, U, hU, hu⟩, e⟩

/-- Adding a constant to the input increases the size by one gate. -/
theorem HasCirc.comp_add_const [AddCommGroup α] [LinearBits α] {D : α → F2} (h : HasCirc D s) (c : α) :
    HasCirc (fun x => D (x + c)) (s + 1) :=
  let ⟨_, b, hu, e⟩ := h.exists_comp_shift (IsShift.id.add_const c)
  (hu.op (· + ·) ((IsProj.const b).hasCirc (s := 0))).congr e

/-- Every single output bit has its own circuit of size `t`; the whole output may be very long. -/
def LocalCirc (f : α → β) (t : ℕ) : Prop := ∀ j, HasCirc (fun x => bit j (f x)) t

theorem HasCirc.localCirc {f : α → β} (h : HasCirc f s) : LocalCirc f s := fun j => (IsProj.id.bit j).comp_circ h
theorem LocalCirc.mono {f : α → β} (h : LocalCirc f s) (hst : s ≤ t) : LocalCirc f t := fun j => (h j).mono hst
theorem LocalCirc.congr {f g : α → β} (h : LocalCirc f s) (e : ∀ x, g x = f x) : LocalCirc g s :=
  (funext e : g = f) ▸ h
theorem IsProj.localCirc {f : α → β} (h : IsProj f) : LocalCirc f s := h.hasCirc.localCirc
theorem IsAffine.localCirc {f : α → β} (h : IsAffine f) : LocalCirc f (len α + 1) := fun j =>
  (IsAffine.hasCirc (f := fun x => bit j (f x)) fun _ => h j).mono (by simp)
theorem LocalCirc.hasCirc {f : α → β} (h : LocalCirc f t) : HasCirc f (len β * t) := HasCirc.of_bits h

theorem IsShift.localCirc {f : α → β} (h : IsShift f) : LocalCirc f 1 := fun j => by
  obtain ⟨u, hu, c, e⟩ := h j
  have hu' : IsProj u := fun _ => hu
  exact (IsProj.op (fun a _ => a + c) hu' hu').congr e
theorem IsShift.hasCirc {f : α → β} (h : IsShift f) : HasCirc f (len β) := by simpa using h.localCirc.hasCirc

/-- Converting an encoded value to its one-hot form. -/
theorem localCirc_hot {ν : Type} [Finite ν] [Bits ν] [Faithful ν] : LocalCirc (fun x : ν => (id x : Hot ν)) (len ν) :=
  open Classical in fun v => hasCirc_eq_const v

/-- A map in which every output bit is determined by at most one input bit. -/
theorem localCirc_one {f : α → β}
    (h : ∀ j, ∃ w ∈ inputs α, ∀ x x', w x = w x' → bit j (f x) = bit j (f x')) : LocalCirc f 1 := fun j => by
  classical
  obtain ⟨w, hw, h⟩ := h j
  have hw' : IsProj w := fun _ => hw
  refine (hw'.op (fun b _ => if hb : ∃ x, w x = b then bit j (f hb.choose) else 0) hw').congr fun x => ?_
  have hx : ∃ x', w x' = w x := ⟨x, rfl⟩
  rw [dite_eq_left hx]
  exact h _ _ hx.choose_spec.symm
theorem LocalCirc.comp_proj {g : β → γ} {f : α → β} (hg : LocalCirc g s) (hf : IsProj f) :
    LocalCirc (fun x => g (f x)) s := fun j => (hg j).comp_proj hf
theorem IsProj.comp_local {g : β → γ} {f : α → β} (hg : IsProj g) (hf : LocalCirc f s) :
    LocalCirc (fun x => g (f x)) s := fun j =>
  comp_mem_of_mem_inputs (S := {w | HasCirc w s}) hf (fun c => (IsProj.const c).hasCirc) (hg j)
theorem localCirc_F2 {f : α → F2} : LocalCirc f s ↔ HasCirc f s := ⟨fun h => h (), HasCirc.localCirc⟩
theorem LocalCirc.pi {ι : Type} [Finite ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i}
    (h : ∀ i, LocalCirc (fun x => f x i) s) : LocalCirc f s := fun j => h j.1 j.2
theorem LocalCirc.prodMk {f : α → β} {g : α → γ} (hf : LocalCirc f s) (hg : LocalCirc g s) :
    LocalCirc (fun x => (f x, g x)) s := by
  rintro (j | j)
  exacts [hf j, hg j]
theorem LocalCirc.add [AddCommGroup β] [LinearBits β] {f g : α → β} (hf : LocalCirc f s) (hg : LocalCirc g t) :
    LocalCirc (fun x => f x + g x) (s + t + 1) :=
  fun j => ((hf j).op (· + ·) (hg j)).congr fun _ => LinearBits.bit_add j _ _

theorem LocalCirc.sum [AddCommGroup β] [LinearBits β] {ι : Type} (T : Finset ι) {f : ι → α → β}
    (h : ∀ i ∈ T, LocalCirc (f i) s) : LocalCirc (fun x => ∑ i ∈ T, f i x) (T.card * (s + 1)) := fun j =>
  ((HasCirc.sum T fun i hi => h i hi j).congr fun _ => bit_sum T _ j).mono (by simp)
/-- A single-output circuit of size `s` reads no more than `2 s + 1` input bits. -/
theorem HasCirc.comp_local {D : β → F2} {f : α → β} (hD : HasCirc D s) (hf : LocalCirc f t) :
    HasCirc (fun x => D (f x)) (s + (2 * s + 1) * t) := by
  obtain ⟨n, hn, S, hS, hD⟩ := hasCirc_F2.1 hD
  have := hS.pull_local (A := inputs α) (t := t) f (by
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    exacts [hasCirc_F2.1 (hf j), hasCirc_F2.1 (IsProj.const c).hasCirc]) D hD
  exact (hasCirc_F2.2 this).mono (Nat.add_le_add hn (Nat.mul_le_mul_right _ (by omega)))
theorem LocalCirc.comp {g : β → γ} {f : α → β} (hg : LocalCirc g s) (hf : LocalCirc f t) :
    LocalCirc (fun x => g (f x)) (s + (2 * s + 1) * t) := fun j => (hg j).comp_local hf

/-- A string in which every bit is determined by at most one of the wires `W`. -/
theorem hasCirc_of_wires {J : Type} [Fintype J] {W : α → β} (hW : HasCirc W s)
    {f : α → J → F2} (h : ∀ j, ∃ v : β → F2, IsProj v ∧ ∀ x x', v (W x) = v (W x') → f x j = f x' j) :
    HasCirc f (Fintype.card J + s) := by
  classical
  choose v hv h using h
  let φ (j : J) (b : F2) : F2 := if hb : ∃ x, v j (W x) = b then f hb.choose j else 0
  have gates := (HasCirc.pi_const fun j => (hv j).op (fun b _ => φ j b) (hv j)).mono (Nat.mul_one _).le
  refine (gates.comp hW).congr fun x => funext fun j => ?_
  have hx : ∃ x', v j (W x') = v j (W x) := ⟨x, rfl⟩
  exact (h j _ _ hx.choose_spec.symm).trans (by simp only [φ, dite_eq_left hx])

end Complexity
