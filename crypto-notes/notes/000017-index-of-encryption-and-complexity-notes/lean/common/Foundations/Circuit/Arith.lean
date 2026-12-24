import Foundations.Bits.Degree
import Foundations.Circuit.Boolean

/-! Arithmetic circuits over F2, together with their formal (syntactic) degree. -/

noncomputable section

namespace Pke

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {s t d e : ℕ}

/-- A wire consists of a function together with a bound on its formal degree. -/
abbrev DegWire (X : Type) : Type := (X → F2) × ℕ

/-- `Arith A n S`: starting from the wires `A`, the wires `S` are obtained by `n` sum and product gates. -/
inductive Arith {X : Type} (A : Set (DegWire X)) : ℕ → Set (DegWire X) → Prop
  | start : Arith A 0 A
  | add {n : ℕ} {S : Set (DegWire X)} {a b : DegWire X} :
      Arith A n S → a ∈ S → b ∈ S → Arith A (n + 1) (insert (a.1 + b.1, max a.2 b.2) S)
  | mul {n : ℕ} {S : Set (DegWire X)} {a b : DegWire X} :
      Arith A n S → a ∈ S → b ∈ S → Arith A (n + 1) (insert (a.1 * b.1, a.2 + b.2) S)

/-- The input wires: bits of the input, of degree 1, and constants, of degree 0. -/
def arithInputs (α : Type) [Bits α] : Set (DegWire α) :=
  Set.range (fun i : Idx α => (bit i, 1)) ∪ Set.range fun c : F2 => (fun _ => c, 0)

theorem const_mem_arithInputs (c : F2) : ((fun _ => c), 0) ∈ arithInputs α := .inr ⟨c, rfl⟩

theorem bit_mem_arithInputs (i : Idx α) : (bit i, 1) ∈ arithInputs α := .inl ⟨i, rfl⟩

/-- The function `u` occurs in `S` as a wire whose formal degree is at most `d`. -/
def IsWire {X : Type} (S : Set (DegWire X)) (u : X → F2) (d : ℕ) : Prop := ∃ e ≤ d, (u, e) ∈ S

/-- `f` is computed by an arithmetic circuit with at most `s` gates and outputs of formal degree at most `d`. -/
def HasArith (f : α → β) (s d : ℕ) : Prop :=
  ∃ n ≤ s, ∃ S, Arith (arithInputs α) n S ∧ ∀ j, IsWire S (fun x => bit j (f x)) d

section Wires
variable {X Y : Type} {A S S' : Set (DegWire X)} {B T : Set (DegWire Y)} {n m : ℕ} {u v : X → F2}

theorem IsWire.mono (h : IsWire S u d) (hS : S ⊆ S') (hd : d ≤ e) : IsWire S' u e :=
  let ⟨k, hk, h⟩ := h; ⟨k, hk.trans hd, hS h⟩

theorem Arith.subset (h : Arith A n S) : A ⊆ S := by
  induction h with
  | start => exact subset_rfl
  | add _ _ _ ih | mul _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem Arith.add_wire (h : Arith A n S) (hu : IsWire S u d) (hv : IsWire S v e) :
    ∃ S', Arith A (n + 1) S' ∧ S ⊆ S' ∧ IsWire S' (u + v) (max d e) :=
  let ⟨_, hk, hu⟩ := hu; let ⟨_, hl, hv⟩ := hv
  ⟨_, h.add hu hv, Set.subset_insert _ _, _, max_le_max hk hl, Set.mem_insert _ _⟩

theorem Arith.mul_wire (h : Arith A n S) (hu : IsWire S u d) (hv : IsWire S v e) :
    ∃ S', Arith A (n + 1) S' ∧ S ⊆ S' ∧ IsWire S' (u * v) (d + e) :=
  let ⟨_, hk, hu⟩ := hu; let ⟨_, hl, hv⟩ := hv
  ⟨_, h.mul hu hv, Set.subset_insert _ _, _, Nat.add_le_add hk hl, Set.mem_insert _ _⟩

/-- A second circuit can be appended to a first one when each of its input wires, composed with `f`, is a wire
of the first circuit of degree at most `e` times its own. -/
theorem Arith.append (hA : Arith A n S) (hB : Arith B m T) (f : X → Y) (e : ℕ)
    (hf : ∀ w ∈ B, IsWire S (fun x => w.1 (f x)) (w.2 * e)) :
    ∃ S', Arith A (n + m) S' ∧ S ⊆ S' ∧ ∀ w ∈ T, IsWire S' (fun x => w.1 (f x)) (w.2 * e) := by
  induction hB with
  | start => exact ⟨S, hA, subset_rfl, hf⟩
  | add _ ha hb ih =>
    obtain ⟨U, hU, hSU, hT⟩ := ih
    obtain ⟨U', hU', hsub, hw⟩ := hU.add_wire (hT _ ha) (hT _ hb)
    refine ⟨U', hU', hSU.trans hsub, ?_⟩
    rintro w (rfl | hw')
    · exact hw.mono subset_rfl (max_le (Nat.mul_le_mul_right _ (le_max_left _ _))
        (Nat.mul_le_mul_right _ (le_max_right _ _)))
    · exact (hT w hw').mono hsub le_rfl
  | mul _ ha hb ih =>
    obtain ⟨U, hU, hSU, hT⟩ := ih
    obtain ⟨U', hU', hsub, hw⟩ := hU.mul_wire (hT _ ha) (hT _ hb)
    refine ⟨U', hU', hSU.trans hsub, ?_⟩
    rintro w (rfl | hw')
    · exact hw.mono subset_rfl (Nat.add_mul _ _ _).ge
    · exact (hT w hw').mono hsub le_rfl

/-- Two circuits with common inputs are combined in parallel. -/
theorem Arith.union (hS : Arith A n S) (hS' : Arith A m S') :
    ∃ U, Arith A (n + m) U ∧ S ⊆ U ∧ ∀ u d, IsWire S' u d → IsWire U u d := by
  obtain ⟨U, hU, hsub, h⟩ := hS.append hS' (fun x => x) 1 fun w hw => ⟨w.2, by omega, hS.subset hw⟩
  exact ⟨U, hU, hsub, fun u d ⟨k, hk, hu⟩ => (h _ hu).mono subset_rfl (by simpa using hk)⟩

/-- A sum of products of wires is computed with two gates per term. -/
theorem Arith.sum_mul {ι : Type} (h : Arith A n S) (h0 : IsWire S 0 d) (L : Finset ι) {a b : ι → DegWire X}
    (ha : ∀ l, IsWire S (a l).1 (a l).2) (hb : ∀ l, IsWire S (b l).1 (b l).2) (hd : ∀ l, (a l).2 + (b l).2 ≤ d) :
    ∃ S', Arith A (n + 2 * L.card) S' ∧ S ⊆ S' ∧ IsWire S' (∑ l ∈ L, (a l).1 * (b l).1) d := by
  induction L using Finset.cons_induction with
  | empty => exact ⟨S, h, subset_rfl, h0⟩
  | cons l L hl ih =>
    obtain ⟨U, hU, hsub, hsum⟩ := ih
    obtain ⟨U₁, hU₁, h₁, hmul⟩ := hU.mul_wire ((ha l).mono hsub le_rfl) ((hb l).mono hsub le_rfl)
    obtain ⟨U₂, hU₂, h₂, hadd⟩ := hU₁.add_wire hmul (hsum.mono h₁ le_rfl)
    rw [Finset.card_cons, Finset.sum_cons]
    exact ⟨U₂, hU₂, hsub.trans (h₁.trans h₂), hadd.mono subset_rfl (max_le (hd l) le_rfl)⟩

theorem Arith.circuit (h : Arith A n S) : Circuit (Prod.fst '' A) n (Prod.fst '' S) := by
  induction h with
  | start => exact .start
  | add _ ha hb ih => exact Set.image_insert_eq ▸ ih.gate (· + ·) ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
  | mul _ ha hb ih => exact Set.image_insert_eq ▸ ih.gate (· * ·) ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩

end Wires

theorem Arith.isWire_const {n : ℕ} {S : Set (DegWire α)} (h : Arith (arithInputs α) n S) (c : F2) :
    IsWire S (fun _ => c) d := ⟨0, d.zero_le, h.subset (.inr ⟨c, rfl⟩)⟩

theorem HasArith.hasCirc {f : α → β} (h : HasArith f s d) : HasCirc f s := by
  obtain ⟨n, hn, S, hS, h⟩ := h
  have e : Prod.fst '' arithInputs α = inputs α := by
    rw [arithInputs, Set.image_union, ← Set.range_comp, ← Set.range_comp]; rfl
  exact ⟨n, hn, _, e ▸ hS.circuit, fun j => let ⟨_, _, hj⟩ := h j; Set.mem_image_of_mem Prod.fst hj⟩
theorem HasArith.degLE {f : α → β} (h : HasArith f s d) (j : Idx β) : DegLE (fun x => bit j (f x)) d := by
  obtain ⟨n, -, S, hS, h⟩ := h
  have key : ∀ w ∈ S, DegLE w.1 w.2 := by
    clear h
    induction hS with
    | start =>
      rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
      exacts [DegLE.bit i, DegLE.const c]
    | add _ ha hb ih =>
      rintro w (rfl | hw)
      exacts [((ih _ ha).mono (le_max_left _ _)).add ((ih _ hb).mono (le_max_right _ _)), ih w hw]
    | mul _ ha hb ih =>
      rintro w (rfl | hw)
      exacts [(ih _ ha).mul (ih _ hb), ih w hw]
  obtain ⟨k, hk, hj⟩ := h j
  exact (key _ hj).mono hk
theorem HasArith.mono {f : α → β} (h : HasArith f s d) (hs : s ≤ t) (hd : d ≤ e) : HasArith f t e :=
  let ⟨n, hn, S, hS, h⟩ := h; ⟨n, hn.trans hs, S, hS, fun j => (h j).mono subset_rfl hd⟩
theorem HasArith.congr {f g : α → β} (h : HasArith f s d) (e : ∀ x, g x = f x) : HasArith g s d :=
  (funext e : g = f) ▸ h
theorem HasArith.const (c : β) : HasArith (fun _ : α => c) s d :=
  ⟨0, s.zero_le, _, .start, fun _ => Arith.start.isWire_const _⟩
theorem IsProj.hasArith {f : α → β} (h : IsProj f) : HasArith f 0 1 := by
  refine ⟨0, le_rfl, _, .start, fun j => ?_⟩
  rcases h j with ⟨i, e⟩ | ⟨c, e⟩
  exacts [⟨1, le_rfl, .inl ⟨i, Prod.ext e rfl⟩⟩, e ▸ Arith.start.isWire_const c]
theorem HasArith.comp {g : β → γ} {f : α → β} (hg : HasArith g s d) (hf : HasArith f t e) :
    HasArith (fun x => g (f x)) (s + t) (d * e) := by
  obtain ⟨m, hm, T, hT, hg⟩ := hg
  obtain ⟨n, hn, S, hS, hf⟩ := hf
  obtain ⟨S', hS', -, h⟩ := hS.append hT f e <| by
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    exacts [(hf j).mono subset_rfl (Nat.one_mul e).ge, hS.isWire_const c]
  refine ⟨_, by omega, S', hS', fun j => ?_⟩
  obtain ⟨k, hk, hj⟩ := hg j
  exact (h _ hj).mono subset_rfl (Nat.mul_le_mul_right _ hk)
theorem HasArith.comp_proj {g : β → γ} {f : α → β} (hg : HasArith g s d) (hf : IsProj f) :
    HasArith (fun x => g (f x)) s d := (hg.comp hf.hasArith).mono le_rfl (by omega)
theorem IsProj.comp_arith {g : β → γ} {f : α → β} (hg : IsProj g) (hf : HasArith f s d) :
    HasArith (fun x => g (f x)) s d := (hg.hasArith.comp hf).mono (by omega) (by omega)
theorem HasArith.prodMk {f : α → β} {g : α → γ} (hf : HasArith f s d) (hg : HasArith g t d) :
    HasArith (fun x => (f x, g x)) (s + t) d := by
  obtain ⟨n, hn, S, hS, hf⟩ := hf
  obtain ⟨m, hm, T, hT, hg⟩ := hg
  obtain ⟨U, hU, hSU, hTU⟩ := hS.union hT
  refine ⟨_, by omega, U, hU, ?_⟩
  rintro (j | j)
  exacts [(hf j).mono hSU le_rfl, hTU _ _ (hg j)]
theorem HasArith.pi_const {ι : Type} [Fintype ι] {δ : ι → Type} [∀ i, Bits (δ i)] {f : α → ∀ i, δ i}
    (h : ∀ i, HasArith (fun x => f x i) s d) : HasArith f (Fintype.card ι * s) d := by
  have key : ∀ T : Finset ι, ∃ n ≤ T.card * s, ∃ S, Arith (arithInputs α) n S ∧
      ∀ i ∈ T, ∀ j, IsWire S (fun x => bit j (f x i)) d := by
    intro T
    induction T using Finset.cons_induction with
    | empty => exact ⟨0, by simp, _, .start, by simp⟩
    | cons a T ha ih =>
      obtain ⟨n, hn, S, hS, hT⟩ := ih
      obtain ⟨m, hm, S', hS', ha'⟩ := h a
      obtain ⟨U, hU, h1, h2⟩ := hS.union hS'
      refine ⟨_, by rw [Finset.card_cons, Nat.succ_mul]; omega, U, hU, fun i hi j => ?_⟩
      rcases Finset.mem_cons.1 hi with rfl | hi
      exacts [h2 _ _ (ha' j), (hT i hi j).mono h1 le_rfl]
  obtain ⟨n, hn, S, hS, hT⟩ := key Finset.univ
  exact ⟨n, hn, S, hS, fun j => hT j.1 (Finset.mem_univ _) j.2⟩
theorem HasArith.of_bits {f : α → β} (h : ∀ j, HasArith (fun x => bit j (f x)) s d) : HasArith f (len β * s) d :=
  let ⟨n, hn, S, hS, hf⟩ := HasArith.pi_const (f := fun x j => bit j (f x)) h
  ⟨n, card_idx (α := β) ▸ hn, S, hS, fun j => hf ⟨j, ()⟩⟩
theorem HasArith.add [AddCommGroup β] [LinearBits β] {f g : α → β} (hf : HasArith f s d) (hg : HasArith g t d) :
    HasArith (fun x => f x + g x) (s + t + len β) d := by
  have xor : HasArith (fun p : β × β => p.1 + p.2) (len β * 1) 1 := by
    refine HasArith.of_bits fun j => ?_
    obtain ⟨S, hS, -, h⟩ := (Arith.start (A := arithInputs (β × β))).add_wire
      ⟨1, le_rfl, .inl ⟨.inl j, rfl⟩⟩ ⟨1, le_rfl, .inl ⟨.inr j, rfl⟩⟩
    exact HasArith.congr ⟨1, le_rfl, S, hS, fun _ => h⟩ fun p => LinearBits.bit_add j p.1 p.2
  exact (xor.comp (hf.prodMk hg)).mono (by omega) (by omega)
theorem HasArith.mul {f g : α → F2} (hf : HasArith f s d) (hg : HasArith g t e) :
    HasArith (fun x => f x * g x) (s + t + 1) (d + e) := by
  obtain ⟨n, hn, S, hS, hf⟩ := hf
  obtain ⟨m, hm, T, hT, hg⟩ := hg
  obtain ⟨U, hU, hSU, hTU⟩ := hS.union hT
  obtain ⟨V, hV, -, h⟩ := hU.mul_wire ((hf ()).mono hSU le_rfl) (hTU _ _ (hg ()))
  exact ⟨_, by omega, V, hV, fun _ => h⟩
theorem HasArith.sum [AddCommGroup β] [LinearBits β] {ι : Type} (T : Finset ι) {f : ι → α → β}
    (h : ∀ i ∈ T, HasArith (f i) s d) : HasArith (fun x => ∑ i ∈ T, f i x) (T.card * (s + len β)) d := by
  induction T using Finset.cons_induction with
  | empty => exact HasArith.const 0
  | cons a T ha ih =>
    have := (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))
    exact (this.congr fun x => Finset.sum_cons ha).mono (by rw [Finset.card_cons, Nat.succ_mul]; omega) le_rfl
theorem HasArith.prod {ι : Type} (T : Finset ι) {f : ι → α → F2} (h : ∀ i ∈ T, HasArith (f i) s d) :
    HasArith (fun x => ∏ i ∈ T, f i x) (T.card * (s + 1)) (T.card * d) := by
  induction T using Finset.cons_induction with
  | empty => exact HasArith.const 1
  | cons a T ha ih =>
    have := (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))
    exact (this.congr fun x => Finset.prod_cons ha).mono (by rw [Finset.card_cons, Nat.succ_mul]; omega)
      (by rw [Finset.card_cons, Nat.succ_mul]; omega)
theorem IsAffine.hasArith {f : α → β} (h : IsAffine f) : HasArith f (len β * (len α + 1)) 1 := by
  refine HasArith.of_bits fun j => ?_
  obtain ⟨c, a, e⟩ := isAffine_iff.1 (fun _ => h j : IsAffine fun x => bit j (f x))
  have := (HasArith.const (s := 0) c).add
    (HasArith.sum Finset.univ fun i _ => ((IsProj.id.bit i).const_mul (a i)).hasArith)
  exact (this.congr e).mono (by simp [card_idx]) le_rfl
/-- Choosing between two values according to a bit. -/
theorem HasArith.ite {c f g : α → F2} {u : ℕ} (hc : HasArith c u e) (hf : HasArith f s d) (hg : HasArith g t d) :
    HasArith (fun x => if c x = 1 then f x else g x) (2 * u + s + t + 4) (e + d) :=
  (((hc.mul hf).add ((hc.add (.const (s := 0) 1)).mul hg)).congr fun _ => F2.ite_one ..).mono
    (by simp only [len_F2]; omega) le_rfl
/-- Testing whether the input equals a given constant. -/
theorem hasArith_eq_const [Faithful β] [DecidableEq β] (b : β) :
    HasArith (fun a => if a = b then (1 : F2) else 0) (2 * len β) (len β) := by
  have := HasArith.prod Finset.univ fun (j : Idx β) _ =>
    ((IsProj.id (α := β)).bit j).hasArith.add (.const (s := 0) (bit j b + 1))
  exact (this.congr fun a => by simp only [ite_eq_prod_bits, add_assoc]).mono (by simp [card_idx, Nat.mul_comm])
    (by simp [card_idx])
/-- A state that is updated in `n` successive steps. -/
theorem HasArith.iterate {st : ℕ → α → β} {step : α × β → β} (h0 : HasArith (st 0) t 1) (hs : HasArith step s d)
    (hd : 1 ≤ d) (e : ∀ i x, st (i + 1) x = step (x, st i x)) (n : ℕ) : HasArith (st n) (t + n * s) (d ^ n) := by
  induction n with
  | zero => exact h0.mono (by omega) (by simp)
  | succ n ih =>
    have := hs.comp ((IsProj.id.hasArith.mono le_rfl (Nat.one_le_pow _ _ hd)).prodMk ih)
    exact (this.congr (e n)).mono (by rw [Nat.succ_mul]; omega) (Nat.pow_succ').ge
theorem HasArith.affine_mul {f g : α → F2} (hf : IsAffine f) (hg : HasArith g s d) :
    HasArith (fun x => f x * g x) (s + len α + 2) (d + 1) :=
  (hf.hasArith.mul hg).mono (by rw [len_F2]; omega) (by omega)
/-- Shared values, each with its own degree: the bit `v i`, of formal degree `dg i`, is a sum of at most `k`
products of two factors, each an input wire or a value of smaller rank. -/
theorem HasArith.rank {ι : Type} [Fintype ι] (rk dg : ι → ℕ) {v : ι → α → F2} {k : ℕ}
    (h : ∀ i, ∃ (a b : Fin k → DegWire α), (∀ x, v i x = ∑ l, (a l).1 x * (b l).1 x) ∧
      (∀ l, (a l).2 + (b l).2 ≤ dg i) ∧
      ∀ w ∈ Set.range a ∪ Set.range b, w ∈ arithInputs α ∨ ∃ j, rk j < rk i ∧ w = (v j, dg j))
    (hd : ∀ i, dg i ≤ d) : HasArith (fun x i => v i x) (Fintype.card ι * (2 * k)) d := by
  classical
  have key : ∃ S, Arith (arithInputs α) (Fintype.card ι * (2 * k)) S ∧ ∀ i ∈ Finset.univ, IsWire S (v i) (dg i) := by
    refine rank_induction rk
      (P := fun T => ∃ S, Arith (arithInputs α) (T.card * (2 * k)) S ∧ ∀ i ∈ T, IsWire S (v i) (dg i))
      ⟨_, by simpa using Arith.start, by simp⟩ ?_
    rintro i T hi hlow ⟨S, hS, hT⟩
    obtain ⟨a, b, hv, hdeg, hw⟩ := h i
    have wire : ∀ w ∈ Set.range a ∪ Set.range b, IsWire S w.1 w.2 := fun w hw' => by
      rcases hw w hw' with h | ⟨j, hj, rfl⟩
      exacts [⟨_, le_rfl, hS.subset h⟩, hT j (hlow j hj)]
    obtain ⟨U, hU, hsub, hsum⟩ := hS.sum_mul (hS.isWire_const 0) Finset.univ (fun l => wire _ (.inl ⟨l, rfl⟩))
      (fun l => wire _ (.inr ⟨l, rfl⟩)) hdeg
    refine ⟨U, by simpa [Finset.card_insert_of_notMem hi, Nat.succ_mul] using hU, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · have e : v j = ∑ l, (a l).1 * (b l).1 := funext fun x => by simp [hv x]
      exact e ▸ hsum
    · exact (hT j hj).mono hsub le_rfl
  obtain ⟨S, hS, hv⟩ := key
  exact ⟨_, le_rfl, S, hS, fun j => (hv j.1 (Finset.mem_univ _)).mono subset_rfl (hd _)⟩

end Pke
