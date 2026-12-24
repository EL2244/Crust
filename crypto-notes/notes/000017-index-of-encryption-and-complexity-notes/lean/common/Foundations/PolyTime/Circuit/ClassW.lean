import Foundations.Circuit.ClassW
import Foundations.PolyTime.Bits.Affine
import Foundations.PolyTime.Circuit.Xor
import Foundations.PolyTime.Search.Numbering

/-! The class W: uniform families of layered circuits. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {X Y Z ι : α → Type} [∀ a, Bits (X a)]
  [∀ a, Coded (Idx (X a))] [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Bits (Z a)] [∀ a, Coded (Idx (Z a))]
  [∀ a, Coded (ι a)]
variable {r r' : ℕ} {n n' m m' : α → ℕ}

/-- Circuits of class W that are written down in polynomial time. The gates `G a` lie in `r` layers with at
most `n a` gates each, and every gate is a computed function of a list of at most `m a` XORs of wires
from below. -/
def UW (e : α → Tree) (f : ∀ a, X a → Y a) (r : ℕ) (n m : α → ℕ) : Prop :=
  ∃ (G : α → Type) (_ : ∀ a, Coded (G a)) (_ : ∀ a, Fintype (G a)) (lay : ∀ a, G a → Fin r)
    (ins : ∀ a, G a → List (Option (Idx (X a)) ⊕ G a → F2)) (φ : ∀ a, G a → List F2 → F2)
    (out : ∀ a, Idx (Y a) → Option (Idx (X a)) ⊕ G a → F2) (val : ∀ a, G a → X a → F2),
    (Listed e fun a => Idx (X a)) ∧ PTime e lay ∧ PTime e ins ∧
    (PTime (ext e fun a => G a × List F2) fun p => φ p.1 p.2.1 p.2.2) ∧
    (PTime (ext e fun a => Idx (Y a)) fun p => out p.1 p.2) ∧ ∀ a,
      (∀ l, (Finset.univ.filter fun g => lay a g = l).card ≤ n a) ∧ (∀ g, (ins a g).length ≤ m a) ∧
      (∀ g, ∀ c ∈ ins a g, ∀ g', c (.inr g') ≠ 0 → lay a g' < lay a g) ∧
      (∀ g x, val a g x = φ a g ((ins a g).map fun c => xorVal c (val a) x)) ∧
      ∀ x j, bit j (f a x) = xorVal (out a j) (val a) x

variable {f : ∀ a, X a → Y a}
theorem UW.inW (h : UW e f r n m) (a : α) : InW (f a) r (n a) (m a) := by
  obtain ⟨G, _, _, lay, ins, φ, out, val, -, -, -, -, -, h⟩ := h
  obtain ⟨card, fan, low, gate, eq⟩ := h a
  have below : ∀ l ≤ r, ∃ S, Layers (WideGate (m a)) (n a) (inputs (X a)) l S ∧ ∀ g, lay a g < l → val a g ∈ S := by
    intro l hl
    induction l with
    | zero => exact ⟨_, .start, nofun⟩
    | succ l ih =>
      obtain ⟨S, hS, mem⟩ := ih (Nat.le_of_succ_le hl)
      have wide (g : {g // lay a g = ⟨l, hl⟩}) : WideGate (m a) S (val a g) := by
        have := WideGate.of_card (S := S) (κ := Fin (ins a g).length) (by simpa using fan g)
          (w := fun i => xorVal (ins a g)[i.1] (val a))
          (fun i => xorVal_mem_affSpan hS.subset fun g' h => mem g' (g.2 ▸ low g _ (List.getElem_mem _) g' h :
            lay a g' < ⟨l, hl⟩)) fun y => φ a g (List.ofFn y)
        convert this using 2 with x
        rw [gate, List.ofFn_getElem_eq_map _ fun c => xorVal c (val a) x]
      obtain ⟨T, hT, sub, top⟩ := hS.layer_of_card_le (by simpa [Fintype.card_subtype] using card ⟨l, hl⟩) _ wide
        (WideGate.idle _ S)
      refine ⟨T, hT, fun g hg => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hg with lt | eq
      exacts [sub (mem g lt), top ⟨g, Fin.ext eq⟩]
  obtain ⟨S, hS, mem⟩ := below r le_rfl
  exact ⟨S, hS, fun j => funext (eq · j) ▸ xorVal_mem_affSpan hS.subset fun g _ => mem g (lay a g).2⟩

theorem UW.listed (h : UW e f r n m) : Listed e fun a => Idx (X a) :=
  let ⟨_, _, _, _, _, _, _, _, hX, _⟩ := h
  hX

theorem UW.pull (h : UW e f r n m) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    UW e' (fun a => f (φ a)) r (fun a => n (φ a)) fun a => m (φ a) :=
  let ⟨_, _, _, _, _, _, _, _, hX, hlay, hins, hψ, hout, h⟩ := h
  ⟨_, _, _, _, _, _, _, _, hX.pull φ hφ, hlay.pull φ hφ, hins.pull φ hφ, hψ.pull _ (hφ.ext_map _),
    hout.pull _ (hφ.ext_map _), fun a => h (φ a)⟩

theorem UW.mono (h : UW e f r n m) (hr : r ≤ r') (hn : ∀ a, n a ≤ n' a) (hm : ∀ a, m a ≤ m' a) :
    UW e f r' n' m' := by
  obtain ⟨G, _, _, lay, ins, φ, out, val, hX, hlay, hins, hφ, hout, h⟩ := h
  have := hlay.listed
  refine ⟨G, inferInstance, inferInstance, fun a g => (lay a g).castLE hr, ins, φ, out, val, hX, by ptime, hins, hφ,
    hout, fun a => ?_⟩
  obtain ⟨card, fan, low, rest⟩ := h a
  exact ⟨fun l => (card_filter_comp_eq_le (Fin.castLE_injective hr) card l).trans (hn a), fun g => (fan g).trans (hm a),
    fun g c hc g' h => low g c hc g' h, rest⟩

theorem UW.congr {g : ∀ a, X a → Y a} (h : UW e f r n m) (eq : ∀ a x, g a x = f a x) : UW e g r n m :=
  (funext fun a => funext (eq a) : g = f) ▸ h

theorem UAffine.uW (h : UAffine e f) (hX : Listed e fun a => Idx (X a)) : UW e f r n m := by
  obtain ⟨c, hc, eq⟩ := h.exists_coeff
  refine ⟨fun _ => Empty, inferInstance, inferInstance, fun _ => nofun, fun _ => nofun, fun _ => nofun,
    fun a j => Sum.elim (c a j) nofun, fun _ => nofun, hX, ?_, ?_, ?_, by ptime,
    fun a => ⟨by simp, nofun, nofun, nofun, fun x j => by simp [xorVal, eq]⟩⟩
  iterate 2 exact .lam (.const _) (PTree.self.congr fun p => nomatch p.2)
  exact PTree.self.congr fun p => nomatch p.2.1

theorem UW.comp {g : ∀ a, Y a → Z a} (hg : UW e g r n m) (hf : UW e f r' n m) :
    UW e (fun a x => g a (f a x)) (r + r') n m := by
  obtain ⟨G, _, _, lay, ins, φ, out, val, hY, hlay, hins, hφ, hout, hg⟩ := hg
  obtain ⟨G', _, _, lay', ins', φ', out', val', hX, hlay', hins', hφ', hout', hf⟩ := hf
  classical
  have := hlay.listed
  have := hlay'.listed
  -- each input of the upper circuit is an output of the lower circuit
  let M (a) : Option (Idx (Y a)) ⊕ G a → Option (Idx (X a)) ⊕ G a ⊕ G' a → F2 :=
    Sum.elim (fun o => pushXor .inr (withOne (out' a) o)) fun g => Pi.single (.inr (.inl g)) 1
  have hM : PTime e M := by unfold M; ptime
  let all (a) : G a ⊕ G' a → X a → F2 := Sum.elim (fun g x => val a g (f a x)) (val' a)
  have upper (a x c) : xorVal (substXor (M a) c) (all a) x = xorVal c (val a) (f a x) := by
    refine xorVal_substXor_of_eq ?_ c
    rintro (o | g)
    · exact (xorVal_pushXor (fun _ => rfl) _).trans (xorVal_withOne ((hf a).2.2.2.2 x) o)
    · exact (xorVal_single ..).trans (one_mul _)
  have lower (a x c) : xorVal (pushXor .inr c) (all a) x = xorVal c (val' a) x := xorVal_pushXor (fun _ => rfl) c
  refine ⟨fun a => G a ⊕ G' a, inferInstance, inferInstance,
    fun a => Sum.elim (fun g => (lay a g).addNat r') fun g => (lay' a g).castLE (Nat.le_add_left r' r),
    fun a => Sum.elim (fun g => (ins a g).map (substXor (M a))) fun g => (ins' a g).map (pushXor .inr),
    fun a g l => Sum.elim (φ a · l) (φ' a · l) g, fun a j => substXor (M a) (out a j), all, hX,
    .sumElimTable (.lam ‹_› (PTime.addNat (by ptime) (.const r'))) (by ptime), by ptime,
    by ptime, by ptime, fun a => ?_⟩
  obtain ⟨card, fan, low, gate, eq⟩ := hg a
  obtain ⟨card', fan', low', gate', -⟩ := hf a
  refine ⟨fun l => ?_, by rintro (g | g) <;> simp [fan, fan'], ?_, ?_, fun x j => (eq _ j).trans (upper ..).symm⟩
  · rw [card_filter_sum]
    by_cases hl : l < r'
    · rw [Finset.filter_false_of_mem fun g _ eq => by simp [← eq] at hl, Finset.card_empty, zero_add]
      exact card_filter_comp_eq_le (Fin.castLE_injective (Nat.le_add_left r' r)) card' l
    · rw [add_comm, Finset.filter_false_of_mem fun g _ eq => by simp [← eq] at hl, Finset.card_empty, zero_add]
      exact card_filter_comp_eq_le (Fin.strictMono_addNat r').injective card l
  · rintro (g | g) _ mem w hw <;> obtain ⟨c, hc, rfl⟩ := List.mem_map.1 mem
    · obtain g' | g' := w
      · obtain ⟨o | k, hk, hw⟩ := exists_of_substXor_ne_zero hw
        · obtain ⟨_, -, ⟨⟩⟩ := exists_of_pushXor_ne_zero hw
        · obtain rfl : g' = k := by simpa [M, Pi.single_apply] using hw
          exact Nat.add_lt_add_right (low g c hc _ hk) r'
      · exact (lay' a g').2.trans_le (Nat.le_add_left ..)
    · obtain ⟨g', hg', rfl⟩ := exists_of_pushXor_ne_zero hw
      exact low' g c hc g' hg'
  · rintro (g | g) x
    · exact (gate g (f a x)).trans (by simp [Function.comp_def, upper])
    · exact (gate' g x).trans (by simp [Function.comp_def, lower])

theorem UW.comp_affine {g : ∀ a, Y a → Z a} (hg : UW e g r n m) (hf : UAffine e f) (hX : Listed e fun a => Idx (X a)) :
    UW e (fun a x => g a (f a x)) r n m := hg.comp (r' := 0) (hf.uW hX)

/-- Each new output is an XOR of old outputs, and its terms are computed from its position. -/
theorem UW.xor_bits (h : UW e f r n m) {g : ∀ a, X a → Z a} [∀ a, Fintype (ι a)] {c : ∀ a, Idx (Z a) → ι a → F2}
    {π : ∀ a, Idx (Z a) → ι a → Option (Idx (Y a))} (hc : PTime (ext e fun a => Idx (Z a)) fun p => c p.1 p.2)
    (hπ : PTime (ext e fun a => Idx (Z a)) fun p => π p.1 p.2)
    (eq : ∀ a x k, bit k (g a x) = ∑ i, c a k i * (π a k i).elim 1 (bit · (f a x))) : UW e g r n m := by
  obtain ⟨G, _, _, lay, ins, φ, out, val, hX, hlay, hins, hφ, hout, h⟩ := h
  have := hlay.listed
  have := hc.listed
  refine ⟨G, inferInstance, inferInstance, lay, ins, φ,
    fun a k => substXor (fun i => withOne (out a) (π a k i)) (c a k), val, hX, hlay, hins, hφ,
    by ptime, fun a => ?_⟩
  obtain ⟨card, fan, low, gate, bits⟩ := h a
  exact ⟨card, fan, low, gate, fun x k => by simp only [eq, xorVal_substXor, xorVal_withOne (bits x)]⟩

theorem UAffine.comp_uW {g : ∀ a, Y a → Z a} (hg : UAffine e g) (hf : UW e f r n m) :
    UW e (fun a x => g a (f a x)) r n m :=
  let ⟨_, hc, eq⟩ := hg
  hf.xor_bits (π := fun _ _ o => o) hc (.lam hc.listed .var) fun a x => eq a (f a x)

theorem UW.prodMk {g : ∀ a, X a → Z a} (hf : UW e f r n m) (hg : UW e g r n' m) :
    UW e (fun a x => (f a x, g a x)) r (fun a => n a + n' a) m := by
  obtain ⟨G, _, _, lay, ins, φ, out, val, hX, hlay, hins, hφ, hout, hf⟩ := hf
  obtain ⟨G', _, _, lay', ins', φ', out', val', -, hlay', hins', hφ', hout', hg⟩ := hg
  have := hlay.listed
  have := hlay'.listed
  have left (a x c) : xorVal (pushXor .inl c) (Sum.elim (val a) (val' a)) x = xorVal c (val a) x :=
    xorVal_pushXor (fun _ => rfl) c
  have right (a x c) : xorVal (pushXor .inr c) (Sum.elim (val a) (val' a)) x = xorVal c (val' a) x :=
    xorVal_pushXor (fun _ => rfl) c
  let both (a) (j : Idx (Y a) ⊕ Idx (Z a)) : Option (Idx (X a)) ⊕ G a ⊕ G' a → F2 :=
    j.elim (fun j => pushXor .inl (out a j)) fun j => pushXor .inr (out' a j)
  have hboth : PTime (ext e fun a => Idx (Y a) ⊕ Idx (Z a)) fun p => both p.1 p.2 := by
    unfold both
    ptime
  refine ⟨fun a => G a ⊕ G' a, inferInstance, inferInstance, fun a => Sum.elim (lay a) (lay' a),
    fun a => Sum.elim (fun g => (ins a g).map (pushXor .inl)) fun g => (ins' a g).map (pushXor .inr),
    fun a g l => Sum.elim (φ a · l) (φ' a · l) g, both, fun a => Sum.elim (val a) (val' a), hX,
    by ptime, by ptime, by ptime, hboth, fun a => ?_⟩
  obtain ⟨card, fan, low, gate, eq⟩ := hf a
  obtain ⟨card', fan', low', gate', eq'⟩ := hg a
  refine ⟨fun l => ?_, by rintro (g | g) <;> simp [fan, fan'], ?_, ?_, ?_⟩
  · rw [card_filter_sum]
    exact Nat.add_le_add (card l) (card' l)
  · rintro (g | g) _ mem w hw <;> obtain ⟨c, hc, rfl⟩ := List.mem_map.1 mem <;>
      obtain ⟨g', hg', rfl⟩ := exists_of_pushXor_ne_zero hw
    exacts [low g c hc g' hg', low' g c hc g' hg']
  · rintro (g | g) x
    · exact (gate g x).trans (by simp [Function.comp_def, left])
    · exact (gate' g x).trans (by simp [Function.comp_def, right])
  · rintro x (j | j)
    exacts [(eq x j).trans (left ..).symm, (eq' x j).trans (right ..).symm]

theorem UW.pi [∀ a, Fintype (ι a)] {δ : ∀ a, ι a → Type} [∀ a i, Bits (δ a i)] [∀ a i, Coded (Idx (δ a i))]
    {f : ∀ a, X a → ∀ i, δ a i} (hX : Listed e fun a => Idx (X a)) (hι : Listed e ι)
    (h : UW (ext e ι) (fun p x => f p.1 x p.2) r (fun p => n p.1) fun p => m p.1) :
    UW e f r (fun a => Fintype.card (ι a) * n a) m := by
  obtain ⟨G, _, _, lay, ins, φ, out, val, -, hlay, hins, hφ, hout, h⟩ := h
  have hG : Listed e fun a => Σ i, G ⟨a, i⟩ := .sigma hι hlay.listed
  have fst : PTree (ext e fun a => Σ i, G ⟨a, i⟩) fun p => ext e ι ⟨p.1, p.2.1⟩ := ptree_ext.node PTree.self.snd.fst
  have snd : PTime (ext e fun a => Σ i, G ⟨a, i⟩) fun p => p.2.2 := PTree.self.snd.snd
  have part (a i x c) : xorVal (pushXor (Sigma.mk i) c) (fun g : Σ i, G ⟨a, i⟩ => val ⟨a, g.1⟩ g.2) x =
      xorVal c (val ⟨a, i⟩) x := xorVal_pushXor (fun _ => rfl) c
  refine ⟨fun a => Σ i, G ⟨a, i⟩, inferInstance, inferInstance, fun a g => lay ⟨a, g.1⟩ g.2,
    fun a g => (ins ⟨a, g.1⟩ g.2).map (pushXor (Sigma.mk g.1)), fun a g => φ ⟨a, g.1⟩ g.2,
    fun a j => pushXor (Sigma.mk j.1) (out ⟨a, j.1⟩ j.2), fun a g => val ⟨a, g.1⟩ g.2, hX, ?_, ?_, ?_, ?_, fun a => ?_⟩
  · exact .lam hG (.app _ _ (hlay.pull _ fst) snd)
  · exact .lam hG (.map (.app _ _ (hins.pull _ fst) snd)
      (.pushXor (by ptime) (by ptime) (PTree.node PTree.self.fst.fst.snd.fst PTime.var) .var))
  · exact hφ.pull (fun p : Σ a, (Σ i, G ⟨a, i⟩) × List F2 => ⟨⟨p.1, p.2.1.1⟩, p.2.1.2, p.2.2⟩)
      ((ptree_ext.node PTree.self.snd.fst.fst).node (PTree.self.snd.fst.snd.node PTree.self.snd.snd))
  · exact .pushXor (by ptime) (by ptime) (PTree.node PTree.self.fst.snd.fst PTime.var)
      (hout.pull (fun p : Σ a, Σ i, Idx (δ a i) => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) ptree_ext_sigma)
  refine ⟨fun l => ?_, fun g => by simpa using (h ⟨a, g.1⟩).2.1 g.2, fun g _ mem w hw => ?_,
    fun g x => ((h ⟨a, g.1⟩).2.2.2.1 g.2 x).trans (by simp [Function.comp_def, part]),
    fun x j => ((h ⟨a, j.1⟩).2.2.2.2 x j.2).trans (part ..).symm⟩
  · rw [Finset.card_filter, Fintype.sum_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => by simpa only [Finset.card_filter] using (h ⟨a, i⟩).1 l
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 mem
    obtain ⟨g', hg', rfl⟩ := exists_of_pushXor_ne_zero hw
    exact (h ⟨a, g.1⟩).2.2.1 g.2 c hc g' hg'

/-- The tuple indexed by the elements of a computed finite set. -/
theorem UW.pi_finset {s : ∀ a, Finset (ι a)} {f : ∀ a, ι a → X a → Y a} (hX : Listed e fun a => Idx (X a))
    (hs : PTime e s)
    (h : UW (sub (ext e ι) fun p => p.2 ∈ s p.1) (fun p => f p.1.1 p.1.2) r (fun p => n p.1.1) fun p => m p.1.1) :
    UW e (fun a x (i : s a) => f a i x) r (fun a => (s a).card * n a) m := by
  simpa only [Fintype.card_coe] using UW.pi (f := fun a x (i : s a) => f a i x) hX (.coeFinset hs)
    (h.pull (fun p : Σ a, s a => ⟨⟨p.1, p.2.1⟩, p.2.2⟩) .self)

theorem UW.add [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)] {g : ∀ a, X a → Y a} (hf : UW e f r n m)
    (hg : UW e g r n' m) : UW e (fun a x => f a x + g a x) r (fun a => n a + n' a) m := by
  refine (hf.prodMk hg).xor_bits (ι := fun _ => Bool) (c := fun _ _ _ => 1)
    (π := fun a k b => some (cond b (.inl k) (.inr k) : Idx (Y a) ⊕ Idx (Y a))) (by ptime) ?_ fun a x k => ?_
  · show PTime (ext e fun a => Idx (Y a)) fun p (b : Bool) =>
      some (cond b (.inl p.2) (.inr p.2) : Idx (Y p.1) ⊕ Idx (Y p.1))
    ptime
  · rw [LinearBits.bit_add, Fintype.sum_bool, one_mul, one_mul]
    rfl

/-- A case distinction on a property of the parameters that is decided. -/
theorem UW.branch {f : ∀ a, X a → F2} {c : α → Prop} (hX : Listed e fun a => Idx (X a)) (hc : PDec e c)
    (yes : UW (sub e c) (fun p => f p.1) r (fun p => n p.1) fun p => m p.1)
    (no : UW (sub e fun a => ¬c a) (fun p => f p.1) r (fun p => n p.1) fun p => m p.1) : UW e f r n m := by
  classical
  have part {c : α → Prop} (hc : PDec e c) (h : UW (sub e c) (fun p => f p.1) r (fun p => n p.1) fun p => m p.1) :
      UW e (fun a x => if c a then f a x else 0) r (fun a => if c a then n a else 0) m := by
    have copies : Listed e fun a => {_u : Unit // c a} := by ptime
    have total : UAffine e fun a (y : {_u : Unit // c a} → F2) => ∑ u, y u := by ptime
    refine ((total.comp_uW (UW.pi (f := fun a x (_ : {_u : Unit // c a}) => f a x) (n := n) (m := m) hX copies
      (h.pull (fun p : Σ a, {_u : Unit // c a} => ⟨p.1, p.2.2⟩) ptree_ext))).congr fun a x => ?_).mono le_rfl
      (fun a => ?_) fun _ => le_rfl <;> by_cases h : c a <;> simp [h]
  refine (((part hc yes).add (part hc.not no)).congr fun a x => ?_).mono le_rfl (fun a => ?_) fun _ => le_rfl <;>
    by_cases h : c a <;> simp [h]

/-- A single layer suffices for a function of at most `m` bits that is given by a computed function `ψ` of
those bits. -/
theorem UW.table {φ : ∀ a, Y a → Z a} {ψ : ∀ a, Idx (Z a) → (Idx (Y a) → F2) → F2}
    (hY : Listed e fun a => Idx (Y a)) (hZ : Listed e fun a => Idx (Z a))
    (hψ : PTime (ext e fun a => Idx (Z a) × (Idx (Y a) → F2)) fun p => ψ p.1 p.2.1 p.2.2)
    (eq : ∀ a y j, bit j (φ a y) = ψ a j (bits y)) (hm : ∀ a, len (Y a) ≤ m a) :
    UW e φ 1 (fun a => len (Z a)) m := by
  classical
  refine ⟨fun a => Idx (Z a), inferInstance, inferInstance, fun _ _ => 0,
    fun a _ => (allOf (Idx (Y a))).map fun i => Pi.single (.inl (some i)) 1,
    fun a j l => ψ a j fun i => l.getD ((allOf (Idx (Y a))).idxOf i) 0, fun a j => Pi.single (.inr j) 1,
    fun a j y => bit j (φ a y), hY, by ptime, by ptime,
    by ptime, by ptime, fun a => ⟨fun l => ?_, fun _ => ?_,
      fun j _ mem g hg => ?_, fun j y => (eq a y j).trans (congrArg _ (funext fun i => ?_)),
      fun y j => by rw [xorVal_single, one_mul]; rfl⟩⟩
  · exact (Finset.card_le_univ _).trans card_idx.le
  · simpa [card_idx] using hm a
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 mem
    simp at hg
  · simp [xorVal_single, wireVal, List.getElem?_idxOf (mem_allOf i)]

/-- Applying a function of at most `m` bits, given by a computed function `ψ` of those bits, adds one layer. -/
theorem UW.gate (hf : UW e f r n m) {φ : ∀ a, Y a → Z a} {ψ : ∀ a, Idx (Z a) → (Idx (Y a) → F2) → F2}
    (hY : Listed e fun a => Idx (Y a)) (hZ : Listed e fun a => Idx (Z a))
    (hψ : PTime (ext e fun a => Idx (Z a) × (Idx (Y a) → F2)) fun p => ψ p.1 p.2.1 p.2.2)
    (eq : ∀ a y j, bit j (φ a y) = ψ a j (bits y)) (hm : ∀ a, len (Y a) ≤ m a) (hn : ∀ a, len (Z a) ≤ n a) :
    UW e (fun a x => φ a (f a x)) (r + 1) n m :=
  Nat.add_comm 1 r ▸ ((UW.table hY hZ hψ eq hm).mono le_rfl hn fun _ => le_rfl).comp hf

/-- The special case where `f` takes values in a cube `ι a → F2`. -/
theorem UW.gate_cube [∀ a, Fintype (ι a)] {f : ∀ a, X a → ι a → F2} (hf : UW e f r n m) {φ : ∀ a, (ι a → F2) → F2}
    (hι : Listed e ι) (hφ : PTime (ext e fun a => ι a → F2) fun p => φ p.1 p.2)
    (hm : ∀ a, Fintype.card (ι a) ≤ m a) (hn : ∀ a, 1 ≤ n a) : UW e (fun a x => φ a (f a x)) (r + 1) n m := by
  have hI : Listed e fun a => Σ _ : ι a, Unit := .sigma hι (.const _)
  refine hf.gate (ψ := fun a _ v => φ a fun i => v ⟨i, ()⟩) hI (.const _) ?_ (fun _ _ _ => rfl)
    (fun a => by simpa using hm a) (by simpa using hn)
  ptime

end Pke.Unif
