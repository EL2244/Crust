import Shared.Complexity.Classes.Membership

/-!
# NP and the polynomial hierarchy

To put a predicate in `withWitness C`, and so in NP or in a level of the hierarchy, use `PIn.exists_bounded` or
`PIn.exists_short` with a witness of any recognized type. To use that it is there, use `PIn.verifier`.
-/

noncomputable section

namespace Complexity

variable {α : Type} {e : α → Tree} {β : α → Type} [∀ a, Coded (β a)] {C D : Set Lang} {p : α → Prop} {b : α → ℕ}

theorem withWitness_mono (h : C ⊆ D) : withWitness C ⊆ withWitness D := fun _ k => k.imp fun _ k => ⟨h k.1, k.2⟩

section
variable [Robust C]

theorem PIn.exists_string {q : α → List Bool → Prop} (hq : PIn (ext e fun _ => List Bool) (fun x => q x.1 x.2) C)
    (hb : PBound e b) (short : ∀ a w, q a w → ∃ w', w'.length ≤ b a ∧ q a w') :
    PIn e (fun a => ∃ w, q a w) (withWitness C) := by
  obtain ⟨V, hV, eq⟩ := (hq.pull (e' := fun x : α × List Bool => enc ((e x.1).word, x.2)) (fun x => ⟨x.1, x.2⟩)
    (PTree.node (.of_word PTree.self.fst) PTree.self.snd)).exists_lang
  obtain ⟨c, hc⟩ := hb.le_poly_size
  refine ⟨{x | ∃ w : List Bool, w.length ≤ poly c x.length ∧ encode (x, w) ∈ V}, ⟨V, hV, c, fun _ => .rfl⟩,
    fun a => (e a).word, PTree.self.word, fun a => ⟨fun ⟨w, h⟩ => ?_, fun ⟨w, _, h⟩ => ⟨w, (eq (a, w)).2 h⟩⟩⟩
  obtain ⟨w, le, h⟩ := short a w h
  exact ⟨w, le.trans (hc a), (eq (a, w)).1 h⟩

/-- If there is a witness, then there is a short one. -/
theorem PIn.exists_short {q : ∀ a, β a → Prop} (hβ : Recognized e β) (hq : PIn (ext e β) (fun x => q x.1 x.2) C)
    (hb : PBound e b) (short : ∀ a w, q a w → ∃ w', (enc w').size ≤ b a ∧ q a w') :
    PIn e (fun a => ∃ w, q a w) (withWitness C) := by
  have test : PIn (ext e fun _ => List Bool) (fun x => ∃ w, ofPrefix (β x.1) x.2 = some w ∧ q x.1 w) C :=
    .exists_eq_some (by ptime) (hq.pull (fun x : Σ x : Σ _ : α, List Bool, β x.1 => ⟨x.1.1, x.2⟩) (ptree_ext.ext_map β))
  refine (PIn.exists_string (q := fun a s => ∃ w, ofPrefix (β a) s = some w ∧ q a w) test hb ?_).congr fun a =>
    ⟨fun ⟨w, h⟩ => ⟨_, w, ofPrefix_encode w, h⟩, fun ⟨_, w, _, h⟩ => ⟨w, h⟩⟩
  rintro a _ ⟨w, -, h⟩
  obtain ⟨w, le, h⟩ := short a w h
  exact ⟨encode w, (Tree.length_word _).trans_le le, w, ofPrefix_encode w, h⟩

/-- All elements of the type of witnesses are short. -/
theorem PIn.exists_bounded {q : ∀ a, β a → Prop} (hq : PIn (ext e β) (fun x => q x.1 x.2) C)
    (hβ : Recognized e β := by ptime) (short : Bounded e β := by ptime) : PIn e (fun a => ∃ w, q a w) (withWitness C) :=
  let ⟨_, hb, le⟩ := short
  hq.exists_short hβ hb fun a w h => ⟨w, le a w, h⟩

theorem PIn.exists_length_le {q : α → List Bool → Prop} (hb : PTime e b)
    (hq : PIn (ext e fun _ => List Bool) (fun x => q x.1 x.2) C) :
    PIn e (fun a => ∃ w, w.length ≤ b a ∧ q a w) (withWitness C) :=
  .exists_string (.guard (by ptime) hq) hb.pbound fun _ w h => ⟨w, h.1, h⟩

theorem PIn.forall_length_le {q : α → List Bool → Prop} (hb : PTime e b)
    (hq : PIn (ext e fun _ => List Bool) (fun x => q x.1 x.2) C) :
    PIn e (fun a => ∀ w, w.length ≤ b a → q a w) (co (withWitness (co C))) :=
  pIn_co.2 ((PIn.exists_length_le (q := fun a w => ¬q a w) hb hq.not).congr fun a => by simp)

/-- A verifier that accepts only short witnesses. -/
theorem PIn.verifier (h : PIn e p (withWitness C)) : ∃ (q : α → List Bool → Prop) (b : α → ℕ),
    PIn (ext e fun _ => List Bool) (fun x => q x.1 x.2) C ∧ PTime e b ∧ (∀ a w, q a w → w.length ≤ b a) ∧
      ∀ a, p a ↔ ∃ w, q a w := by
  obtain ⟨L, ⟨V, hV, c, spec⟩, f, hf, eq⟩ := h
  exact ⟨fun a w => w.length ≤ poly c (f a).length ∧ encode (f a, w) ∈ V, fun a => poly c (f a).length,
    .guard (by ptime) (.of_mem hV (by ptime)), by ptime, fun _ _ h => h.1, fun a => (eq a).trans (spec _)⟩

theorem PIn.toWitness (h : PIn e p C) : PIn e p (withWitness C) :=
  (PIn.exists_string (q := fun a _ => p a) h.weaken (.const 0) fun _ _ h => ⟨[], le_rfl, h⟩).congr fun _ => by simp

instance : Robust (withWitness C) where
  mem h := by
    obtain ⟨q, b, hq, hb, short, eq⟩ := h.verifier
    obtain ⟨V, hV, spec⟩ := hq.exists_lang
    obtain ⟨c, hc⟩ := PBound.le_poly_length (x := fun x => x) hb.pbound
    exact ⟨V, hV, c, fun x => (eq x).trans (exists_congr fun w =>
      ⟨fun h => ⟨(short x w h).trans (hc x), (spec ⟨x, w⟩).1 h⟩, fun h => (spec ⟨x, w⟩).2 h.2⟩)⟩
  of_pdec h := h.pIn.toWitness
  cases {_ _ c _ _} hc h h' := by
    obtain ⟨q, b, hq, hb, short, eq⟩ := h.verifier
    obtain ⟨q', b', hq', hb', short', eq'⟩ := h'.verifier
    refine (PIn.exists_string (q := fun a w => c a ∧ q a w ∨ ¬c a ∧ q' a w) (Robust.cases hc.weaken hq hq')
      (hb.pbound.add hb'.pbound) fun a w h => ⟨w, ?_, h⟩).congr fun a => by simp [eq, eq', exists_or]
    rcases h with h | h
    exacts [(short a w h.2).trans (Nat.le_add_right ..), (short' a w h.2).trans (Nat.le_add_left ..)]
  all {α e n r} hn h := by
    obtain ⟨q, b, hq, hb, short, eq⟩ := h.verifier
    obtain ⟨B, hB, le⟩ := PBound.uniform (m := fun a i => b ⟨a, i⟩) hb.pbound hn.size
    obtain ⟨V, hV, spec⟩ := hq.exists_lang
    have test : PIn (ext e fun _ => List (List Bool)) (fun x => ∀ i < n x.1, q ⟨x.1, i⟩ (x.2.getD i [])) C := by
      have base : PTime e e := PTree.self
      refine Robust.all (by ptime) ((PIn.of_mem hV (f := fun x => encode ((e x.1.1, x.2), x.1.2.getD x.2 []))
        (by ptime)).congr fun x => spec ⟨⟨x.1.1, x.2⟩, _⟩)
    refine (PIn.exists_short (q := fun a (l : List (List Bool)) => ∀ i < n a, q ⟨a, i⟩ (l.getD i [])) (by ptime) test
      (b := fun a => n a * (4 * B a + 1 + 1) + 1) (by ptime) fun a l h =>
        ⟨(List.range (n a)).map (l.getD · []), ?_, fun i hi => by simpa [hi] using h i hi⟩).congr fun a => ⟨?_, ?_⟩
    · refine (size_enc_list_le (k := 4 * B a + 1) fun w hw => ?_).trans (by simp)
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
      rw [List.mem_range] at hi
      have := (short _ _ (h i hi)).trans (le a i (by simp only [size_enc_nat]; omega))
      exact (Tree.size_ofBits_le _).trans (by omega)
    · intro h
      have each (i) : ∃ w, i < n a → q ⟨a, i⟩ w :=
        if hi : i < n a then ((eq ⟨a, i⟩).1 (h i hi)).imp fun _ h _ => h else ⟨[], fun h => (hi h).elim⟩
      choose w hw using each
      exact ⟨(List.range (n a)).map w, fun i hi => by simpa [hi] using hw i hi⟩
    · exact fun ⟨l, h⟩ i hi => (eq ⟨a, i⟩).2 ⟨_, h i hi⟩
  any {α e n r} hn h := by
    obtain ⟨q, b, hq, hb, short, eq⟩ := h.verifier
    obtain ⟨B, hB, le⟩ := PBound.uniform (m := fun a i => b ⟨a, i⟩) hb.pbound hn.size
    have test : PIn (ext e fun _ => List Bool) (fun x => ∃ i < n x.1, q ⟨x.1, i⟩ x.2) C :=
      Robust.any (by ptime) (hq.pull (fun x : Σ _ : Σ _ : α, List Bool, ℕ => ⟨⟨x.1.1, x.2⟩, x.1.2⟩)
        (ptree_ext_swap (γ := fun _ => ℕ)))
    refine (PIn.exists_string (q := fun a w => ∃ i < n a, q ⟨a, i⟩ w) test hB fun a w h => ⟨w, ?_, h⟩).congr fun a =>
      ⟨fun ⟨i, hi, h⟩ => ((eq ⟨a, i⟩).1 h).imp fun _ h => ⟨i, hi, h⟩, fun ⟨w, i, hi, h⟩ => ⟨i, hi, (eq ⟨a, i⟩).2 ⟨w, h⟩⟩⟩
    obtain ⟨i, hi, h⟩ := h
    exact (short _ _ h).trans (le a i (by simp only [size_enc_nat]; omega))

theorem subset_withWitness : C ⊆ withWitness C := fun _ h => Robust.mem (mem_iff_pIn.1 h).toWitness

/-- Two witnesses are one. -/
@[simp] theorem withWitness_withWitness : withWitness (withWitness C) = withWitness C := by
  refine Set.Subset.antisymm (fun L h => Robust.mem ?_) subset_withWitness
  obtain ⟨q, b, hq, hb, short, eq⟩ := (mem_iff_pIn.1 h).verifier
  obtain ⟨q', b', hq', hb', short', eq'⟩ := hq.verifier
  obtain ⟨B, hB, le⟩ := PBound.uniform (m := fun x w => b' ⟨x, w⟩) (k := fun x => 4 * b x + 1) hb'.pbound (by ptime)
  refine (PIn.exists_short (q := fun x (w : List Bool × List Bool) => q' ⟨x, w.1⟩ w.2) (by ptime)
    (hq'.pull (fun x : Σ _ : List Bool, List Bool × List Bool => ⟨⟨x.1, x.2.1⟩, x.2.2⟩)
      ((PTree.self.fst.node PTree.self.snd.fst).node PTree.self.snd.snd))
    (b := fun x => 4 * b x + 4 * B x + 3) (by ptime) fun x w h => ⟨w, ?_, h⟩).congr fun x => ?_
  · have first := short x w.1 ((eq' ⟨x, w.1⟩).2 ⟨_, h⟩)
    have size₁ : (enc w.1).size ≤ _ := Tree.size_ofBits_le w.1
    have size₂ : (enc w.2).size ≤ _ := Tree.size_ofBits_le w.2
    have second := (short' _ _ h).trans (le x w.1 (by omega))
    change (enc w.1).size + (enc w.2).size + 1 ≤ _
    omega
  · exact (eq x).trans ⟨fun ⟨w, h⟩ => let ⟨v, h⟩ := (eq' ⟨x, w⟩).1 h; ⟨(w, v), h⟩,
      fun ⟨w, h⟩ => ⟨w.1, (eq' ⟨x, w.1⟩).2 ⟨_, h⟩⟩⟩

instance robust_alternating : ∀ k, Robust (alternating C k)
  | 0 => ‹Robust C›
  | k + 1 => have := robust_alternating k; inferInstanceAs (Robust (withWitness (co (alternating C k))))

end

instance : Robust NP := inferInstanceAs (Robust (withWitness P))
instance : Robust coNP := inferInstanceAs (Robust (co NP))
instance (k : ℕ) : Robust (SigmaP k) := robust_alternating k
instance (k : ℕ) : Robust (PiP k) := inferInstanceAs (Robust (co (SigmaP k)))

/-! ## NP -/

/-- A problem is in NP if its instances have short witnesses that are checked in polynomial time. -/
theorem language_mem_NP {X : Type} [Coded X] {A : Set X} {W : X → Type} [∀ x, Coded (W x)] (R : ∀ x, W x → Prop)
    (spec : ∀ x, x ∈ A ↔ ∃ w, R x w) (check : PDec (ext enc W) fun p => R p.1 p.2)
    (hX : Recognized (enc : List Bool → Tree) fun _ => X := by ptime) (hW : Recognized enc W := by ptime)
    (short : Bounded enc W := by ptime) : language A ∈ NP :=
  PIn.language_mem (C := NP) ((PIn.exists_bounded (C := P) check.pIn hW short).congr spec) hX

/-- An NP-hard problem is not decided in polynomial time, unless `P = NP`. -/
theorem HardFor.P_eq_NP {X : Type} [Coded X] {A : Set X} (h : HardFor NP A) (hA : PolyDecidable A) : P = NP :=
  P_subset.antisymm (h.subset hA.pdec.pIn)

/-! ## The polynomial hierarchy -/

theorem SigmaP_zero : SigmaP 0 = P := rfl
theorem SigmaP_succ (k : ℕ) : SigmaP (k + 1) = withWitness (PiP k) := rfl
theorem SigmaP_one : SigmaP 1 = NP := congrArg withWitness co_P
theorem PiP_one : PiP 1 = coNP := congrArg co SigmaP_one

theorem PiP_subset_SigmaP_succ (k : ℕ) : PiP k ⊆ SigmaP (k + 1) := subset_withWitness

theorem SigmaP_subset_PiP_succ (k : ℕ) : SigmaP k ⊆ PiP (k + 1) := co_subset_comm.1 (PiP_subset_SigmaP_succ k)

theorem SigmaP_mono {j k : ℕ} (h : j ≤ k) : SigmaP j ⊆ SigmaP k := by
  induction j generalizing k with
  | zero => exact P_subset
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    exact withWitness_mono (co_mono (ih (by omega)))

theorem SigmaP_subset_PH (k : ℕ) : SigmaP k ⊆ PH := fun _ h => ⟨k, h⟩

/-- If one level adds nothing, the hierarchy collapses. -/
theorem PH_eq_of_succ_subset {k : ℕ} (h : SigmaP (k + 1) ⊆ SigmaP k) : PH = SigmaP k := by
  have all (j) : SigmaP j ⊆ SigmaP k := by
    induction j with
    | zero => exact P_subset
    | succ j ih => exact (withWitness_mono (co_mono ih)).trans h
  exact Set.Subset.antisymm (fun _ ⟨j, hj⟩ => all j hj) (SigmaP_subset_PH k)

/-- If a level is closed under complements, the hierarchy collapses to it. -/
theorem PH_eq_of_PiP_subset {k : ℕ} (h : PiP (k + 1) ⊆ SigmaP (k + 1)) : PH = SigmaP (k + 1) :=
  PH_eq_of_succ_subset ((withWitness_mono h).trans (withWitness_withWitness (C := PiP k)).subset)

theorem PH_eq_P (h : NP ⊆ P) : PH = P := PH_eq_of_succ_subset (k := 0) (SigmaP_one ▸ h)

end Complexity
