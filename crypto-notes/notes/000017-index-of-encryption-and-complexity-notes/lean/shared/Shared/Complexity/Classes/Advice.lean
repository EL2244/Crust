import Shared.Complexity.Classes.Witness

/-!
# Advice

`C/poly` is robust if `C` is. Yap's theorem: if `coNP ⊆ NP/poly`, then the polynomial hierarchy collapses to its third level.
-/

noncomputable section

namespace Complexity

variable {α γ : Type} [Coded γ] {e : α → Tree} {C D : Set Lang} {p : α → Prop} {n : α → ℕ}

theorem withAdvice_mono (h : C ⊆ D) : withAdvice C ⊆ withAdvice D := fun _ k => k.imp fun _ k => ⟨h k.1, k.2⟩

/-- One string of advice serves for all parameters up to a given size. -/
def Advised (e : α → Tree) (p : α → Prop) (C : Set Lang) : Prop :=
  ∃ V ∈ C, ∃ advice : ℕ → List Bool, PSize enc advice ∧ ∀ a N, (e a).size ≤ N → (p a ↔ encode (e a, advice N) ∈ V)

private theorem Advised.exists_lang {x : α → List Bool} (h : Advised (fun a => enc (x a)) p C) :
    ∃ L ∈ withAdvice C, ∀ a, p a ↔ x a ∈ L := by
  obtain ⟨V, hV, advice, size, eq⟩ := h
  obtain ⟨c, hc⟩ := (PBound.pull (e' := enc) size (fun m : ℕ => 4 * m + 1)
    (show PTime enc fun m : ℕ => 4 * m + 1 by ptime)).le_poly_of_size_le (m := fun m => m) 2 fun m => by simp [size_enc_nat]
  exact ⟨{x | encode (x, advice (4 * x.length + 1)) ∈ V},
    ⟨V, hV, fun m => advice (4 * m + 1), c, fun m => (length_lt_size_enc _).le.trans (hc m), fun _ => .rfl⟩,
    fun a => eq a _ (Tree.size_ofBits_le _)⟩

section
variable [Robust C]

private theorem advised (τ : ℕ → γ) (hτ : PSize enc τ) (hn : PTime e n) (h : PIn (fun a => enc (e a, τ (n a))) p C) :
    Advised e p C := by
  obtain ⟨c, hc⟩ := hn.pbound
  let all (N : ℕ) := (List.range ((N + 1) ^ c + 1)).map τ
  let code (y : {y : α × ℕ // (e y.1).size ≤ y.2}) : Tree := enc (e y.1.1, encode (all y.1.2))
  have base : PTree code fun y => e y.1.1 := PTree.self.fst
  have list : PTime code fun y => all y.1.2 := .of_encode PTree.self.snd
  have item : PTime code fun y => τ (n y.1.1) := (list.getD (hn.pull _ base) (.const (τ 0))).congr fun y => by
    have := Nat.lt_succ_of_le ((hc y.1.1).trans (Nat.pow_le_pow_left (Nat.succ_le_succ y.2) c))
    simp [all, this]
  obtain ⟨V, hV, eq⟩ := (h.pull (e' := code) (·.1.1) (base.node item)).exists_lang
  refine ⟨V, hV, fun N => encode (all N), ?_, fun a N le => eq ⟨(a, N), le⟩⟩
  have count : PTime enc fun N : ℕ => (N + 1) ^ c + 1 := by ptime
  obtain ⟨b, hb, le⟩ := PBound.uniform (m := fun (_ i : ℕ) => (enc (τ i)).size)
    (PBound.pull hτ (fun p : Σ _ : ℕ, ℕ => p.2) PTree.self.snd) count.size
  refine (((PBound.const 4).mul ((count.pbound.mul (hb.add (.const 1))).add (.const 1))).add (.const 1)).of_le fun N =>
    (Tree.size_ofBits_le _).trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ ((Tree.length_word _).trans_le ?_)))
  refine (size_enc_list_le (k := b N) fun t ht => ?_).trans (by simp [all])
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
  have := List.mem_range.1 hi
  exact le N i (by simp only [size_enc_nat]; omega)

theorem PIn.advised (h : PIn e p (withAdvice C)) : Advised e p C := by
  obtain ⟨L, ⟨V, hV, τ, c, short, spec⟩, f, hf, eq⟩ := h
  exact Complexity.advised τ ((((PBound.const 4).mul (PTime.self.poly c).pbound).add (.const 1)).of_le fun m =>
    (Tree.size_ofBits_le _).trans (by have := short m; omega)) hf.length
    ⟨V, hV, fun a => encode (f a, τ (f a).length),
      PTime.encode (.pair (hf.pull (fun a => a) PTree.self.fst) PTree.self.snd), fun a => (eq a).trans (spec _)⟩

/-- The advice may be any short value that depends on a computed number. -/
theorem PIn.of_advice (τ : ℕ → γ) (hτ : PSize enc τ) (hn : PTime e n) (h : PIn (fun a => enc (e a, τ (n a))) p C) :
    PIn e p (withAdvice C) :=
  let ⟨L, hL, eq⟩ := (Complexity.advised (e := fun a => enc (e a).word) τ hτ (hn.pull (fun a => a) (.of_word PTree.self))
    (h.pull (fun a => a) (PTree.node (.of_word PTree.self.fst) PTree.self.snd))).exists_lang
  ⟨L, hL, _, PTree.self.word, eq⟩

theorem PIn.toAdvice (h : PIn e p C) : PIn e p (withAdvice C) :=
  .of_advice (fun _ => ()) (.const _) (.const 0) (h.pull (fun a => a) PTree.self.fst)

/-- One advice for polynomially many instances. -/
private theorem PIn.shared {r : α → ℕ → Prop} (hn : PTime e n)
    (h : PIn (ext e fun _ => ℕ) (fun x => r x.1 x.2) (withAdvice C)) :
    ∃ (τ : ℕ → List Bool) (N : α → ℕ) (r' : α → ℕ → Prop), PSize enc τ ∧ PTime e N ∧
      PIn (ext (fun a => enc (e a, τ (N a))) fun _ => ℕ) (fun x => r' x.1 x.2) C ∧ ∀ a, ∀ i < n a, (r a i ↔ r' a i) := by
  obtain ⟨V, hV, τ, size, eq⟩ := h.advised
  have := ptime_size (e := e)
  refine ⟨τ, fun a => (e a).size + 2 * n a + 2, fun a i => encode ((e a, i), τ ((e a).size + 2 * n a + 2)) ∈ V, size,
    by ptime, .of_mem hV (PTime.encode ((PTree.self.fst.fst.node PTree.self.snd).node PTree.self.fst.snd)),
    fun a i hi => eq ⟨a, i⟩ _ ?_⟩
  change (e a).size + (enc i).size + 1 ≤ _
  rw [size_enc_nat]
  omega

instance : Robust (withAdvice C) where
  mem {L} h :=
    let ⟨L', hL, eq⟩ := Advised.exists_lang (x := fun x => x) h.advised
    (Set.ext eq : L = L') ▸ hL
  of_pdec h := h.pIn.toAdvice
  cases {α e c _ _} hc h h' := by
    obtain ⟨V, hV, τ, size, eq⟩ := h.advised
    obtain ⟨V', hV', τ', size', eq'⟩ := h'.advised
    exact .of_advice (fun N => (τ N, τ' N)) (size.pair size') ptime_size (Robust.cases (hc.pull (fun a => a) PTree.self.fst)
      ⟨V, hV, fun a => encode (e a, τ (e a).size), PTime.encode (PTree.self.fst.node PTree.self.snd.fst), fun a => eq a _ le_rfl⟩
      ⟨V', hV', fun a => encode (e a, τ' (e a).size), PTime.encode (PTree.self.fst.node PTree.self.snd.snd),
        fun a => eq' a _ le_rfl⟩)
  all hn h := by
    obtain ⟨τ, N, r', size, hN, hr, eq⟩ := h.shared hn
    exact .of_advice τ size hN ((Robust.all (hn.pull (fun a => a) PTree.self.fst) hr).congr fun a => forall₂_congr (eq a))
  any hn h := by
    obtain ⟨τ, N, r', size, hN, hr, eq⟩ := h.shared hn
    exact .of_advice τ size hN ((Robust.any (hn.pull (fun a => a) PTree.self.fst) hr).congr fun a =>
      exists_congr fun i => and_congr_right (eq a i))

theorem subset_withAdvice : C ⊆ withAdvice C := fun _ h => Robust.mem (mem_iff_pIn.1 h).toAdvice

end

/-- **Yap's theorem.** For a statement `∀ u, ∃ v, r u v` with `r` in coNP, guess the advice. Then check that the NP test
with this advice implies `r`, and that the statement holds with the test in the place of `r`. -/
theorem PH_eq_of_coNP_subset_withAdvice (h : coNP ⊆ withAdvice NP) : PH = SigmaP 3 := by
  refine PH_eq_of_PiP_subset fun L hL => Robust.mem ?_
  obtain ⟨q, b, hq, hb, short, outer⟩ := PIn.verifier (C := PiP 2) (pIn_co.1 (mem_iff_pIn.1 hL))
  obtain ⟨r, b', hr, hb', short', inner⟩ := PIn.verifier (C := PiP 1) (pIn_co.1 hq)
  obtain ⟨V, hV, advice, size, spec⟩ := (hr.mono (PiP_one ▸ h)).advised
  obtain ⟨B, hB, le⟩ := PBound.uniform (m := fun x u => b' ⟨x, u⟩) (k := fun x => 4 * b x + 1) hb'.pbound (by ptime)
  obtain ⟨N, hN, large⟩ := ((PBound.size.add ((PBound.const 4).mul (hb.pbound.add hB))).add (.const 4)).exists_ptime
  let test (x s u v : List Bool) := encode (((x, u), v), s) ∈ V
  have right (x u v) (hu : u.length ≤ b x) (hv : v.length ≤ b' ⟨x, u⟩) : r ⟨x, u⟩ v ↔ test x (advice (N x)) u v := by
    have size₁ : (enc u).size ≤ _ := Tree.size_ofBits_le u
    have size₂ : (enc v).size ≤ _ := Tree.size_ofBits_le v
    have := hv.trans (le x u (by omega))
    refine spec ⟨⟨x, u⟩, v⟩ _ (le_trans ?_ (large x))
    change (enc x).size + (enc u).size + 1 + (enc v).size + 1 ≤ _
    omega
  let good (x s : List Bool) := ∀ u, u.length ≤ b x →
    (∀ v, v.length ≤ b' ⟨x, u⟩ → ¬test x s u v ∨ r ⟨x, u⟩ v) ∧ ∃ v, v.length ≤ b' ⟨x, u⟩ ∧ test x s u v
  have sound (x s) (h : good x s) : x ∈ L := not_not.1 fun no => by
    obtain ⟨u, hu⟩ := (outer x).1 no
    obtain ⟨implies, v, hv, passes⟩ := h u (short x u hu)
    exact (inner ⟨x, u⟩).2 ⟨v, (implies v hv).neg_resolve_left passes⟩ hu
  have complete (x) (hx : x ∈ L) : good x (advice (N x)) := fun u hu => by
    obtain ⟨v, hv⟩ := (inner ⟨x, u⟩).1 fun h => (outer x).2 ⟨u, h⟩ hx
    exact ⟨fun v hv => by rw [right x u v hu hv]; tauto, v, short' _ _ hv, (right x u v hu (short' _ _ hv)).1 hv⟩
  have checked : PIn (ext enc fun _ : List Bool => List Bool) (fun y => good y.1 y.2) (PiP 2) := by
    have closed : co (withWitness (co (PiP 2))) ⊆ PiP 2 := by
      rw [PiP, co_co]
      exact co_mono (withWitness_withWitness (C := PiP 1)).subset
    let c := ext (ext enc fun _ : List Bool => List Bool) fun _ => List Bool
    have drop : PTree c fun y => ext enc (fun _ : List Bool => List Bool) ⟨y.1.1, y.2⟩ := PTree.self.fst.fst.node PTree.self.snd
    have tested : PIn (ext c fun _ => List Bool) (fun y => test y.1.1.1 y.1.1.2 y.1.2 y.2) NP :=
      .of_mem hV (by unfold c; ptime)
    have low : NP ⊆ PiP 2 := SigmaP_one ▸ SigmaP_subset_PiP_succ 1
    have low' : PiP 1 ⊆ PiP 2 := co_mono (SigmaP_mono one_le_two)
    refine (PIn.forall_length_le hb.weaken (PIn.and ?_ ?_)).mono closed
    · exact (PIn.forall_length_le (hb'.pull _ drop)
        ((tested.not.mono (PiP_one.ge.trans low')).or ((hr.pull _ (drop.ext_map _)).mono low'))).mono closed
    · exact (PIn.exists_length_le (hb'.pull _ drop) tested).mono ((withWitness_withWitness (C := P)).subset.trans low)
  exact (PIn.exists_string (q := good) checked (PBound.pull size N hN) fun x s h =>
    ⟨_, (length_lt_size_enc _).le, complete x (sound x s h)⟩).congr fun x =>
    ⟨fun h => ⟨_, complete x h⟩, fun ⟨s, h⟩ => sound x s h⟩

end Complexity
