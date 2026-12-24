import SymmetricActions.Quantum.Finder

/-! # Orbit states, and searching a product (Lemma 12.6)

The superposition over the orbit of a state under `N` is a name for that orbit. We search the second factor `Q` on these
names, and only then search `N`. So the steps of the two searches add, and it is only the numbers of copies that multiply. -/

noncomputable section
namespace SymmetricActions.Quantum
open Function Complexity Pointwise

variable {G Z : Type} [Group G] [MulAction G Z] {p s u K T R : ℕ} {N Q H : Subgroup G} {F : Set (Set Z)}

/-- The orbit state of `A`: the superposition, over the members of its orbit, of `K + 1` copies of that member. -/
def orbitState (N : Subgroup G) (K : ℕ) (A : Set Z) : Set ((Fin K → Z) × Z) :=
  {q | ∃ a ∈ N, q.1 ∈ copies K (a • A) ∧ q.2 ∈ a • A}

theorem orbitState_smul {a : G} (ha : a ∈ N) (A : Set Z) : orbitState N K (a • A) = orbitState N K A := Set.ext fun _ =>
  ⟨fun ⟨c, hc, h⟩ => ⟨c * a, N.mul_mem hc ha, by rwa [mul_smul]⟩,
    fun ⟨c, hc, h⟩ => ⟨c * a⁻¹, N.mul_mem hc (N.inv_mem ha), by rwa [mul_smul, inv_smul_smul]⟩⟩

theorem smul_orbitState {b : G} (comm : ∀ a ∈ N, Commute a b) (A : Set Z) : b • orbitState N K A = orbitState N K (b • A) :=
  Set.ext fun q => Set.mem_smul_set_iff_inv_smul_mem.trans <| exists_congr fun a => and_congr_right fun ha => by
    rw [← mul_smul, (comm a ha).eq, mul_smul, ← smul_copies b, Set.mem_smul_set_iff_inv_smul_mem (a := b),
      Set.mem_smul_set_iff_inv_smul_mem (a := b)]
    rfl

/-- Different orbits have orthogonal states. -/
theorem IsFamily.same_orbit (family : IsFamily N F) {A B : Set Z} (hA : A ∈ F) (hB : B ∈ F) {q : (Fin K → Z) × Z} :
    q ∈ orbitState N K A → q ∈ orbitState N K B → ∃ a ∈ N, a • A = B
  | ⟨a, ha, _, h⟩, ⟨c, hc, _, h'⟩ => ⟨c⁻¹ * a, N.mul_mem (N.inv_mem hc) ha, by
    rw [mul_smul, family.disjoint.elim_set (family.smul_mem a ha A hA) (family.smul_mem c hc B hB) _ h h', inv_smul_smul]⟩

/-- The orbit states form a `Q`-family. -/
theorem IsFamily.orbitStates (family : IsFamily H F) (hN : N ≤ H) (hQ : Q ≤ H) (comm : ∀ b ∈ Q, ∀ a ∈ N, Commute a b) :
    IsFamily Q (orbitState N K '' F) where
  smul_mem := by
    rintro b hb _ ⟨A, hA, rfl⟩
    exact ⟨b • A, family.smul_mem b (hQ hb) A hA, (smul_orbitState (comm b hb) A).symm⟩
  disjoint := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ ne
    refine Set.disjoint_left.2 fun q h h' => ne ?_
    obtain ⟨a, ha, rfl⟩ := (family.of_le hN).same_orbit hA hB h h'
    exact (orbitState_smul ha A).symm

/-- `member A z` is the member of the orbit of `A` in which `z` lies, if there is one. -/
def Locates (N : Subgroup G) (member : F → Z → F) : Prop := ∀ (A : F) z, ∀ a ∈ N, z ∈ a • A.1 → (member A z).1 = a • A.1

theorem IsFamily.exists_locates (family : IsFamily N F) : ∃ member : F → Z → F, Locates N member := by
  have (A : F) (z : Z) : ∃ B : F, ∀ a ∈ N, z ∈ a • A.1 → B.1 = a • A.1 := by
    by_cases h : ∃ B : F, z ∈ B.1
    · exact h.imp fun B hB a ha hz => family.disjoint.elim_set B.2 (family.smul_mem a ha _ A.2) z hB hz
    · exact ⟨A, fun a ha hz => (h ⟨⟨_, family.smul_mem a ha _ A.2⟩, hz⟩).elim⟩
  choose member h using this
  exact ⟨member, h⟩

variable [Bits G] [Faithful G] [Fintype G]

section Preparing
variable [Bits Z] [Faithful Z] [Fintype Z] {member : F → Z → F}

/-- **Acting.** An element `a` of `N`, in superposition, acts on `K + 1` copies of `A`. -/
theorem turns_acted (acts : ActsWithin G Z T) (hK : 1 ≤ K) (hmember : Locates N member) :
    Turns p (70 * (K * T)) (fun A : F => pairs K A.1 A.1 ×ˢ A.1 ×ˢ (N : Set G))
      fun A => entangled (fun q : Z × G => pairs K A.1 (member A q.1).1) {q | q.2 ∈ N ∧ q.1 ∈ q.2 • A.1} := by
  have act {f : G → G} (hf : HasCirc f T) : HasCirc (fun q : ((Fin K → Z) × (Fin K → Z)) × Z × G =>
      ((q.1.1, f q.2.2 • q.1.2), f q.2.2 • q.2.1, q.2.2)) (K * T + 3 * T) := by
    have input := IsProj.id (α := ((Fin K → Z) × (Fin K → Z)) × Z × G)
    have many := (acts.copies hK).smul.comp ((hf.comp_proj input.snd.snd).prodMk (input.fst.snd.hasCirc (s := 0)))
    have one := acts.smul.comp ((hf.comp_proj input.snd.snd).prodMk (input.snd.fst.hasCirc (s := 0)))
    have all := ((input.fst.fst.hasCirc (s := 0)).prodMk many).prodMk (one.prodMk (input.snd.snd.hasCirc (s := 0)))
    exact all.mono (by omega)
  refine Turns.mono (.reversible (act (f := fun a => a) IsProj.id.hasCirc) (act acts.inv) ?_ ?_) ?_
  · rintro A ⟨⟨w', w⟩, z, a⟩ ⟨⟨hw', hw⟩, hz, ha⟩
    have moved : a • z ∈ a • A.1 := Set.smul_mem_smul_set_iff.2 hz
    exact ⟨⟨⟨ha, moved⟩, hw', fun k hk => (hmember A _ a ha moved).ge (Set.smul_mem_smul_set (hw k hk))⟩, by simp⟩
  · rintro A ⟨⟨w', w⟩, z, a⟩ ⟨⟨ha, hz⟩, hw', hw⟩
    exact ⟨⟨⟨hw', fun k hk => Set.mem_smul_set_iff_inv_smul_mem.1 ((hmember A z a ha hz).le (hw k hk))⟩,
      Set.mem_smul_set_iff_inv_smul_mem.1 hz, ha⟩, by simp⟩
  · have := acts.short
    have := (acts.copies hK).short
    have : T ≤ K * T := Nat.le_mul_of_pos_left T hK
    simp only [len_prod]
    omega

/-- **Erasing.** A register holds `a` and a copy of `a • A`, beside `K` copies each of `A` and `a • A`. The finder gives a
solution `b` that depends only on `a • A`. We replace `a` by `b⁻¹ a`, which ranges over the stabilizer whatever `a • A` is, and
run the finder backwards. -/
theorem Finder.erase (finder : Finder p K s N F N) (acts : ActsWithin G Z T) (hmember : Locates N member) :
    Turns p (2 * s + 4 * (K * T) + 36 * T)
      (fun A : F => entangled (fun q : Z × G => pairs K A.1 (member A q.1).1) {q | q.2 ∈ N ∧ q.1 ∈ q.2 • A.1})
      fun A => entangled (fun q : Z × G => pairs K A.1 (member A q.1).1)
        {q | (∃ a ∈ N, q.1 ∈ a • A.1) ∧ q.2 ∈ N ∧ q.2 • A.1 = A.1} := by
  obtain ⟨answer, mem, right, read⟩ := finder
  have find (C : F → Set (Z × G)) := Turns.superpose read (by simp [Set.ncard_prod]) (fun A q => (A, member A q.1)) C
  have solves {A : F} {z a} (ha : a ∈ N) (hz : z ∈ a • A.1) : answer (A, member A z) • A.1 = a • A.1 :=
    (right (A, member A z) a ha (hmember A z a ha hz).symm).trans (hmember A z a ha hz)
  have replace {f : G → G} (hf : HasCirc f T) :
      HasCirc (fun q : (((Fin K → Z) × (Fin K → Z)) × G) × Z × G => (q.1, q.2.1, f q.1.2 * q.2.2)) (2 * T) :=
    (IsProj.id.fst.hasCirc.prodMk (s := 0) (IsProj.id.snd.fst.hasCirc.prodMk (s := 0)
      (acts.mul.comp₂ (t := 0) (hf.comp_proj IsProj.id.fst.snd) IsProj.id.snd.snd.hasCirc))).mono (by omega)
  refine (((find _).trans (.reversible (replace acts.inv) (replace IsProj.id.hasCirc) ?_ ?_)).trans (find _).symm).mono ?_
  · rintro A ⟨⟨w, b⟩, z, a⟩ ⟨⟨ha, hz⟩, hw, hb⟩
    obtain rfl : b = answer (A, member A z) := hb
    exact ⟨⟨⟨⟨a, ha, hz⟩, N.mul_mem (N.inv_mem (mem _)) ha,
      (mul_smul ..).trans (inv_smul_eq_iff.2 (solves ha hz).symm)⟩, hw, rfl⟩, by simp⟩
  · rintro A ⟨⟨w, b⟩, z, c⟩ ⟨⟨⟨a, ha, hz : z ∈ a • A.1⟩, hc, fixed : c • A.1 = A.1⟩, hw, hb⟩
    obtain rfl : b = answer (A, member A z) := hb
    exact ⟨⟨⟨N.mul_mem (mem _) hc,
      show z ∈ (answer (A, member A z) * c) • A.1 by rwa [mul_smul, fixed, solves ha hz]⟩, hw, rfl⟩, by simp⟩
  · have := acts.short
    have : K * len Z ≤ K * T := Nat.mul_le_mul_left K (by omega)
    simp only [len_prod, len_fun, Fintype.card_fin]
    omega

/-- **Preparing an orbit state:** act by the superposition over `N`, and erase the group element. -/
theorem Finder.yields_orbitState (finder : Finder p K s N F N) (acts : ActsWithin G Z T) (family : IsFamily N F) (hK : 1 ≤ K)
    (group : Yields p u (fun _ : Unit => (Set.univ : Set Unit)) fun _ => (N : Set G)) :
    Yields p (u + 2 * s + 120 * (K * T)) (fun A : F => copies (3 * K) A.1) fun A => orbitState N K A.1 := by
  obtain ⟨member, hmember⟩ := family.exists_locates
  have divide : Yields p 0 (fun A : F => copies (3 * K) A.1) fun A => pairs K A.1 A.1 ×ˢ A.1 :=
    (Yields.fewer (by omega : K + K + 1 ≤ 3 * K)).trans (((Turns.uncons (K + K)).trans .swap).trans (Turns.split K K).left).yields
  have start : Yields p _ (fun A : F => copies (3 * K) A.1) fun A => pairs K A.1 A.1 ×ˢ A.1 ×ˢ (N : Set G) :=
    divide.trans (Turns.unit.yields.trans (group.comp fun _ : F => ()).right).right
  have input := IsProj.id (α := ((Fin K → Z) × (Fin K → Z)) × Z × G)
  have output := IsProj.id (α := ((Fin K → Z) × Z) × (Fin K → Z) × G)
  -- After the erasing, the state is a product.
  have factor : Turns p _
      (fun A : F => entangled (fun q : Z × G => pairs K A.1 (member A q.1).1)
        {q | (∃ a ∈ N, q.1 ∈ a • A.1) ∧ q.2 ∈ N ∧ q.2 • A.1 = A.1})
      fun A => orbitState N K A.1 ×ˢ copies K A.1 ×ˢ {c : G | c ∈ N ∧ c • A.1 = A.1} :=
    .reversible (s := 0) ((input.fst.snd.prodMk input.snd.fst).prodMk (input.fst.fst.prodMk input.snd.snd)).hasCirc
      ((output.snd.fst.prodMk output.fst.fst).prodMk (output.fst.snd.prodMk output.snd.snd)).hasCirc
      (fun A q ⟨⟨⟨a, ha, hz⟩, hc⟩, hw', hw⟩ => ⟨⟨⟨a, ha, fun k hk => (hmember A q.2.1 a ha hz).le (hw k hk), hz⟩, hw', hc⟩, rfl⟩)
      fun A q ⟨⟨a, ha, hw, hz⟩, hw', hc⟩ => ⟨⟨⟨⟨a, ha, hz⟩, hc⟩, hw', fun k hk => (hmember A q.1.2 a ha hz).ge (hw k hk)⟩, rfl⟩
  have run := (start.trans (((turns_acted acts hK hmember).trans (finder.erase acts hmember)).trans factor).yields).trans .fst
  have := acts.short
  have := (acts.copies hK).short
  have : T ≤ K * T := Nat.le_mul_of_pos_left T hK
  exact run.mono (by simp only [len_prod]; omega)

end Preparing

/-- **Products** (Lemma 12.6), for two subgroups that commute. -/
theorem Searchable.product {K' : ℕ} (searchN : Searchable p K R N) (searchQ : Searchable p K' R Q) (hK : 1 ≤ K) (hK' : 1 ≤ K')
    (hR : 1 ≤ R) (group : Yields p R (fun _ : Unit => (Set.univ : Set Unit)) fun _ => (N : Set G)) (hN : N ≤ H) (hQ : Q ≤ H)
    (comm : ∀ b ∈ Q, ∀ a ∈ N, Commute a b) (factor : ∀ g ∈ H, ∃ a ∈ N, ∃ b ∈ Q, a * b = g) :
    Searchable p (3 * K * K') (500 * R) H := by
  intro Z _ _ _ _ T F acts family
  have finder := searchN Z T F acts (family.of_le hN)
  have le : T ≤ K * T := Nat.le_mul_of_pos_left T hK
  have wide := acts.copies hK
  have actsOnNames : ActsWithin G ((Fin K → Z) × Z) (2 * (K * T)) :=
    ⟨by have := acts.short; have := wide.short; rw [len_prod]; omega, acts.mul.mono (by omega), acts.inv.mono (by omega),
      ((wide.smul.comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.fst)).prodMk
        (acts.smul.comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.snd))).mono (by omega)⟩
  -- Search `Q` on the names.
  obtain ⟨b, mem, right, read⟩ := searchQ _ _ _ actsOnNames (family.orbitStates (K := K) hN hQ comm)
  let name (A : F) : orbitState N K '' F := ⟨_, A.1, A.2, rfl⟩
  have names := (finder.yields_orbitState acts (family.of_le hN) hK group).each K'
  have first := Reads.of_yields ((names.comp Prod.fst).prod (names.comp Prod.snd)) (read.comp (Prod.map name name))
  -- Correct the result by an element of `N`.
  have more : K ≤ 3 * K * K' := by nlinarith
  refine ((finder.mono more le_rfl hN).correct acts family (hK.trans more) (fun _ => hQ (mem _)) first ?_).mono le_rfl ?_ le_rfl
  · rintro ⟨A, B⟩ _ hg (e : _ • A.1 = B.1)
    obtain ⟨a, ha, c, hc, rfl⟩ := factor _ hg
    have same : b (name A, name B) • orbitState N K A.1 = orbitState N K B.1 := right (name A, name B) c hc <|
      show c • orbitState N K A.1 = orbitState N K B.1 by rw [← e, mul_smul, orbitState_smul ha, smul_orbitState (comm c hc)]
    rw [smul_orbitState (comm _ (mem _))] at same
    rcases B.1.eq_empty_or_nonempty with empty | ⟨z, hz⟩
    · have : A.1 = ∅ := Set.smul_set_eq_empty.1 (e.trans empty)
      exact ⟨1, N.one_mem, by simp [empty, this]⟩
    · have point : (fun _ => z, z) ∈ orbitState N K B.1 := ⟨1, N.one_mem, by simpa [copies] using ⟨fun _ => hz, hz⟩⟩
      exact (family.of_le hN).same_orbit (family.smul_mem _ (hQ (mem _)) _ A.2) B.2 (same.ge point) point
  · have : K * T ≤ R * (K * T) := Nat.le_mul_of_pos_left _ hR
    have : R ≤ R * (K * T) := Nat.le_mul_of_pos_right _ (by have := acts.short; omega)
    nlinarith

end SymmetricActions.Quantum
