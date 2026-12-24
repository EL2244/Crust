import SixRounds.Six.Configuration

/-!
# Some chain can always wait

This is Section 14, the heart of the proof. Among the given chains, let `Z` have the latest value in the two middle rounds.
Since every chain is named from both sides, we may take that to be its round 4. Then `Z` is rising, so its values in the
rounds 5 and 6 are later still. We show that the first of them is not in the table (Claim 1), that it can be changed without
disturbing any other chain (Claim 2), and that the same then holds for the second.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

variable {K W : Type} [AddCommGroup W] (F : Point K W → W) (T : Set (Point K W)) (C : Set (Side K W))
  (Ω : Set (Point K W)) (shift : (Point K W → F2) → W → F2) (time : Point K W → ℕ) (𝒵 : Set (Side K W))

/-- The changes of the outer and of the inner word of the far side of a chain. -/
def farChange (δ : Point K W → F2) (Z : Side K W) : F2 × F2 :=
  (shift δ (Z.word F 5) + δ (Z.point F 6), shift δ (Z.word F 6))

/-- Some perturbation changes the far side of `Z` by `m`, and no other side of a chain in `𝒵`. That side is *independent*
(Definition 10.6) if this holds for both `m = (1, 0)` and `m = (0, 1)`. -/
def MovesAlone (Z : Side K W) (m : F2 × F2) : Prop :=
  ∃ δ, Perturbs F T C δ ∧ farChange F shift δ Z = m ∧ ∀ Z' ∈ 𝒵, Z' ≠ Z → farChange F shift δ Z' = (0, 0)

/-- `𝒵` is a set of chains of `Ω`, each named from both sides, at which the cipher has not been queried. -/
structure Unqueried : Prop where
  rev_mem : ∀ {Z}, Z ∈ 𝒵 → Z.rev F ∈ 𝒵
  liesIn : ∀ {Z}, Z ∈ 𝒵 → Z.LiesIn F Ω
  not_mem : ∀ {Z}, Z ∈ 𝒵 → Z ∉ C

/-- In a configuration, `Z` has the latest value in round 4 among such a set of chains. -/
structure Latest (Z : Side K W) : Prop extends Configuration F T C Ω shift time, Unqueried F C Ω 𝒵 where
  mem : Z ∈ 𝒵
  latest : ∀ {Z'}, Z' ∈ 𝒵 → time (Z'.point F 4) ≤ time (Z.point F 4)

/-- Of all the outputs on the chains of `𝒵` and their middle words, `δ` changes just the output at `p`. -/
structure Isolates (δ : Point K W → F2) (p : Point K W) : Prop where
  perturbs : Perturbs F T C δ
  self : δ p = 1
  outputs : ∀ Z ∈ 𝒵, ∀ i, 1 ≤ i ∧ i ≤ 6 → δ (Z.point F i) ≠ 0 → Z.point F i = p
  middle : ∀ Z ∈ 𝒵, shift δ (Z.word F 4) = 0

variable [Module F2 W] {F T C Ω shift time 𝒵} {Z Z' c : Side K W} {δ : Point K W → F2} {p : Point K W}

namespace Latest
variable (h : Latest F T C Ω shift time 𝒵 Z)
include h

theorem latest_three (hZ : Z' ∈ 𝒵) : time (Z'.point F 3) ≤ time (Z.point F 4) :=
  Z'.point_rev F 4 3 ▸ h.latest (h.rev_mem hZ)

omit [Module F2 W] in
theorem queried_liesIn (hc : c ∈ C) : c.LiesIn F Ω := fun j hj => h.used_subset (point_mem_used hc j hj)

/-- `Z` rises from round 3 to round 4, and being a valley it goes on rising. -/
theorem rising : time (Z.point F 4) < time (Z.point F 5) ∧ time (Z.point F 5) < time (Z.point F 6) := by
  have := h.latest_three h.mem
  have h₄ := h.good.no_peak (h.liesIn h.mem) 3
  have h₅ := h.good.no_peak (h.liesIn h.mem) 4
  simp only [Nat.reduceAdd] at h₄ h₅
  omega

/-- A chain that rises through round 4, no earlier than `Z`, shares its round 5 with no other chain of `𝒵`. -/
theorem alone (hc : c.LiesIn F Ω) (up : time (c.point F 3) ≤ time (c.point F 4)) (late : time (Z.point F 4) ≤ time (c.point F 4))
    (hZ : Z' ∈ 𝒵) (e : Z'.point F 5 = c.point F 5) : Z' = c :=
  h.good.no_merge hc (h.liesIn hZ) 3 e up (by have := h.latest_three hZ; omega)

/-- **Claim 1.** The value of `Z` in round 5 has not been fixed. The three cases use the rules (Length), (Meet) and (Xor). -/
theorem not_fixed : Z.point F 5 ∉ T := by
  intro fixed
  have sep := h.separated
  have chk := h.checked
  have used₄ : Z.point F 4 ∈ used F T C := h.earlier (.inl fixed) h.rising.1.le
  have used₃ : Z.point F 3 ∈ used F T C := h.earlier used₄ (h.latest_three h.mem)
  -- The word `x₅` is known, so whatever changes `x₃` changes the output of round 4 too.
  have cancels {δ} (hδ : Perturbs F T C δ) : shift δ (Z.word F 3) = δ (Z.point F 4) :=
    xor_eq_zero.1 ((h.step hδ (h.liesIn h.mem) 3).symm.trans (h.table hδ fixed))
  have open₃ : Z.point F 3 ∉ T := fun fixed₃ => by
    have open₄ : Z.point F 4 ∉ T := fun fixed₄ => h.not_mem h.mem (h.queried (h.closed.liesIn 2 fixed₃ fixed₄ fixed))
    obtain ⟨δ, hδ, one⟩ := sep.exists_perturbs chk open₄
    exact zero_ne_one ((h.table hδ fixed₃).symm.trans ((cancels hδ).trans one))
  obtain ⟨c', hc', at₃⟩ := sep.of_mem_used used₃ open₃
  have drift {δ} (hδ : Perturbs F T C δ) : c'.drift F δ 3 = δ (Z.point F 4) := by
    rw [← h.chain hδ hc' 3 (by omega), Side.word_eq at₃, cancels hδ]
  by_cases fixed₄ : Z.point F 4 ∈ T
  · -- `x₃` is known from the rounds 1 and 2 of a cipher query, so (Meet) applies.
    have known : ¬ Interior F T c' 3 := fun int => by
      have hδ := sep.perturbs_variableAt chk hc' int
      exact one_ne_zero ((sep.drift_variableAt chk hc' int).symm.trans ((drift hδ).trans (hδ.table fixed₄)))
    rw [← at₃] at open₃
    obtain ⟨a, b, _, _, _, mem, interior⟩ := sep.gap chk hc' fun l => open₃ (l 3 (by omega))
    have := (mem 3 (by omega)).not.1 open₃
    rw [interior] at known
    exact open₃ (h.closed.meet c' Z at₃ ((mem 1 (by omega)).2 (by omega)) ((mem 2 (by omega)).2 (by omega)) fixed₄ fixed)
  -- `Z` crosses two cipher queries. They must share their round 2, and then (Xor) applies.
  obtain ⟨c, hc, at₄⟩ := sep.of_mem_used used₄ fixed₄
  have apart : c.point F 4 ≠ c'.point F 4 := fun e => h.not_mem h.mem (Side.eq_of_points 3 at₃ (e.symm.trans at₄) ▸ hc')
  have int : Interior F T c' 3 := by_contra fun n => by
    obtain ⟨δ, hδ, one⟩ := sep.exists_perturbs chk fixed₄
    exact zero_ne_one ((hδ.drift_eq_zero hc' (by omega) n).symm.trans ((drift hδ).trans one))
  have at₂ : c.point F 2 = c'.point F 2 := by
    have := drift (sep.perturbs_variableAt chk hc' int)
    rw [sep.drift_variableAt chk hc' int, ← at₄,
      sep.variableAt_point chk hc' int hc ((Side.forward_eq at₄).trans (Side.forward_eq at₃).symm) 4] at this
    by_contra n
    simp [Linked, n, apart] at this
  have fixed₆ : c.point F 6 ∈ T := by_contra fun n => by
    obtain ⟨δ, hδ, one⟩ := sep.exists_perturbs chk n
    have e : 0 + δ (c'.point F 2) = δ (Z.point F 4) := drift hδ
    exact zero_ne_one (α := F2) (by xor [hδ.even hc, e, congrArg δ at₂, congrArg δ at₄, one])
  have fixed₁ : c.point F 1 ∈ T := by_contra fun n =>
    apart (by rw [sep.own hc ⟨⟨1, le_rfl, by omega, n⟩, 4, by omega, by omega, at₄ ▸ fixed₄⟩ hc' at₂.symm])
  have fixed₁' : c'.point F 1 ∈ T := by_contra fun n =>
    apart (by rw [sep.own hc' ⟨⟨1, le_rfl, by omega, n⟩, 3, by omega, by omega, at₃ ▸ open₃⟩ hc at₂])
  have complete : (c.rev F).LiesIn F T := by
    refine chk.second (x₂ := (Z.rev F).word F 2) (x₆ := (c'.rev F).word F 6) (sep.rev_mem hc) (by rwa [c.point_rev F 1 6])
      (by rwa [c.point_rev F 6 1]) ?_ ?_ ?_
    · rw [← Z.point_rev F 2 5] at fixed
      simpa only [Side.point, Side.rev, Side.forward_eq at₄, Side.key_eq at₄] using fixed
    · rw [← c'.point_rev F 6 1] at fixed₁'
      simpa only [Side.point, Side.rev, Side.forward_eq at₂, Side.key_eq at₂] using fixed₁'
    · simp only [Side.word_rev F _ (i := 2) (j := 5) rfl, Side.word_rev F _ (i := 6) (j := 1) rfl]
      xor [c.word_step F 3, c.word_step F 1, Z.word_step F 3, c'.word_step F 1, Side.word_eq at₃, congrArg F at₂, congrArg F at₄]
  exact fixed₄ (by rw [← at₄, ← c.point_rev F 3 4]; exact complete 3 (by omega))

omit [Module F2 W] in
/-- A late value that has not been used can be changed by itself. -/
theorem isolates_only (hp : p ∈ Ω) (new : p ∉ used F T C) (late : time (Z.point F 4) ≤ time p) :
    Isolates F T C shift 𝒵 (only p) p :=
  ⟨perturbs_only new, only_self p, fun _ _ _ _ => not_imp_comm.1 only_of_ne,
    fun _ hZ => h.lazy hp (h.liesIn hZ 4 (by omega)) new ((h.latest hZ).trans late)⟩

/-- A cipher query through the value of `Z` in round 5 was evaluated backwards from there. -/
theorem backwards (hc : c ∈ C) (int : Interior F T c 4) (at₅ : c.point F 5 = Z.point F 5) :
    time (c.point F 5) < time (c.point F 4) ∧ time (c.point F 4) < time (c.point F 3) := by
  have : ¬ time (c.point F 3) ≤ time (c.point F 4) := fun up => h.not_mem h.mem <|
    h.good.no_merge (h.liesIn h.mem) (h.queried_liesIn hc) 3 at₅ (h.latest_three h.mem) (by omega) ▸ hc
  have := h.fromAnEnd c hc 3 int
  simp only [Nat.reduceAdd] at this
  omega

/-- The values that share a variable with it come too late to lie on the chains of `𝒵`. -/
theorem linked_late (hc : c ∈ C) (int : Interior F T c 4) (at₅ : c.point F 5 = Z.point F 5) {c'} (hc' : c' ∈ C)
    (l : Linked F c 3 c') : time (Z.point F 4) < time (c'.point F 3) ∧ time (Z.point F 4) < time (c'.point F 4) ∧
      ∀ Z' ∈ 𝒵, Z'.point F 5 = c'.point F 5 → Z'.point F 5 = Z.point F 5 := by
  have := h.rising.1
  have back := h.backwards hc int at₅
  have t₅ := congrArg time at₅
  by_cases ne : c' = c
  · subst ne; exact ⟨by omega, by omega, fun _ _ e => e.trans at₅⟩
  have int' := (h.separated.linked h.checked hc hc' int l ne).1
  rcases l with at₃ | at₅'
  · have : ¬ time (c'.point F 5) ≤ time (c'.point F 4) := fun down =>
      ne (h.good.no_merge (h.queried_liesIn hc) (h.queried_liesIn hc') 5 at₃ back.1.le (by omega))
    have up := h.fromAnEnd c' hc' 3 int'
    simp only [Nat.reduceAdd] at up
    have t₃ := congrArg time at₃
    exact ⟨by omega, by omega, fun Z' hZ e =>
      (h.not_mem hZ (h.alone (h.queried_liesIn hc') (by omega) (by omega) hZ e ▸ hc')).elim⟩
  · have := h.backwards hc' int' (at₅'.trans at₅)
    have : time (c'.point F 5) = time (c.point F 5) := congrArg time at₅'
    exact ⟨by omega, by omega, fun _ _ e => e.trans (at₅'.trans at₅)⟩

/-- **Claim 2.** The value of `Z` in round 5 can be changed without changing another value or a middle word on `𝒵`. -/
theorem exists_isolates : ∃ δ, Isolates F T C shift 𝒵 δ (Z.point F 5) := by
  have sep := h.separated
  have chk := h.checked
  by_cases old : Z.point F 5 ∈ used F T C
  swap; · exact ⟨_, h.isolates_only (h.liesIn h.mem 5 (by omega)) old h.rising.1.le⟩
  obtain ⟨c, hc, at₅⟩ := sep.of_mem_used old h.not_fixed
  have int : Interior F T c 4 := by
    have open₅ := at₅ ▸ h.not_fixed
    obtain ⟨a, b, _, _, _, mem, interior⟩ := sep.gap chk hc fun l => open₅ (l 5 (by omega))
    rw [mem 5 (by omega)] at open₅
    exact (interior 4).2 (by omega)
  have hδ := sep.perturbs_variableAt chk hc int
  have outputs (Z') (hZ : Z' ∈ 𝒵) (i) (hi : 1 ≤ i ∧ i ≤ 6) (n : variableAt F C c 3 (Z'.point F i) ≠ 0) :
      Z'.point F i = Z.point F 5 := by
    obtain ⟨c', hc', l, e⟩ := variableAt_ne_zero n
    obtain ⟨late, -, five⟩ := h.linked_late hc int at₅ hc' l
    rcases e with e | e
    · rcases Side.align e with e | e
      exacts [absurd (e ▸ h.latest_three hZ) late.not_ge, absurd (e ▸ h.latest_three (h.rev_mem hZ)) late.not_ge]
    · rcases Side.align e with e' | e'
      exacts [e.trans (e'.symm.trans (five _ hZ e')), e.trans (e'.symm.trans (five _ (h.rev_mem hZ) e'))]
  refine ⟨_, hδ, by rw [← at₅, sep.variableAt_self chk hc int 5]; simp, outputs, fun Z' hZ => ?_⟩
  by_cases fixed : Z'.point F 4 ∈ T
  · exact h.table hδ fixed
  obtain ⟨c', hc', at₄⟩ := sep.of_mem_used (h.earlier old ((h.latest hZ).trans h.rising.1.le)) fixed
  rw [← Side.word_eq at₄, h.chain hδ hc' 4 (by omega)]
  have zero (k) (hk : k = 1 ∨ k = 3) : variableAt F C c 3 (c'.point F k) = 0 := by_contra fun n => by
    obtain ⟨b, -, l, e⟩ := variableAt_ne_zero n
    have hd : c'.forward = c.forward := by
      rw [← l.forward_eq]
      rcases e with e | e <;> exact ((Side.position_eq e).resolve_right (by omega)).1
    refine n ((sep.variableAt_point chk hc int hc' hd k).trans (ite_eq_right fun l => ?_))
    exact (h.linked_late hc int at₅ hc' l.1).2.1.not_ge (at₄ ▸ h.latest hZ)
  simp [Side.drift, zero]

/-- Changing an outer value that `Z` has to itself moves one word of its far side, and nothing else. -/
theorem farChange_eq [DecidableEq (Side K W)] {j : ℕ} (hj : j = 5 ∨ j = 6) (iso : Isolates F T C shift 𝒵 δ (Z.point F j))
    (own : ∀ Z' ∈ 𝒵, Z'.point F j = Z.point F j → Z' = Z) (hZ : Z' ∈ 𝒵) :
    farChange F shift δ Z' = (if Z' = Z ∧ 6 = j then 1 else 0, if Z' = Z ∧ 5 = j then 1 else 0) := by
  have out (i) (hi : 4 ≤ i ∧ i ≤ 6) : δ (Z'.point F i) = if Z' = Z ∧ i = j then 1 else 0 := by
    split_ifs with e
    · rw [e.1, e.2, iso.self]
    by_contra n
    have same := iso.outputs Z' hZ i (by omega) n
    obtain rfl : i = j := ((Side.position_eq same).resolve_right (by omega)).2
    exact e ⟨own Z' hZ same, rfl⟩
  have three : shift δ (Z'.word F 3) = 0 := Z'.word_rev F (i := 4) (j := 3) rfl ▸ iso.middle _ (h.rev_mem hZ)
  rw [farChange, h.step iso.perturbs (h.liesIn hZ) 3, h.step iso.perturbs (h.liesIn hZ) 4, three, iso.middle _ hZ,
    out 4 (by omega), out 5 (by omega), out 6 (by omega), ite_eq_right (by omega)]
  simp only [zero_add]

/-- The far side of `Z` is independent. -/
theorem independent : MovesAlone F T C shift 𝒵 Z (1, 0) ∧ MovesAlone F T C shift 𝒵 Z (0, 1) := by
  classical
  obtain ⟨δ, iso⟩ := h.exists_isolates
  have five {Z'} := h.farChange_eq (Z' := Z') (.inl rfl) iso fun _ => h.alone (h.liesIn h.mem) (h.latest_three h.mem) le_rfl
  have inner {Z'} (hZ : Z' ∈ 𝒵) : shift δ (Z'.word F 6) = if Z' = Z then 1 else 0 := by
    simpa [farChange] using congrArg Prod.snd (five hZ)
  -- The input of `Z` in round 6 moves, unlike those of the used points and of the other chains.
  have new : Z.point F 6 ∉ used F T C := fun old => by
    refine one_ne_zero (α := F2) (((inner h.mem).trans (ite_eq_left rfl)).symm.trans ?_)
    by_cases fixed : Z.point F 6 ∈ T
    · exact h.table iso.perturbs fixed
    obtain ⟨c, hc, e⟩ := h.separated.of_mem_used old fixed
    rw [← Side.word_eq e, h.chain iso.perturbs hc 6 (by omega)]
    exact iso.perturbs.drift_eq_zero hc (by omega) fun int => by have := int.bounds; omega
  have iso' := h.isolates_only (h.liesIn h.mem 6 (by omega)) new (h.rising.1.trans h.rising.2).le
  have six {Z'} := h.farChange_eq (Z' := Z') (.inr rfl) iso' fun Z' hZ e => by_contra fun ne => by
    simpa [inner hZ, inner h.mem, ne] using congrArg (shift δ) (Side.word_eq e)
  exact ⟨⟨_, iso'.perturbs, by simp [six h.mem], fun _ hZ ne => by simp [six hZ, ne]⟩,
    _, iso.perturbs, by simp [five h.mem], fun _ hZ ne => by simp [five hZ, ne]⟩

end Latest

/-- **Some chain can always wait** (Proposition 14.1). In a configuration, every nonempty set of unqueried chains contains
one with an independent side. -/
theorem Configuration.some_chain_can_wait (h : Configuration F T C Ω shift time) (h𝒵 : Unqueried F C Ω 𝒵) (finite : 𝒵.Finite)
    (nonempty : 𝒵.Nonempty) : ∃ Z ∈ 𝒵, MovesAlone F T C shift 𝒵 Z (1, 0) ∧ MovesAlone F T C shift 𝒵 Z (0, 1) := by
  obtain ⟨Z, mem, latest⟩ := 𝒵.exists_max_image (fun Z => time (Z.point F 4)) finite nonempty
  exact ⟨Z, mem, Latest.independent ⟨h, h𝒵, mem, latest _⟩⟩

end SixRounds.Six
