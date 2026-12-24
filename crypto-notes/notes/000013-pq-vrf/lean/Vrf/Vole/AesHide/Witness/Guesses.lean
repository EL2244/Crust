import Vrf.Vole.AesHide.Statement.Wrappers
import Vrf.Vole.AesHide.Proof.Two
import Vrf.Vole.AesHide.Proof.Miss
/-! # The guesses and the other parts of the simulators, written out -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Function Finset
attribute [local irreducible] List.finRange
variable {P : Params}

theorem eq_add {a b c : Blk} : a = b + c ↔ b = a + c :=
  ⟨fun h => by rw [h, add_assoc, blk_add_self, add_zero], fun h => by rw [h, add_assoc, blk_add_self, add_zero]⟩
theorem turn (a b c : Blk) : a + b + c = c + b + a := by abel
theorem eq_invFun {f : Blk → Blk} (h : Injective f) {a b} : invFun f b = a ↔ b = f a :=
  ⟨fun e => e ▸ (rightInverse_invFun (Finite.injective_iff_surjective.1 h) b).symm, fun e => e ▸ leftInverse_invFun h a⟩
theorem met_forward (m : Made P) (π : Proof (ops P)) (lab : m.note.1 = m.v.lab) (o : π.opening = m.o) (c : π.later.c = m.c) (k x y) :
    m.δ ∈ (faker P).guess m.σ π m.note ⟨.inr (.inl (k, true, x)), y⟩ ↔
      ∃ j, m.key j = k ∧ (x = m.arg j ∨ ∃ p, j = .inl p ∧ y = m.node p) := by
  simp only [faker, List.mem_append, List.mem_flatMap, mem_toList, mem_univ, true_and, if_true, o, c, lab, Sum.exists, or_assoc,
    List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_and, exists_false, Sum.inl.injEq, exists_eq_left']
  refine or_congr (exists_congr fun p => and_congr .rfl (or_congr ?_ ?_)) (or_congr (exists_congr fun p => and_congr .rfl ?_)
    (exists_congr fun e => and_congr .rfl ?_))
  · exact eq_add.trans (eq_comm.trans (eq_add.trans .rfl))
  · refine eq_add.trans ((eq_invFun (orth_inj _)).trans (eq_comm.trans (eq_add.trans (eq_comm.trans ?_))))
    exact eq_comm.trans (iff_of_eq (congrArg (y = ·) (turn ..)))
  · exact eq_add.trans (eq_comm.trans (eq_add.trans .rfl))
  · exact eq_add.trans (by rw [add_comm]; rfl)
theorem met (m : Made P) (π : Proof (ops P)) (lab : m.note.1 = m.v.lab) (o : π.opening = m.o) (c : π.later.c = m.c) (e) :
    m.δ ∈ (faker P).guess m.σ π m.note e ↔ m.Met e := by
  have lo (k x y e) (h : Entry e k x y) (g : (faker P).guess m.σ π m.note e = (faker P).guess m.σ π m.note ⟨.inr (.inl (k, true, x)), y⟩) :
      m.δ ∈ (faker P).guess m.σ π m.note e ↔ m.Met e := by
    rw [g, met_forward m π lab o c]
    refine ⟨fun ⟨j, a, b⟩ => .inr ⟨j, x, y, a ▸ h, b⟩, ?_⟩
    rintro (a | ⟨j, x', y', a, b⟩)
    · rcases h with rfl | rfl <;> cases a
    · rcases h with rfl | rfl <;> rcases a with a | a <;> cases a <;> exact ⟨j, rfl, b⟩
  rcases e with ⟨z | ⟨k, _ | _, x⟩ | z, v⟩
  · have no : m.Met ⟨.inl z, v⟩ ↔ z = .coins m.σ m.δ :=
      ⟨fun h => h.elim Sum.inl.inj fun ⟨_, _, _, h, _⟩ => (by rcases h with h | h <;> cases h), fun h => .inl (congrArg _ h)⟩
    rw [no]
    cases z <;> first | exact ⟨fun h => (List.not_mem_nil h).elim, fun h => by cases h⟩ | skip
    simp only [faker, List.mem_ite_nil_right, List.mem_singleton, Pt.coins.injEq]
    exact and_congr_right' eq_comm
  · exact lo k v x _ (.inr rfl) rfl
  · exact lo k x v _ (.inl rfl) rfl
  · exact ⟨nofun, fun h => h.elim nofun fun ⟨_, _, _, h, _⟩ => (by rcases h with h | h <;> cases h)⟩
theorem met_padded (m : Made P) (a) (π : Proof (ops P)) (lab : m.note.1 = m.v.lab) (o : π.opening = m.o) (c : π.later.c = m.c) (e) :
    m.δ ∈ (padded P).guess m.σ π (m.note, a) e ↔ m.Met e ∨ ∃ j x y, Entry e (m.key (.inr j)) x y ∧ y + a j = m.δ := by
  refine List.mem_append.trans (or_congr (met m π lab o c e) ?_)
  have key (j : Ends P) : Sum.elim (fun p => m.note.2.2.1 p.1 p.2) m.note.2.2.2 j = m.key (.inr j) := by cases j <;> rfl
  rcases e with ⟨z | ⟨k, _ | _, x⟩ | z, v⟩
  · exact ⟨nofun, fun ⟨_, _, _, h, _⟩ => (by rcases h with h | h <;> cases h)⟩
  iterate 2
    simp only [key, List.mem_flatMap, mem_toList, mem_univ, true_and, List.mem_ite_nil_right, List.mem_singleton]
    refine exists_congr fun j => ⟨?_, fun ⟨_, _, h, e⟩ => by rcases h with h | h <;> cases h; exact ⟨rfl, e.symm⟩⟩
    rintro ⟨rfl, e⟩
    first | exact ⟨_, _, .inr rfl, e.symm⟩ | exact ⟨_, _, .inl rfl, e.symm⟩
  · exact ⟨nofun, fun ⟨_, _, _, h, _⟩ => (by rcases h with h | h <;> cases h)⟩
theorem find_first {n : ℕ} (p : Fin n → Bool) (i) : (List.finRange n).find? p = some i ↔ p i ∧ ∀ j < i, ¬ p j := by
  rw [List.find?_eq_some_iff_getElem]
  refine and_congr_right fun _ => ⟨fun ⟨k, hk, e, h⟩ j hj => ?_, fun h => ⟨i, by simp, by simp, fun j hj => by simpa using h ⟨j, by omega⟩ hj⟩⟩
  simp only [List.getElem_finRange] at e h
  subst e
  simpa using h j hj
theorem guessExact : GuessExact := fun _ m a e lab => ⟨fun π o c => ⟨met m π lab o c e, met_padded m a π lab o c e⟩,
  fun π o c => ⟨met m (withThird π) lab o c e, met_padded m a (withThird π) lab o c e⟩⟩
theorem fakerPins : FakerPins := fun P g σ => by
  intro note
  have one (π) : fixed g ((faker P).note σ π) = .pure (note (val g ((ops P).labels σ π))) := by
    rw [fixed_eq_val _ (cost_note loose σ π).1]
    simp only [faker, val_bind, val_pure, val_all, val_allD]; rfl
  have two (π) : fixed g ((padded P).note σ π) = (unif _).map (note (val g ((ops P).labels σ π)), ·) := by
    simp only [padded, Math.fixed_seq, one, Math.fixed_sample, Math.fixed_pure, PMF.pure_bind]; rfl
  refine ⟨fun π => ⟨one π, two π⟩, fun π => ⟨one (withThird π), two (withThird π)⟩, rfl, fun _ => rfl, fun p i c => ?_, fun p h z v => ?_,
    ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  · refine Option.map_eq_some_iff.trans ⟨fun ⟨j, a, b⟩ => ?_, fun ⟨a, b, c⟩ => ⟨i, (find_first ..).2 ⟨decide_eq_true a,
      fun j hj h => b j hj (of_decide_eq_true h)⟩, c ▸ rfl⟩⟩
    cases b
    exact ⟨of_decide_eq_true ((find_first ..).1 a).1, fun j hj h => ((find_first ..).1 a).2 j hj (decide_eq_true h), rfl⟩
  · rcases z with z | z | ⟨k, _ | _, x⟩
    · cases z <;> simp [faker]
      exact ⟨fun ⟨a, b⟩ => ⟨_, by rw [a], b.symm⟩, fun ⟨_, a, b⟩ => by cases a; exact ⟨rfl, b.symm⟩⟩
    · simp [faker]
    · simp [faker, Core.both]
      refine ⟨fun ⟨a, b⟩ => ⟨_, .inr ⟨by rw [a, ← b, Equiv.apply_symm_apply], rfl⟩⟩, ?_⟩
      rintro ⟨_, ⟨a, -⟩ | ⟨a, b⟩⟩ <;> cases a
      exact ⟨rfl, (Equiv.symm_apply_apply ..).trans b.symm⟩
    · simp [faker, Core.both]
      refine ⟨fun ⟨a, b⟩ => ⟨_, .inl ⟨by rw [a], b.symm⟩⟩, ?_⟩
      rintro ⟨_, ⟨a, b⟩ | ⟨a, -⟩⟩ <;> cases a
      exact ⟨rfl, b.symm⟩
end Vrf.Vole.Cipher
