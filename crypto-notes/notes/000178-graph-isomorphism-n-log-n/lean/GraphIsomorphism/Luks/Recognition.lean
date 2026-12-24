import GraphIsomorphism.Groups.GiantTest
import GraphIsomorphism.Luks.Forks

/-!
# Recognizing a Cameron group (Lemma 11.5)

Take each triple of points for a fork, read off a frame from its orbit, and test the result. A true fork passes the
test, and whatever passes the test is good enough for the algorithm.
-/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv PermGroups Pointwise

variable {α : Type} {e : α → Tree} {V Y : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [∀ a, Coded (Y a)] [∀ a, DecidableEq (Y a)] [∀ a, MulAction (Perm (V a)) (Y a)] {G : ∀ a, Subgroup (Perm (V a))}
  {B : ∀ a, Finset (Y a)} {d : α → ℕ}

namespace Forks

variable {T : ∀ a, Finset (Y a × Y a × Y a)} {ω ν η : ∀ a, Y a} {n : α → ℕ} (hB : PTime e B) (hT : PTime e T)
  (hn : PTime e n)

include hB hT hn

theorem ptime_ball (hη : PTime e η) : PTime e fun a => ball (B a) (T a) (η a) (n a) := by
  refine .iterate_of_small (f := fun a => grow (B a) (T a)) (by polytime [PDec.bex]) hn (by polytime) hB.size
    fun a i _ => ?_
  have sub : ball (B a) (T a) (η a) i ⊆ B a := by
    cases i
    · exact Finset.filter_subset ..
    · rw [ball, Function.iterate_succ_apply']
      exact Finset.filter_subset ..
  change (enc (sorted (ball (B a) (T a) (η a) i))).size ≤ (enc (sorted (B a))).size
  simp only [size_enc_list, sum_map_sorted]
  exact Nat.succ_le_succ (Finset.sum_le_sum_of_subset sub)

theorem pdec_closer (hω : PTime e ω) (hν : PTime e ν) (hη : PTime e η) :
    PDec e fun a => Closer (B a) (T a) (n a) (ω a) (ν a) (η a) := by
  refine .bexLT hn ?_
  polytime [ptime_ball]

theorem ptime_star (hω : PTime e ω) (hν : PTime e ν) : PTime e fun a => star (B a) (T a) (n a) (ω a) (ν a) := by
  polytime [pdec_closer, PDec.bex]

theorem ptime_frame : PTime e fun a => frame (B a) (T a) (n a) := by polytime [ptime_star]

end Forks

theorem pdec_isFrame {F : ∀ a, Finset (Finset (Finset (Y a)))} (act : PAct e V Y) (hd : PTime e d) (hG : PTime e G)
    (hB : PTime e B) (hF : PTime e F) : PDec e fun a => IsFrame (d a) (G a) (B a) (F a) := by
  simp only [isFrame_iff]
  polytime [pdec_isGiantOn, PDec.bexLT]

/-- **Lemma 11.5.** The frame of a Cameron group with `k ≥ 8` can be found in polynomial time. -/
theorem exists_frame [∀ a, Fintype (Y a)] (act : PAct e V Y) (hd : PTime e d) (hG : PTime e G) (hB : PTime e B)
    (two : ∀ a, 2 ≤ (B a).card) (cameron : ∀ a, ∃ k j r, k ≤ d a ∧ Nonempty (Naming (G a) (B a) k j r)) :
    ∃ F : ∀ a, Finset (Finset (Finset (Y a))), PTime e F ∧ ∀ a, IsFrame (d a) (G a) (B a) (F a) := by
  have triples : PTime e fun a => B a ×ˢ B a ×ˢ B a := hB.sprod (hB.sprod hB)
  let guess (a) (t : {t // t ∈ B a ×ˢ B a ×ˢ B a}) := Forks.frame (B a) (orb (G a) t.1) ((B a).card * d a + 1)
  have orbit : PTime (ext e fun a => {t // t ∈ B a ×ˢ B a ×ˢ B a}) fun p => orb (G p.1) p.2.1 :=
    .orb_of_bound (by polytime) hG.weaken PTime.var.subtypeVal (triples.card.weaken.pbound.of_le fun ⟨a, t, ht⟩ => by
      obtain ⟨_, _, _, -, ⟨N⟩⟩ := cameron a
      refine Finset.card_le_card (Invariant.orb_subset (fun g hg t => ?_) ht)
      simp [N.invariant.smul_mem_iff hg])
  have computed : PTime (ext e fun a => {t // t ∈ B a ×ˢ B a ×ˢ B a}) fun p => guess p.1 p.2 :=
    Forks.ptime_frame hB.weaken orbit (hB.card.mulNat hd).succ.weaken
  obtain ⟨t, ht, spec⟩ := PDec.exists_ptime (p := fun a t => IsFrame (d a) (G a) (B a) (guess a t)) (.coeFinset triples)
    (pdec_isFrame (act.pull _ ptree_ext) hd.weaken hG.weaken hB.weaken computed) fun a => by
      obtain ⟨k, j, r, le, ⟨N⟩⟩ := cameron a
      have bounds := N.bounds
      obtain ⟨b, ω, ν, h⟩ := N.exists_arc_removing ⟨0, by omega⟩ ⟨0, by omega⟩
      obtain ⟨c, ν', ne, h'⟩ := h.exists_other
      have fork : N.IsFork (ω, ν, ν') := ⟨_, _, b, c, ne, h, h'⟩
      have few : r ≤ (B a).card :=
        N.size ▸ Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (N.two_le_choose (two a)) r)
      refine ⟨⟨(ω, ν, ν'), by simp [h.1, h.2.1, h'.2.1]⟩, ?_⟩
      dsimp only [guess]
      rw [Forks.frame_eq (fun t => mem_orb.trans (fork.orbit t)) (Nat.lt_succ_of_le (Nat.mul_le_mul few le))]
      exact N.isFrame le (two a)
  exact ⟨fun a => guess a (t a), PTime.subst (f := guess) computed ht, spec⟩

end GraphIsomorphism
