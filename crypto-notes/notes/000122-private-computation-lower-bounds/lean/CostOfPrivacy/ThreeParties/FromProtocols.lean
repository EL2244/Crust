import CostOfPrivacy.ThreeParties.Delta

/-!
# Protocols give systems of three transcripts

A private three-party protocol gives one by cut and paste. So does a two-party protocol for shares, with Carol as its
dealer (Corollary 9.6(c)); there we write down the three transcripts directly, without building the new protocol.
-/

noncomputable section

namespace CostOfPrivacy.ThreeParties

open Finset Protocol

variable {n : ℕ} {R M : Type} {f : Fn 2 n}

/-! ## Three parties -/

section
variable {π : Protocol 3 n Unit M}

/-- The transcripts of the channels that Alice, Bob and Carol do not see. -/
def transcripts (π : Protocol 3 n Unit M) (e : π.Execution) : Fin 3 → List (M × M) :=
  ![π.channel e 1 2, π.channel e 0 2, π.channel e 0 1]

private theorem transcripts_eq_iff {e e' : π.Execution} (i j l : Fin 3) (ne : i ≠ j) (hi : l ≠ i) (hj : l ≠ j) :
    transcripts π e l = transcripts π e' l ↔ π.channel e i j = π.channel e' i j := by
  wlog lt : i < j generalizing i j
  · exact (this j i ne.symm hj hi (by omega)).trans ⟨channel_eq_comm, channel_eq_comm⟩
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
    (i = 1 ∧ j = 2 ∧ l = 0) ∨ (i = 0 ∧ j = 2 ∧ l = 1) ∨ (i = 0 ∧ j = 1 ∧ l = 2) := by omega
  all_goals rfl

/-- The three transcripts of a private three-party protocol. -/
def ofProtocol (h : π.ComputesForCarol f) : System f (List (M × M)) where
  run x := (π.plainRun x).map (transcripts π)
  privacy i x x' alike := by
    have views : (π.plainRun x).map (π.view · i) = (π.plainRun x').map (π.view · i) := match i, alike with
      | 0, alike => h.alice x x' alike
      | 1, alike => h.bob x x' alike
      | 2, alike => h.carol x x' alike
    refine map_eq_of_determined views (fun e => edge i (transcripts π e)) fun e e' same => edge_eq_iff.2 fun l hl => ?_
    obtain ⟨j, hi, hj⟩ := Fin.exists_ne_and_ne_of_two_lt i l (by decide)
    exact (transcripts_eq_iff j i l hi hj.symm (by simpa using hl)).2 ((view_eq_iff.1 same).2 j hi)
  triangle v x occurs := by
    simp only [Law.map_map, Law.mem_support_map] at occurs
    choose e possible sees using occurs
    have agree (i j) (ne : i ≠ j) : π.channel (e i) i j = π.channel (e j) i j := by
      obtain ⟨l, hi, hj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
      rw [← transcripts_eq_iff i j l ne hi hj, edge_eq_iff.1 (sees i) l (by simpa), edge_eq_iff.1 (sees j) l (by simpa)]
    have parts (i) := mem_support_run.1 (possible i)
    have pasted : (fun j => e j j) ∈ (π.plainRun ![x 0 0, x 1 1]).support := mem_support_run.2
      ⟨fun | 0 => (parts 0).1 0 | 1 => (parts 1).1 1 | 2 => (parts 2).1 2, (parts 0).2.1, fun j => (parts j).2.2 j⟩
    rw [← Law.pr_eq_one_iff.1 (h.correct _) _ pasted, ← Law.pr_eq_one_iff.1 (h.correct _) _ (possible 2), result,
      view_paste e agree, result]

end

/-! ## Two parties and their dealer -/

variable {π : Protocol 2 n R M} {D : Correlation 2 R}

/-- Carol deals, and Alice and Bob compute shares. Alice then gives Bob a bit `ρ`, and each sends Carol its share
plus `ρ`. -/
def dealerTranscripts (π : Protocol 2 n R M) (ρ : Bit) (e : π.Execution) : Fin 3 → (R ⊕ List (M × M)) × Bit :=
  ![(.inl (e 1).dealt, π.result e 1 + ρ), (.inl (e 0).dealt, π.result e 0 + ρ), (.inr (π.channel e 0 1), ρ)]

/-- Their distribution. -/
def dealerRun (π : Protocol 2 n R M) (D : Correlation 2 R) (x : Inputs 2 n) :=
  (unif Bit).bind fun ρ => (π.run D x).map (dealerTranscripts π ρ)

/-- Carol sees her own strings and two random bits that add up to `f x`. -/
theorem dealerRun_carol (h : π.ComputesShares D f) (x : Inputs 2 n) : (dealerRun π D x).map (edge 2) =
    (D.prod (unif Bit)).map fun w => ((.inl (w.1 1), f x + w.2), (.inl (w.1 0), w.2)) := by
  ext φ
  calc _ = (π.run D x).ex fun e => (unif Bit).ex fun ρ => φ (edge 2 (dealerTranscripts π ρ e)) := Law.ex_comm _ _ _
    _ = (π.run D x).ex fun e => (unif Bit).ex fun b => φ ((.inl (e 1).dealt, f x + b), (.inl (e 0).dealt, b)) := by
        refine Law.ex_congr_support _ fun e he => .trans ?_ (ex_unif_comp (law_add_left (π.result e 0)) _)
        simp only [← Law.pr_eq_one_iff.1 (h.correct x) e he, Fin.sum_univ_two,
          (by decide : ∀ a b ρ : Bit, a + b + (a + ρ) = b + ρ)]
        rfl
    _ = _ := by simp only [run_eq, Law.ex_bind, Law.ex_map, Law.ex_const, Law.ex_prod]

/-- The three transcripts of two parties and their dealer. -/
def ofShares (h : π.ComputesShares D f) : System f ((R ⊕ List (M × M)) × Bit) where
  run := dealerRun π D
  privacy i x x' alike := by
    have party (j : Fin 2) (i : Fin 3) (same : x j = x' j) (determined : ∀ ρ e e', π.view e j = π.view e' j →
        edge i (dealerTranscripts π ρ e) = edge i (dealerTranscripts π ρ e')) :
        (dealerRun π D x).map (edge i) = (dealerRun π D x').map (edge i) := by
      simp only [dealerRun, Law.bind_map, Law.map_map]
      have hidden : π.viewOf D {j} x = π.viewOf D {j} x' := h.privacy {j} (by simp) (by simpa)
      exact Law.bind_congr _ fun ρ => map_eq_of_determined hidden _
        fun e e' views => determined ρ e e' (congrFun views ⟨j, mem_singleton_self j⟩)
    match i, alike with
    | 0, alike =>
      refine party 0 0 alike fun ρ e e' same => ?_
      have ⟨start, channel⟩ := view_eq_iff.1 same
      simp [edge, dealerTranscripts, result, same, start, channel_eq_comm (channel 1 (by decide))]
    | 1, alike =>
      refine party 1 1 alike fun ρ e e' same => ?_
      have ⟨start, channel⟩ := view_eq_iff.1 same
      simp [edge, dealerTranscripts, result, same, start, channel 0 (by decide)]
    | 2, (alike : f x = f x') => rw [dealerRun_carol h, dealerRun_carol h, alike]
  triangle v x occurs := by
    simp only [dealerRun, Law.bind_map, Law.map_map, Law.mem_support_bind, Law.mem_support_map] at occurs
    choose ρ _ e possible sees using occurs
    have shared (i j l : Fin 3) (hi : l ≠ i := by decide) (hj : l ≠ j := by decide) :
        dealerTranscripts π (ρ i) (e i) l = dealerTranscripts π (ρ j) (e j) l := by
      rw [edge_eq_iff.1 (sees i) l (by simpa), edge_eq_iff.1 (sees j) l (by simpa)]
    have ⟨talk, mask⟩ := Prod.mk.inj (shared 0 1 2)
    have ⟨dealt₀, share₀⟩ := Prod.mk.inj (shared 0 2 1)
    have ⟨dealt₁, share₁⟩ := Prod.mk.inj (shared 1 2 0)
    -- Paste Alice from her execution and Bob from his. Their strings are those of Carol's execution.
    have views := view_paste (fun j : Fin 2 => e j.castSucc) fun
      | 0, 0, _ | 1, 1, _ => rfl
      | 0, 1, _ => Sum.inr.inj talk
      | 1, 0, _ => channel_eq_comm (Sum.inr.inj talk).symm
    have parts (i) := mem_support_run.1 (possible i)
    have dealt : (fun j : Fin 2 => (e j.castSucc j).dealt) = fun j => (e 2 j).dealt :=
      funext (Fin.forall_fin_two.2 ⟨Sum.inl.inj dealt₀, Sum.inl.inj dealt₁⟩)
    have pasted : (fun j : Fin 2 => e j.castSucc j) ∈ (π.run D ![x 0 0, x 1 1]).support := mem_support_run.2
      ⟨Fin.forall_fin_two.2 ⟨(parts 0).1 0, (parts 1).1 1⟩, dealt ▸ (parts 2).2.1, fun j => (parts _).2.2 j⟩
    calc f ![x 0 0, x 1 1] = π.result (e 0) 0 + π.result (e 1) 1 := by
          simp only [← Law.pr_eq_one_iff.1 (h.correct _) _ pasted, Fin.sum_univ_two, result, views]; rfl
      _ = π.result (e 2) 0 + π.result (e 2) 1 := by
          have unmask : ∀ ρ a b : Bit, a + b = a + ρ + (b + ρ) := by decide
          rw [unmask (ρ 0), share₀, mask, share₁, ← unmask]
      _ = f (x 2) := by rw [← Law.pr_eq_one_iff.1 (h.correct _) _ (possible 2), Fin.sum_univ_two]

/-- Carol's channels carry her strings and two more bits. -/
theorem H_ofShares_le (h : π.ComputesShares D f) : (ofShares h).H (edge 2) ≤ D.entropy + 2 := by
  have sees : ((ofShares h).P.map fun ω => edge 2 ω.2) = ((law f).prod (D.prod (unif Bit))).map
      fun w => ((.inl (w.2.1 1), w.1 + w.2.2), (.inl (w.2.1 0), w.2.2)) :=
    Law.bind_congr (unif (Inputs 2 n)) (dealerRun_carol h)
  have bit (μ : Law Bit) : μ.entropy ≤ 1 := by simpa using μ.entropy_le_of_card_le (k := 1) (by simp)
  rw [System.H, sees]
  refine (Law.entropy_map_le _ _).trans ?_
  rw [Law.entropy_prod, Law.entropy_prod]
  linarith [bit (law f), bit (unif Bit)]

end CostOfPrivacy.ThreeParties
