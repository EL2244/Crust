import Foundations.Prob.Hiding

/-! Independent samples given together with a shared key or public part. -/

noncomputable section

namespace Pke

/-- Indistinguishability of a key together with many samples, where the samples use independent coins and
each is a small function of the key. -/
theorem Indist.sharedKey {ι Ω PK K K' A : Type} [Fintype ι] [Finite Ω] [Nonempty Ω] [Bits PK] [Finite K] [Nonempty K]
    [Finite K'] [Nonempty K'] [Bits A] {key : Ω → PK} {X : ι → PK → K → A} {Y : ι → PK → K' → A} {s s' t : ℕ} {ε : ℝ}
    (h : ∀ i, (law fun ω : Ω × K => (key ω.1, X i (key ω.1) ω.2)) ≈[s, ε]
      law fun ω : Ω × K' => (key ω.1, Y i (key ω.1) ω.2))
    (hX : ∀ i k, LocalCirc (fun p => X i p k) t) (hY : ∀ i k, LocalCirc (fun p => Y i p k) t)
    (hs : s' + (2 * s' + 1) * t ≤ s) :
    (law fun ω : Ω × (ι → K) => (key ω.1, fun i => X i (key ω.1) (ω.2 i))) ≈[s', Fintype.card ι * ε]
      law fun ω : Ω × (ι → K') => (key ω.1, fun i => Y i (key ω.1) (ω.2 i)) := by
  classical
  -- in hybrid `m`, the samples with index below `m` are of the second kind
  let rk := Fintype.equivFin ι
  let W (m : ℕ) (ξ : ι → K × K') (p : PK) : PK × (ι → A) :=
    (p, fun i => if rk i < m then Y i p (ξ i).2 else X i p (ξ i).1)
  let H (m : ℕ) : Law (PK × (ι → A)) := (unif _).bind fun ξ => law fun ω => W m ξ (key ω)
  -- the remaining coins serve as advice
  let Φ (i : ι) (ξ : ι → K × K') (y : PK × A) : PK × (ι → A) := (y.1, Function.update (W (rk i) ξ y.1).2 i y.2)
  have resample (m i) :
      H m = (unif _).bind fun ξ => law fun q : Ω × K × K' => W m (Function.update ξ i q.2) (key q.1) :=
    (unif_bind_update i _).trans (Law.bind_congr _ fun ξ =>
      (Pke.law_prod' fun q : Ω × K × K' => W m (Function.update ξ i q.2) (key q.1)).symm)
  have before (i) : H (rk i) =
      (unif _).bind fun ξ => (law fun ω : Ω × K => (key ω.1, X i (key ω.1) ω.2)).map (Φ i ξ) := by
    rw [resample _ i]
    refine Law.bind_congr _ fun ξ => ?_
    refine Eq.trans ?_ (law_comp
      (law_pair_unif law_id fun _ => law_fst (Ξ := K') fun k => k) fun ω => Φ i ξ (key ω.1, X i (key ω.1) ω.2))
    refine law_congr fun q => Prod.ext rfl (funext fun j => ?_)
    by_cases hj : j = i <;> simp [W, Φ, hj]
  have after (i) : H (rk i + 1) =
      (unif _).bind fun ξ => (law fun ω : Ω × K' => (key ω.1, Y i (key ω.1) ω.2)).map (Φ i ξ) := by
    rw [resample _ i]
    refine Law.bind_congr _ fun ξ => ?_
    refine Eq.trans ?_ (law_comp
      (law_pair_unif law_id fun _ => law_snd (Ξ := K) fun k => k) fun ω => Φ i ξ (key ω.1, Y i (key ω.1) ω.2))
    refine law_congr fun q => Prod.ext rfl (funext fun j => ?_)
    by_cases hj : j = i
    · simp [W, Φ, hj]
    · simp [W, Φ, hj, Ne.le_iff_lt (rk.injective.ne hj)]
  have circ (i ξ) : LocalCirc (Φ i ξ) t := by
    refine IsProj.id.fst.localCirc.prodMk (.pi fun j => ?_)
    simp only [W, Function.update_apply]
    split_ifs
    exacts [IsProj.id.snd.localCirc, (hY _ _).comp_proj IsProj.id.fst, (hX _ _).comp_proj IsProj.id.fst]
  have chain : H 0 ≈[s', Fintype.card ι * ε] H (Fintype.card ι) := Indist.chain fun m hm => by
    obtain ⟨i, hi⟩ := rk.surjective ⟨m, hm⟩
    obtain rfl : rk i = m := congrArg Fin.val hi
    rw [before, after]
    exact Indist.bind _ fun ξ => Indist.map_local (h i) (circ i ξ) hs
  convert chain using 1
  · rw [← law_comp (law_pair_unif law_id fun _ => law_pi_unif fun _ => law_fst (Ξ := K') fun k => k), Pke.law_prod']
    rfl
  · rw [← law_comp (law_pair_unif law_id fun _ => law_pi_unif fun _ => law_snd (Ξ := K) fun k => k), Pke.law_prod']
    simp [H, W]

/-- Indistinguishability of a public part together with many samples, where the samples use independent keys
and each is a small function of the public part. -/
theorem Indist.shared {ι Pub K K' A : Type} [Fintype ι] [Finite Pub] [Nonempty Pub] [Bits Pub] [Finite K] [Nonempty K]
    [Finite K'] [Nonempty K'] [Bits A] {X : ι → Pub → K → A} {Y : ι → Pub → K' → A} {s s' t : ℕ} {ε : ℝ}
    (h : ∀ i, (law fun ω : Pub × K => (ω.1, X i ω.1 ω.2)) ≈[s, ε] law fun ω : Pub × K' => (ω.1, Y i ω.1 ω.2))
    (hX : ∀ i k, LocalCirc (fun p => X i p k) t) (hY : ∀ i k, LocalCirc (fun p => Y i p k) t)
    (hs : s' + (2 * s' + 1) * t ≤ s) :
    (law fun ω : Pub × (ι → K) => (ω.1, fun i => X i ω.1 (ω.2 i))) ≈[s', Fintype.card ι * ε]
      law fun ω : Pub × (ι → K') => (ω.1, fun i => Y i ω.1 (ω.2 i)) :=
  Indist.sharedKey (key := fun p => p) h hX hY hs

/-- Pseudorandomness of a public part together with many pads, where the pads use independent keys and each
is a small function of the public part. -/
theorem Pseudorandom.shared {ι Pub K A : Type} [Fintype ι] [Finite Pub] [Nonempty Pub] [Bits Pub] [Finite K]
    [Nonempty K] [Finite A] [Nonempty A] [Bits A] {P : Pub → K → A} {s s' t : ℕ} {ε : ℝ}
    (h : Pseudorandom s ε fun ω : Pub × K => (ω.1, P ω.1 ω.2)) (hP : ∀ k, LocalCirc (fun p => P p k) t)
    (hs : s' + (2 * s' + 1) * t ≤ s) :
    Pseudorandom s' (Fintype.card ι * ε) fun ω : Pub × (ι → K) => (ω.1, fun i => P ω.1 (ω.2 i)) :=
  Indist.shared (X := fun _ => P) (Y := fun _ _ a => a) (fun _ => h) (fun _ => hP)
    (fun _ _ => (IsProj.const _).localCirc) hs

end Pke
