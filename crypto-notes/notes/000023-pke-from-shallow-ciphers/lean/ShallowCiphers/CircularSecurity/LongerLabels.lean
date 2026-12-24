import ShallowCiphers.CircularSecurity.GeneralizedHints

/-! # Longer labels (Lemma 9.13)

A pseudorandom generator G lengthens the labels of a generalized hint problem. Its keys κ need not be uniform, so an entry
Y of the instance cannot serve as a key itself. Instead a fresh key κ is drawn for each entry, and the *header* Y + κ is
added to the public parameter. The long entry is G(κ). The map computes it for the selected entries, where it knows Y. At
the other entries Y is uniform and hides κ, so G(κ) looks uniform. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography

variable {R I P : Type} [Bits R] [Fintype I] [Bits P] {l T t Z : ℕ} {ψ : R × (I → F2) → I → Str l} {G : Str l → P}

/-- The map with long labels. Its parameter holds a header for each entry. -/
def withLongLabels (ψ : R × (I → F2) → I → Str l) (G : Str l → P) : (R × (I → F2 → Str l)) × (I → F2) → I → P :=
  fun p i => G (ψ (p.1.1, p.2) i + p.1.2 i (p.2 i))

theorem hasCirc_withLongLabels (hψ : HasCirc ψ T) (hG : HasCirc G t) :
    HasCirc (withLongLabels ψ G) (T + Fintype.card I * (t + 4 * l)) := by
  refine HasCirc.share (f := fun p : (R × (I → F2 → Str l)) × (I → F2) => ψ (p.1.1, p.2))
    (g := fun x i => G (x.2 i + x.1.1.2 i (x.1.2 i))) (hψ.comp_proj (by fun_prop)) (.pi_const fun i => hG.comp ?_)
  have select : HasCirc (fun x : ((R × (I → F2 → Str l)) × (I → F2)) × (I → Str l) =>
      x.2 i + if x.1.2 i = 1 then x.1.1.2 i 1 else x.1.1.2 i 0) (0 + (0 + 0 + 0 + 3 * len (Str l)) + len (Str l)) :=
    .add (IsProj.hasCirc (by fun_prop))
      (.ite (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop)) (IsProj.hasCirc (by fun_prop)))
  refine (select.mono (by simp; omega)).congr fun x => ?_
  rcases F2.eq_zero_or_one (x.1.2 i) with h | h <;> simp [h]

variable [Finite P] [Nonempty P] {keys : Law (Str l)} {ε : ℝ} (generator : Pseudorandom (keys.map G) Z ε)
include generator

/-- At a uniform entry, the header and the long entry look uniform together. -/
theorem header_hides_key :
    (unif (Str l)).prod (unif P) ≈[Z, ε] keys.bind fun κ => (unif (Str l)).map fun y => (y + κ, G κ) := by
  have independent : (keys.bind fun κ => (unif (Str l)).map fun y => (y + κ, G κ)) = (unif (Str l)).prod (keys.map G) :=
    (keys.bind_congr fun κ => law_comp (law_add_right κ) fun header => (header, G κ)).trans (Law.bind_comm ..)
  exact independent ▸ (Indist.prod_right _ generator).symm

/-- So given all the headers, the long entries look like a table in which the long labels are planted. -/
theorem long_entries_look_planted (labels : I → Str l) (hidden : I → F2) : ∃ headers : Law (I → F2 → Str l),
    (headers.bind fun H => (planted (fun q => G (labels q + H q (hidden q))) hidden).map fun Y => (H, Y))
      ≈[Z, Fintype.card I * ε]
    ((keys.iid F2).iid I).bind fun κ => (planted labels hidden).map fun Y => (Y + κ, fun q b => G (κ q b)) := by
  let header (q : I) (b : F2) : Law (Str l) := if b = hidden q then keys.map (labels q + ·) else unif _
  have entry (q : I) (b : F2) :
      ((header q b).bind fun h => (if b = hidden q then Law.pure (G (labels q + h)) else unif P).map fun y => (h, y))
        ≈[Z, if b = hidden q then 0 else ε]
      keys.bind fun κ => (if b = hidden q then Law.pure (labels q) else unif _).map fun y => (y + κ, G κ) := by
    unfold header
    split_ifs
    exacts [.of_eq (by simp [LinearBits.add_add_cancel_left]), header_hides_key generator]
  have row (c : F2) : ∑ b, (if b = c then 0 else ε) = ε := by
    rcases F2.eq_zero_or_one c with rfl | rfl <;> simp [F2.sum_univ]
  have table := (Indist.pi fun q => Indist.pi (entry q)).map_proj
    (f := fun pairs => (fun q b => (pairs q b).1, fun q b => (pairs q b).2)) (by fun_prop)
  simp +contextual only [Law.pi_bind, Law.pi_map, row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at table
  simp only [planted_eq_pi]
  exact ⟨.pi fun q => .pi (header q), table⟩

theorem HintSolved.of_long_labels {q : I} {η : ℝ} (h : HintSolved (withLongLabels ψ G) q Z η) :
    HintSolved ψ q (Z + len (I → F2 → Str l)) (η - Fintype.card I * ε) := by
  -- The reduction draws a key for each entry, and writes down the headers and the long entries.
  let reduce (κ : I → F2 → Str l) (x : R × (I → F2 → Str l)) := ((x.1, x.2 + κ), fun i b => G (κ i b))
  have size (κ) : HasCirc (reduce κ) (0 + len (I → F2 → Str l) + 0) :=
    (IsProj.id.fst.hasCirc.prodMk (IsShift.id.snd.add_const _).hasCirc).prodMk (IsProj.const _).hasCirc
  refine Solved.of_reduction (answer' := fun p : R × (I → F2) => p.2 q) ?_ ((keys.iid F2).iid I) reduce
    (by simpa only [zero_add, add_zero] using size) (fun p => p) (fun _ => rfl) fun _ => rfl
  -- Its output looks like an instance with a random parameter.
  choose headers close using fun p : R × (I → F2) => long_entries_look_planted generator (ψ p) p.2
  exact Solved.of_mixture h headers (fun p H => ((p.1, H), p.2)) (fun _ _ => rfl) fun p =>
    (close p).map_proj (f := fun y => ((p.1, y.1), y.2)) (by fun_prop)

end ShallowCiphers
