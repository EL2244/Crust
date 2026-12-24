import KeysThatCompose.Background.PublicInput
import KeysThatCompose.Solvable.Derivation
import KeysThatCompose.Solvable.Tuples

/-!
# The first line looks true, and the last is visibly false

Bob publishes five plaintexts. Their ciphertexts look like fresh plaintexts, in whatever order they come, so a key
appears to hide every permutation of the places. Without a key a permutation shows, unless two of the plaintexts are
equal.

The paper lets Bob draw again if all five are equal. Here he need not, since the plaintexts of a pseudorandom cipher
almost never repeat.
-/

noncomputable section
namespace KeysThatCompose.Solvable
open Complexity Cryptography Logic Cipher

variable {G : Type} [Group G] [Finite G] {C : Cipher G} {μ ν : Law C.Block} {t S : ℕ} {ε : ℝ}

/-! ## What pseudorandomness gives -/

/-- The ciphertexts look like fresh plaintexts, in whatever order they come. -/
theorem ciphertexts_in_any_order (h : PseudorandomOn G μ t S ε) (s : Key t) :
    ((μ.iid (Fin t)).bind fun Y => law fun g : G => (Y, fun i => g • Y (s i))) ≈[S, ε]
      (μ.iid (Fin t)).prod (μ.iid (Fin t)) := by
  convert Indist.map_proj h (f := fun pairs => (fun i => (pairs i).1, fun i => (pairs (s i)).2)) (by fun_prop) using 1
  · simp only [Law.bind_map, knownPairs, Law.iid, Law.pi_map]
    exact Law.bind_comm ..
  · conv_lhs => arg 2; rw [Law.iid, ← Law.pi_map_comp (fun _ => μ) s.injective]
    simp only [Law.iid, Law.pi_prod]
    rfl

/-- Equal plaintexts have equal ciphertexts, which fresh plaintexts would not imitate. So plaintexts rarely repeat. -/
theorem repeats_are_rare (h : PseudorandomOn G μ t S ε) (spread : μ.collision ≤ 1 / 2) (large : 4 * C.length < S)
    {i j : Fin t} (ne : i ≠ j) : ((μ.iid (Fin t)).pr fun Y => Y i = Y j) ≤ 2 * ε := by
  have half : ((μ.iid (Fin t)).pr fun Y => Y i = Y j) ≤ 1 / 2 := by
    simp only [Law.pr_pi_update _ i fun Y : Fin t → C.Block => Y i = Y j, Function.update_self,
      Function.update_of_ne ne.symm]
    exact (Law.ex_pi_apply (fun _ => μ) j μ.mass).trans_le spread
  have equal : HasCirc (fun Y : Fin t → C.Block => if (Y i).1 = (Y j).1 then (1 : F2) else 0) (2 * C.length) :=
    have block (i : Fin t) : IsProj fun Y : Fin t → C.Block => Y i := by fun_prop
    (HasCirc.eqTest (β := Str C.length) (s := 0) (t := 0) (block i).hasCirc (block j).hasCirc).mono (by simp [len_fun])
  have test := ciphertexts_in_any_order h 1 _ <|
    (HasCirc.op (fun a b => if a = 1 ∧ ¬b = 1 then 1 else 0) (equal.comp_proj IsProj.id.fst)
      (equal.comp_proj IsProj.id.snd)).mono (by omega)
  have gap : ((μ.iid (Fin t)).prod (μ.iid (Fin t))).pr (fun c => c.1 i = c.1 j ∧ ¬c.2 i = c.2 j) ≤ ε :=
    (le_abs_self _).trans (by simpa [Subtype.val_inj] using test)
  rw [Law.pr_prod_and _ _ (fun Y : Fin t → C.Block => Y i = Y j) fun Y : Fin t → C.Block => ¬Y i = Y j,
    Law.pr_not] at gap
  linarith [mul_le_mul_of_nonneg_left half ((μ.iid (Fin t)).pr_nonneg fun Y => Y i = Y j)]

/-! ## The two ends of the derivation -/

/-- Bob's public block: five random encryptions of one block from `ν`. -/
def fiveBlocks (ν : Law C.Block) : Law (C.tuples 5).Block :=
  ν.bind fun x => ((randomEncryption G x).iid (Fin 5)).map join

theorem law_masks {Y : Type} (i : ℕ) (f : G × Key 5 → Y) :
    (law fun h : masks G i => f h) = law fun g : derivedSeries G i => f (g, 1) :=
  .symm <| law_comp (e := fun g : derivedSeries G i => (⟨(g, 1), mem_masks.2 ⟨g.2, rfl⟩⟩ : masks G i))
    (law_bijective ⟨fun _ _ eq => Subtype.ext (congrArg (·.1.1) eq),
      fun h => ⟨⟨_, (mem_masks.1 h.2).1⟩, Subtype.ext (Prod.ext rfl (mem_masks.1 h.2).2.symm)⟩⟩) fun h => f h

theorem law_derivedSeries_zero {Y : Type} (f : G → Y) : (law fun g : derivedSeries G 0 => f g) = law f :=
  law_equiv Subgroup.topEquiv.toEquiv f

/-- **A key appears to hide every permutation of the five places.** -/
theorem first_line_looks_true (h : NearlyAll ν ε fun x => PseudorandomOn G (randomEncryption G x) 5 S ε) (s : Key 5) :
    LooksTrue (masks G) (fiveBlocks ν) S (3 * ε) (hidden G 0 s) := by
  have side (s : Key 5) : masked (fiveBlocks ν) (masks G 0) (1, s) = ν.bind fun x =>
      (((randomEncryption G x).iid (Fin 5)).bind fun Y => law fun g : G => (Y, fun i => g • Y (s⁻¹ i))).map
        fun p => (join p.1, join p.2) := by
    have key (x y : (C.tuples 5).Block) := (law_masks 0 fun h : G × Key 5 => (x, h • y)).trans
      (law_derivedSeries_zero fun g : G => (x, (g, (1 : Key 5)) • y))
    simp only [masked, key]
    exact Law.ext' fun φ => by simp [fiveBlocks, smul_join]
  have nonneg : 0 ≤ ε := (Law.pr_nonneg _ _).trans h
  show masked _ _ (1, 1) ≈[S, _] masked _ _ (1, s)
  rw [side, side]
  refine (Indist.bind_bad ν (add_nonneg nonneg nonneg) fun x good => ?_).mono le_rfl
    ((add_le_add le_rfl h).trans (by linarith))
  have fresh := ciphertexts_in_any_order (not_not.1 good)
  exact ((fresh _).trans (fresh _).symm).map_proj (by fun_prop)

omit [Finite G] in
/-- At the end of the derived series there is no mask, so a test of equality shows whether the blocks have moved. -/
theorem refutes_of_moved {d : ℕ} (solvable : derivedSeries G d = ⊥) {s : Key 5} {Y : Fin 5 → C.Block}
    (moved : Y (s 0) ≠ Y 0) : Refutes (masks G) (fun y => y ≠ join Y) (join Y) (hidden G d s) := by
  intro h mem
  obtain rfl : h = 1 := by simpa [mem_masks, solvable, Prod.ext_iff] using mem
  suffices (fun i => Y (s⁻¹ i)) ≠ Y by simpa [smul_join] using this
  exact fun eq => moved (by simpa using (congrFun eq (s 0)).symm)

/-- **Without a key, a permutation of the five places nearly always shows.** -/
theorem last_line_is_refuted {d : ℕ} (solvable : derivedSeries G d = ⊥) {s : Key 5} (moves : s 0 ≠ 0)
    (large : 4 * C.length < S) (h : NearlyAll ν ε fun x =>
      (randomEncryption G x).collision ≤ 1 / 2 ∧ PseudorandomOn G (randomEncryption G x) 5 S ε) :
    NearlyAll (fiveBlocks ν) (3 * ε) fun x => Refutes (masks G) (fun y => y ≠ x) x (hidden G d s) := by
  have nonneg : 0 ≤ ε := (Law.pr_nonneg _ _).trans h
  refine le_trans (ν.ex_le_add_pr (c := 2 * ε) (by positivity) (fun _ => Law.pr_le_one _ _) fun x good => ?_)
    ((add_le_add le_rfl h).trans (by linarith))
  obtain ⟨spread, pseudorandom⟩ := not_not.1 good
  exact (((randomEncryption G x).iid (Fin 5)).pr_mono fun _ => not_imp_comm.1 (refutes_of_moved solvable)).trans
    (repeats_are_rare pseudorandom spread large moves)

end KeysThatCompose.Solvable
