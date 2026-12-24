import WholeProof
/-! One closed instance, in the basis of the byte format, that meets the hypotheses of the soundness, join and
simulation theorems. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
attribute [local irreducible] eL fcl xin linInv pack16 wL frob unpack wd evF tblS pack om Nc

/-- Rows 0..13 are the front rows, 14 and 15 the rows of M, 16 and 17 the rows of pi. -/
def rowNo : Fin 18 ≃ Fin 14 ⊕ Bool × Fin 2 :=
  (finSumFinEquiv (m := 14) (n := 2 * 2)).symm.trans
    (.sumCongr (.refl _) (finProdFinEquiv.symm.trans (.prodCongr finTwoEquiv (.refl _))))
/-- The constants of one_instance for l opened columns. -/
noncomputable def coefsAt (l : ℕ) : Coefs := (one_instance l (fun i => Nc i 0 i) cantor_deg).choose
noncomputable def layoutAt (l : ℕ) : Layout (Fin 4) 18 3 2 5 := (coefsAt l).ly rowNo
/-- The prover's layout for a key and its own statement. -/
noncomputable def layAt (l : ℕ) (key : ℕ → B) : Lay K LL (Fin 4) Unit (Fin 14) Empty (Fin 2) (Fin 4 → K) 3 2 5 3 3 3 :=
  (coefsAt l).lay (pk key) (packed key)
/-- Row w of the honest table on tape T. -/
noncomputable def rowAt (l : ℕ) (key : ℕ → B) (T : Lay.Tape K LL (Fin 14) (Fin 2) (Fin 4 → K) 3 2 5 3 3 3 5 l) (w : Fin 18) : K[X] :=
  Lay.poly (fun x => Nc (nx x) 0 (nx x))
    (Sum.elim ((layAt l key).low T.1.1.2 T.1.2 (rowNo w)) ((layAt l key).top T.1.1.1 (rowNo w)))

lemma cf_at (l : ℕ) : ∀ (x : Fin l ⊕ Cube 3) j, (Nc (nx x) 0 (nx x)).natDegree ≤ 8 + l - 1 ∧
    ∑ i ∈ range (8 + l - 1 + 1), (coefsAt l).cf j i * (Nc (nx x) 0 (nx x)).coeff i = if x = .inr j then 1 else 0 :=
  (one_instance l _ cantor_deg).choose_spec.1
theorem compiles_at (N l : ℕ) (q : ℕ → B) : Compiles ((coefsAt l).pub N l rowNo q) (layoutAt l) q :=
  (one_instance l _ cantor_deg).choose_spec.2.1 N rowNo q

/-- The compiled relation holds on the honest table of every key and tape, and on no table for the zero statement. -/
theorem rel_at (N l : ℕ) : (∀ key T, (∀ w, (rowAt l key T w).natDegree ≤ 8 + l - 1) ∧
    ((coefsAt l).pub N l rowNo (pk key)).Rel (rowAt l key T)) ∧ ∀ F, ¬ ((coefsAt l).pub N l rowNo 0).Rel F := by
  refine ⟨fun key T => ⟨fun _ => poly_deg (Nb := fun i => Nc i 0 i) (cf_at l) _, (rel_iff (compiles_at N l _) _).2 ?_⟩, fun F rel => ?_⟩
  · convert sat_S key T.1.1.1.1 using 2 with u
    refine congrArg (unpack · _) ((read_poly (Nb := fun i => Nc i 0 i) (cf_at l) _ _).trans ?_)
    simp only [layoutAt, Coefs.ly, Equiv.apply_symm_apply]; rfl
  · have := sat_key _ _ ((rel_iff (compiles_at N l 0) _).1 rel)
    refine no_pre (key 0 ((layoutAt l).wire (8 + l - 1) F)) fun i hi => ?_
    unfold pk
    split_ifs with c
    · exact (this i c).1
    · exact (this (i - 16) (by omega)).2

/-- These data meet all hypotheses of ls_aes, at both sets and for every statement. -/
theorem ls_aes_hyps (q : ℕ → B) : ∀ s ∈ [(3328, 15, 12, 10, 6), (1024, 20, 10, 0, 9)],
    let pb := (coefsAt s.2.1).pub s.1 s.2.1 rowNo q
    Nonempty (Fin s.1 ↪ Fin (2 ^ s.2.2.1)) ∧ Compiles pb (layoutAt s.2.1) q ∧ pb.n1 = 2 ∧ pb.n2 = 3 ∧
      pb.d = 8 + s.2.1 - 1 ∧ Function.Injective pb.x ∧ Function.Injective pb.hp := fun s hs => by
  have h : s = (3328, 15, 12, 10, 6) ∨ s = (1024, 20, 10, 0, 9) := by simpa using hs
  have hN : s.1 ≤ 2 ^ s.2.2.1 ∧ s.1 ≤ 4096 := by rcases h with rfl | rfl <;> decide
  exact ⟨⟨Fin.castLEEmb hN.1⟩, compiles_at s.1 s.2.1 q, rfl, rfl, rfl, points_inj _ hN.2,
    (algebraMap K LL).injective.comp (points_inj 4 (by norm_num))⟩

/-- At the short set, before grinding, the verifier accepts a transcript on the honest table of every key and tape. -/
theorem acc_short (key : ℕ → B) (T : Lay.Tape K LL (Fin 14) (Fin 2) (Fin 4 → K) 3 2 5 3 3 3 5 15) : ∃ tl, tl.length = 20 ∧
    Acc (((coefsAt 15).pub 3328 15 rowNo (pk key)).proto
      (fun t : Fin 15 → Fin (2 ^ 12) => univ.filter fun p => ∃ i, p.castLE (by norm_num) = t i)
      (fun t => Function.Injective t ∧ ∀ i, ∃ p : Fin 3328, p.castLE (by norm_num) = t i) univ
      (fun p w => (rowAt 15 key T w).eval (om be 12 p))
      (fun p i => (Lay.poly (fun x => Nc (nx x) 0 (nx x)) (T.2 i)).eval (om be 12 p)) fun _ _ => True) tl := by
  have h := (one_instance 15 _ cantor_deg).choose_spec.2.2 key T.1.1.1
  let k : Coins K LL (Fin 3328) Unit (Fin 14) (Fin 2) 3 2 5 3 3 5 15 := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, Fin.castLEEmb (by norm_num)⟩
  obtain ⟨-, -, -, R, V, -, -, a⟩ := (layAt 15 key).join (n1 := 2) rowNo (fun p : Fin 3328 => om be 12 p) (8 + 15 - 1)
    (fun j i => algebraMap K LL ((coefsAt 15).cf j i)) (fun x => Nc (nx x) 0 (nx x)) (fun x => (cf_at 15 x default).1) (fun x j => by
      have := congrArg (algebraMap K LL) (cf_at 15 x j).2
      simp only [map_sum, map_mul, apply_ite (algebraMap K LL), map_one, map_zero, ← coeff_map] at this
      exact this)
    ((algebraMap K LL).injective.comp (points_inj 4 (by norm_num))) (by simp) k 1 (fun _ _ => rfl) _
    (eqv_top _ fun _ => one_ne_zero)
    (fun t : Fin 15 → Fin (2 ^ 12) => univ.filter fun p => ∃ i, p.castLE (by norm_num) = t i)
    (fun t => Function.Injective t ∧ ∀ i, ∃ p : Fin 3328, p.castLE (by norm_num) = t i) (fun i => (k.J i).castLE (by norm_num))
    ⟨(Fin.castLE_injective (by norm_num)).comp k.J.injective, fun i => ⟨_, rfl⟩⟩ (by ext p; simp [eq_comm]) T h.1 h.2
  exact ⟨_, by simp, a.cast (congrArg (Pub.proto · _ _ _ _ _ _) ((coefsAt 15).no_wires 3328 15 rowNo _ _).1)⟩

/-- Agreement on the first 18 of the 19 messages does not force agreement on the last. -/
theorem ag_strict : ∃ v v' : Sent K LL (Fin 14) (Fin 2) 3 2 5 3 3 3 5 15 (fun _ => true), Ag 18 v v' ∧ ¬ Ag 19 v v' :=
  ⟨(0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 1, 0, 0),
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by norm_num)⟩,
    fun h => zero_ne_one (congrFun (congrFun (h.op (by norm_num)) (.inl 0)) 0)⟩

/-- Coins read off the message before them, with rho_i = 1 in place of 0. -/
noncomputable def echo (v : Sent K LL (Fin 14) (Fin 2) 3 2 5 3 3 3 5 15 fun _ => true) :
    Coins K LL (Fin 3328) Unit (Fin 14) (Fin 2) 3 2 5 3 3 5 15 :=
  open Classical in
  ⟨1, fun i => algebraMap K LL (v.2.2.2.2.2.2 i (.inl 0)), fun _ => algebraMap K LL (v.2.2.2.2.2.2 0 (.inl 1)), v.1.1 0,
    fun i => (v.1.2 i).1, v.2.2.2.1.1, v.2.2.1.1, fun _ => v.2.2.1.1 0, fun _ => v.2.2.1.1 1, v.2.2.1.2,
    fun i => if (v.2.2.2.1.2.1 i).1 = 0 then 1 else (v.2.2.2.1.2.1 i).1,
    if v.2.2.2.2.2.1 0 = 0 then Fin.castLEEmb (by norm_num) else (Fin.castLEEmb (by norm_num)).trans Fin.revPerm.toEmbedding⟩

/-- These coins vary with the messages and meet the hypotheses of aes_proof (d), sim_S and run_unique. -/
theorem echo_hyps : (∀ t v v', Ag t v v' → Cg t (echo v) (echo v')) ∧ (∀ v i, (echo v).ρ i ≠ 0) ∧ (∀ r, ∃ v, (echo v).r = r) ∧
    ∀ key T, ∃! v, (layAt 15 key).sent (echo v) (fun p => om be 12 p) (fun i => Nc i 0 i)
      (fun j => Nc (nx (l := 15) (.inr j)) 0 (nx (l := 15) (.inr j))) (fun _ => true) T = v := by
  classical
  have c : ∀ t v v', Ag t v v' → Cg t (echo v) (echo v') :=
    causal_prev 1 (fun R i => algebraMap K LL (R i (.inl 0))) (fun R _ => algebraMap K LL (R 0 (.inl 1))) (· 0) (fun _ g => g.1) id
      (fun _ _ o => o) (fun o _ => o 0) (fun o _ => o 1) (fun _ o => o) (fun _ g => if g.1 = 0 then 1 else g.1)
      fun _ u => if u 0 = 0 then Fin.castLEEmb (by norm_num) else (Fin.castLEEmb (by norm_num)).trans Fin.revPerm.toEmbedding
  refine ⟨c, fun v i => ?_, fun r => ⟨((fun _ => r, 0), 0, 0, 0, 0, 0, 0), rfl⟩, fun key => Lay.run_unique _ _ _ _ _ echo c⟩
  simp only [echo]
  split_ifs with h
  exacts [one_ne_zero, h]
end AesProofSig
#print axioms AesProofSig.rel_at
#print axioms AesProofSig.ls_aes_hyps
#print axioms AesProofSig.acc_short
#print axioms AesProofSig.ag_strict
#print axioms AesProofSig.echo_hyps
