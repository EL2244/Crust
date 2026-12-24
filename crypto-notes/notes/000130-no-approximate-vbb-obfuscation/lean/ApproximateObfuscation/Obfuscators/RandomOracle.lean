import ApproximateObfuscation.Obfuscators.HeavyQueries
import ApproximateObfuscation.Obfuscators.Learner
import Shared.Cryptography.EfficientIndependence

/-!
# Removing the random oracle

The paper cites this theorem of Canetti, Kalai and Paneth, and here it is proved. The new obfuscator draws an oracle for itself,
runs the old obfuscator, and records the queries of the result on random inputs. It outputs the circuit with this record
hardwired, and with a hash function of limited independence to answer all other queries. The error grows only a little, by
`HeavyQueries`. Nothing new is revealed, because an adversary with the oracle could have made the record itself, by `Learner`.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation

open Complexity Cryptography

/-! ## Hardwiring a record -/

/-- The oracle that answers from the record where it can, and like `R` elsewhere. -/
def Record.orElse {N s ℓ : ℕ} (T : Record N s ℓ) (R : Str ℓ → F2) (q : Str ℓ) : F2 :=
  if ∃ p, T p = (q, 0) then 0 else if ∃ p, T p = (q, 1) then 1 else R q

open scoped Classical in
/-- A true record keeps the answers to the queries of the sample runs. -/
theorem OracleNetlist.record_orElse {ℓ a b N : ℕ} (C : OracleNetlist ℓ a b) (R R' : Str ℓ → F2) (samples : Fin N → Str a) :
    (C.record R samples).orElse R' = (⋃ t, Set.range (C.query R (samples t))).piecewise R R' := by
  funext q
  have recorded (z) : (∃ p, C.record R samples p = (q, z)) ↔ (q ∈ ⋃ t, Set.range (C.query R (samples t))) ∧ R q = z := by
    rw [Set.mem_iUnion]
    exact ⟨by rintro ⟨p, ⟨⟩⟩; exact ⟨⟨p.1, p.2, rfl⟩, rfl⟩, by rintro ⟨⟨t, g, rfl⟩, rfl⟩; exact ⟨(t, g), rfl⟩⟩
  have := F2.eq_zero_or_one (R q)
  have zero := recorded 0
  have one := recorded 1
  unfold Record.orElse Set.piecewise
  split_ifs <;> grind

/-- From an oracle circuit and a record, one can draw in polynomial time a circuit without oracle gates. On each input, it behaves
as if the queries outside the record were answered at random. -/
theorem OracleNetlist.exists_hardwired {α : Type} [Coded α] {ℓ a b N : α → ℕ} {C : ∀ c, OracleNetlist (ℓ c) (a c) (b c)}
    (hℓ : PTime enc ℓ) (ha : PTime enc a) (hb : PTime enc b) (hN : PTime enc N) (hC : PTime enc C) :
    ∃ (plain : ∀ c, Record (N c) (C c).1 (ℓ c) → Law (Netlist (Fin (a c)) (Fin (b c)))) (gates : α → ℕ),
      PPT plain ∧ PBound enc gates ∧ (∀ c T, ∀ D ∈ (plain c T).support, D.1 ≤ gates c) ∧
      ∀ c T x, (plain c T).map (·.run x) = law fun R => (C c).run (T.orElse R) x := by
  obtain ⟨m, hash, hm, hhash, independent⟩ := exists_ptime_kWiseUniform (e := enc) (Q := fun c => Str (ℓ c))
    (k := fun c => (C c).1 * (C c).1 * 1) (n := fun _ => 1) (by ptime) (by ptime) (by ptime)
  obtain ⟨D, hD, run⟩ := PTime.exists_netlist (e := ext enc fun c => Record (N c) (C c).1 (ℓ c) × Str (m c))
    (f := fun p => (C p.1).run (p.2.1.orElse fun q => hash p.1 p.2.2 q 0))
    (by refine OracleNetlist.ptime_run ?_ ?_ ?_ ?_ ?_ <;> (try unfold Record.orElse) <;> ptime)
  obtain ⟨gates, hgates, le⟩ := hD.sigmaFst.pbound.exists_forall_le (by ptime)
  refine ⟨fun c T => law fun seed => D ⟨c, T, seed⟩, gates, ?_, hgates, fun c T _ mem => ?_, fun c T x => ?_⟩
  · have draw : Efficient (Y := fun c => Netlist (Fin (a c)) (Fin (b c))) fun c p => D ⟨c, p⟩ := efficient_iff.2 hD
    efficient [draw.call]
  · obtain ⟨seed, rfl⟩ := mem_support_law.1 mem
    exact le ⟨c, T, seed⟩
  have few : HasQueries (fun R : Str (ℓ c) → Str 1 => (C c).run (T.orElse (R · 0)) x) _ :=
    ((C c).hasQueries_run x).comp (C := fun R : Str (ℓ c) → Str 1 => T.orElse (R · 0)) fun q =>
      (HasQueries.query q).map fun r : Str 1 => T.orElse (fun _ => r 0) q
  simp only [law_map, run]
  exact (close_zero_iff.1 ((queryIndist_of_kWiseUniform (independent c)).close few)).trans
    (law_equiv ((Equiv.refl _).arrowCongr (Equiv.funUnique (Fin 1) F2)) fun R => (C c).run (T.orElse R) x)

/-- An oracle circuit of any shape. -/
abbrev AnyOracleCircuit : Type := Σ ℓ a b, OracleNetlist ℓ a b

/-- What is polynomial in the description of an oracle circuit is polynomial in its dimensions. -/
theorem AnyOracleCircuit.exists_poly {f : AnyOracleCircuit → ℕ} (hf : PBound enc f) (c : ℕ) :
    ∃ d, ∀ m ℓ a b (C : OracleNetlist ℓ a b), ℓ ≤ poly c m → a + b ≤ m → C.1 ≤ poly c m → f ⟨ℓ, a, b, C⟩ ≤ poly d m := by
  let shape (C : AnyOracleCircuit) : ℕ × ℕ × ℕ × ℕ := (C.1, C.2.1, C.2.2.1, C.2.2.2.1)
  have short : Bounded enc fun s : ℕ × ℕ × ℕ × ℕ => Gates (Fin s.2.1) (Fin s.2.2.1) s.2.2.2 ×
    (Fin s.2.2.2 → Option (Fin s.1 → Fin s.2.1 ⊕ F2 ⊕ Fin s.2.2.2)) := by ptime
  have sizes (C : AnyOracleCircuit) :
      (enc (shape C)).size = (enc C.1).size + ((enc C.2.1).size + ((enc C.2.2.1).size + (enc C.2.2.2.1).size + 1) + 1) + 1 ∧
      (enc C).size = (enc C.1).size + ((enc C.2.1).size + ((enc C.2.2.1).size +
        ((enc C.2.2.2.1).size + (enc C.2.2.2.2).size + 1) + 1) + 1) + 1 := ⟨rfl, rfl⟩
  obtain ⟨k, le⟩ := hf.pull_of_size (e' := fun C => enc (shape C)) (fun C => C)
    (((PBound.size.add ((short.pull shape .self).psize fun C => C.2.2.2.2)).add (.const 1)).of_le fun C => by
      have := sizes C
      change _ ≤ (enc (shape C)).size + (enc C.2.2.2.2).size + 1
      omega)
  obtain ⟨d, le'⟩ := polyBounded_of_pbound (s := fun m => (4 * poly c m + 2 * m + 8) ^ k) (.pow (by ptime) k)
  refine ⟨d, fun m ℓ a b C _ _ _ => (le _).trans (le_trans (Nat.pow_le_pow_left ?_ k) (le' m))⟩
  simp only [(sizes _).1, size_enc_nat]
  omega

/-! ## The theorem -/

/-- **Canetti, Kalai and Paneth.** A random oracle can be removed, for any constant increase of the error. Our adversaries are
given no security parameter, so the number of inputs has to serve as one. -/
theorem IsOracleObfuscator.remove_oracle {𝒞 : Set AnyCircuit} {ε ε' : ℝ} {O : OracleObfuscator} (hO : IsOracleObfuscator 𝒞 ε O)
    (wide : ∃ k, ∀ C ∈ 𝒞, C.size ≤ poly k C.inputs) (lt : ε < ε') : ∃ O', IsObfuscator .nonuniform 𝒞 ε' O' := by
  obtain ⟨c, small⟩ := hO.small
  obtain ⟨k, wide⟩ := wide
  obtain ⟨M, accuracy⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
  -- The number of runs is a large multiple of the number of the obfuscator's queries.
  let runs (a : ℕ) : ℕ := (M + 1) * (poly c (poly k a) + 1)
  have hℓ : PTime enc fun C : AnyOracleCircuit => C.1 := PTree.self.fst
  have ha : PTime enc fun C : AnyOracleCircuit => C.2.1 := PTree.self.snd.fst
  have hb : PTime enc fun C : AnyOracleCircuit => C.2.2.1 := PTree.self.snd.snd.fst
  have hC : PTime enc fun C : AnyOracleCircuit => C.2.2.2 := PTree.self.snd.snd.snd
  have hN : PTime enc fun C : AnyOracleCircuit => runs C.2.1 := by unfold runs; ptime
  obtain ⟨plain, gates, fast, hgates, le_gates, behaves⟩ := OracleNetlist.exists_hardwired hℓ ha hb hN hC
  refine ⟨fun C => (O.experiment C).bind fun p => (unif (Fin (runs C.inputs) → Str C.inputs)).bind fun samples =>
    plain ⟨_, _, _, p.2⟩ (p.2.record p.1 samples), ?small, fun C mem => ?correct, fun A hA => ?blackBox⟩
  case small =>
    obtain ⟨d, le⟩ := AnyOracleCircuit.exists_poly hgates c
    refine ⟨d, fun C mem D possible => ?_⟩
    simp only [OracleObfuscator.experiment, Law.mem_support_bind, Law.mem_support_map] at possible
    obtain ⟨_, ⟨B, hB, R, -, rfl⟩, samples, -, possible⟩ := possible
    exact (le_gates _ _ D possible).trans
      (le C.size _ _ _ _ (small C mem).1 (by unfold AnyCircuit.size; omega) (((small C mem).2 B hB).2 R))
  case correct =>
    have more : poly c C.size ≤ poly c (poly k C.inputs) + 1 :=
      Nat.le_succ_of_le (Nat.add_le_add_right (Nat.pow_le_pow_left (wide C mem) c) c)
    have added : ((poly c (poly k C.inputs) + 1 : ℕ) : ℝ) / runs C.inputs = 1 / (M + 1) := by
      simp only [runs]
      push_cast
      field_simp
    refine le_trans ?_ ((add_le_add (hO.correct C mem) (added.trans_le accuracy.le)).trans_eq (add_sub_cancel ε ε'))
    rw [OracleObfuscator.experiment, Law.ex_bind, Law.ex_bind, Law.ex_bind, ← (O.algorithm C).ex_const (_ / _), ← Law.ex_add]
    refine Law.ex_mono_support _ fun B hB => le_trans (le_of_eq ?_)
      (error_learned_le (((small C mem).2 B hB).1.mono more) (N := runs C.inputs) (by positivity) OracleNetlist.run
        (fun C' R x => Set.range (C'.query R x)) (fun C' R R' x agree => ?_) C.run)
    · refine (unif _).ex_congr fun R => (unif _).ex_congr fun samples => (Law.ex_comm ..).trans (Law.ex_congr _ fun x => ?_)
      simp only [← OracleNetlist.record_orElse]
      exact congrArg (Law.pr · (· ≠ C.run x)) (behaves ⟨_, _, _, B.run R⟩ _ x)
    · unfold OracleNetlist.run OracleNetlist.query
      simp only [OracleNetlist.value_congr fun g => agree _ ⟨g, rfl⟩, and_self]
  case blackBox =>
    obtain ⟨A', hA', accepts⟩ := OracleNetlist.exists_learner hℓ ha hN hC
      (D := fun C T => (plain C T).bind fun D => A ⟨C.2.1, C.2.2.1, D⟩)
      (ppt_iff.2 ((ppt_iff.1 fast).bind (hA.call (PTree.node ha.weaken.weaken (PTree.node hb.weaken.weaken PTime.var)))))
    have simulated := hO.blackBox A' hA'
    simp only [accepts] at simulated
    exact simulated

end ApproximateObfuscation
