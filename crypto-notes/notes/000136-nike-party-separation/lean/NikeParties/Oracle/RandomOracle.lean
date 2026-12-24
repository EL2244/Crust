import NikeParties.Oracle.Separation

/-!
# An additional random oracle does not help (Remark 7.4)

The table already contains a random oracle. Pair the private keys `0w` and `1w`. With positive probability the two
public keys differ in every pair, and then we let the answer to `w` say which is the greater. Sorting each pair leaves a
table that is independent of these answers, and the two together are equivalent to the original. By Fubini's theorem the
sorted table can be fixed so that the separation holds for almost every choice of the answers.

The paper takes the public keys of odd length as its random oracle. With pairs, the part that is fixed is an oracle in
its own right, which can be queried without the random one.
-/

noncomputable section

namespace NikeParties

open Complexity MeasureTheory
open ProbabilityTheory (uniformOn uniformOn_univ)

variable {k : ℕ} {T : Table} {O R H : Oracle}

instance isProbabilityMeasure_randomOracle : IsProbabilityMeasure randomOracle := by
  unfold randomOracle
  infer_instance

/-! ## Exchanging private keys -/

/-- Exchange `0w` and `1w` wherever `R w` holds. -/
def swapKey (R : Oracle) : Word → Word
  | [] => []
  | b :: w => (b ^^ R w) :: w

theorem swapKey_involutive (R : Oracle) : Function.Involutive (swapKey R) := by rintro (_ | _) <;> simp [swapKey]

@[simp] theorem length_swapKey (R : Oracle) (x : Word) : (swapKey R x).length = x.length := by cases x <;> rfl

def Point.swap (R : Oracle) : Point → Point
  | .g x => .g (swapKey R x)
  | .f Y => .f Y

@[simp] theorem Point.width_swap (R : Oracle) (p : Point) : (p.swap R).width k = p.width k := by
  cases p <;> simp [swap, width]

/-- The table in which those private keys have exchanged their public keys. -/
def Table.swap (T : Table) (R : Oracle) : Table := fun p => T (p.swap R)

theorem Table.swap_swap (T : Table) (R R' : Oracle) : (T.swap R).swap R' = T.swap fun w => R' w ^^ R w :=
  funext <| by rintro ((_ | _) | _) <;> simp [swap, Point.swap, swapKey]

theorem Point.swap_involutive (R : Oracle) : Function.Involutive (swap R) := by
  rintro (x | _)
  exacts [congrArg g (swapKey_involutive R x), rfl]

/-- Private keys are uniform, so the sessions of Protocol 5.4 are distributed as before. -/
theorem realSession_swap (n : ℕ) : realSession k n (T.swap R) = realSession k n T := by
  have uniform : randomWord n = (randomWord n).map (swapKey R) :=
    Law.eq_map_of_mass_equiv (swapKey_involutive R).toPerm fun x => by simp [mass_randomWord]
  conv_rhs => rw [realSession, uniform, Law.iid, Law.pi_map]
  rfl

theorem Oracle.Computes.swap (hT : O.Computes T.answer) (hR : O.Computes R) : O.Computes (T.swap R).answer :=
  ((hR.pull fun q : Query => q.privateKey.tail).bind (hT.pull fun p : Query × Bool =>
    let x := (p.1.privateKey.take 1).map (· ^^ p.2) ++ p.1.privateKey.tail
    p.1.fields.2.elim (.pub x) (.key x ·))).congr (by rintro ((_ | _) | (_ | _)) <;> rfl)

/-- The random oracle inside a table: it says which pairs are out of order. -/
def Table.order (T : Table) : Oracle := fun w => decide (enc (T (.g (true :: w))) ≤ enc (T (.g (false :: w))))

theorem Oracle.Computes.order (hT : O.Computes T.answer) : O.Computes T.order :=
  ((hT.pull fun w => .pub (true :: w)).pair (hT.pull fun w => .pub (false :: w))).map
    (fun _ y => decide (enc y.1 ≤ enc y.2)) (.decide (.enc_le PTime.self.snd.fst PTime.self.snd.snd))

/-- In each pair, the two public keys differ. -/
def Table.NoTies (T : Table) : Prop := ∀ w, T (.g (true :: w)) ≠ T (.g (false :: w))

theorem Table.NoTies.order_swap (h : T.NoTies) (R : Oracle) (w : Word) : (T.swap R).order w = (R w ^^ T.order w) := by
  have ne := enc_injective.ne (h w)
  rcases (R w).dichotomy with answer | answer <;>
    simp [order, swap, Point.swap, swapKey, answer, ne.le_iff_lt, ← not_lt]

/-! ## Probabilities -/

theorem measurePreserving_swap (k : ℕ) :
    MeasurePreserving (fun p : Table × Oracle => p.1.swap p.2) ((idealTable k).prod randomOracle) (idealTable k) := by
  have measurable : Measurable fun p : Oracle × Table => p.2.swap p.1 := measurable_pi_iff.2 fun
    | .f Y => measurable_snd.eval (a := Point.f Y)
    | .g [] => measurable_snd.eval (a := Point.g [])
    | .g (b :: w) => (measurable_from_prod_countable_left (f := fun p : Table × Bool => p.1 (.g ((b ^^ p.2) :: w)))
        fun a => measurable_pi_apply (Point.g ((b ^^ a) :: w))).comp
        (f := fun p : Oracle × Table => (p.2, p.1 w)) (by fun_prop)
  have each (R : Oracle) : (idealTable k).map (·.swap R) = idealTable k :=
    (Measure.map_infinitePi_infinitePi_of_inj (Ω := fun _ => Word) (Point.swap_involutive R).injective).trans
      (by simp only [Point.width_swap, idealTable])
  exact (measurePreserving_snd.comp ((MeasurePreserving.id randomOracle).skew_product
    (g := fun R (T : Table) => T.swap R) measurable (.of_forall each))).comp Measure.measurePreserving_swap

theorem measurePreserving_xor (A : Oracle) :
    MeasurePreserving (fun (R : Oracle) w => R w ^^ A w) randomOracle randomOracle := by
  have bit (a : Bool) : (uniformOn Set.univ).map (· ^^ a) = uniformOn Set.univ := Measure.ext_of_singleton fun b => by
    rw [Measure.map_apply .of_discrete .of_discrete, show (· ^^ a) ⁻¹' {b} = {b ^^ a} by ext x; revert a b x; simp,
      uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton]
  refine ⟨by fun_prop, ?_⟩
  rw [randomOracle, Measure.infinitePi_map_pi _ (f := fun w b => b ^^ A w) fun _ => .of_discrete]
  simp only [bit]

theorem pr_tie_le {n : ℕ} {w : Word} (h : w.length = n) :
    ((randomTable k (n + 1)).pr fun T => T (.g (true :: w)) = T (.g (false :: w))) ≤ 1 / 2 ^ (3 * (n + 1)) := by
  rw [(isProduct_randomTable k _).pr_resample (S := fun _ => {.g (false :: w)}) (F := fun T => T (.g (false :: w)))
    (fun _ _ _ => rfl) (fun _ _ same => same _ rfl) fun y T => T (.g (true :: w)) = y]
  refine Law.ex_le_const _ fun T => le_of_eq_of_le ?_ (Fixed.mass_randomWord_le _ (T (.g (false :: w))))
  subst h
  have uniform : (randomTable k (w.length + 1)).map (· (.g (true :: w))) = randomWord (3 * (w.length + 1)) :=
    randomTable_map_apply (g_mem_points.2 le_rfl)
  rw [← uniform, Law.mass_map]
  exact Law.pr_congr _ fun _ => by simp

/-- With positive probability there is no tie at any length. -/
theorem frequently_noTies (k : ℕ) : ∃ᵐ T ∂idealTable k, T.NoTies := by
  let Tie (n : ℕ) (T : Table) := ∃ w ∈ words n, T (.g (true :: w)) = T (.g (false :: w))
  have rare (n : ℕ) : idealTable k {T | Tie n (T.upTo k (n + 1))} ≤ .ofReal (1 / 2 / 2 / 2 ^ n) := by
    rw [← ofReal_measureReal, measureReal_upTo]
    refine ENNReal.ofReal_le_ofReal
      ((Law.pr_exists_mem_le_card_mul _ _ fun w hw => pr_tie_le (mem_words.1 hw)).trans ?_)
    calc _ ≤ (2 : ℝ) ^ n * (1 / 2 ^ (n + n + 2)) := by
          rw [card_words, Nat.cast_pow, Nat.cast_ofNat]
          gcongr _ * (1 / 2 ^ ?_)
          exacts [one_le_two, by omega]
      _ = _ := by field_simp; ring
  intro ties
  have all : idealTable k Set.univ ≤ idealTable k (⋃ n, {T | Tie n (T.upTo k (n + 1))}) :=
    measure_mono_ae <| ties.mono fun T tie _ =>
      let ⟨w, same⟩ := not_forall_not.1 tie
      Set.mem_iUnion.2 ⟨w.length, w, mem_words.2 rfl, by simpa [Table.upTo] using same⟩
  have total := all.trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum rare))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_two' _),
    tsum_geometric_two'] at total
  norm_num at total

/-! ## The separation -/

/-- **Remark 7.4.** -/
theorem separationWithRandomOracle : SeparationWithRandomOracle := by
  intro k _
  obtain ⟨H, hH⟩ := exists_complete
  obtain ⟨T, noTies, hT, good⟩ := ((frequently_noTies k).and_eventually <| (ae_isFull k).and <|
    Measure.ae_ae_of_ae_prod <| (measurePreserving_swap k).quasiMeasurePreserving.ae <|
      (ae_looksUniform k H).and (almostEveryOracle k H hH)).exists
  have full {T : Table} (hT : T.IsFull k) (R) : (T.swap R).IsFull k := fun p => (hT _).trans (p.width_swap R)
  let sorted := T.swap T.order
  have answer : (world sorted H).Computes sorted.answer := (full hT _).computes_answer H
  refine ⟨world sorted H, baseProtocol k sorted, plain_baseProtocol (full hT _), isEfficient_baseProtocol answer _, ?_⟩
  filter_upwards [(measurePreserving_xor T.order).quasiMeasurePreserving.ae good] with R good M
  rw [← T.swap_swap] at good
  obtain ⟨secure, separates, bound⟩ := good
  -- The sorted table and the random oracle together are equivalent to the table `sorted.swap R`.
  have answer' : ((world sorted H).join R).Computes sorted.answer := answer.trans .left
  have forth : ((world sorted H).join R).Computes (world (sorted.swap R) H) :=
    (answer'.swap .right).world (.trans .right .left)
  have whole : (world (sorted.swap R) H).Computes (sorted.swap R).answer := (full (full hT _) R).computes_answer H
  have order : (world (sorted.swap R) H).Computes R := whole.order.congr fun w => by
    simp [sorted, T.swap_swap, noTies.order_swap]
  have back : (world (sorted.swap R) H).Computes ((world sorted H).join R) := by
    have undo : (sorted.swap R).swap R = sorted := funext fun p => congrArg sorted (Point.swap_involutive R p)
    exact .join (.world (by simpa only [undo] using whole.swap order) .right) order
  refine ⟨isNIKE_baseProtocol (full hT _) answer' (fun u D hD => ?_) M, fun ⟨P, efficient, correct, safe⟩ =>
    (separates M).2 ⟨P, efficient.of_oracle back, correct, fun D hD => safe D (hD.of_oracle forth)⟩,
    fun d hd hdk P s c efficient size => ?_⟩
  · simpa only [sessionGap, realSession_swap] using secure u D (hD.of_oracle back)
  · have : NeZero (k + d) := .of_pos (by omega)
    obtain ⟨E, hE, succeeds⟩ := bound M d hd hdk P s c (efficient.of_oracle back) size
    exact ⟨E, hE.of_oracle forth, succeeds⟩

/-- **Remark 7.4,** for constructions. -/
theorem noBlackBoxConstructionWithRandomOracle : NoBlackBoxConstructionWithRandomOracle := by
  intro M k _ construction
  obtain ⟨O, P, plain, efficient, good⟩ := separationWithRandomOracle k
  have parties : Protocol.IsEfficient O M.parties P := ⟨efficient.setup.imp fun _ => .of_uniform,
    fun i => (efficient.gen i).imp fun _ => .of_uniform, fun i => (efficient.derive i).of_uniform⟩
  obtain ⟨_, some⟩ := good.exists
  obtain ⟨R, good, P', efficient', correct', reduction⟩ :=
    (good.and (construction O P parties (some M).1.2.1 plain)).exists
  refine (good M).2.1 ⟨P', efficient', correct', fun D hD breaks => ?_⟩
  obtain ⟨S, hS, breaks⟩ := reduction _ D hD breaks
  exact (good M).1.2.2 S (hS.of_oracle (.join .self .self)) breaks

end NikeParties
