import Standards.Rfc9591.Lemmas
import Theorems.Field
import Mathlib.LinearAlgebra.Lagrange

/-! RFC 9591, sections 3 to 5 and Appendices A to C, for any ciphersuite whose group is as 3.1 describes it. -/
namespace Standards.Rfc9591
open Polynomial

/-- What 3.1 asks of a group. `Log A a` says that `A` represents `a` times `B`, which identifies the group
with the integers modulo its prime order. -/
structure Group.Lawful (G : Group) (Log : G.Element → G.Scalar → Prop) : Prop where
  identity : Log G.Identity 0
  base : Log G.B 1
  add {A B a b} : Log A a → Log B b → Log (A + B) (a + b)
  neg {A a} : Log A a → Log (-A) (-a)
  mul {A a} (k) : Log A a → Log (G.ScalarMult A k) (k * a)
  equal {A B a b} : Log A a → Log B b → (A == B ↔ a = b)
  serialize_eq_none {A a} : Log A a → (G.SerializeElement A = none ↔ a = 0)
  canonical {A B a b} : Log A a → Log B b → (G.SerializeElement A = G.SerializeElement B ↔ a = b)
  deserialize {buf A} : G.DeserializeElement buf = some A → (∃ a, Log A a) ∧ G.SerializeElement A = some buf
  deserialize_serialize {buf A a} : Log A a → G.SerializeElement A = some buf →
    ∃ A', G.DeserializeElement buf = some A' ∧ Log A' a
  scalar {buf s} : G.DeserializeScalar buf = some s ↔ G.SerializeScalar s = buf

theorem notation_examples : [1, 2, 3].length = 3 ∧ [1, 2, 3].reverse = [3, 2, 1] ∧
    ∀ p [NeZero p], (2 : GF p) ^ 3 = 8 := by
  refine ⟨rfl, rfl, fun p _ => GF.toZMod_injective ?_⟩
  rw [GF.toZMod_pow]; exact (by rw [show (2 : GF p) = .ofNat p 2 from rfl, show (8 : GF p) = .ofNat p 8 from rfl]; norm_num)

variable {G : Ciphersuite} [GF.OddPrime G.Order] {Log : G.Element → G.Scalar → Prop} (h : G.toGroup.Lawful Log)

/-! ## Polynomials -/

omit [GF.OddPrime G.Order] in
private theorem sub_ne {i j : G.NonZeroScalar} (e : j ≠ i) : j.val ≠ i.val := fun e' => e (Subtype.ext e')

/-- The value is that of the Lagrange basis polynomial at zero, and no factor of the denominator is zero. -/
theorem derive_interpolating_value_eq (L : List G.NonZeroScalar) (i) : derive_interpolating_value G L i =
    if i ∈ L ∧ L.Nodup then some (∏ j ∈ L.toFinset.erase i, j.val / (j.val - i.val)) else none := by
  have check (M : List G.NonZeroScalar) : forIn M PUnit.unit.{1} (fun j _ => if 1 < L.count j then none
      else some (ForInStep.yield PUnit.unit)) = if ∀ j ∈ M, L.count j ≤ 1 then some PUnit.unit else none := by
    induction M with
    | nil => simp
    | cons a M ih => by_cases e : 1 < L.count a <;> simp [e, ih, not_lt.1]
  have nodup : (∀ j ∈ L, L.count j ≤ 1) ↔ L.Nodup := by
    rw [List.nodup_iff_count_le_one]
    exact ⟨fun H j => if e : j ∈ L then H j e else by simp [List.count_eq_zero_of_not_mem e], fun H j _ => H j⟩
  have loop (M : List G.NonZeroScalar) (s : G.Scalar × G.Scalar) : forIn M s (fun j s =>
      if j = i then some (ForInStep.yield (s.1, s.2)) else some (.yield (s.1 * j.val, s.2 * (j.val - i.val)))) =
      some (s.1 * ((M.filter (· ≠ i)).map (·.val)).prod, s.2 * ((M.filter (· ≠ i)).map (·.val - i.val)).prod) := by
    induction M generalizing s with
    | nil => simp
    | cons a M ih => by_cases e : a = i <;> simp [e, ih, mul_assoc]
  have none_eq (α : Type) : (failure : Option α) = none := rfl
  by_cases hi : i ∈ L
  · simp only [derive_interpolating_value, hi, not_true, ite_false, true_and, none_eq, Option.bind_eq_bind, Option.bind_none,
      Option.pure_def, Option.bind_some, gt_iff_lt, check, loop, nodup, one_mul]
    split_ifs with n
    · rw [Option.bind_some, Finset.prod_div_distrib, ← Finset.filter_ne', ← List.prod_toFinset _ (n.filter _),
        ← List.prod_toFinset _ (n.filter _), List.toFinset_filter]
      simp
    · rfl
  · simp [derive_interpolating_value, hi]

theorem denominator_ne_zero (L : List G.NonZeroScalar) (i) : ∏ j ∈ L.toFinset.erase i, (j.val - i.val) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hj => sub_ne_zero.2 (sub_ne (Finset.ne_of_mem_erase hj))

theorem polynomial_evaluate_eq (x : G.Scalar) (coeffs : List G.Scalar) :
    polynomial_evaluate G x coeffs = ∑ j : Fin coeffs.length, coeffs[j] * x ^ j.val := by
  rw [polynomial_evaluate_eq_foldr]
  induction coeffs with
  | nil => rfl
  | cons a L ih => rw [List.foldr_cons, ih]; simp [Fin.sum_univ_succ, Finset.sum_mul, pow_succ, mul_assoc, add_comm]

theorem polynomial_example (x : G.Scalar) : polynomial_evaluate G x [3, 2, 1] = x ^ 2 + 2 * x + 3 := by
  simp [polynomial_evaluate_eq_foldr]; ring

private theorem interpolation {L : List G.NonZeroScalar} (n : L.Nodup) {f : List G.Scalar} (hf : f.length ≤ L.length) :
    (L.map fun i => (∏ j ∈ L.toFinset.erase i, j.val / (j.val - i.val)) * polynomial_evaluate G i f).sum =
      polynomial_evaluate G 0 f := by
  let F : G.Scalar[X] := ∑ j : Fin f.length, C f[j] * X ^ j.val
  have eval (x) : polynomial_evaluate G x f = F.eval x := by simp [F, polynomial_evaluate_eq, eval_finsetSum]
  have := Lagrange.eq_interpolate (s := L.toFinset) (v := Subtype.val) (f := F) Subtype.val_injective.injOn
    ((degree_sum_fin_lt _).trans_le (by rw [List.toFinset_card_of_nodup n]; exact_mod_cast hf))
  rw [eval, this, Lagrange.interpolate_apply, eval_finsetSum, ← List.sum_toFinset _ n]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval, eval_mul, eval_C, Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_sub, eval_X, mul_comm (F.eval _)]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [← neg_sub j.val, inv_neg]; ring

private theorem mapM_eq_some {α β : Type} {f : α → Option β} {g : α → β} {L : List α} (e : ∀ a ∈ L, f a = some (g a)) :
    L.mapM f = some (L.map g) := by
  induction L <;> simp_all

/-- C.1.1: points with distinct x-coordinates on a polynomial with no more coefficients than there are points. -/
theorem polynomial_interpolate_constant_eq_some {points : List (Share G)} {f : List G.Scalar}
    (n : (points.map (·.1)).Nodup) (hf : f.length ≤ points.length) (on : ∀ p ∈ points, p.2 = polynomial_evaluate G p.1 f) :
    polynomial_interpolate_constant G points = some (polynomial_evaluate G 0 f) := by
  rw [polynomial_interpolate_constant_eq, mapM_eq_some (fun p hp => by
    rw [derive_interpolating_value_eq, if_yes ⟨List.mem_map_of_mem hp, n⟩, Option.map_some, on p hp]),
    Option.map_some, ← List.sum_eq_foldl, ← interpolation n (by simpa)]
  simp [Function.comp_def, mul_comm]

/-! ## Signatures -/

include h

theorem Group.Lawful.baseMult (k) : Log (G.ScalarBaseMult k) k := by simpa [Group.ScalarBaseMult] using h.mul k h.base

omit [GF.OddPrime G.Order] in
theorem decodeSignature_eq_some {signature sig} (e : decodeSignature G signature = some sig) :
    (∃ r, Log sig.1 r) ∧ encodeSignature G sig = some signature := by
  simp only [decodeSignature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨R, hR, z, hz, rfl⟩ := e
  refine ⟨(h.deserialize hR).1, ?_⟩
  simp [encodeSignature, (h.deserialize hR).2, h.scalar.1 hz, ← Vector.toList_inj, first, List.take_of_length_le]

omit [GF.OddPrime G.Order] in
theorem decodeSignature_encodeSignature {R r z signature} (hR : Log R r) (e : encodeSignature G (R, z) = some signature) :
    ∃ R', decodeSignature G signature = some (R', z) ∧ Log R' r := by
  simp only [encodeSignature, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨buf, e, rfl⟩ := e
  obtain ⟨R', e', l⟩ := h.deserialize_serialize hR e
  have {h h'} : first G.Ne (buf ++ G.SerializeScalar z).toList h = buf ∧
      first G.Ns ((buf ++ G.SerializeScalar z).toList.drop G.Ne) h' = G.SerializeScalar z := by
    simp [← Vector.toList_inj, first, List.take_of_length_le]
  exact ⟨R', by
    unfold decodeSignature; dsimp only
    rw [(this (h' := by simp)).1, (this (h := by simp)).2, e', h.scalar.2 rfl]; rfl, l⟩

/-- For each `R` and message, one `z` is valid. -/
theorem prime_order_verify_eq {R r PK sk} (hR : Log R r) (hPK : Log PK sk) (msg z) :
    prime_order_verify G msg (R, z) PK = (compute_challenge G R PK msg).map fun c => decide (z = r + c * sk) := by
  have this (c) : (G.ScalarBaseMult z == R + G.ScalarMult PK c) = decide (z = r + c * sk) :=
    Bool.eq_iff_iff.2 (by simpa using h.equal (h.baseMult z) (h.add hR (h.mul c hPK)))
  simp [prime_order_verify, compute_challenge, this, Option.bind_assoc, Option.map_eq_bind]

theorem prime_order_verify_sign {msg sk r sig} (e : prime_order_sign G msg sk r = some sig) :
    prime_order_verify G msg sig (G.ScalarBaseMult sk) = some true := by
  have : prime_order_sign G msg sk r = (compute_challenge G (G.ScalarBaseMult r) (G.ScalarBaseMult sk) msg).map
      fun c => (G.ScalarBaseMult r, r + c * sk) := by
    simp [prime_order_sign, compute_challenge, Option.bind_assoc, Option.map_eq_bind]
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 (this ▸ e)
  simp [prime_order_verify_eq h (h.baseMult r) (h.baseMult sk), hc]

/-! ## The protocol -/

theorem commit_log {sk r r' nonces comms} (e : commit G sk r r' = some (nonces, comms)) :
    Log comms.1 nonces.1 ∧ Log comms.2 nonces.2 := by
  simp only [commit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨d, -, e, -, rfl, rfl⟩ := e
  exact ⟨h.baseMult d, h.baseMult e⟩

omit [GF.OddPrime G.Order] in
/-- The list that passes has the encodings received, consists of elements of the group and holds the participant's own. -/
theorem validateCommitmentList_eq_some {i comm received L} (e : validateCommitmentList G i comm received = some L) :
    List.Forall₂ (fun (i, D, E) c => G.SerializeScalar c.1 = i ∧ G.SerializeElement c.2.1 = some D ∧
      G.SerializeElement c.2.2 = some E ∧ (∃ d, Log c.2.1 d) ∧ ∃ e, Log c.2.2 e) received L.val ∧
    ∃ c ∈ L.val, c.1 = i ∧ c.2.1 == comm.1 ∧ c.2.2 == comm.2 := by
  simp only [validateCommitmentList, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some'] at e
  obtain ⟨M, hM, -, own, e⟩ := e
  split at e <;> cases e
  refine ⟨?_, by simpa [and_assoc] using own⟩
  dsimp only
  clear * - h hM
  induction received generalizing M with
  | nil => cases hM; exact .nil
  | cons a received ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.dite_none_left_eq_some,
      Option.pure_def, Option.some.injEq] at hM
    obtain ⟨_, ⟨i, hi, _, D, hD, E, hE, rfl⟩, M, hM, rfl⟩ := hM
    exact .cons ⟨h.scalar.1 hi, (h.deserialize hD).2, (h.deserialize hE).2, (h.deserialize hD).1, (h.deserialize hE).1⟩
      (ih _ hM)

omit [GF.OddPrime G.Order] in
/-- A list of encodings of elements of the group passes if it is in order and holds the participant's own. -/
theorem validateCommitmentList_isSome {i comm received} {L : CommitmentList G} {d e : Commitment G → G.Scalar}
    (enc : List.Forall₂ (fun (i, D, E) c => G.SerializeScalar c.1 = i ∧ G.SerializeElement c.2.1 = some D ∧
      G.SerializeElement c.2.2 = some E) received L.val)
    (hL : ∀ c ∈ L.val, Log c.2.1 (d c) ∧ Log c.2.2 (e c)) (own : (i, comm) ∈ L.val) :
    (validateCommitmentList G i comm received).isSome := by
  obtain ⟨L, asc⟩ := L
  dsimp only at enc hL own
  have : ∃ M, received.mapM (fun (i, hiding_enc, binding_enc) => do
      let i ← G.DeserializeScalar i
      if h : i = 0 then none else
      return (⟨i, h⟩, ← G.DeserializeElement hiding_enc, ← G.DeserializeElement binding_enc)) = some M ∧
      List.Forall₂ (fun c (m : Commitment G) => m.1 = c.1 ∧ Log m.2.1 (d c) ∧ Log m.2.2 (e c)) L M := by
    clear asc own
    induction enc with
    | nil => exact ⟨_, rfl, .nil⟩
    | @cons a c _ _ ha _ ih =>
      obtain ⟨M, hM, ih⟩ := ih fun c hc => hL c (.tail _ hc)
      obtain ⟨D, hD, lD⟩ := h.deserialize_serialize (hL c (.head _)).1 ha.2.1
      obtain ⟨E, hE, lE⟩ := h.deserialize_serialize (hL c (.head _)).2 ha.2.2
      exact ⟨(c.1, D, E) :: M, by rw [List.mapM_cons, hM]; simp [hD, hE, h.scalar.2 ha.1, c.1.2], .cons ⟨rfl, lD, lE⟩ ih⟩
  obtain ⟨M, hM, same⟩ := this
  have ids : M.map (·.1) = L.map (·.1) :=
    List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (same.flip.imp fun _ _ e => e.1))
  have asc' : Ascending G M := by
    have (N : List (Commitment G)) : Ascending G N ↔ (N.map (·.1)).Pairwise (·.val.val ≤ ·.val.val) := by
      rw [List.pairwise_map]
    rwa [this, ids, ← this]
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem own
  obtain ⟨e₁, l₁, l₂⟩ := same.get hk (same.length_eq ▸ hk)
  simp only [List.get_eq_getElem, e] at e₁ l₁ l₂
  have found : M.any fun m => m.1 = i && m.2.1 == comm.1 && m.2.2 == comm.2 := List.any_eq_true.2
    ⟨_, List.getElem_mem (same.length_eq ▸ hk), by
      simp [e₁, (h.equal l₁ (hL _ own).1).2 rfl, (h.equal l₂ (hL _ own).2).2 rfl]⟩
  simp only [validateCommitmentList, hM]
  simp only [Option.bind_eq_bind, Option.bind_some, found, dif_yes asc']
  rfl

omit [GF.OddPrime G.Order] in
theorem validateShares_eq_some {n} {received} {shares : Vector G.Scalar n} :
    validateShares G received = some shares ↔ shares.map G.SerializeScalar = received := by
  have (L : List _) (M) : L.mapM G.DeserializeScalar = some M ↔ M.map G.SerializeScalar = L := by
    induction L generalizing M with
    | nil => cases M <;> simp
    | cons a L ih => cases M <;> simp [Option.bind_eq_some_iff, ih, h.scalar]
  rw [← Vector.toList_inj, Vector.toList_map, ← this, Vector.toList, ← Array.toList_mapM, ← Vector.toArray_mapM]
  rw [validateShares]
  cases received.mapM G.DeserializeScalar <;> simp [Vector.toList, Vector.toArray_inj]

/-- A share passes if and only if it is the one that `sign` computes. -/
theorem verify_signature_share_eq {PK_i sk D d E e} (hk : Log PK_i sk) (hD : Log D d) (hE : Log E e) (i z L PK msg) :
    verify_signature_share G i PK_i (D, E) z L PK msg = (sign G i sk PK (d, e) msg L).map fun z' => decide (z = z') := by
  have this (ρ c l) : (G.ScalarBaseMult z == D + G.ScalarMult E ρ + G.ScalarMult PK_i (c * l)) =
      decide (z = d + e * ρ + l * sk * c) := Bool.eq_iff_iff.2 <| by
    rw [h.equal (h.baseMult z) (h.add (h.add hD (h.mul ρ hE)) (h.mul _ hk)), decide_eq_true_eq]; ring_nf
  simp only [verify_signature_share, sign, this, Option.bind_eq_bind, Option.map_bind, Function.comp_def]
  congr; funext _; congr; funext _; congr; funext _
  cases compute_challenge .. <;> cases derive_interpolating_value .. <;> rfl

variable {MIN MAX NUM : ℕ} {f : Vector G.Scalar MIN} {PK : G.Element} {L : CommitmentList G} {d e : Commitment G → G.Scalar}
  {msg : Bytes} {shares : Vector G.Scalar NUM}

/-- Let `shares` be the outputs of `sign`. The aggregate of any list `received` is valid if and only if the two have
the same sum. -/
theorem prime_order_verify_aggregate (ht : Threshold G MIN MAX) (hs : Selection MIN L.val.length MAX)
    (hPK : Log PK (polynomial_evaluate G 0 f)) (hL : ∀ c ∈ L.val, Log c.2.1 (d c) ∧ Log c.2.2 (e c))
    (signed : List.Forall₂ (fun c z => sign G c.1 (polynomial_evaluate G c.1 f) PK (d c, e c) msg L = some z)
      L.val shares.toList) {n} (received : Vector G.Scalar n) :
    ∃ sig, aggregate G L msg PK received = some sig ∧ (∃ r, Log sig.1 r) ∧
      prime_order_verify G msg sig PK = some (decide (received.toList.sum = shares.toList.sum)) := by
  simp only [sign, Option.bind_eq_bind, Option.bind_eq_some_iff, binding_factor_for_participant_eq,
    participants_from_commitment_list_eq, derive_interpolating_value_eq, Option.ite_none_right_eq_some,
    Option.pure_def, Option.some.injEq] at signed
  -- The values that do not depend on the participant.
  obtain ⟨B, hB, -, -, R, hR, -, ⟨⟨-, n⟩, -⟩, c, hc, -⟩ := signed.get (ht.1.trans_le hs.1)
    (signed.length_eq ▸ ht.1.trans_le hs.1)
  let ρ (a : Commitment G) := (B.lookup a.1).getD 0
  have each : List.Forall₂ (fun a z => B.lookup a.1 = some (ρ a) ∧ z = d a + e a * ρ a +
      (∏ j ∈ (L.val.map (·.1)).toFinset.erase a.1, j.val / (j.val - a.1.val)) * polynomial_evaluate G a.1 f * c)
      L.val shares.toList := signed.imp <| by
    rintro a _ ⟨_, hB', r, hr, _, hR', _, ⟨-, rfl⟩, _, hc', rfl⟩
    cases hB.symm.trans hB'; cases hR.symm.trans hR'; cases hc.symm.trans hc'
    simp [ρ, hr]
  have found : ∀ a ∈ L.val, B.lookup a.1 = some (ρ a) := fun a ha => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    exact (each.get hk (each.length_eq ▸ hk)).1
  have log : Log R (L.val.map fun a => d a + e a * ρ a).sum := by
    rw [compute_group_commitment_eq, mapM_eq_some (g := fun a => (a, ρ a)) fun a ha => by simp [found a ha]] at hR
    cases hR
    simp only [List.foldl_map, List.sum_eq_foldl]
    exact List.foldl_rel h.identity fun a ha _ _ l => by
      simpa [add_assoc, mul_comm] using h.add (h.add l (hL a ha).1) (h.mul (ρ a) (hL a ha).2)
  have sum : shares.toList.sum = (L.val.map fun a => d a + e a * ρ a).sum + c * polynomial_evaluate G 0 f := by
    rw [← interpolation n (by simpa using hs.1), ← List.sum_map_mul_left, List.map_map, ← List.sum_map_add]
    congr 1
    exact (List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (each.imp fun _ _ e => by simp [e.2, mul_comm])).symm
  refine ⟨(R, _), by simp only [aggregate_eq, hB, hR, Option.bind_eq_bind, Option.bind_some]; rfl, ⟨_, log⟩, ?_⟩
  simp [prime_order_verify_eq h log hPK, hc, sum, List.sum_eq_foldl]

/-- The aggregate of a subset of the outputs of `sign` is valid if and only if the others have the sum zero. -/
theorem prime_order_verify_subset (ht : Threshold G MIN MAX) (hs : Selection MIN L.val.length MAX)
    (hPK : Log PK (polynomial_evaluate G 0 f)) (hL : ∀ c ∈ L.val, Log c.2.1 (d c) ∧ Log c.2.2 (e c))
    (signed : List.Forall₂ (fun c z => sign G c.1 (polynomial_evaluate G c.1 f) PK (d c, e c) msg L = some z)
      L.val shares.toList) {n} {subset : Vector G.Scalar n} {others} (split : (subset.toList ++ others).Perm shares.toList) :
    ∃ sig, aggregate G L msg PK subset = some sig ∧ prime_order_verify G msg sig PK = some (decide (others.sum = 0)) := by
  obtain ⟨sig, e, -, v⟩ := prime_order_verify_aggregate h ht hs hPK hL signed subset
  exact ⟨sig, e, by simpa [← split.sum_eq] using v⟩

/-- The aggregate is valid if all shares pass `verify_signature_share`. -/
theorem prime_order_verify_of_shares (ht : Threshold G MIN MAX) (hs : Selection MIN L.val.length MAX)
    (hPK : Log PK (polynomial_evaluate G 0 f)) (hL : ∀ c ∈ L.val, Log c.2.1 (d c) ∧ Log c.2.2 (e c))
    {keys : G.NonZeroScalar → G.Element} (hk : ∀ c ∈ L.val, Log (keys c.1) (polynomial_evaluate G c.1 f))
    (valid : List.Forall₂ (fun c z => verify_signature_share G c.1 (keys c.1) c.2 z L PK msg = some true)
      L.val shares.toList) :
    ∃ sig, aggregate G L msg PK shares = some sig ∧ prime_order_verify G msg sig PK = some true := by
  obtain ⟨sig, e, -, v⟩ := prime_order_verify_aggregate h ht hs hPK hL (shares := shares) (msg := msg)
    (List.forall₂_of_length_eq_of_get valid.length_eq fun k h₁ h₂ => by
      have m := List.get_mem L.val ⟨k, h₁⟩
      simpa using (verify_signature_share_eq h (hk _ m) (hL _ m).1 (hL _ m).2 ..).symm.trans (valid.get h₁ h₂)) shares
  exact ⟨sig, e, by simpa using v⟩

/-! ## The trusted dealer -/

omit h [GF.OddPrime G.Order] in
theorem identifiers_val (hM) (k : Fin MAX) : (identifiers G MAX hM)[k].val.val = k + 1 := by
  simp [identifiers, GF.val]

omit h in
theorem secret_share_shard_spec (s a) (ht) : let (shares, f) := secret_share_shard G MAX MIN s a ht
    polynomial_evaluate G 0 f = s ∧ (shares.toList.map (·.1)).Nodup ∧
      ∀ k : Fin MAX, shares[k].1.val.val = k + 1 ∧ shares[k].2 = polynomial_evaluate G shares[k].1 f := by
  refine ⟨by rw [Vector.toList_cast, Vector.toList_append]; simp [polynomial_evaluate_eq_foldr], ?_, fun k => by simpa using identifiers_val ht.2.2 k⟩
  simp only [Vector.toList_map, List.map_map, Function.comp_def, List.map_id', identifiers, Vector.toList_ofFn]
  exact List.nodup_ofFn.2 fun i j e => Fin.ext (by simpa [GF.val] using congrArg (·.val.val) e)

omit h in
/-- Any `MIN_PARTICIPANTS` or more distinct shares give the secret. -/
theorem secret_share_combine_shard (s a) (ht) {some_shares : List (Share G)}
    (sub : some_shares.Subperm (secret_share_shard G MAX MIN s a ht).1.toList) (hM : MIN ≤ some_shares.length) :
    secret_share_combine G MIN some_shares = some s := by
  obtain ⟨zero, n, on⟩ := secret_share_shard_spec s a ht
  obtain ⟨l, p, sl⟩ := sub
  have := polynomial_interpolate_constant_eq_some (points := some_shares) (f := (secret_share_shard G MAX MIN s a ht).2)
    ((p.map _).nodup_iff.1 (n.sublist (sl.map _))) (by simpa) fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (sl.subset (p.symm.subset hx))
      exact (on ⟨k, by simpa using hk⟩).2
  simp only [secret_share_combine, hM.not_gt, this]
  exact congrArg some zero

variable {C : Vector G.Element MIN}

private theorem log_sum (hC : ∀ j : Fin MIN, Log C[j] f[j]) (x : G.Scalar) :
    Log ((List.finRange MIN).foldl (fun S j => S + G.ScalarMult C[j] (x ^ j.val)) G.Identity)
      (polynomial_evaluate G x f) := by
  have : polynomial_evaluate G x f = (List.finRange MIN).foldl (fun s j => s + x ^ j.val * f[j]) 0 := by
    rw [← List.foldl_map (g := (· + ·)), ← List.sum_eq_foldl, ← Fin.sum_univ_def, polynomial_evaluate_eq]
    exact Fintype.sum_equiv (finCongr (by simp)) _ _ fun j => by simp [mul_comm]
  exact this ▸ List.foldl_rel h.identity fun j _ _ _ l => h.add l (h.mul _ (hC j))

theorem vss_commit_log (j : Fin MIN) : Log (vss_commit G MIN f)[j] f[j] := by simpa [vss_commit] using h.baseMult _

/-- A share passes if and only if it lies on the committed polynomial. -/
theorem vss_verify_iff (hC : ∀ j : Fin MIN, Log C[j] f[j]) {i y} :
    vss_verify G MIN (i, y) C ↔ y = polynomial_evaluate G i f := by
  simpa [vss_verify] using h.equal (h.baseMult y) (log_sum h hC i)

theorem derive_group_info_log (hC : ∀ j : Fin MIN, Log C[j] f[j]) (ht) :
    let (PK, keys) := derive_group_info G MAX MIN C ht
    Log PK (polynomial_evaluate G 0 f) ∧
      ∀ k : Fin MAX, Log keys[k] (polynomial_evaluate G (identifiers G MAX ht.2.2)[k] f) := by
  refine ⟨?_, fun k => by simpa using log_sum h hC _⟩
  obtain ⟨⟨_ | ⟨a, f⟩⟩, rfl⟩ := f
  · exact absurd ht.1 (by simp)
  · simpa [polynomial_evaluate_eq_foldr] using hC ⟨0, ht.1⟩

/-- The outputs of the dealer are the configuration that section 5 assumes. -/
theorem trusted_dealer_keygen_spec (s a) (ht) :
    let (shares, PK, C) := trusted_dealer_keygen G MAX MIN s a ht
    let (PK', keys) := derive_group_info G MAX MIN C ht
    Log PK s ∧ PK' = PK ∧ ∀ k : Fin MAX, vss_verify G MIN shares[k] C ∧ Log keys[k] shares[k].2 := by
  obtain ⟨zero, -, on⟩ := secret_share_shard_spec s a ht
  obtain ⟨l, l'⟩ := derive_group_info_log h (vss_commit_log h (f := (secret_share_shard G MAX MIN s a ht).2)) ht
  refine ⟨(congrArg (Log _) zero).mp l, rfl, fun k => ⟨(vss_verify_iff h (vss_commit_log h)).2 (on k).2, ?_⟩⟩
  simpa [trusted_dealer_keygen, secret_share_shard] using l' k

/-- Figure 1, after the key generation in C: the participants hold shares from the dealer, `commit` and `sign`. -/
def Run (G : Ciphersuite) {MIN MAX} (s : G.Scalar) (a : Vector G.Scalar (MIN - 1)) (ht : Threshold G MIN MAX)
    (L : CommitmentList G) (msg : Bytes) (sig_shares : List G.Scalar) : Prop :=
  let (shares, PK, _) := trusted_dealer_keygen G MAX MIN s a ht
  Selection MIN L.val.length MAX ∧ List.Forall₂ (fun c z => ∃ sk r r' nonces, (c.1, sk) ∈ shares ∧
    commit G sk r r' = some (nonces, c.2) ∧ sign G c.1 sk PK nonces msg L = some z) L.val sig_shares

/-- The signature is valid for the public key of the dealer's secret. -/
theorem Run.valid {s a} {ht : Threshold G MIN MAX} (run : Run G s a ht L msg shares.toList) :
    let PK := (trusted_dealer_keygen G MAX MIN s a ht).2.1
    ∃ sig, aggregate G L msg PK shares = some sig ∧ prime_order_verify G msg sig PK = some true := by
  obtain ⟨hs, run⟩ := run
  obtain ⟨zero, -, on⟩ := secret_share_shard_spec s a ht
  have nonces (c : Commitment G) : ∃ n : G.Scalar × G.Scalar, c ∈ L.val → Log c.2.1 n.1 ∧ Log c.2.2 n.2 := by
    by_cases hc : c ∈ L.val
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨_, _, _, n, -, e, -⟩ := run.get hk (run.length_eq ▸ hk)
      exact ⟨n, fun _ => commit_log h e⟩
    · exact ⟨0, (absurd · hc)⟩
  choose n hn using nonces
  obtain ⟨sig, e, -, v⟩ := prime_order_verify_aggregate h ht hs (f := (secret_share_shard G MAX MIN s a ht).2)
    ((congrArg (Log _) zero).mpr (trusted_dealer_keygen_spec h s a ht).1) hn (shares := shares) (msg := msg)
    (List.forall₂_of_length_eq_of_get run.length_eq fun k h₁ h₂ => by
      obtain ⟨sk, _, _, nonces, mem, e, signed⟩ := run.get h₁ h₂
      obtain ⟨j, hj, ej⟩ := Vector.getElem_of_mem mem
      have : sk = polynomial_evaluate G _ _ :=
        (congrArg (fun p : Share G => p.2 = polynomial_evaluate G p.1 _) ej).mp (on ⟨j, hj⟩).2
      have l := hn _ (List.get_mem _ ⟨k, h₁⟩)
      have same {A a b} (x : Log A a) (y : Log A b) : a = b := (h.canonical x y).1 rfl
      rw [same l.1 (commit_log h e).1, same l.2 (commit_log h e).2, ← signed]
      exact this ▸ rfl) shares
  exact ⟨sig, e, v.trans (by simp)⟩

end Standards.Rfc9591
