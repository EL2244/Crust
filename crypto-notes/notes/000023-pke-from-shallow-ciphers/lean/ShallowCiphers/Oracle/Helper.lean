import ShallowCiphers.Oracle.Join

/-! # The helping part of the oracle

The eavesdropper of Barak and Mahmoody makes few queries but does much computation. The oracle therefore has a second
part, which does this computation for her: told the transcript and the answers so far, it gives her next query or her
output. It does not depend on the random part, so it is of no use against the cipher. It does what the PSPACE oracle does
for Impagliazzo and Rudich. -/

noncomputable section
namespace ShallowCiphers.Oracle
open Complexity Cryptography Filter

/-! ## Running a decision tree with help -/

section
variable {m T : ℕ}

/-- A query is written as a string of m bits, and the circuit asks about all its prefixes. -/
private def prefixes (ω : Short m → F2) (z : Str m) : Str m := fun l => ω ⟨l, resize m l z⟩

private def nextQuery : QueryAlg (Short m) F2 F2 → Str m
  | .ret _ => 0
  | .ask q _ => resize q.1 m q.2

private def advance (answers : Str m) : QueryAlg (Short m) F2 F2 → QueryAlg (Short m) F2 F2
  | .ret b => .ret b
  | .ask q branch => branch (answers q.1)

/-- The node of the tree t after i queries to ω. -/
private def node (ω : Short m → F2) (t : QueryAlg (Short m) F2 F2) : ℕ → QueryAlg (Short m) F2 F2
  | 0 => t
  | i + 1 => advance (prefixes ω (nextQuery (node ω t i))) (node ω t i)

/-- The answers to the first i queries, followed by zeros. -/
private def history (ω : Short m → F2) (t : QueryAlg (Short m) F2 F2) (i : ℕ) : Fin T → Str m :=
  fun j => if j.val < i then prefixes ω (nextQuery (node ω t j)) else 0

/-- The helper finds the node from the history alone. -/
private def replay (answers : Fin T → Str m) (t : QueryAlg (Short m) F2 F2) : ℕ → QueryAlg (Short m) F2 F2
  | 0 => t
  | i + 1 => advance (if h : i < T then answers ⟨i, h⟩ else 0) (replay answers t i)

private theorem replay_history (ω : Short m → F2) (t : QueryAlg (Short m) F2 F2) {i : ℕ} (le : i ≤ T) :
    ∀ j ≤ i, replay (history (T := T) ω t i) t j = node ω t j
  | 0, _ => rfl
  | j + 1, lt => by
    rw [replay, node, replay_history ω t le j (by omega), dite_eq_left (by omega), history, ite_eq_left (Nat.lt_of_succ_le lt)]

private theorem node_run (ω : Short m → F2) (t : QueryAlg (Short m) F2 F2) (i : ℕ) :
    (node ω t i).run ω = t.run ω ∧ ((node ω t i).asked ω).length ≤ (t.asked ω).length - i := by
  induction i with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ i ih =>
    rw [node]
    generalize node ω t i = now at ih
    cases now with
    | ret b => exact ⟨ih.1, Nat.zero_le _⟩
    | ask q branch =>
      have answer : prefixes ω (resize q.1 m q.2) q.1 = ω q := by rw [prefixes, resize_resize q.1.2.le]
      simp only [QueryAlg.run, QueryAlg.asked, List.length_cons] at ih
      simp only [advance, nextQuery, answer]
      exact ⟨ih.1, by omega⟩

/-- A function that reads T short answers of R has a small circuit, given gates for a few functions that do not depend
on R. They give each bit of each query, and the output. -/
theorem exists_help {X : Type} [Bits X] (F : (Short m → F2) → X → F2) (few : ∀ x, HasQueries (F · x) T) :
    ∃ help : Option (Fin T × Fin m) → X × (Fin T → Str m) → F2, ∀ (R H : Oracle) (s : ℕ),
      (∀ j, (join R H).HasCirc (help j) s) → (join R H).HasCirc (F (R.below m)) (s + T * (m * (m + 2) + m * s)) := by
  choose t cost run using few
  refine ⟨fun j p => j.elim ((replay p.2 (t p.1) T).run 0) fun ib => nextQuery (replay p.2 (t p.1) ib.1) ib.2,
    fun R H s help => ?_⟩
  have ask : (join R H).HasCirc (prefixes (R.below m)) (m * (m + 2)) := by
    simpa using HasCircWith.pi_const (f := prefixes (R.below m)) fun l =>
      ((hasCirc_left R H l).comp_proj (isProj_resize (m := m))).mono (Nat.add_le_add_right l.2.le 2)
  have histories :
      (join R H).HasCirc (fun x => history (T := T) (R.below m) (t x) T) (0 + T * (m * (m + 2) + m * s)) := by
    refine HasCirc.iterate (state := fun i x => history (R.below m) (t x) i)
      (step := fun i p j => if j.val = i then prefixes (R.below m) (nextQuery (replay p.2 (t p.1) i)) else p.2 j)
      ((IsProj.const 0).with.congr fun x => funext fun j => ite_eq_right (by omega))
      (fun i lt => ?_) fun i lt x => funext fun j => ?_
    · have query : (join R H).HasCirc (fun p : X × (Fin T → Str m) => nextQuery (replay p.2 (t p.1) i)) (m * s) := by
        simpa using HasCircWith.pi_const (f := fun p : X × (Fin T → Str m) => nextQuery (replay p.2 (t p.1) i))
          fun b => help (some (⟨i, lt⟩, b))
      have record : IsProj fun (p : (X × (Fin T → Str m)) × Str m) (j : Fin T) => if j.val = i then p.2 else p.1.2 j := by
        fun_prop
      exact (ask.comp query).share (record.with (s := 0))
    · dsimp only
      rw [replay_history _ _ (by omega) i le_rfl, history, history]
      by_cases now : j.val = i
      · rw [ite_eq_left now, ite_eq_left (by omega), now]
      · rw [ite_eq_right now]
        exact if_congr (by omega) rfl rfl
  refine ((histories.share (help none)).mono (by omega)).congr fun x => ?_
  -- After T queries the tree is at a leaf.
  obtain ⟨same, leaf⟩ := node_run (R.below m) (t x) T
  rw [Nat.sub_eq_zero_of_le ((cost x).length_le _)] at leaf
  refine (run x _).symm.trans (?_ : _ = (replay _ _ T).run 0)
  rw [replay_history _ _ le_rfl T le_rfl, ← same]
  generalize node (R.below m) (t x) T = last at leaf
  cases last with
  | ret b => rfl
  | ask q branch => simp at leaf

end

/-! ## Storing the help in the oracle -/

/-- One table on l bits holds 2^κ functions of l - κ bits. -/
theorem exists_table {K α : Type} [Finite K] [Bits α] [Faithful α] (g : K → α → F2) {κ l : ℕ}
    (few : Nat.card K ≤ 2 ^ κ) (long : κ + len α ≤ l) :
    ∃ table : Str l → F2, ∀ k, ∃ address : α → Str l, IsProj address ∧ ∀ x, g k x = table (address x) := by
  obtain ⟨code, distinct⟩ := exists_code K few
  let number : Idx α ≃ Fin (len α) := Finite.equivFin _
  let address (p : K × α) : Str l := resize _ l (Fin.append (code p.1) fun i => bit (number.symm i) p.2)
  have injective : Function.Injective address := fun p p' same => by
    have same := resize_injective long same
    refine Prod.ext (distinct (by simpa using congrArg left same)) (Faithful.inj (funext fun j => ?_))
    simpa [bits] using congrFun (congrArg right same) (number j)
  exact ⟨Function.extend address (fun p => g p.1 p.2) 0, fun k =>
    ⟨fun x => address (k, x), by dsimp only [address]; fun_prop,
      fun x => (injective.extend_apply (fun p => g p.1 p.2) 0 (k, x)).symm⟩⟩

/-- **One length of the helper serves exponentially many eavesdroppers.** -/
theorem exists_helper_table : ∀ᶠ m : ℕ in atTop, ∀ (K : Type) [Finite K], Nat.card K ≤ 2 ^ m ^ 14 →
    ∀ eve : K → (Short m → F2) → List (Str m) → F2, (∀ k seen, HasQueries (eve k · seen) (m ^ 6)) →
      ∃ table, ∀ R H : Oracle, H.ask (m ^ 16) = table → ∀ k, ∀ n ≤ m,
        (join R H).HasCirc (fun seen : Fin n → Str m => eve k (R.below m) (List.ofFn seen)) (m ^ 24) := by
  have numbers : ∀ᶠ m : ℕ in atTop, 2 ^ m ^ 14 * ((m + 1) * (m ^ 6 * m + 1)) ≤ 2 ^ m ^ 15 ∧
      m ^ 15 + (m * m + m ^ 6 * m) ≤ m ^ 16 ∧ m ^ 16 + 2 + m ^ 6 * (m * (m + 2) + m * (m ^ 16 + 2)) ≤ m ^ 24 := by growth
  filter_upwards [numbers] with m ⟨functions, room, size⟩ K _ few eve queries
  choose help runs using fun k (n : Fin (m + 1)) =>
    exists_help (fun ω (seen : Fin m → Str m) => eve k ω (List.ofFn (seen ∘ Fin.castLE n.is_le))) fun _ => queries k _
  obtain ⟨table, holds⟩ := exists_table (fun p : K × Fin (m + 1) × Option (Fin (m ^ 6) × Fin m) => help p.1 p.2.1 p.2.2)
    (κ := m ^ 15) (l := m ^ 16) (le_trans (by simpa using few) functions) (by simpa using room)
  refine ⟨table, fun R H stored k n short => ?_⟩
  have circuit := runs k ⟨n, Nat.lt_succ_of_le short⟩ R H (m ^ 16 + 2) fun j =>
    let ⟨address, free, same⟩ := holds (k, _, j)
    ((hasCirc_right R H _).comp_proj free).congr (stored ▸ same)
  exact ((circuit.mono size).comp_proj (.extend (Fin.castLE short) .id (.const 0))).congr fun seen =>
    congrArg (fun seen => eve k _ (List.ofFn seen)) (Function.extend_comp (Fin.castLE_injective short) seen 0).symm

/-! ## Building an oracle in stages -/

section
variable {length : ℕ → ℕ} (table : (m : ℕ) → (Short m → F2) → Str (length m) → F2)

private def staged (l : ℕ) (z : Str l) : F2 :=
  table (length.invFun l) (fun q => if q.1.val < l then staged q.1 q.2 else 0) (resize l _ z)

/-- Stage m fixes the answers at one length, and it may depend on the answers at the lengths below m. -/
theorem exists_by_stages (grows : StrictMono length) : ∃ H : Oracle, ∀ m, H.ask (length m) = table m (H.below m) := by
  refine ⟨⟨staged table⟩, fun m => funext fun z => ?_⟩
  dsimp only
  rw [staged, Function.leftInverse_invFun grows.injective m, resize_self]
  exact congrArg (table m · z) (funext fun q => ite_eq_left (q.1.2.trans_le (grows.id_le m)))

end
end ShallowCiphers.Oracle
