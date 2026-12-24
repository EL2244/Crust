import Shared.Complexity.PolyTime.Circuit.GateAdvice
import Shared.Complexity.PolyTime.Calculus.MoreLists
import WhiteBox.Background.Tactic

/-!
# Advice as an oracle

Circuits of polynomial size compute the same as machines whose oracle looks only at the length of a query.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Shared

/-- The oracles that look only at the length of the query. -/
def Power.advice : Power where
  oracles := {O | ∃ table : ℕ → Bool, O = fun z => table z.length}
  nonempty := ⟨_, fun _ => false, rfl⟩
  directed := by
    rintro _ ⟨T₁, rfl⟩ _ ⟨T₂, rfl⟩
    refine ⟨_, ⟨fun n => if n % 2 = 0 then T₁ (n / 2) else T₂ (n / 2), rfl⟩,
      Oracle.reducesTo_of_ptime (fun z => z ++ z) (by ptime) fun z => ?_,
      Oracle.reducesTo_of_ptime (fun z => true :: (z ++ z)) (by ptime) fun z => ?_⟩
    · simp only [List.length_append]
      rw [ite_eq_left (by omega), show (z.length + z.length) / 2 = z.length by omega]
    · simp only [List.length_cons, List.length_append]
      rw [ite_eq_right (by omega), show (z.length + z.length + 1) / 2 = z.length by omega]

/-- Any advice of polynomial length can be read from such an oracle, bit by bit. -/
theorem Time.advice {w : ℕ → Tree} (short : PBound enc fun t => (w t).size) : Time enc w .advice := by
  obtain ⟨N, hN, le⟩ := short.exists_ptime
  let table (n : ℕ) : Bool := (w n.unpair.1).word.getD n.unpair.2 false
  have bit : Time (ext (enc : ℕ → Tree) fun _ => ℕ) (fun x => (w x.1).word.getD x.2 false) .advice :=
    ⟨_, ⟨table, rfl⟩, (OTime.ask (O := fun _ (z : BitString) => table z.length)
      (q := fun x : Σ _ : ℕ, ℕ => List.replicate (Nat.pair x.1 x.2) false) (by unfold Nat.pair; ptime)).congr
        fun x => by simp only [table, List.length_replicate, Nat.unpair_pair]⟩
  have bits := Time.listMap (F := fun t i => (w t).word.getD i false) hN.range bit
  have padded (t : ℕ) : (w t).word <+: (List.range (N t)).map ((w t).word.getD · false) := by
    have : (w t).word.length ≤ N t := (codeLength_eq (w t)).trans_le (le t)
    refine List.prefix_iff_eq_take.2 (List.ext_getElem (by simpa using this) fun i h _ => ?_)
    simp [List.getElem?_eq_getElem h]
  refine (Time.name _ (fun _ z => (Tree.parse z).fst) bits (.of_ptime (PTree.parse PTime.var).fst)).congr fun t => ?_
  obtain ⟨rest, same⟩ := padded t
  rw [← same, Tree.parse_word_append]
  rfl

variable {X Y : ℕ → Type} [∀ t, Coded (X t)] [∀ t, Bits (X t)] [∀ t, Coded (Idx (X t))] [∀ t, Coded (Y t)] [∀ t, Bits (Y t)]
  [∀ t, Coded (Idx (Y t))]

/-- On short inputs a machine reads only polynomially many bits of the oracle, and these can be wired into a circuit. -/
theorem Time.polySize {f : ∀ t, X t → Y t} (h : Time (ext enc X) (fun x => f x.1 x.2) .advice) (hX : PSpace enc X)
    (hY : PSpace enc Y) (short : Bounded enc X) : PolySize f := by
  obtain ⟨_, ⟨table, rfl⟩, h⟩ := h
  obtain ⟨M, hM, run⟩ := OTime.exists_algorithm (x := ext enc X) (f := fun x => enc (f x.1 x.2)) h
  obtain ⟨c, hc⟩ := hM.short
  obtain ⟨b, hb, le⟩ := ((PBound.size (e := ext enc X)).add (.const 1)).pow c |>.exists_forall_le short
  let advice (t : ℕ) : BitString := (List.range (b t)).map table
  have same (x : Σ t, X t) (k : ℕ) (hk : k ≤ M.rounds (ext enc X x)) :
      M.answers (fun z => (advice x.1).getD z.length false) (ext enc X x) k =
        M.answers (fun z => table z.length) (ext enc X x) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have bound := hc (ext enc X x) (M.answers (fun z => table z.length) (ext enc X x) k) (by simpa using hk)
      rw [codeLength_eq, codeLength_eq] at bound
      have := (length_lt_size_enc _).trans_le (bound.trans (le x))
      simp [OracleAlgorithm.answers, ih (by omega), advice, -List.getD_eq_getElem?_getD, List.getD_eq_getElem, this]
  refine .of_advice advice ((Bounded.const Bool).psize_list (hb.of_le fun t => by simp [advice])) fun e ht ha =>
    ⟨?_, hX.pull id ht, hY.pull id ht⟩
  have input : PTime (ext e X) (ext enc X) := PTree.node ht.weaken PTime.var
  have := (hM.oTime (O := fun (x : Σ t, X t) (z : BitString) => (advice x.1).getD z.length false) input).ptime (by ptime)
  exact PTree.congr this fun x => (run x).symm.trans (congrArg (M.output _) (same x _ le_rfl).symm)

theorem Time.of_hasCirc {f : ∀ t, X t → Y t} {s : ℕ → ℕ} (h : ∀ t, HasCirc (f t) (s t)) (hs : PBound enc s)
    (hX : PSpace enc X) (hY : PSpace enc Y) : Time (ext enc X) (fun x => f x.1 x.2) .advice := by
  obtain ⟨w, -, short, hf⟩ := exists_advice h hs hX hY
  exact ((Time.advice short).pull (Sigma.fst (β := X)) ptree_ext).andThen
    (.of_ptime (hf.pull id (PTree.self.snd.node PTree.self.fst.snd)))

theorem sample_advice_iff {A : ∀ t, X t → Law (Y t)} (hX : PSpace enc X) (hY : PSpace enc Y) (short : Bounded enc X) :
    Sample (ext enc X) (fun x => A x.1 x.2) .advice ↔ ∃ c, ∀ t, HasRandomCirc (A t) (t ^ c + c) := by
  constructor
  · intro h
    obtain ⟨r, g, hr, hg, same⟩ := h.common short
    obtain ⟨s, hs, circuit⟩ := Time.polySize (f := fun t (x : X t × Str (r t)) => g t x.1 x.2) (by relative) (by ptime) hY
      (by ptime)
    obtain ⟨c, hc⟩ := hs.add (polyBounded_of_pbound hr.pbound)
    exact ⟨c, fun t => ⟨r t, (Nat.le_add_left ..).trans (hc t), _,
      (circuit t).mono ((Nat.le_add_right ..).trans (hc t)), same t⟩⟩
  · rintro ⟨c, h⟩
    choose r few g circuit same using h
    have hs : PTime enc fun t : ℕ => t ^ c + c := by ptime
    let padded (t : ℕ) (x : X t × Str (t ^ c + c)) : Y t := g t (x.1, fun i => x.2 (Fin.castLE (few t) i))
    have time : Time (ext enc fun t => X t × Str (t ^ c + c)) (fun x => padded x.1 x.2) .advice :=
      .of_hasCirc (fun t => (circuit t).comp_proj (by fun_prop)) hs.pbound (hX.prod (.cube hs)) hY
    have laws (t : ℕ) (x : X t) : A t x = law fun ρ => padded t (x, ρ) :=
      (same t x).trans (law_comp (law_coordinates (Fin.castLE_injective _)) _).symm
    clear_value padded
    simp only [laws]
    relative

end WhiteBox
