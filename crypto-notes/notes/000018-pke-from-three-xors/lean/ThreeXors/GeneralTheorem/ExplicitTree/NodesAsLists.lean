import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements

/-! # The nodes of the tree as lists of numbers

The working definitions describe the tree of Construction 18.13 with plain numbers: a step is the rank of a segment and
a sorted list of columns. The proofs use a `Shape`, with finite types of segments and columns. The two descriptions have
the same nodes (`isNode_iff`), segments (`in_segment_iff`), paths (`path_iff`) and sets of nodes (`setOf_iff`). -/

open scoped Classical

noncomputable section
namespace Pke.GeneralProof
open Finset Pke.Keys

variable {κ ω z n : ℕ} {hω : 0 < ω} {hz : 0 < z}

/-! ## Steps, nodes and segments -/

/-- A step in numbers: the rank of its segment and the sorted list of its columns. -/
def step (s : (shape κ hω hz).Step) : ℕ × List ℕ := ((shape κ hω hz).rank s.1, (s.2.1.sort (· ≤ ·)).map Fin.val)

/-- A node in numbers: the list of its steps. -/
def nodeAsList (ν : (shape κ hω hz).Node) : Generic.Steps := ν.1.map step

/-- A segment is determined by its rank. -/
theorem rank_inj {τ : Shape} {φ φ' : τ.Floor} (h : τ.rank φ = τ.rank φ') : φ = φ' := by
  rw [Shape.rank_eq, Shape.rank_eq] at h
  exact finProdFinEquiv.injective (Fin.ext h)

/-- Every number below the number of segments is a rank. -/
theorem exists_rank {r : ℕ} (h : r < Generic.segments κ) : ∃ φ, (shape κ hω hz).rank φ = r :=
  ⟨finProdFinEquiv.symm ⟨r, h⟩, by rw [Shape.rank_eq, Equiv.apply_symm_apply]⟩

/-- The tier of a segment can be read from its rank. -/
theorem tier_rank (φ : (shape κ hω hz).Floor) : Generic.tier κ ((shape κ hω hz).rank φ) = φ.1 := by
  have lt : φ.2.1 < Generic.steps κ + 5 := φ.2.2
  show (φ.1.1 * (Generic.steps κ + 5) + φ.2.1) / (Generic.steps κ + 5) = _
  rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt lt, zero_add]

theorem mem_step {s : (shape κ hω hz).Step} {c : Fin ((shape κ hω hz).cols s.1)} : c.1 ∈ (step s).2 ↔ c ∈ s.2.1 :=
  ⟨fun h => let ⟨_, m, e⟩ := List.mem_map.1 h; Fin.ext e ▸ (mem_sort _).1 m,
    fun h => List.mem_map.2 ⟨c, (mem_sort _).2 h, rfl⟩⟩
theorem step_inj : Function.Injective (step : (shape κ hω hz).Step → _) := by
  rintro ⟨φ, T⟩ ⟨φ', T'⟩ e
  obtain rfl : φ = φ' := rank_inj (congrArg Prod.fst e)
  refine congrArg (Sigma.mk φ) (Subtype.ext (Finset.ext fun c => ?_))
  exact (mem_step (s := ⟨φ, T⟩)).symm.trans (e ▸ mem_step (s := ⟨φ, T'⟩))
theorem nodeAsList_injective : Function.Injective (nodeAsList : (shape κ hω hz).Node → _) := fun _ _ e =>
  Subtype.ext ((List.map_inj_right fun _ _ h => step_inj h).1 e)
theorem length_nodeAsList (ν : (shape κ hω hz).Node) : (nodeAsList ν).length = ν.1.length := List.length_map _

/-- A step lists z columns of its segment in increasing order. -/
theorem step_columns_valid (s : (shape κ hω hz).Step) : (step s).2.Pairwise (· < ·) ∧ (step s).2.length = z ∧
    ∀ c ∈ (step s).2, c < Generic.columns κ ω z (step s).1 :=
  ⟨List.pairwise_map.2 (pairwise_lt_sort s.2.1), (List.length_map _).trans ((length_sort _).trans s.2.2),
    fun _ h => let ⟨c, _, e⟩ := List.mem_map.1 h; e ▸ c.2⟩

/-- Conversely, every such list comes from a step. -/
theorem exists_step {r : ℕ} {T : List ℕ} (hr : r < Generic.segments κ) (sorted : T.Pairwise (· < ·))
    (len : T.length = z) (lt : ∀ c ∈ T, c < Generic.columns κ ω z r) : ∃ s : (shape κ hω hz).Step, step s = (r, T) := by
  classical
  obtain ⟨φ, rfl⟩ := exists_rank (hω := hω) (hz := hz) hr
  let A : Finset (Fin ((shape κ hω hz).cols φ)) := univ.filter fun c => c.1 ∈ T
  have p : ((A.sort (· ≤ ·)).map Fin.val).Pairwise (· < ·) := List.pairwise_map.2 (pairwise_lt_sort A)
  have e : (A.sort (· ≤ ·)).map Fin.val = T := by
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => absurd h (Nat.lt_asymm h')) p sorted
      ((List.perm_ext_iff_of_nodup (p.imp Nat.ne_of_lt) (sorted.imp Nat.ne_of_lt)).2
         fun c => ⟨fun h => ?_, fun h => ?_⟩)
    · obtain ⟨c, m, rfl⟩ := List.mem_map.1 h
      exact (mem_filter.1 ((mem_sort _).1 m)).2
    · exact List.mem_map.2 ⟨⟨c, lt c h⟩, (mem_sort _).2 (mem_filter.2 ⟨mem_univ _, h⟩), rfl⟩
  exact ⟨⟨φ, A,
    ((length_sort (· ≤ ·)).symm.trans (List.length_map Fin.val).symm).trans ((congrArg List.length e).trans len)⟩,
    Prod.ext rfl e⟩

/-- A list of steps uses a segment if and only if it uses its rank. -/
theorem mem_ranks {l : List (shape κ hω hz).Step} {s : (shape κ hω hz).Step} :
    (step s).1 ∈ (l.map step).map Prod.fst ↔ s.1 ∈ l.map Sigma.fst := by
  simp only [List.map_map, List.mem_map]
  exact exists_congr fun s' => and_congr_right fun _ => ⟨fun h => rank_inj h, fun h => congrArg (shape κ hω hz).rank h⟩

/-- The two descriptions have the same nodes. -/
theorem isNode_iff {ν : Generic.Steps} : Generic.IsNode κ ω z ν ↔ ∃ ν' : (shape κ hω hz).Node, nodeAsList ν' = ν := by
  constructor
  -- Convert a valid list of numbers step by step.
  · induction ν with
    | nil => exact fun _ => ⟨⟨[], .nil⟩, rfl⟩
    | cons a μ ih =>
      obtain ⟨r, T⟩ := a
      rintro ⟨nd, h⟩
      obtain ⟨new, nd⟩ := List.nodup_cons.1 nd
      obtain ⟨μ', rfl⟩ := ih ⟨nd, fun r T μ' s => h r T μ' (s.trans (List.suffix_cons ..))⟩
      obtain ⟨a, b, c, d⟩ := h r T _ (List.suffix_refl _)
      have hr : r < Generic.segments κ := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).1
        (show Generic.tier κ r < Generic.tiers κ by generalize (nodeAsList μ').length / Generic.steps κ = q at d; omega)
      obtain ⟨s, e⟩ := exists_step (hω := hω) (hz := hz) hr a b c
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [tier_rank, length_nodeAsList] at d
      exact ⟨⟨s :: μ'.1, .cons μ'.2 (fun m => new (mem_ranks.2 m)) d⟩, rfl⟩
  -- Conversely, each step of a node is valid and lies in the right tier.
  · rintro ⟨⟨l, hl⟩, rfl⟩
    show Generic.IsNode κ ω z (l.map step)
    induction hl with
    | nil => exact ⟨List.nodup_nil, fun _ _ _ h => nomatch List.suffix_nil.1 h⟩
    | @cons s l _ new d ih =>
      refine ⟨List.nodup_cons.2 ⟨fun m => new (mem_ranks.1 m), ih.1⟩, fun r T μ h => ?_⟩
      rcases List.suffix_cons_iff.1 h with e | h
      · obtain ⟨e', rfl⟩ := List.cons.inj e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
        refine ⟨(step_columns_valid s).1, (step_columns_valid s).2.1, (step_columns_valid s).2.2, ?_⟩
        rw [tier_rank, List.length_map]
        exact d
      · exact ih.2 r T μ h

/-- The segments start in the order of their ranks. -/
theorem first_coordinate_mono (κ ω z : ℕ) : Monotone fun r => z * Generic.start κ ω r := fun _ _ h =>
  Nat.mul_le_mul_left z (monotone_nat_of_le_succ (f := Generic.start κ ω) (fun _ => Nat.le_add_right ..) h)

/-- The two descriptions put each coordinate in the same segment. -/
theorem in_segment_iff {r : ℕ} {x : Fin n} : Generic.In κ ω z r x ↔ (shape κ hω hz).rank (floor κ hω hz n x) = r := by
  have pos : 0 < Generic.segments κ := Nat.mul_pos (Nat.mul_pos two_pos κ.succ_pos) (Nat.succ_pos _)
  -- The rank q of the segment of x is that of the last segment that starts at or before x.
  have e : (shape κ hω hz).rank (floor κ hω hz n x) = intervalOf pos (fun r => z * Generic.start κ ω r) x := by
    rw [Shape.rank_eq]; exact congrArg Fin.val (Equiv.apply_symm_apply ..)
  have key (i : ℕ) := intervalOf_le_iff (hR := pos) (S := fun r => z * Generic.start κ ω r) (x := x) (i := i)
  rw [e]
  generalize intervalOf pos (fun r => z * Generic.start κ ω r) x = q at key
  have mono := first_coordinate_mono κ ω z
  constructor
  -- If x lies between the starts of r and r + 1, then q = r.
  · rintro ⟨a, b, c⟩
    refine le_antisymm ((key r).2 fun r' h => ?_) ((key q).1 le_rfl ⟨r, a⟩ b)
    rcases c with c | c
    · exact Nat.le_of_lt_succ (mono.reflect_lt (h.trans_lt c))
    · have := r'.2; omega
  -- And x does lie between the starts of q and q + 1, unless q is the last segment.
  · rintro rfl
    refine ⟨q.2, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos q.1 with h | h
      · rw [h]; exact Nat.zero_le _
      · by_contra lt
        have := (key (q - 1)).2 fun r' h' => Nat.le_sub_one_of_lt (mono.reflect_lt (h'.trans_lt (not_le.1 lt)))
        omega
    · by_contra no
      obtain ⟨a, b⟩ := not_or.1 no
      have := (key q).1 le_rfl ⟨q + 1, by have := q.2; omega⟩ (not_lt.1 a)
      exact absurd this (Nat.not_succ_le_self _)

/-! ## Columns, paths and the sets of nodes -/

variable {C : Codes} {label : Fin n → C.Label} {col : Generic.Steps → Fin n → ℕ}
  {col' : Fin n → (shape κ hω hz).Node → ∀ φ, Fin ((shape κ hω hz).cols φ)}

/-- The two descriptions give each coordinate the same column at every node. -/
def SameColumns (col : Generic.Steps → Fin n → ℕ)
    (col' : Fin n → (shape κ hω hz).Node → ∀ φ, Fin ((shape κ hω hz).cols φ)) : Prop :=
  ∀ μ x, col (nodeAsList μ) x = col' x μ (floor κ hω hz n x)

/-- With the same columns, a node has the same path in both descriptions. -/
theorem path_iff (h : SameColumns col col') {ν : (shape κ hω hz).Node} {x : Fin n} :
    Generic.path κ ω z col (nodeAsList ν) x ↔ x ∈ (Shape.system (floor κ hω hz n) label col').path ν := by
  rw [Shape.mem_system_path]
  constructor
  · rintro ⟨r, T, μ, suf₀, inn, mem⟩
    obtain ⟨l, suf, e⟩ := List.suffix_map_iff.1 suf₀
    obtain ⟨⟨φ, A⟩, l, rfl, e₁, rfl⟩ := List.map_eq_cons_iff.1 e.symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
    obtain rfl : floor κ hω hz n x = φ := rank_inj (in_segment_iff.1 inn)
    let μ : (shape κ hω hz).Node := ⟨l, ν.2.suffix ((List.suffix_cons ..).trans suf)⟩
    exact ⟨μ, A, suf, (mem_step (s := ⟨_, A⟩)).1 (h μ x ▸ mem)⟩
  · rintro ⟨μ, A, suf, mem⟩
    exact ⟨_, _, nodeAsList μ, suf.map step, in_segment_iff.2 rfl, (h μ x).symm ▸ (mem_step (s := ⟨_, A⟩)).2 mem⟩

/-- With the same columns, a node has the same set in both descriptions. -/
theorem setOf_iff (h : SameColumns col col') {ν : (shape κ hω hz).Node} {x : Fin n} :
    Generic.setOf κ ω z col (nodeAsList ν) x ↔ x ∈ (Shape.system (floor κ hω hz n) label col').la ν := by
  rw [System.la, mem_union, Shape.mem_system_below]
  refine or_congr (path_iff h) ⟨fun ⟨r, a, b⟩ => ?_, fun b => ⟨_, (in_segment_iff (hω := hω) (hz := hz)).2 rfl, ?_⟩⟩
  · rw [← (in_segment_iff (hω := hω) (hz := hz)).1 a, tier_rank, length_nodeAsList] at b
    exact b
  · rw [tier_rank, length_nodeAsList]
    exact b

/-- Every choice of columns for the `Shape` can be written in numbers. -/
theorem exists_columns_as_numbers (col' : Fin n → (shape κ hω hz).Node → ∀ φ, Fin ((shape κ hω hz).cols φ)) :
    ∃ col, SameColumns col col' ∧ ∀ μ (x : Fin n) r, Generic.In κ ω z r x.val → col μ x < Generic.columns κ ω z r := by
  have : Nonempty (shape κ hω hz).Node := ⟨⟨[], .nil⟩⟩
  refine ⟨fun μ x => col' x (Function.invFun nodeAsList μ) (floor κ hω hz n x), fun μ x => ?_, fun μ x r h => ?_⟩
  · simp only [Function.leftInverse_invFun nodeAsList_injective μ]
  · rw [← (in_segment_iff (hω := hω) (hz := hz)).1 h]
    exact Fin.is_lt _

/-- Every valid choice of columns in numbers comes from one for the `Shape`. -/
theorem exists_columns_of_numbers
    (h : ∀ μ (x : Fin n) r, Generic.In κ ω z r x.val → col μ x < Generic.columns κ ω z r) :
    ∃ col' : Fin n → (shape κ hω hz).Node → ∀ φ, Fin ((shape κ hω hz).cols φ), SameColumns col col' :=
  ⟨fun x μ φ => ⟨col (nodeAsList μ) x % (shape κ hω hz).cols φ, Nat.mod_lt _ (hz.trans_le ((shape κ hω hz).t_le φ))⟩,
    fun μ x => (Nat.mod_eq_of_lt (h _ x _ (in_segment_iff.2 rfl))).symm⟩

end Pke.GeneralProof
