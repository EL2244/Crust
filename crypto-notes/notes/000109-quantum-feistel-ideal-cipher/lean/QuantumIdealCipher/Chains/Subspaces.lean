import QuantumIdealCipher.Chains.Arcs

/-! # Cycles and subspaces

Which words of a cycle are known once others are. These facts are used for the span of a database, and also for the
kernel of a functional. -/

noncomputable section
namespace QuantumIdealCipher
open Network (near)
variable {net : Network} {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {U U' : Submodule F2 V}

theorem round_in_iff {w : net.Round V} : w.In U ↔ w.sideWord false ∈ U ∧ w.sideWord true ∈ U :=
  ⟨fun h => ⟨h _, h _⟩, fun h p => by obtain ⟨_ | _, rfl⟩ := round_part p; exacts [h.1, h.2]⟩

theorem round_point_in_iff {w : net.Round V} {back : Bool} :
    (w.point back).In U ↔ w.sideWord (back && decide (net.d = 1)) ∈ U :=
  ⟨fun h => h (.inr 0), fun h i => by rcases i with l | l; exacts [l.elim0, Subsingleton.elim 0 l ▸ h]⟩

namespace Cycle

/-- The vertex of level `i` lies in `U`. -/
structure VertexIn (Z : Cycle F) (U : Submodule F2 V) (i : ℕ) : Prop where
  mask : Z.mask ∈ U
  x : ∀ c, i ≤ c → c < i + net.d → Z.x c ∈ U

/-- Some vertex lies in `U`. If `U` is the span of the known words, we say that the cycle has a known vertex. -/
def Touches (Z : Cycle F) (U : Submodule F2 V) : Prop := ∃ i ≤ net.r, Z.VertexIn U i

/-- The whole cycle lies in `U`. -/
structure In (Z : Cycle F) (U : Submodule F2 V) : Prop where
  mask : Z.mask ∈ U
  x : ∀ c, Z.x c ∈ U

variable {Z : Cycle F} {i j : Fin net.r} {back : Bool}

theorem VertexIn.mono {i : ℕ} (h : Z.VertexIn U i) (le : U ≤ U') : Z.VertexIn U' i :=
  ⟨le h.mask, fun c a b => le (h.x c a b)⟩

theorem Touches.mono (h : Z.Touches U) (le : U ≤ U') : Z.Touches U' := h.imp fun _ h => ⟨h.1, h.2.mono le⟩

theorem Touches.mask (h : Z.Touches U) : Z.mask ∈ U := h.elim fun _ h => h.2.mask

theorem In.vertex (h : Z.In U) (i : ℕ) : Z.VertexIn U i := ⟨h.mask, fun c _ _ => h.x c⟩

/-- A vertex has two words. -/
theorem vertexIn_iff {i : ℕ} : Z.VertexIn U i ↔ Z.x i ∈ U ∧ if net.d = 2 then Z.x (i + 1) ∈ U else Z.mask ∈ U := by
  have := net.bounds
  refine ⟨fun h => ⟨h.x i le_rfl (by omega), ?_⟩, fun ⟨first, second⟩ => ⟨?_, fun c _ _ => ?_⟩⟩
  · split_ifs
    exacts [h.x _ (by omega) (by omega), h.mask]
  · split_ifs at second with d
    exacts [Z.mask_eq d ▸ U.zero_mem, second]
  · obtain rfl | ⟨rfl, d⟩ : c = i ∨ c = i + 1 ∧ net.d = 2 := by omega
    exacts [first, by rwa [ite_eq_left d] at second]

/-- Round `i` involves only the coordinates from `i` to `i + d`. -/
theorem round_in (mask : Z.mask ∈ U) (h : ∀ c : ℕ, i ≤ c → c ≤ i + net.d → Z.x c ∈ U) : (Z.round i).In U := by
  have := net.bounds
  simp only [round_in_iff, Entry.sideWord, Trace.round_word, Trace.side]
  split_ifs
  · exact ⟨h _ (by omega) (by omega), U.add_mem (h _ le_rfl (by omega)) (h _ (by omega) (by omega))⟩
  · exact ⟨U.add_mem (h _ le_rfl (by omega)) mask, h _ (by omega) (by omega)⟩

/-- A known entry leads from either of its vertices to the other. -/
theorem vertexIn_succ_iff (h : (Z.round i).In U) : Z.VertexIn U (i + 1) ↔ Z.VertexIn U i := by
  simp only [round_in_iff, Entry.sideWord, Trace.round_word, Trace.side] at h
  simp only [vertexIn_iff]
  split_ifs at h ⊢
  · exact ⟨fun v => ⟨(U.add_mem_iff_left v.2).1 h.2, v.1⟩, fun v => ⟨v.2, (U.add_mem_iff_right v.1).1 h.2⟩⟩
  · exact ⟨fun v => ⟨(U.add_mem_iff_left v.2).1 h.1, v.2⟩, fun v => ⟨h.2, v.2⟩⟩

/-- Two consecutive entries give the vertex between them. -/
theorem vertexIn_of_rounds (next : j.val = i + 1) (h : (Z.round i).In U) (h' : (Z.round j).In U) : Z.VertexIn U j := by
  simp only [round_in_iff, Entry.sideWord, Trace.round_word, Trace.side, ← next] at h h'
  rw [vertexIn_iff]
  split_ifs at h h' ⊢
  exacts [⟨h.1, h'.1⟩, ⟨h.2, (U.add_mem_iff_right h.2).1 h'.1⟩]

theorem VertexIn.point (h : Z.VertexIn U (near back i)) : ((Z.round i).point back).In U := by
  rw [vertexIn_iff] at h
  rcases net.d_eq with d | d <;> cases back <;> simp_all [round_point_in_iff, Trace.side, near, U.add_mem]

theorem VertexIn.offset {i : ℕ} (h : Z.VertexIn U (near back i)) : Z.offset i back ∈ U := by
  rw [vertexIn_iff] at h
  rcases net.d_eq with d | d <;> cases back <;> simp_all [Trace.offset, near]

theorem cipher_point_in_iff : (Z.cipher.point back).In U ↔ Z.VertexIn U (net.outer back) := by
  have word : ∀ l, (Z.cipher.point back).word (.inr l) = Z.x (net.outer back + l) := fun _ => by cases back <;> rfl
  refine ⟨fun h => ⟨?_, fun c _ _ => ?_⟩, fun h => ?_⟩
  · exact net.d_eq.elim (fun d => h (.inl ⟨0, show 0 < 2 - net.d by omega⟩)) fun d => Z.mask_eq d ▸ U.zero_mem
  · have := h (.inr ⟨c - net.outer back, show _ < net.d by omega⟩)
    rwa [word, show net.outer back + (c - net.outer back) = c by omega] at this
  · rintro (l | l)
    exacts [h.mask, word l ▸ h.x _ (Nat.le_add_right _ _) (Nat.add_lt_add_left l.2 _)]

theorem cipher_in_iff : Z.cipher.In U ↔ Z.VertexIn U 0 ∧ Z.VertexIn U net.r :=
  ⟨fun h => ⟨cipher_point_in_iff.1 (h.point false), cipher_point_in_iff.1 (h.point true)⟩, fun h =>
    Entry.in_of_point ((cipher_point_in_iff (back := false)).2 h.1) fun l =>
      h.2.x _ (Nat.le_add_right _ _) (Nat.add_lt_add_left l.2 _)⟩

theorem In.round (h : Z.In U) (i : Fin net.r) : (Z.round i).In U := round_in h.mask fun c _ _ => h.x c

theorem In.cipher (h : Z.In U) : Z.cipher.In U := cipher_in_iff.2 ⟨h.vertex _, h.vertex _⟩

theorem touches_of_cipher_point (h : (Z.cipher.point back).In U) : Z.Touches U :=
  ⟨_, net.outer_le back, cipher_point_in_iff.1 h⟩

/-- A window of known entries has a known vertex. -/
theorem HasWindow.touches {R : Set (net.Round V)} (h : Z.HasWindow R) (hR : ∀ w ∈ R, w.In U) : Z.Touches U := by
  obtain ⟨s, window⟩ := h
  obtain ⟨i, j, next, first, second⟩ := net.exists_pair_inWindow s
  exact ⟨j, j.2.le, vertexIn_of_rounds next (hR _ (window i first)) (hR _ (window j second))⟩

/-- The round entries give all the coordinates. -/
theorem in_of_rounds (h : ∀ i, (Z.round i).In U) : Z.In U := by
  obtain ⟨i, hi, vertex⟩ := (hasWindow_of_mem_cycles (R := {w | w.In U}) h).touches fun _ h => h
  refine ⟨vertex.mask, fun c => ?_⟩
  obtain inside | beyond := Nat.lt_or_ge c (net.r + net.d)
  · obtain ⟨j, hj, low, high⟩ := net.exists_level inside
    exact (along_all_rounds (P := Z.VertexIn U) (fun j => vertexIn_succ_iff (h j)) hi hj vertex).x c low high
  · exact Z.x_eq c beyond ▸ U.zero_mem

/-- A round point in `U` is the point of a vertex in `U`. -/
theorem exists_of_point {w : net.Round V} (hw : w ∈ F.entries) (h : (w.point back).In U) :
    ∃ Z : Cycle F, Z.round w.tag.1 = w ∧ Z.VertexIn U (near back w.tag.1) := by
  let t : Trace net V := ⟨w.tag.2, 0, fun _ => w.sideWord (back && decide (net.d = 1))⟩
  obtain ⟨Z, agree⟩ := exists_agreeAt F t (level := near back w.tag.1) (by unfold near; split_ifs <;> omega)
  have point : (t.round w.tag.1).point back = w.point back := by
    refine Point.ext rfl rfl (funext ?_)
    rintro (l | l)
    · exact l.elim0
    · obtain rfl : l = 0 := Subsingleton.elim _ _
      rcases net.d_eq with d | d <;> cases back <;> simp [Entry.point, Shape.asked, Trace.side, t, d]
  refine ⟨Z, ?_, ?_, fun c a b => agree.x c a b ▸ round_point_in_iff.1 h⟩
  · rw [← Oracle.entryAt_point (Z.round_mem _) back, Trace.round_point_congr agree, point, Oracle.entryAt_point hw]
  · exact (net.d_eq.elim agree.mask Z.mask_eq : Z.mask = 0) ▸ U.zero_mem

theorem VertexIn.touches (h : Z.VertexIn U (near back i)) : Z.Touches U := ⟨_, by cases back; exacts [i.2.le, i.2], h⟩

/-- A query to the cipher at one end of a cycle reveals the other end. -/
theorem x_mem_learn {c : ℕ} (low : net.outer (!back) ≤ c) (high : c < net.outer (!back) + net.d) :
    Z.x c ∈ F.cipher.learn U (Z.cipher.point back) := by
  obtain ⟨l, rfl⟩ : ∃ l : Fin net.d, net.outer (!back) + l = c :=
    ⟨⟨c - net.outer (!back), by omega⟩, Nat.add_sub_cancel' low⟩
  rw [← Trace.cipher_answer, ← F.cipher.answer_point Z.cipher_mem]
  exact F.cipher.answer_mem_learn l

end Cycle

/-! ## All the cycles with a known vertex -/

/-- The cycles with a vertex in `U`. -/
def touching (F : Oracle net.roundShape V) (U : Submodule F2 V) : Set (Cycle F) := {Z | Z.Touches U}

/-- The span of `U` and of every cycle with a vertex in `U`. -/
def reach (F : Oracle net.roundShape V) (U : Submodule F2 V) : Submodule F2 V := U ⊔ spanOf (roundsOf (touching F U))

theorem le_reach : U ≤ reach F U := le_sup_left

theorem reach_mono (le : U ≤ U') : reach F U ≤ reach F U' :=
  sup_le_sup le (spanOf_mono fun _ ⟨Z, hZ, h⟩ => ⟨Z, Cycle.Touches.mono hZ le, h⟩)

theorem Cycle.Touches.in_reach {Z : Cycle F} (h : Z.Touches U) : Z.In (reach F U) :=
  in_of_rounds fun j => (in_spanOf (A := roundsOf (touching F U)) ⟨Z, h, j, rfl⟩).mono le_sup_right

/-- An entry with a known point lies on a cycle with a known vertex. -/
theorem mem_roundsOf_touching {w : net.Round V} {back : Bool} (hw : w ∈ F.entries) (h : (w.point back).In U) :
    w ∈ roundsOf (touching F U) :=
  (Cycle.exists_of_point hw h).imp fun _ h => ⟨h.2.touches, _, h.1⟩

/-- So its answer can be reached. -/
theorem in_reach_of_point {w : net.Round V} {back : Bool} (hw : w ∈ F.entries) (h : (w.point back).In U) :
    w.In (reach F U) :=
  (in_spanOf (mem_roundsOf_touching hw h)).mono le_sup_right

/-- A finite subspace has finitely many vertices, and so it touches finitely many cycles. -/
theorem touching_finite (h : U.FG) : (touching F U).Finite := by
  have := net.bounds
  have : Finite U := (finite_of_fg h).to_subtype
  -- A vertex is given by its level, its key, its mask, and its first and last coordinate.
  have through (v : Fin (net.r + 1) × net.Key × U × U × U) :=
    Cycle.exists_agreeAt F ⟨v.2.1, v.2.2.1, fun c => if c = v.1 then v.2.2.2.1 else v.2.2.2.2⟩ (Nat.le_of_lt_succ v.1.2)
  choose cycle agree using through
  refine (Set.finite_range cycle).subset fun Z ⟨i, hi, vertex⟩ => ?_
  have first : Z.x i ∈ U := vertex.x i le_rfl (by omega)
  have last : Z.x (i + net.d - 1) ∈ U := vertex.x _ (by omega) (by omega)
  refine ⟨(⟨i, by omega⟩, Z.key, ⟨_, vertex.mask⟩, ⟨_, first⟩, ⟨_, last⟩),
    Cycle.eq_of_agreeAt hi ((agree _).trans ⟨rfl, fun _ => rfl, fun c low high => ?_⟩)⟩
  dsimp only at low high ⊢
  split_ifs <;> exact congrArg Z.x (by omega)

omit [Module F2 V] in
theorem roundsOf_finite {𝒵 : Set (Cycle F)} (h : 𝒵.Finite) : (roundsOf 𝒵).Finite :=
  ((h.prod (Set.finite_univ (α := Fin net.r))).image fun q => q.1.round q.2).subset
    fun _ ⟨Z, hZ, j, e⟩ => ⟨(Z, j), ⟨hZ, trivial⟩, e⟩

end QuantumIdealCipher
