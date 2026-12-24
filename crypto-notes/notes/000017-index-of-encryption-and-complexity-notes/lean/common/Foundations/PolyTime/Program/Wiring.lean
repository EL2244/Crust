import Foundations.PolyTime.Bits.Space
import Foundations.PolyTime.Program.Vector
import Foundations.PolyTime.Search.Codable

/-! Relates uniform programs over F2 to path sums with affine entries and to a universal program, proves
polynomial-time evaluation at computed inputs, and shows that the wiring codes a program of bounded size. -/

noncomputable section

namespace Pke.Unif

universe u v

variable {α : Type u} {e : α → Tree} {X I : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, Coded (I a)] [∀ a, Fintype (I a)] {S T B : α → ℕ} {f : ∀ a, X a → F2}

/-! ## Sums over paths -/

@[ptime] theorem PTime.pathSum {B : α → ℕ} {A : ∀ a, Fin (B a + 1) → Fin (B a + 1) → F2} (hA : PTime e A) :
    PTime e fun a => pathSum (A a) := by
  have nodes := hA.listed
  have hB : PTime e fun a => B a + 1 := .of_listed_fin nodes
  -- `i` rounds determine the sums at the first `i` nodes
  have all := PTime.recurrence (σ := fun a i (v : Fin (B a + 1)) => if v < i then nodeSum (A a) v else 0)
    (f := fun a i s v => if v < i + 1 then if v = 0 then 1 else ∑ u ∈ Finset.Iio v, s u * A a u v else 0)
    (by ptime) (fun a i _ => funext fun v => ?_) hB ((PTime.zero (by ptime)).congr fun _ => by simp [Pi.zero_def])
    (by ptime)
  · exact (PTime.app _ (fun a => Fin.last (B a)) all hB.pred).congr fun a => by simp [Pke.pathSum]
  refine ite_congr rfl (fun hv => ?_) fun _ => rfl
  split_ifs with zero
  · rw [zero, nodeSum_zero]
  · rw [nodeSum_of_ne _ zero]
    refine Finset.sum_congr rfl fun u hu => congrArg (· * A a u v) (ite_eq_left ?_).symm
    have := Fin.lt_def.1 (Finset.mem_Iio.1 hu)
    omega

@[ptime] theorem PTime.univProg {B : α → ℕ} {w : ∀ a, WIdx (B a) (I a) → F2} {z : ∀ a, I a → F2} (hw : PTime e w)
    (hz : PTime e z) : PTime e fun a => univProg (B a) (w a) (z a) := by
  have hI := hz.listed
  have nodes : Listed e fun a => Fin (B a + 1) :=
    hw.listed.of_surjective (f := fun _ i => i.1) (by ptime) fun _ u => ⟨(u, u, .none), rfl⟩
  unfold Pke.univProg univLabel
  ptime

/-- The final term of a sequence whose initial term is the constant 1. -/
theorem UProg.last {p : ∀ a, Fin (B a + 1) → X a → F2} (hX : Listed e fun a => Idx (X a)) (hB : PTime e B)
    (zero : ∀ a x, p a 0 x = 1) (h : UProg (ext e fun a => Fin (B a)) (fun q => p q.1 q.2.succ) fun q => S q.1) :
    UProg e (fun a => p a (Fin.last (B a))) S := by
  refine .branch (c := fun a => B a = 0) (by ptime) ((UProg.one (hX.pull _ ptree_sub)).congr fun a x => ?_)
    ((h.pull (fun a : {a // ¬B a = 0} => ⟨a.1, B a.1 - 1, by have := a.2; omega⟩)
      (ptree_sub.node hB.pred.restrict)).congr fun a x => ?_)
  · rw [show Fin.last (B a.1) = 0 from Fin.ext a.2, zero]
  · exact congrArg (p a.1 · x) (Fin.ext (by have := a.2; simp; omega))

theorem uProg_pathSum_affine {A : ∀ a, Fin (S a + 1) → Fin (S a + 1) → X a → F2} (hS : PTime e S)
    (hA : UAffine (ext e fun a => Fin (S a + 1) × Fin (S a + 1)) fun q => A q.1 q.2.1 q.2.2) :
    UProg e (fun a x => pathSum fun u v => A a u v x) S := by
  have hX : Listed e fun a => Idx (X a) := hA.listed.pull (fun a => ⟨a, 0, 0⟩) (PTime.ptree_ext (by ptime))
  refine .last (p := fun a v x => nodeSum (fun u v => A a u v x) v) hX hS (fun _ _ => nodeSum_zero _)
    ((UNode.of_rank_ext (rk := fun _ => Fin.val) (p := fun a v x => nodeSum (fun u v => A a u v x) v.succ)
      (src := fun a v => A a 0 v.succ) (A := fun a u v => A a u.succ v.succ) (by ptime) ?_ ?_
      fun a v x => nodeSum_succ _ v).uProg.mono fun _ => (Fintype.card_fin _).le)
  · exact hA.pull (fun q : Σ a, Fin (S a) => ⟨q.1, 0, q.2.succ⟩) (ptree_ext.node (by ptime : PTime _ _))
  · exact hA.pull (fun q : Σ a, Fin (S a) × Fin (S a) => ⟨q.1, q.2.1.succ, q.2.2.succ⟩)
      (ptree_ext.node (by ptime : PTime _ _))

theorem UProg.exists_pathSum (h : UProg e f S) (hS : PTime e S) :
    ∃ c : ∀ a, Fin (S a + 1) → Fin (S a + 1) → Option (Idx (X a)) → F2, PTime e c ∧
      ∀ a x, f a x = pathSum fun u v => affForm (c a u v) (bits x) := by
  classical
  obtain ⟨N, _, _, D, hX, hrk, hsrc, hlab, hout, good⟩ := h
  choose le p eq out using good
  have hN := hrk.listed
  obtain ⟨ψ, hψ, hψ', mono⟩ := hN.option.exists_equivFin_rank
    (rk := fun a o => o.elim 0 fun v => (D a).rank v + 1) (by ptime)
  let L (a) (w v : Option (N a)) : Option (Idx (X a)) → F2 :=
    v.elim 0 fun v => w.elim ((D a).src v) fun u => if (D a).rank u < (D a).rank v then (D a).lab u v else 0
  have hL : PTime e L := by unfold L; ptime
  let ν (a) (i : Fin (S a + 1)) : Option (N a) :=
    if h : i.val ≤ ψ a (D a).out then (ψ a).symm ⟨i, h.trans_lt (ψ a _).2⟩ else (D a).out
  have hν : PTime e ν := by unfold ν; ptime
  have pos (a v) : ψ a none < ψ a (some v) := mono a _ _ (Nat.succ_pos _)
  refine ⟨fun a i j => if j.val ≤ ψ a (D a).out then L a (ν a i) (ν a j) else
    if i.val = ψ a (D a).out then Pi.single none 1 else 0, by clear_value L ν; ptime, fun a x => ?_⟩
  have bound : (ψ a (D a).out).val ≤ S a := by
    have := (ψ a (D a).out).2
    have := le a
    simp only [Fintype.card_option] at *
    omega
  have := pathSum_eq_of_numbering (ψ a) (fun o => o.elim 1 (p a) x) (fun w v => affForm (L a w v) (bits x))
    ?_ ?_ ?_ (D a).out bound (ν a) fun _ => rfl
  · simp only [apply_ite (affForm · (bits x)), affForm_single, affForm_zero, Option.elim_none, mul_one, this, out]
  · rintro (_ | v) hv
    exacts [rfl, absurd (pos a v) (by omega)]
  · rintro (_ | v) hv
    · obtain ⟨w, hw⟩ := (ψ a).surjective ⟨0, (ψ a none).pos⟩
      cases w with
      | none => exact absurd (congrArg Fin.val hw) hv
      | some w => exact absurd (hw ▸ pos a w) (Nat.not_lt_zero _)
    · simp [eq a v x, L, Finset.sum_filter, apply_ite (affForm · (bits x))]
  · rintro (_ | u) (_ | v) ne
    · exact absurd (affForm_zero _) ne
    · exact pos a v
    · exact absurd (affForm_zero _) ne
    · refine mono a _ _ (Nat.succ_lt_succ (by_contra fun h => ne ?_))
      simp [L, h]

/-! ## Programs as wirings -/

theorem UProg.exists_univ (h : UProg e f S) (hS : PTime e S) (hI : Listed e I) (z : ∀ a, X a → I a → F2)
    {pos : ∀ a, Idx (X a) → I a} (hpos : PTime e pos) (hz : ∀ a j x, z a x (pos a j) = bit j x) :
    ∃ w : ∀ a, WIdx (S a) (I a) → F2, PTime e w ∧ ∀ a x, f a x = univProg (S a) (w a) (z a x) := by
  classical
  have hX := h.listed
  obtain ⟨c, hc, eq⟩ := h.exists_pathSum hS
  refine ⟨fun a w => ∑ j with j.map (pos a) = w.2.2, c a w.1 w.2.1 j, by ptime, fun a x =>
    (eq a x).trans (congrArg Pke.pathSum ?_)⟩
  funext u v
  rw [univLabel, affForm_eq_of_letters (y := bits x) (hz a · x)]
theorem uProg_univProg_affine {w : ∀ a, WIdx (S a) (I a) → F2} {z : ∀ a, X a → I a → F2} (hw : PTime e w)
    (hX : Listed e fun a => Idx (X a)) (hz : UAffine e z) : UProg e (fun a x => univProg (S a) (w a) (z a x)) S := by
  have hS : PTime e S := (PTime.of_listed_fin
    (hw.listed.of_surjective (f := fun _ i => i.1) (by ptime) fun _ u => ⟨(u, u, .none), rfl⟩)).pred
  have hI : Listed e fun a => Option (I a) :=
    hw.listed.of_surjective (f := fun _ i => i.2.2) (by ptime) fun _ i => ⟨(0, 0, i), rfl⟩
  refine uProg_pathSum_affine (A := fun a u v x => univLabel (w a) (z a x) u v) hS ?_
  unfold univLabel
  ptime

/-- A uniform program is evaluated at a computed input in polynomial time. -/
theorem UProg.ptime [∀ a, Coded (X a)] (h : UProg e f S) (hX : PBits e X) {x : ∀ a, X a} (hx : PTime e x) :
    PTime e fun a => f a (x a) := by
  obtain ⟨T, hT, -, h⟩ := h.exists_ptime_size
  have hI := h.listed
  obtain ⟨w, hw, eq⟩ := h.exists_univ hT hI (fun _ => bits) (pos := fun _ j => j) (by ptime) fun _ _ _ => rfl
  exact (hw.univProg (.bits hX hI hx)).congr fun a => eq a _

theorem UProgs.ptime {Y : α → Type} [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
    {f : ∀ a, X a → Y a} {x : ∀ a, X a} (h : UProgs e f S) (hX : PBits e X) (hY : PSpace e Y) (hx : PTime e x) :
    PTime e fun a => f a (x a) := hY.of_bits (UProg.ptime h (hX.pull _ ptree_ext) hx.weaken)

/-! ## The codes -/
namespace Codable
variable {σ : α → Type u} {b : α → ℕ}

/-- The wiring serves as the code of a program of bounded size. -/
theorem prog (hX : Listed e fun a => Idx (X a)) (hb : PBound e b) (f : ∀ a, σ a → X a → F2)
    (S : ∀ a, σ a → ℕ) :
    Codable e fun _ e' φ s => UProg e' (fun a => f (φ a) (s a)) (fun a => S (φ a) (s a)) ∧
      (PTime e' fun a => S (φ a) (s a)) ∧ ∀ a, S (φ a) (s a) ≤ b (φ a) := by
  let τ (a) := Σ s, WIdx (S a s) (Idx (X a)) → F2
  have wiring := graded (σ := τ) (β := fun a n => WIdx n (Idx (X a)) → F2) (by ptime) hb _ fun _ s => s.2
  refine ((wiring.and ((nat hb fun a (s : τ a) => S a s.1).and
    (pointwise fun a s => ∀ x, f a s.1 x = univProg _ s.2 (bits x)))).exists).congr fun _ e' φ s hφ => ?_
  have hX := hX.pull φ hφ
  refine ⟨fun ⟨h, hS, le⟩ => ?_, fun ⟨w, ⟨hw, _⟩, hS, eq⟩ => ⟨?_, hS⟩⟩
  · obtain ⟨w, hw, eq⟩ := h.exists_univ hS hX (fun _ => bits) (pos := fun _ j => j) (by ptime) fun _ _ _ => rfl
    exact ⟨w, ⟨hw, le⟩, ⟨hS, le⟩, eq⟩
  · exact (uProg_univProg_affine hw hX (UAffine.id hX).bits).congr eq

end Codable

end Pke.Unif
