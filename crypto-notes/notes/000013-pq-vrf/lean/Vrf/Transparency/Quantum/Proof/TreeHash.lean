import Vrf.Transparency.Quantum.Statement.TreeHash
import Vrf.Transparency.Quantum.Proof.Lucky
import Vrf.Transparency.Cipher.Proof.Tables
import Vrf.Transparency.Proof.Twin
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Vrf.Select Vrf.Vole Merkle Agreement
open scoped ENNReal
namespace Hashing
variable {Pk Y D N X α β : Type} (zero : N) (bits : List (Y → Bool))
/-- The code draws nothing, makes at most `n` calls and gives `v g` on the hash `g`. -/
def Gives (p : Prog X (fun _ => N) α) (n : ℕ) (v : (X → N) → α) : Prop :=
  NoDraw p ∧ Law.Calls Qrom.all p n ∧ ∀ g, val g p = v g
theorem Gives.pure (a : α) : Gives (Pure.pure a : Prog X (fun _ => N) α) 0 fun _ => a := ⟨trivial, trivial, fun _ => rfl⟩
theorem Gives.call (x : X) : Gives (N := N) (call x) 1 fun g => g x := ⟨fun _ => trivial, ⟨le_rfl, fun _ => trivial⟩, fun _ => rfl⟩
theorem Gives.bind {p : Prog X (fun _ => N) α} {f : α → Prog X (fun _ => N) β} {n m v} {w : α → (X → N) → β} (h : Gives p n v) (h' : ∀ a, Gives (f a) m (w a)) :
    Gives (p >>= f) (n + m) fun g => w (v g) g :=
  ⟨noDraw_bind h.1 fun a => (h' a).1, Hop.calls_add h.2.1 fun a => (h' a).2.1, fun g => by rw [val_bind, h.2.2, (h' _).2.2]⟩
theorem Gives.of {p : Prog X (fun _ => N) α} {n n' v v'} (h : Gives p n v) (a : n ≤ n') (e : ∀ g, v g = v' g) : Gives p n' v' :=
  ⟨h.1, Law.calls_mono h.2.1 a, fun g => (h.2.2 g).trans (e g)⟩
theorem Gives.via {I : Type} (e : X → I) {p : Prog X (fun _ => N) α} {n v} (h : Gives p n v) :
    Gives (p.via fun x => Common.call (e x)) n fun g => v (g ∘ e) := by
  refine ⟨?_, ?_, fun g => (?_ : _ = val (g ∘ e) p).trans (h.2.2 _)⟩
  · have := h.1; clear h; induction p with
    | ret => trivial
    | draw => exact this.elim
    | ask x k ih => exact fun y => ih y (this y)
  · have := h.2.1; clear h; induction p generalizing n with
    | ret => trivial
    | draw d k ih => exact fun y m => ih y (this y m)
    | ask x k ih => exact ⟨this.1, fun y => ih y (this.2 y)⟩
  · clear h; induction p with
    | ret => rfl
    | draw d k ih => exact ih _
    | ask x k ih => exact ih _
theorem Gives.map {p : Prog X (fun _ => N) α} {n v} (f : α → β) (h : Gives p n v) : Gives (f <$> p) n fun g => f (v g) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => .pure _
abbrev tree (g : Point Pk Y D N → N) : Merkle.Tree Pk Y D N := ⟨g, zero, bits⟩
def valued (g : X → N) (l : List X) : List (X × N) := l.map fun x => (x, g x)
theorem Gives.mapM {f : α → Prog X (fun _ => N) β} {n} {v : α → (X → N) → β} (h : ∀ a, Gives (f a) n (v a)) :
    ∀ l : List α, Gives (l.mapM f) (l.length * n) fun g => l.map (v · g)
  | [] => (Gives.pure _).of (by simp) fun _ => rfl
  | a :: l => by
    rw [List.mapM_cons]
    exact ((h a).bind fun _ => (Gives.mapM h l).bind fun _ => .pure _).of (by simp [add_mul, add_comm]) fun _ => rfl
theorem all (l : List X) : Gives (hashAll (N := N) l) l.length fun g => valued g l :=
  (Gives.mapM (fun _ => (Gives.call _).bind fun _ => .pure _) l).of (by simp) fun _ => rfl
theorem paired {g : X → N} {L : List X} {u v} (hu : u ∈ L) (hv : v ∈ L) (h : u ≠ v ∧ g u = g v ∨ g u = zero) (x₀) :
    let x := pair zero x₀ (valued g L); x.1 ≠ x.2 ∧ g x.1 = g x.2 ∨ g x.1 = zero := by
  have e : ∃ x : _ × _, x.1 ∈ valued g L ∧ x.2 ∈ valued g L ∧ (x.1.1 ≠ x.2.1 ∧ x.1.2 = x.2.2 ∨ x.1.2 = zero) :=
    ⟨(_, _), List.mem_map_of_mem hu, List.mem_map_of_mem hv, h⟩
  obtain ⟨u, v, w⟩ := e.choose_spec
  obtain ⟨_, -, a⟩ := List.mem_map.1 u
  obtain ⟨_, -, b⟩ := List.mem_map.1 v
  simp only [pair, dif_pos e]
  rw [← a, ← b] at w ⊢; exact w
theorem bottom (π : Path Y D N) : Gives (bottomBy (Pk := Pk) zero π) 2 fun g =>
    (((tree zero bits g).bottom π).1, valued g ((tree zero bits g).bottom π).2) := by
  unfold bottomBy Merkle.Tree.bottom
  rcases π.leaf with _ | d
  · rcases π.other with _ | o
    · exact (Gives.pure _).of (by omega) fun _ => rfl
    · exact ((Gives.call _).bind fun _ => .pure _).of (by omega) fun _ => rfl
  · exact ((Gives.call _).bind fun _ => (Gives.call _).bind fun _ => .pure _).of (by omega) fun _ => rfl
theorem climb (π : Path Y D N) : ∀ l, Gives (climbBy (Pk := Pk) zero π l) (l.length + 2) fun g =>
    (((tree zero bits g).climb π l).1, valued g ((tree zero bits g).climb π l).2)
  | [] => (bottom zero bits π).of (by simp) fun _ => rfl
  | (_, _) :: l => ((climb π l).bind fun _ => (Gives.call _).bind fun _ => .pure _).of (by simp) fun _ => rfl
theorem points (pk : Pk) (π : Path Y D N) : Gives (pointsBy zero bits pk π) (bits.length + 3) fun g => valued g ((tree zero bits g).points pk π) :=
  ((climb zero bits π _).bind fun _ => (Gives.call _).bind fun _ => .pure _).of (by simp) fun _ => rfl
theorem split (l : List (Y × D)) (p q : Y × D → Bool) (h : ∀ a, q a = !p a) : (l.filter p).length + (l.filter q).length = l.length := by
  rw [funext h]; exact (List.length_eq_length_filter_add p).symm
theorem node : ∀ bs (l : List (Y × D)), Gives (nodeBy (Pk := Pk) zero bs l) ((bs.length + 2) * l.length) fun g => (tree zero bits g).node bs l
  | _, [] => by unfold nodeBy Merkle.Tree.node; exact (Gives.pure _).of (by omega) fun _ => rfl
  | _, [a] => by
    unfold nodeBy Merkle.Tree.node; exact ((Gives.call _).bind fun _ => .call _).of (by simp) fun _ => rfl
  | [], _ :: _ :: _ => by unfold nodeBy Merkle.Tree.node; exact (Gives.pure _).of (by omega) fun _ => rfl
  | b :: bs, x :: y :: l => by
    unfold nodeBy Merkle.Tree.node
    refine ((node bs _).bind fun _ => (node bs _).bind fun _ => .call _).of ?_ fun _ => rfl
    rw [← add_assoc, ← mul_add, split _ _ _ (by simp)]; simp only [List.length_cons]; nlinarith
theorem path (y : Y) : ∀ bs (l : List (Y × D)), Gives (pathBy (Pk := Pk) zero y bs l) ((bs.length + 2) * l.length) fun g => (tree zero bits g).path y bs l
  | _, [] => by unfold pathBy Merkle.Tree.path; exact (Gives.pure _).of (by omega) fun _ => rfl
  | _, [a] => by
    unfold pathBy Merkle.Tree.path; split
    · exact (Gives.pure _).of (by omega) fun _ => rfl
    · exact ((Gives.call _).bind fun _ => .pure _).of (by simp) fun _ => rfl
  | [], _ :: _ :: _ => by unfold pathBy Merkle.Tree.path; exact (Gives.pure _).of (by omega) fun _ => rfl
  | b :: bs, x :: z :: l => by
    unfold pathBy Merkle.Tree.path
    refine ((path y bs _).bind fun _ => (node zero bits bs _).bind fun _ => .pure _).of ?_ fun _ => rfl
    rw [add_zero, ← mul_add, split _ _ _ (by simp)]; simp only [List.length_cons]; nlinarith
theorem against (pk : Pk) (l : List (Y × D)) (pk' : Pk) (π : Path Y D N) :
    Gives (againstBy zero bits pk l pk' π) (2 * (bits.length + 3) + (bits.length + 2) * l.length) fun g =>
      valued g ((tree zero bits g).points pk' π ++ (tree zero bits g).points pk ((tree zero bits g).path π.y bits l)) :=
  ((points zero bits pk' π).bind fun _ => (path zero bits _ _ l).bind fun _ => (points zero bits pk _).bind fun _ => .pure _).of
    (by omega) fun _ => (List.map_append ..).symm
theorem found {g : Point Pk Y D N → N} {l l' L} (s : l ⊆ L) (s' : l' ⊆ L) (h : ∃ b ∈ suspects l l', (tree zero bits g).Holds b) (x₀) :
    let x := pair zero x₀ (valued g L); x.1 ≠ x.2 ∧ g x.1 = g x.2 ∨ g x.1 = zero := by
  obtain ⟨b, m, h⟩ := h
  rcases List.mem_append.1 m with m | m <;> obtain ⟨a, m', rfl⟩ := List.mem_map.1 m
  · obtain ⟨u, v⟩ := List.pair_mem_product.1 m'
    exact paired zero (s u) (s' v) (.inl h) x₀
  · have := (List.mem_append.1 m').elim (@s _) (@s' _)
    exact paired zero this this (.inr h) x₀
variable {Q A : Type} {R : Q → Type} [Fintype A] [Fintype N] [Nonempty N]
theorem law_given (E : Env Q R) (p : Prog (A ⊕ Q) (Two (fun _ => N) R) α) :
    (beside (.random fun _ => unif N) E).law p = (unif (A → N)).bind fun g => E.law (Select.given g p) := by
  obtain ⟨τ, a, -, b, -⟩ := Qrom.randomTable A (fun _ => N) fun _ => unif N
  obtain rfl : τ = unif _ := PMF.ext fun g => by simp [a, ENNReal.inv_pow]
  rw [Core.Proof.law_swap, Ctr.beside_congr b, Qrom.law_beside]
  refine congrArg _ (funext fun g => congrArg _ ?_)
  induction p with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext ih)
  | ask x k ih => rcases x with x | x; exacts [ih _, congrArg (Prog.ask x) (funext ih)]
end Hashing
open Hashing in
theorem pair_bound {X N Q α : Type} {R : Q → Type} [Fintype X] [Fintype N] [Nonempty N] (zero : N) (x₀ : X)
    {W : Env Q R} {a} (tab : Quantum.Tabled W a) {q d h k : ℕ} {B : Prog _ (Two (fun _ => N) R) α} (c : Counted (Sum.elim Qrom.all a) Sum.isLeft 1 q d h B)
    {f : α → Prog X (fun _ => N) (List (X × N))} {ok : α → Prop} (l : Leaves ok B) {n : α → ℕ}
    {v : α → (X → N) → List (X × N)} (hf : ∀ o, Gives (f o) (n o) (v o)) (hn : ∀ o, ok o → n o ≤ k)
    {ev : (X → N) → α → Prop} (hv : ∀ g o, ev g o → let x := pair zero x₀ (v o g); x.1 ≠ x.2 ∧ g x.1 = g x.2 ∨ g x.1 = zero) :
    Within W a zero x₀ q d h k (overHashes fun g => W.Pr (ev g <$> Select.given g B)) f B := by
  unfold Within
  intro F
  set x := overHashes fun g => W.Pr (ev g <$> Select.given g B)
  have one : x ≤ breaks W zero F := by
    rw [breaks, Env.Pr, Hashing.law_given, ← mean_ind_true, mean_bind, mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => mean_ne_top _ fun _ => ind_le_one _,
      Finset.sum_div, ENNReal.toReal_natCast]
    refine Finset.sum_le_sum fun g _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [mean_ind_true]
    have : Select.given g (F >>= fun x => do
        let u : N ← call (Sum.inl x.1); let v : N ← call (Sum.inl x.2); pure (x.1 ≠ x.2 ∧ u = v ∨ u = zero)) =
        (fun o => let x := pair zero x₀ (v o g); x.1 ≠ x.2 ∧ g x.1 = g x.2 ∨ g x.1 = zero) <$> Select.given g B := by
      simp only [F, pairFinder, LawfulMonad.bind_assoc, given_seq, given_left g (hf _).1, (hf _).2.2, LawfulMonad.pure_bind,
        map_eq_pure_bind]
      rfl
    rw [this]
    exact ((Twin.refl _).mono fun o _ e => e ▸ hv g o).pr_le W
  have two : Counted (Sum.elim Qrom.all a) Sum.isLeft 1 q d (h + k) F := by
    rw [show F = B >>= fun o => if ok o then pair zero x₀ <$> left (f o) else pure (x₀, x₀) from
      Nizk.bind_congr_leaves l fun o y => (if_pos y).symm]
    refine c.bind fun o => ?_
    split
    · rw [isLeft_eq]; exact Law.calls_map.2 (calls_left (Law.calls_mono (hf o).2.1 (hn o ‹_›)))
    · trivial
  exact ⟨one, two, one.trans (by simpa using (collisions _ _ _ _ W a zero F q d _ tab two).1)⟩
open Hashing in
theorem treeHash : TreeHash := by
  intro G U Y Pub Pk D N Z P R V _ _ _ zero bits x₀ W a q d h m tab t T
  refine ⟨fun B c => ?_, fun B c l => ?_⟩
  · simp only [Twice.collider, pr_collider]
    exact pair_bound zero x₀ tab c (Hop.leaves_true B) (fun o => ((points zero bits _ _).bind fun _ => (points zero bits _ _).bind fun _ => .pure _).of
      le_rfl fun _ => (List.map_append ..).symm) (fun _ _ => by omega)
      fun g o e => found zero bits (List.subset_append_left ..) (List.subset_append_right ..) e x₀
  · simp only [Run.collider, pr_collider]
    refine pair_bound zero x₀ tab c l (fun o => ((against zero bits _ _ _ _).bind fun _ => (against zero bits _ _ _ _).bind fun _ => .pure _).of
      le_rfl fun _ => (List.map_append ..).symm) (fun _ y => ?_) fun g o ⟨b, e, y⟩ => ?_
    · have := Nat.mul_le_mul_left (t + 2) y.1; have := Nat.mul_le_mul_left (t + 2) y.2; simp only [t] at *; omega
    · simp only [Merkle.Tree.against, List.flatMap_singleton] at e
      rcases List.mem_append.1 e with e | e
      · exact found zero bits (fun _ u => List.mem_append_left _ (List.mem_append_left _ u))
          (fun _ u => List.mem_append_left _ (List.mem_append_right _ u)) ⟨b, e, y⟩ x₀
      · exact found zero bits (fun _ u => List.mem_append_right _ (List.mem_append_left _ u))
          (fun _ u => List.mem_append_right _ (List.mem_append_right _ u)) ⟨b, e, y⟩ x₀
section
open Anchored Hashing
variable {X Key S F Sh C Sd A P : Type} [Field F] [AddCommGroup Sh] {n : ℕ} (c : Cipher Key F Sh) (H : Anchored.Hash X S F C Sd)
theorem follow_gives (x : X) (p) : ∀ l y d, Gives (followBy c H x p y d l) l.length
    fun g => valued g ((follow c { H with digest := g } x p y d l).1.map (·.1))
  | [], _, _ => Gives.pure _
  | _ :: l, _, _ => ((Gives.call _).bind fun _ => (follow_gives x p l _ _).bind fun _ => .pure _).of (by simp [add_comm]) fun _ => rfl
theorem rebuilt_gives (x : X) (p) : ∀ a : Answer Key S F C, Gives (rebuiltBy c H x p a) (opened' a)
    fun g => valued g ((a.rebuilt c { H with digest := g } x p).map (·.1))
  | .absent _ => Gives.pure _
  | .present .. => ((Hashing.all _).bind fun _ => (follow_gives c H x p _ _ _).bind fun _ => .pure _).of (by simp [opened'])
      fun _ => by simp only [valued, Answer.rebuilt, List.map_append, List.map_map]; rfl
end
open Anchored Hashing in
theorem historyHash : HistoryHash := by
  intro X Key S F Sh C Sd A P N Q _ _ _ R n c H W a q d h m p tab trees size
  refine ⟨fun T o => ?_, fun I _ enc top x₀ B inj cB l => ?_, fun zero bits x₀ B cB l => ?_⟩
  · simp [trees, rootedClashes, Sum.exists]
  · let L (g) (o : Fork X Key S F Sh C A P n) := seen c { H with digest := g } o ++
      (List.finRange (n + 1)).flatMap fun j => (o.g j).entries.map ((o.g j).pk, ·)
    have key (o) : Gives (entriesBy c H o) (size o) fun g => valued g (L g o) :=
      ((rebuilt_gives c H _ _ _).bind fun _ => (rebuilt_gives c H _ _ _).bind fun _ => (Hashing.all _).bind fun _ => .pure _).of
        (by simp [size, add_assoc, List.length_flatMap, Fin.sum_univ_def]) fun g => by simp only [L, valued, seen, List.map_append]
    refine pair_bound 0 x₀ tab cB l (v := fun o g => valued g ((L (g ∘ enc) o).map enc))
      (fun o => (((key o).via enc).map _).of le_rfl fun g => ?_) (fun o y => y) fun g o ⟨x, e, y, s, s'⟩ => ?_
    · simp only [valued, List.map_map]; rfl
    · obtain ⟨u, v⟩ := List.pair_mem_product.1 e
      exact paired 0 (List.mem_map_of_mem (List.mem_append_left _ u)) (List.mem_map_of_mem v) (.inl ⟨fun k => y.1 (inj s s' k), y.2⟩) x₀
  · intro t
    let pts (g) (pk : Anchored.Pk S F) (l pk') (πs : List (Path F F N)) := πs.flatMap fun π =>
      (tree zero bits g).points pk' π ++ (tree zero bits g).points pk ((tree zero bits g).path π.y bits l)
    have short (o : Rooted X Key S F Sh C A P N n) (j e) : ((o.g j).leaves H e).length ≤ size o.toFork := by
      rw [Gen.leaves, List.length_map]
      exact (List.length_filter_le ..).trans ((Finset.single_le_sum (f := fun j => (o.g j).entries.length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)).trans (Nat.le_add_left ..))
    refine pair_bound zero x₀ tab cB l (fun o => ((Gives.mapM (against zero bits _ _ _) _).bind fun _ =>
      (Gives.mapM (against zero bits _ _ _) _).bind fun _ => .pure _).of le_rfl fun g => (?_ : _ = valued g
        (pts g (o.g o.j).pk ((o.g o.j).leaves H o.e) o.pk o.paths ++ pts g (o.g o.j').pk ((o.g o.j').leaves H o.e') o.pk' o.paths')))
      (fun o y => ?_) fun g o ⟨b, e, y⟩ => ?_
    · simp only [valued, pts, List.map_append, List.flatMap_def, List.map_flatten, List.map_map, Function.comp_def]
    · have u := Nat.mul_le_mul y.2.1 (Nat.add_le_add_left (Nat.mul_le_mul_left (t + 2) ((short o o.j o.e).trans y.1)) (2 * (t + 3)))
      have v := Nat.mul_le_mul y.2.2 (Nat.add_le_add_left (Nat.mul_le_mul_left (t + 2) ((short o o.j' o.e').trans y.1)) (2 * (t + 3)))
      simp only [t] at *; omega
    · simp only [rootedClashes, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right,
        Merkle.Tree.against, List.mem_flatMap] at e
      rcases e with ⟨π, i, e⟩ | ⟨π, i, e⟩
      · exact found zero bits (fun _ u => List.mem_append_left _ (List.mem_flatMap.2 ⟨π, i, List.mem_append_left _ u⟩))
          (fun _ u => List.mem_append_left _ (List.mem_flatMap.2 ⟨π, i, List.mem_append_right _ u⟩)) ⟨b, e, y⟩ x₀
      · exact found zero bits (fun _ u => List.mem_append_right _ (List.mem_flatMap.2 ⟨π, i, List.mem_append_left _ u⟩))
          (fun _ u => List.mem_append_right _ (List.mem_flatMap.2 ⟨π, i, List.mem_append_right _ u⟩)) ⟨b, e, y⟩ x₀
theorem treeFigure : TreeFigure := ⟨by norm_num, fun W _ h => by
  calc _ ≤ ((2 ^ 120) ^ 2 + 2 ^ 120 : ℝ) / 2 ^ 256 := by gcongr
    _ ≤ _ := by norm_num⟩
end Vrf.Transparency.Post
