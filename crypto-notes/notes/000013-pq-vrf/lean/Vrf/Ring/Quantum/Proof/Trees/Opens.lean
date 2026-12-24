import Vrf.Ring.Quantum.Proof.Trees.Chain
/-! # Extraction for hashed forms with digests and a hashed salt -/
noncomputable section
namespace Vrf.Ring.Opened
open Classical Common Vrf.Qrom Vrf.Select Vrf.Vole Vrf.Vole.Count Function Fintype Vrf.Nizk Vrf.Ring.Owned
open Quantum (Tabled)
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad}
section
variable {X : Space (S := S)} {C : X.Chain R} {d : C.D → X.D} (N : Vole.Named d) {g : Tab R X} {s : R.St} (sent : X.Sent) {σ f q} {π : C.Later}
/-- `Named.found` (Vole/Quantum/Proof/Runs.lean), from a lucky challenge. -/
theorem found {ε} {D : R.Doom ε} {P} (acc : val g (C.accepts s σ f q π) = true) (l : C.Lucky g s σ f q π P D) :
    ∃ k ∈ (N.view g s sent σ f q π).names, (N.view g s sent σ f q π).Wins g P D k := by
  have e1 : g (.one ((N.view g s sent σ f q π).nm 0)) = C.c₁ g s σ f π := by rw [Chain.c₁, N.one]; rfl
  have eA : (N.view g s sent σ f q π).passed g P = C.passed g s σ f q π P := by rw [View.passed, e1]; rfl
  have eχ : g (.chi ((N.view g s sent σ f q π).nm (R.more + 1))) = C.χ g s σ f q π := by
    rw [Chain.χ, N.chi, N.nm_le (h := le_rfl)]; rfl
  rcases l with l | ⟨r, hr, l⟩ | l | l
  · exact ⟨_, Finset.mem_insert_self .., by rw [View.Wins, e1]; exact l⟩
  · refine ⟨askAt r ((N.view g s sent σ f q π).nm (r + 1)), by
      simp only [View.names, Finset.mem_insert, Finset.mem_image, Finset.mem_range]; exact .inr (.inr (.inr ⟨r, hr, rfl⟩)), ?_⟩
    rw [askAt, View.Wins, View.ofNat_val, eA, N.list, show R.more - 1 - (R.more - 1 - r) = r by omega]
    dsimp only at l
    rw [N.ask] at l
    rw [N.nm_le (h := hr.le)]
    exact ⟨by omega, l⟩
  · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), by rw [View.Wins, eA, eχ, N.list]; exact l⟩
  · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)), (N.valid sent acc).1, ?_⟩
    rw [eA, eχ, N.list, (N.valid sent acc).2]; exact l
/-- A lucky last call of the transcript on the table t. -/
def lucky {ε} (D : R.Doom ε) (PS : Tab R X → X.Salt → S.First → Set (Point S)) (n : ℝ) (t : Tab R X) (v : View R X) : Pt R X :=
  if h : ∃ k ∈ v.names, v.Hits D PS n t k then h.choose else .one (v.nm 0)
theorem lucky_hits {ε} {D : R.Doom ε} {PS n} {g t : Tab R X} {v : View R X} (eP : PS t = PS g)
    (eT : ∀ y, y.cell ∈ v.names → t y = g y) (h : ∃ k ∈ v.names, v.Hits D PS n g k) : v.Hits D PS n g (lucky D PS n t v) := by
  obtain ⟨k, hk, w⟩ := h
  have ex : ∃ k ∈ v.names, v.Hits D PS n t k := ⟨k, hk, w.1, eP ▸ w.2.1, eP ▸ View.wins_table hk eT w.2.2⟩
  obtain ⟨hk', w'⟩ := ex.choose_spec
  rw [lucky, dif_pos ex]
  exact ⟨w'.1, eP ▸ w'.2.1, View.wins_table hk' (fun y hy => (eT y hy).symm) (eP ▸ w'.2.2)⟩
end
variable {z : Sizes} {N NO Tops : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops]
  {T : Trees S (Pt.Ans (R := R) (X := z.space S N NO Tops)) z.Salt} {e : Tops ≃ T.Tops} {co : Coins z.Key z.Sent}
local notation "O" => Vole.hashed T e (Vole.digests R (z.space S N NO Tops)) Salting.hashed co
theorem opens_le (small : Ops.Small O) {ε} {D : R.Doom ε} (inj : Injective S.lift) (gr : R.Graded (S.dm + 1)) (bo : R.Boolean)
    {St Wt Ky α G : Type} {U : Outer R St Wt Ky} (r : U.Reads D) {M : ℝ} (hM : 0 < M) (hS : M ≤ card z.Salt) (hD : M ≤ card z.D)
    {RG : G → Type} {E : Env G RG} (t : Tabled E Qrom.all) {B : Prog _ (Two RG Pt.Ans) α} (list : α → List (St × Vole.Proof O)) {q d h n}
    (c : Counted Qrom.all Sum.isRight 1 q d h B) (sh : Leaves (fun x => (list x).length ≤ n) B) {fin : α → Prog _ Pt.Ans Prop} (pf : ∀ x, NoDraw (fin x))
    (a : ∀ g x, val g (fin x) → ∃ y ∈ list x, U.fits y.1 y.2.later.m1 ∧ val g (Ops.verify O (U.st y.1) y.2) = true ∧
      ¬ ∃ w ∈ val (inverted O g) (extractBy O U y.1 y.2), U.rel y.1 w) :
    (Core.beside E (.random Pt.law)).Pr (B >>= fun x => own (fin x)) ≤ Core.work q d (h + n * nv S R + 1) * leafErr S +
      chainBound (Core.work q d (h + n * nv S R + 1)) (roundErr S z (card S.Chal) ε) M (R.more + 4) := by
  let K := leafCounts small
  let Tb := Tab R (z.space S N NO Tops)
  let Y := List (R.St × Vole.Proof O) × Tb
  let g₀ : Tb := fun _ => Classical.arbitrary _
  let each (l : List (R.St × Vole.Proof O)) := forEach l fun y => Ops.verify O y.1 y.2
  let look (x : α) : Prog _ Pt.Ans Y := let l := (list x).map fun y => (U.st y.1, y.2); (fun r => (l, r.2)) <$> traced (each l) g₀
  let mix (g u : Tb) : Tb := fun y => if K.m y then g y else u y
  let see (u : Tb) (x : R.St × Vole.Proof O) : View R (z.space S N NO Tops) :=
    named_digests.view u x.1 x.2.sent (Ops.saltOf u O x) (Ops.firstOf u O x).1 (Ops.firstOf u O x).2 x.2.later
  let cand (g : Tb) (y : Y) := ∃ x ∈ y.1, val y.2 (Ops.verify O x.1 x.2) = true ∧
    ∃ k ∈ (see y.2 x).names, (see y.2 x).Hits D K.PS (card S.Chal) (mix g y.2) k
  let Ch := digChain D K.PS (card S.Chal) True (id : z.Salt → z.Salt) (Salting.hashed (St := R.St) (Sent := z.Sent))
  let _ : ∀ k, Fintype (Ch.Cell k) := fun k => (inferInstance : Fintype (Fib Pt.cell k))
  let opened (y : (R.St × Vole.Proof O) × Tb) : Finset (Spot (z.space S N NO Tops)) := Finset.univ.image fun x : Σ i, Idx (S.n i) =>
    (Ops.saltOf y.2 O y.1, x, (val y.2 (T.regrow (Ops.saltOf y.2 O y.1) y.1.2.later.c y.1.2.opening)).getD (fun _ _ => default) x.1 x.2)
  let all (y : Y) := (y.1.take n).toFinset.biUnion fun x => opened (x, y.2)
  have mx {g g' : Tb} (u) (k : ∀ z, K.m z → g' z = g z) : mix g' u = mix g u := funext fun y => if_ctx_congr .rfl (k y) fun _ => rfl
  have facts (g u : Tb) (x) (acc : val g (Ops.verify O x.1 x.2) = true) (s : Vole.Seen g u (Ops.verify O x.1 x.2)) :
      see u x = see g x ∧ K.PS (mix g u) = K.PS g ∧ ∀ y, Pt.cell y ∈ (see g x).names → mix g u y = g y := by
    obtain ⟨-, b, c⟩ := Ops.accepted g O x acc
    obtain ⟨c1, -, c3, c4⟩ := c u s
    replace c4 := Chain.saw c4
    refine ⟨by simp only [see, c1, c3]; exact named_digests.same _ c4, (K.near g _ fun y hy => if_pos hy).1, fun y hy => ?_⟩
    simp only [mix, named_digests.reads _ c4 b y hy, ite_self]
  have seen (g : Tb) (x) : ∀ y ∈ (val g (look x)).1, Vole.Seen g (val g (look x)).2 (Ops.verify O y.1 y.2) := by
    simp only [look, val_map]; exact seen_each (traced_seen _ _)
  have lv := le_nv S R
  refine (chained_read Ch (m := K.m) (win := fun g y => Shared g (all y)) (cand := cand) (look := look)
    (n := n * (2 * S.width + card S.E + 2 * R.more + 8)) (r₀ := 2 * (n * S.width))
    (fun g y => if h : cand g y
      then (fun i => (see y.2 h.choose).link i, lucky D K.PS (card S.Chal) (mix g y.2) (see y.2 h.choose))
      else (fun _ => .one (Classical.arbitrary _), .one (Classical.arbitrary _)))
    (roundErr_nonneg ..) (leafErr_nonneg S) hM (Fin.cases hS fun _ => hD) t
    (digChain_ok D _ (fun g g' k => (K.near g g' fun y hy => k y (K.free y hy)).1) (fun _ => PMF.map_id _) (.inr (.inl trivial)))
    (digChain_apart D K.PS (card S.Chal) True id _) ?_ K.apart (fun g g' y k => ⟨by simp only [cand, mx y.2 k], ?_, by simp only [cand, mx y.2 k]⟩) c sh
    (fun x => noDraw_map _ (traced_plain (plain_forEach _ fun _ => (small.verify ..).1) _)) pf
    (fun x hx => lawCalls_map _ (traced_calls (lawCalls_mono (calls_each (fun _ => lawCalls_of_all (small.verify ..).2) _)
      (Nat.mul_le_mul_right _ (by simpa using hx))) _)) (fun g x hx k => ?_) fun g x => ?_).trans ?_
  · refine Planted.mark (m := isLeaf) ⟨finite_leaf, fun Ω τ tab put o f mo => ⟨_, by
      have := (leaves5b Ω _ S R _ τ tab put o all (n * S.width) f mo fun y => (Finset.card_biUnion_le_card_mul _ _ S.width fun _ _ =>
        Finset.card_image_le.trans (card_leaves ..).le).trans (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (List.length_take_le ..)))).1
      rw [Nat.cast_mul]; exact this⟩⟩ (fun _ h => by simp [K, leafCounts, h]) K.planted.1
  · have a : ∀ σ i j s, g' (.leaf σ i j s) = g (.leaf σ i j s) := fun _ _ _ _ => k _ rfl
    simp only [Shared, leafCom, a]
  · obtain ⟨y, hy, fits, acc, no⟩ := a g x k
    have mem : (U.st y.1, y.2) ∈ (val g (look x)).1 := by simp only [look, val_map]; exact List.mem_map_of_mem hy
    have s := seen g x _ mem
    obtain ⟨a1, a2, a3⟩ := Ops.accepted g O (U.st y.1, y.2) acc
    obtain ⟨c1, c2, c3, -⟩ := a3 _ s
    obtain ⟨f1, f2, f3⟩ := facts g _ _ acc s
    refine (K.fit g _ _ a1 c1 c2 c3).imp (fun ⟨p, hp, w⟩ => ⟨p, Finset.mem_biUnion.2 ⟨_, List.mem_toFinset.2 ?_, hp⟩, w⟩) fun ⟨i, l⟩ => ?_
    · rwa [List.take_of_length_le (by simpa only [look, val_map, List.length_map] using hx)]
    · obtain ⟨k, hk, w⟩ := found named_digests y.2.sent a2 (by_contra fun n => no (extracts O inj gr bo r fits acc i n))
      exact ⟨_, mem, s.val.trans acc, k, f1 ▸ hk, f1 ▸ ⟨View.names_at _ hk, f2 ▸ l, f2 ▸ View.wins_table hk f3 w⟩⟩
  · intro y k
    rw [dif_pos k]
    dsimp only
    obtain ⟨mem, acc, j, hj, w⟩ := k.choose_spec
    have s := seen g x _ mem
    obtain ⟨f1, f2, f3⟩ := facts g _ _ (s.val.symm.trans acc) s
    generalize k.choose = x' at *
    change see y.2 x' = _ at f1
    rw [f1] at hj w ⊢
    exact digChain_hit D K.PS _ id _ trivial (fun _ => rfl) (fun i hi => digests_out _ _ _ _ _ _ _ hi)
      (lucky_hits f2 f3 ⟨j, hj, w.1, f2 ▸ w.2.1, View.wins_table hj (fun y hy => (f3 y hy).symm) (f2 ▸ w.2.2)⟩)
  · have : n * (2 * S.width + card S.E + 2 * R.more + 8) + 2 * (n * S.width) ≤ n * nv S R := by nlinarith
    exact add_le_add (mul_le_mul_of_nonneg_right (work_le _ _ (by norm_cast; omega)) (leafErr_nonneg S))
      (chainBound_mono (work_nonneg ..) (work_le _ _ (by norm_cast; omega)) hM _)
end Vrf.Ring.Opened
