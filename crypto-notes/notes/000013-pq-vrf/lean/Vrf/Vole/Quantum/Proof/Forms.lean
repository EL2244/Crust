import Vrf.Vole.Quantum.Proof.Both
import Vrf.Vole.Count.Main
import Vrf.Vole.Sound.Proof.CallsNodes
import Vrf.Vole.Sound.Numbers
/-! # The counts for one tree and for correlated trees -/
noncomputable section
namespace Vrf.Vole
open Classical Common Qrom Select Vole.Count Function Fintype Gadget
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {z : Sizes} {N NO Tops : Type} [Fintype NO] [Nonempty NO] [Fintype Tops] [Nonempty Tops]
  {T : Trees S (Pt.Ans (R := R) (X := z.space S N NO Tops)) z.Salt} {e : Tops ≃ T.Tops} {sa : Salting R.St z.Sent z.Salt}
  {co : Coins z.Key z.Sent} {C : (z.space S N NO Tops).Chain R}

def isLabel {X : Space (S := S)} : Pt R X → Bool := (· matches .label ..)
theorem finite_label : {u : Pt R (z.space S N NO Tops) | isLabel u}.Finite :=
  (Set.finite_range fun x : z.Salt × Option (S.Leaves S.Com) × S.E × Bits S.Label => Pt.label (X := z.space S N NO Tops) x.1 x.2.1 x.2.2.1 x.2.2.2).subset
    fun u h => by cases u <;> first | exact ⟨(_, _, _, _), rfl⟩ | cases h
theorem small_running (c) (h : (hashed T e (digests R _) sa co).Small) : (hashed T e (running R _ c) sa co).Small :=
  ⟨h.grow, h.reveal, h.decides, h.regrow, h.nonce, h.salt, h.coins, h.leaf, h.hash, fun _ _ _ _ => .pure _ _, fun _ => brief_at _,
    fun _ _ _ _ => .pure _ _, fun _ _ => brief_at _, fun _ _ _ => .pure _ _, fun _ => brief_at _, fun _ _ _ => .pure _ _,
    fun h i => brief_lastCall (c h) i⟩

/-- One point for each challenge, unless an opened leaf is ambiguous. -/
def leafCounts (h : (hashed T e C sa co).Small) : Counts (hashed T e C sa co) (card S.Chal) (leafErr S) :=
  let O := hashed T e C sa co
  let opened (y : (R.St × Proof O) × Tab R (z.space S N NO Tops)) : Finset (Spot (z.space S N NO Tops)) := Finset.univ.image fun x : Σ i, Idx (S.n i) =>
    (O.saltOf y.2 y.1, x, (val y.2 (T.regrow (O.saltOf y.2 y.1) y.1.2.later.c y.1.2.opening)).getD (fun _ _ => default) x.1 x.2)
  { m u := isLeaf u || isLabel u
    r₀ := 2 * S.width
    win g y := Shared g (opened y)
    PS g σ F := Set.range fun c => (c, tagsOf O g σ F c (chosen O g σ F))
    free u h := by cases u <;> first | rfl | cases h
    planted := Planted.mark (m := isLeaf) ⟨finite_leaf, fun Ω τ tab put o f mo => ⟨_, by
      have := (leaves5b Ω _ S R _ τ tab put o opened S.width f mo fun _ => Finset.card_image_le.trans (card_leaves ..).le).1
      rw [Nat.cast_mul]; exact this⟩⟩ (fun _ h => by simp [h]) ((finite_leaf.union finite_label).subset fun u h => by simpa using h)
    few := by have := le_nv S R; omega
    small := h
    near g g' k := by
      have a : ∀ σ i j s, g' (.leaf σ i j s) = g (.leaf σ i j s) := fun _ _ _ _ => k _ rfl
      have b : ∀ σ t e l, g' (.label σ t e l) = g (.label σ t e l) := fun _ _ _ _ => k _ rfl
      refine ⟨?_, fun y => by simp only [Shared, leafCom, a]⟩
      have c : com O g' = com O g := by funext σ i j s; exact congrArg Prod.fst (a σ i j s)
      have c' : chosen O g' = chosen O g := by funext σ F i j; simp only [chosen, c]
      have a' : ∀ σ i j s, val g' (O.leaf σ i j s) = val g (O.leaf σ i j s) := a
      have b' : ∀ σ t e l, val g' (O.hash σ t e l) = val g (O.hash σ t e l) := fun _ _ _ _ => b ..
      funext σ F
      simp only [tagsOf, c', a', b']
    fit g u x a b c d := by
      rcases onePoint _ _ S R O g _ x.2 _ _ a with ⟨s, hs, i, j, -, s', ne, eq⟩ | k
      · refine .inl ⟨(O.saltOf g x, ⟨i, j⟩, s i j), Finset.mem_image.2 ⟨⟨i, j⟩, Finset.mem_univ _, ?_⟩, s', ne, eq⟩
        have := (seen_bind.1 c).1.val
        dsimp only
        erw [b, this, hs]; rfl
      · refine .inr ⟨⟨_, Prod.ext rfl k.symm⟩, Nat.cast_le.2 ?_⟩
        rw [← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
        exact Set.ncard_image_le }
theorem leafErr_nonneg (S : Shape) : 0 ≤ leafErr S := by unfold leafErr; positivity

theorem cap_of_margin {L C x : ℝ} (h : Margin L C x) : Cap L C x := by
  have e' : (2 : ℝ) ^ (-268 : ℝ) = 2 ^ (-268 : ℤ) := by rw [← Real.rpow_intCast]; norm_num
  unfold Margin at h; rw [e'] at h; exact h
/-- Few points, unless the salt is bad or a twig is ambiguous. -/
def leanCounts (F : LeanForm) (C) (h : (leanOps F.G F.z C F.sa F.co).Small) (x : Fin F.G.τ → ℕ) (hH : card F.Head = 128)
    (hC : 2 ^ 136 ≤ card F.Com) (hτ : F.G.τ ≤ 32) (hn : ∀ i, F.G.n i < 64) (hx : ∀ i, Margin (2 ^ (F.G.n i + 1)) (card F.Com) (x i)) :
    Counts (S := F.S) (leanOps F.G F.z C F.sa F.co) (∏ i, (2 ^ (F.G.n i + 1) + 2 * x i)) (1 / 2 ^ 134) :=
  let O := leanOps F.G F.z C F.sa F.co
  let see (y : (F.R.St × Proof O) × Tab (S := F.S) F.R (leanSpace F.G F.Head F.Tail F.Pad F.Com F.dm F.ln F.z)) : F.z.Salt × F.G.Leaves F.Com := (O.saltOf y.2 y.1, (O.firstOf y.2 y.1).1.1)
  { m := Pt.free
    r₀ := 1
    win g y := Spoilt (fun i => x i) 64 (2 ^ (-6 : ℤ)) g (see y)
    PS := pointSet O
    free _ := id
    planted := Planted.mark ⟨finite_tree, fun Ω τ tab put o f mo => ⟨_, by
      have := (firstLemma Ω _ F.G F.Head F.Tail F.Pad F.Com F.dm F.ln F.z F.R τ tab put o see (fun i => x i) f
        (fun u hu => mo u (by simpa using hu)) hH hC hτ fun i => ⟨hn i, cap_of_margin (hx i)⟩).1
      rwa [Nat.cast_one, one_mul, one_div, ← zpow_ofNat, ← zpow_neg]⟩⟩ (fun u h => by cases u <;> first | rfl | cases h)
      ((finite_tree.union finite_label).subset fun u h => by cases u <;> first | exact .inl rfl | exact .inr rfl | cases h)
    few := by have := le_nv F.S F.R; omega
    small := h
    near g g' k := by
      refine ⟨?_, fun y => ?_⟩
      · suffices this : ∀ σ y, val g' (O.recover σ y) = val g (O.recover σ y) by funext σ f; simp only [pointSet, this]
        refine fun σ y => val_free (lawCalls_of ?_) k
        refine (F.regrow_nodes σ _ _ fun _ _ => rfl).bind (b := 0) fun y => ?_
        cases y with
        | none => trivial
        | some s =>
          have a : ∀ i j s, (O.leaf σ i j s).Calls (fun z => !z.free) 0 := fun _ _ _ => .call_zero rfl 0
          have b : ∀ c e l, (O.hash σ c e l).Calls (fun z => !z.free) 0 := fun _ _ _ => .call_zero rfl 0
          exact (calls_zero_allD fun _ => .ite (.pure _ _) (a ..)).bind (b := 0) fun _ =>
            (calls_zero_all fun _ => b ..).bind (b := 0) fun _ => .pure _ _
      · have a : leafCom (S := F.S) g' = leafCom g := by funext σ i j s; exact congrArg Prod.fst (k (.leaf σ i j s) rfl)
        have b : nodes g' = nodes g := by
          funext σ i n p s; exact dite_congr rfl (fun h => k (.node σ ⟨i, ⟨n, h⟩, p⟩ s) rfl) fun _ => rfl
        simp only [Spoilt, BadSalt, Twinned, a, b]
    fit g u y a b c d := or_iff_not_imp_left.2 fun k => ⟨⟨y.2, rfl, a⟩,
      fewPoints F.G _ _ _ _ _ _ _ _ C _ _ g _ _ _ 64 (2 ^ (-6 : ℤ)) (by erw [← b, ← d]; exact k)⟩ }

theorem Ops.QSound.mono {Z V} {O : Ops R Z V} {E₀ ε} {D : R.Doom ε} {b b'} (h : O.QSound E₀ D b) (l : ∀ q d h, b q d h ≤ b' q d h) :
    O.QSound E₀ D b' := fun G RG E a p q d n t pl => (h G RG E a p q d n t pl).trans (l ..)
theorem wholeQuantumAt_of (H : WholeQuantum) : WholeQuantumAt := fun F b D P hg hb hs hc gr c => ((H F _ D P.inj gr).1 c).mono fun q d h => by
  rw [div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left (max_le (roundErr_two (S := F.S) P.field P.lines P.bits hg ?_) ?_) (work_nonneg ..)
  · have : (card F.G.Chal : ℝ) ≤ 2 ^ 128 := by rw [P.bits]; exact_mod_cast Nat.pow_le_pow_right two_pos hb
    exact le_trans (by gcongr) (show ((2 : ℝ) ^ 128) ^ 3 * 2 ^ (-512 : ℤ) / 6 ≤ _ by
      rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num)
  · rw [leafErr, show card F.S.Seed = _ from hs, show card F.S.Com = _ from hc]; norm_num
end Vrf.Vole
