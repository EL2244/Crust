import BlockCiphers.SumsOfProducts.NormalForm.AdditiveBits
import BlockCiphers.SumsOfProducts.NormalForm.DeepForeheadLemma
import BlockCiphers.SumsOfProducts.NormalForm.WindowsFromSeveralFamilies

/-! The gates of one layer are distributed among the players. If the players share each list, then after few
questions every efficiently computable function of pieces on these lists is a sum of gates seen by tuples of players
(`exists_gates`). When teams share the lists, the gates become additive (`exists_gates_teams`). -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

open Finset

/-- Suppose `t` players share the list of row `τ` at coordinate `i`. Then, after few questions, each computed
function of pieces on the lists of a gate number is a sum of computed gates seen by tuples of players. -/
theorem exists_gates (j H A Δ D : ℕ) : ∃ D' A' t₀ : ℕ, ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (At Row Ans Tb : α → Type)
    [∀ a, Coded (At a)] [∀ a, Fintype (At a)] [∀ a, Coded (Row a)] [∀ a, Fintype (Row a)] [∀ a, Coded (Ans a)]
    [∀ a, Finite (Ans a)] [∀ a, Coded (Tb a)] [∀ a, Fintype (Tb a)] (t m : α → ℕ)
    (Lst : ∀ a, Fin H × Row a → Submodule F2 ((At a → F2) → F2))
    (hold : ∀ a, Fin H × Row a → Fin (t a) → Submodule F2 ((At a → F2) → F2)) (ans : ∀ a, Ans a → (At a → F2) → F2),
    UWindow (ext e fun a => Fin H × Row a) Δ (fun x => hold x.1 x.2) (fun x => Lst x.1 x.2) →
    Listed e Row → Listed e Ans → Listed e Tb → PTime e t → PTime e m → (Budget e fun a => m a * t a) →
    (∀ a, t₀ ≤ t a ∧ Fintype.card (Row a) ≤ t a ^ A ∧ 1 ≤ m a ∧ m a ≤ t a ^ A ∧ Fintype.card (Tb a) ≤ m a ∧
      Fintype.card (At a) ≤ 2 ^ m a) →
    ∀ p : ∀ a, Tb a → (Fin H → Row a) → Fin H → (At a → F2) → F2,
    (∀ i, UXC D j (ext e fun a => Tb a × (Fin H → Row a)) (fun x => m x.1) (fun x => t x.1 ^ A) (fun x => ans x.1)
      (fun x => Lst x.1 (i, x.2.2 i)) fun x => p x.1 x.2.1 x.2.2 i) →
    ∀ f : ∀ a, (Fin H → Row a) → (At a → F2) → F2,
    UDet (ext e fun a => Fin H → Row a) (fun x => Sum.elim (ans x.1) fun y : Fin H × Tb x.1 => p x.1 y.2 x.2 y.1)
      (fun x => f x.1 x.2) →
    ∃ (New : α → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → (At a → F2) → F2),
      UAsks D' j e (fun a => m a * t a) (fun a => t a ^ A') (fun a => H * Fintype.card (Row a) * (m a * t a))
        Lst ans q ∧
      ∃ g : ∀ a, (Fin H → Row a) → (Fin H → Fin (t a)) → (At a → F2) → F2,
        UGate D' j (ext (ext e fun a => Fin H → Row a) fun x => Fin H → Fin (t x.1)) (fun x => H * (m x.1.1 * t x.1.1))
          (fun x => t x.1.1 ^ A') (fun x => Sum.elim (ans x.1.1) (q x.1.1))
          (fun x => ⨆ i, hold x.1.1 (i, x.1.2 i) (x.2 i)) (fun x => g x.1.1 x.1.2 x.2) ∧
        ∀ a τ, f a τ = ∑ v, g a τ v := by
  classical
  obtain ⟨A', D', t₀, hdeep⟩ := uDeepForehead.{u} j (A * (H + 1)) Δ D
  refine ⟨D', A', max t₀ 1, fun α e At Row Ans Tb _ _ _ _ _ _ _ _ t m Lst hold ans hwin hRow hAns hTb ht hm hbud
    hnum p hp f hf => ?_⟩
  have ht₁ (a) : 1 ≤ t a := le_of_max_le_right (hnum a).1
  have hA (a) : t a ^ A ≤ t a ^ (A * (H + 1)) := Nat.pow_le_pow_right (ht₁ a) (Nat.le_mul_of_pos_right A H.succ_pos)
  have hcard (a) : Fintype.card (Fin H → Row a) ≤ t a ^ (A * (H + 1)) :=
    calc _ = Fintype.card (Row a) ^ H := by simp
      _ ≤ (t a ^ A) ^ H := Nat.pow_le_pow_left (hnum a).2.1 H
      _ ≤ (t a ^ A) ^ (H + 1) := Nat.pow_le_pow_right (Nat.pow_pos (ht₁ a)) H.le_succ
      _ = _ := (pow_mul _ _ _).symm
  have hτ : Listed e fun a => Fin H → Row a := hRow.piConst _
  -- apply the deep forehead lemma once per coordinate and row
  let C (a : α) := Fin H × Row a
  let W (x : Σ a, C a) := {τ : Fin H → Row x.1 // τ x.2.1 = x.2.2}
  have hC : Listed e C := (Listed.const _).prod hRow
  have hW : Listed (ext e C) W := .subtype (hτ.pull _ ptree_ext) (by ptime)
  have hΓ : UXC D j (ext (ext e C) fun x => W x × Tb x.1) (fun x => m x.1.1) (fun x => t x.1.1 ^ A)
      (fun x => ans x.1.1) (fun x => Lst x.1.1 (x.1.2.1, x.2.1.1 x.1.2.1)) fun x => p x.1.1 x.2.2 x.2.1.1 x.1.2.1 :=
    UXC.constCases (i := fun x : Σ x : Σ a, C a, W x × Tb x.1 => x.1.2.1)
      (U := fun i x => Lst x.1.1 (i, x.2.1.1 i)) (f := fun i x => p x.1.1 x.2.2 x.2.1.1 i)
      (fun i => (hp i).pull (fun x : Σ x : Σ a, C a, W x × Tb x.1 => ⟨x.1.1, x.2.2, x.2.1.1⟩)
        (PTree.self.fst.fst.node (show PTime _ _ by ptime))) (by ptime)
  obtain ⟨New, _, _, q, hask, Y, hY, hsplit⟩ := hdeep (ext e C) (fun x => At x.1) (fun x => Fin (t x.1)) W
    (fun x => Ans x.1) (fun x => t x.1) (fun x => m x.1) (fun x => hold x.1 x.2) (fun x => Lst x.1 x.2)
    (fun x => ans x.1) hwin hW (by ptime) (by ptime) (by ptime) (hbud.pull _ ptree_ext)
    (fun x => let ⟨h₀, _, h₁, h₂, _, h₃⟩ := hnum x.1
      ⟨le_of_max_le_left h₀, by simp, h₁, h₂.trans (hA _), (Fintype.card_subtype_le _).trans (hcard _), h₃⟩)
    (fun x => Tb x.1) (fun x τ k => p x.1 k τ.1 x.2.1) (hTb.pull _ ptree_ext) (fun x => (hnum x.1).2.2.2.2.1)
    (hΓ.mono le_rfl (fun _ => le_rfl) (fun _ => hA _) fun x => by rw [x.2.1.2])
  have hall := UAsks.sigma (m := fun a => m a * t a) (s := fun a => t a ^ A') (n := fun a => m a * t a) (Win := Lst)
    hAns hC (hask.mono_windows (ρ := fun x _ => x.2) (by ptime) fun _ _ => le_rfl)
  have hknow := UKnows.sigma (w := ans) (q := q) hAns hask.listed
  refine ⟨_, inferInstance, inferInstance, _, by simpa [C] using hall, ?_⟩
  -- take the product of the splittings
  let at' (x : Σ _ : Σ a, Fin H → Row a, Fin H) : Σ a, C a := ⟨x.1.1, x.2, x.1.2 x.2⟩
  have hat : PTree (ext (ext e fun a => Fin H → Row a) fun _ => Fin H) fun x => ext e C (at' x) :=
    PTree.self.fst.fst.node (PTime.var.pair (by ptime))
  have hs := (hsplit.pull (fun x => ⟨at' x, x.1.2, rfl⟩) (hat.node PTree.self.fst.snd)).of_knows
    (Y' := fun x => Y (at' x) ⟨x.1.2, rfl⟩) (hknow.pull _ hat)
    (.inr (.fin ((hm.mulNat ht).pull _ PTree.self.fst.fst.fst)))
  have hans := (hAns.sum hall.listed).pull _ (ptree_ext (ι := fun a => Fin H → Row a))
  have hword := ((Listed.const (Fin H)).prod hTb).pull _ (ptree_ext (ι := fun a => Fin H → Row a))
  have hlen := (Listed.fin (hm.mulNat ht)).pull _ (ptree_ext (ι := fun a => Fin H → Row a))
  have hbd : PBound e fun a => 2 ^ Fintype.card (Fin H × Tb a) := hbud.pbound H fun a => by
    rw [Fintype.card_prod, Fintype.card_fin]
    refine Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left H ((hnum a).2.2.2.2.1.trans ?_))
    exact ((Nat.le_mul_of_pos_right _ (ht₁ a)).trans (Nat.le_succ _)).trans (Nat.le_self_pow (by norm_num) _)
  obtain ⟨g, hg, hsum⟩ := (USplits.pi (e := ext e fun a => Fin H → Row a) (w := fun x i k => p x.1 k x.2 i)
    (ans := fun x => Sum.elim (ans x.1) fun y : Σ c, New ⟨x.1, c⟩ => q ⟨x.1, y.1⟩ y.2) (K := fun x => Fin (t x.1))
    (Y := fun x i => Y (at' ⟨x, i⟩) ⟨x.2, rfl⟩) hans (hTb.pull _ ptree_ext) hlen hs).exists_parts hword
    (hbd.pull _ ptree_ext)
    (hf.of_knows ((UKnows.inl (hAns.pull _ ptree_ext)).sumMap hword))
  refine ⟨fun a τ => g ⟨a, τ⟩, ⟨fun x => Fin H × Fin (m x.1.1 * t x.1.1), inferInstance, inferInstance, _,
    by ptime, by simp, ?_, hg⟩, fun a τ => hsum ⟨a, τ⟩⟩
  let φ (x : Σ x : Σ x : Σ a, Fin H → Row a, Fin H → Fin (t x.1), Fin H × Fin (m x.1.1 * t x.1.1)) :
    Σ _ : Σ a, Fin H → Row a, Fin H := ⟨x.1.1, x.2.1⟩
  have hφ : PTree (ext (ext (ext e fun a => Fin H → Row a) fun x => Fin H → Fin (t x.1))
      fun x => Fin H × Fin (m x.1.1 * t x.1.1)) fun x => ext e C (at' (φ x)) :=
    hat.pull φ (PTree.self.fst.fst.node PTree.self.snd.fst)
  have hv : PTime (ext (ext (ext e fun a => Fin H → Row a) fun x => Fin H → Fin (t x.1))
      fun x => Fin H × Fin (m x.1.1 * t x.1.1)) fun x => (x.1.1.2, x.1.2 x.2.1, x.2.2) := by ptime
  exact ((hY.pull (fun x => ⟨at' (φ x), ⟨x.1.1.2, rfl⟩, x.1.2 x.2.1, x.2.2⟩) (hφ.node hv)).of_knows
    (hknow.pull _ hφ)).mono le_rfl (fun x => Nat.le_mul_of_pos_left _ x.2.1.pos) (fun _ => le_rfl)
    fun x => le_iSup (fun i => hold x.1.1.1 (i, x.1.1.2 i) (x.1.2 i)) x.2.1

/-- The splitting of the gates when the lists lie in families of product shape and are shared among the
teams `I`: the gates become additive over the join of the families of the teams. -/
theorem exists_gates_teams (j H A Δ D W : ℕ) : ∃ D' A' t₀ : ℕ, ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (X Row : α → Type)
    [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, Coded (Row a)] [∀ a, Fintype (Row a)] (l l' z t : α → ℕ)
    (𝓛 : Fin H → FamilyOn X l W) (lab : ∀ i a, Row a → Fin (l a) → (𝓛 i).Sy)
    (I : ∀ a, Fin (t a) → (Fin (l' a) ↪ Fin (l a))),
    (∀ i, (𝓛 i).Computed e ∧ PTime e (lab i)) → (∀ i, ((𝓛 i).team I z).Computed e) →
    (PTime e fun a k q => I a k q) → Listed e Row → PTime e l' →
    (∀ a, t₀ ≤ t a ∧ Fintype.card (Row a) ≤ t a ^ A ∧
      ∀ i, ∀ Z : Finset (Fin (l a)), #Z ≤ (𝓛 i).z a → #{k | z a < #{q | I a k q ∈ Z}} ≤ Δ) →
    ∀ ⦃α' : Type u⦄ (e' : α' → Unif.Tree) (φ : α' → α), (PTree e' fun a => e (φ a)) →
    ∀ (At Ans Tb : α' → Type) [∀ a, Coded (At a)] [∀ a, Fintype (At a)] [∀ a, Coded (Ans a)] [∀ a, Finite (Ans a)]
      [∀ a, Coded (Tb a)] [∀ a, Fintype (Tb a)]
      (L : ∀ a, Submodule F2 (X (φ a) → F2) → Submodule F2 ((At a → F2) → F2))
      (m m' : α' → ℕ) (ans : ∀ a, Ans a → (At a → F2) → F2),
    UForms e' L → Listed e' Ans → Listed e' Tb → PTime e' m → (Budget e' fun a => m a * t (φ a)) →
    (∀ a, 1 ≤ m a ∧ m a ≤ t (φ a) ^ A ∧ Fintype.card (Tb a) ≤ m a ∧ Fintype.card (At a) ≤ 2 ^ m a ∧
      m a * t (φ a) ≤ m' a ∧ H * (m a * t (φ a)) ≤ m' a) →
    ∀ p : ∀ a, Tb a → (Fin H → Row (φ a)) → Fin H → (At a → F2) → F2,
    (∀ i, UXC D j (ext e' fun a => Tb a × (Fin H → Row (φ a))) (fun x => m x.1) (fun x => t (φ x.1) ^ A)
      (fun x => ans x.1) (fun x => L x.1 ((𝓛 i).window (φ x.1) (lab i (φ x.1) (x.2.2 i))))
      fun x => p x.1 x.2.1 x.2.2 i) →
    ∀ f : ∀ a, (Fin H → Row (φ a)) → (At a → F2) → F2,
    UDet (ext e' fun a => Fin H → Row (φ a))
      (fun x => Sum.elim (ans x.1) fun y : Fin H × Tb x.1 => p x.1 y.2 x.2 y.1) (fun x => f x.1 x.2) →
    ∃ (New : α' → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → (At a → F2) → F2),
      UAsks D' j e' m' (fun a => t (φ a) ^ A') (fun a => H * Fintype.card (Row (φ a)) * (m a * t (φ a)))
        (fun a (c : Fin H × Row (φ a)) => L a ((𝓛 c.1).window (φ a) (lab c.1 (φ a) c.2))) ans q ∧
      UAdditive D' (j + 1) (ext e' fun a => Fin H → Row (φ a)) (fun x => m' x.1) (fun x => t (φ x.1) ^ (H + A'))
        (fun x c => L x.1 ((FamilyOn.join (fun i => (𝓛 i).team I z) z).window (φ x.1) c))
        (fun x => Sum.elim (ans x.1) (q x.1)) fun x => f x.1 x.2 := by
  obtain ⟨D', A', t₀, h⟩ := exists_gates.{u} j H A Δ D
  refine ⟨D', A', max t₀ 1, fun α e X Row _ _ _ _ l l' z t 𝓛 lab I h𝓛 hteam hI hRow hl' hnum α' e' φ hφ At Ans Tb
    _ _ _ _ _ _ L m m' ans hL hAns hTb hm hbud hnum' p hp f hf => ?_⟩
  have ht₁ (a) : 1 ≤ t a := le_of_max_le_right (hnum a).1
  have ht := PTime.of_listed_fin hI.listed
  have hlists := (UWindowsOf.lists (P := fun _ _ _ => True) hRow h𝓛 fun _ _ => trivial).span.pull _
    (hφ.ext_map fun a => Fin H × Row a)
  -- the label of a row as a team sees it
  have hlab (i) : PTime (ext e fun a => Row a × Fin (t a)) fun x q => lab i x.1 x.2.1 (I x.1 x.2.2 q) := by
    have := (h𝓛 i).2
    have := hI.unlam.unlam
    ptime
  replace hlab (i) := (hlab i).pull _ (hφ.ext_map fun a => Row a × Fin (t a))
  have hteams : USpan (ext (ext e' fun a => Fin H × Row (φ a)) fun x => Fin (t (φ x.1))) fun x =>
      ((𝓛 x.1.2.1).team I z).window (φ x.1.1) fun q => lab x.1.2.1 (φ x.1.1) x.1.2.2 (I (φ x.1.1) x.2 q) :=
    USpan.constCases (M := fun (x : Σ x : Σ a, Fin H × Row (φ a), Fin (t (φ x.1))) i =>
      ((𝓛 i).team I z).window (φ x.1.1) fun q => lab i (φ x.1.1) x.1.2.2 (I (φ x.1.1) x.2 q)) (by ptime) fun i =>
      (hteam i).window_comp _ (hφ.pull _ PTree.self.fst.fst) ((hlab i).pull
        (fun x : Σ x : Σ a, Fin H × Row (φ a), Fin (t (φ x.1)) => ⟨x.1.1, x.1.2.2, x.2⟩)
        (PTree.self.fst.fst.node (PTree.self.fst.snd.snd.node PTree.self.snd)))
  obtain ⟨New, _, _, q, hask, g, hg, hsum⟩ := h e' At (fun a => Row (φ a)) Ans Tb (fun a => t (φ a)) m
    (fun a c => L a ((𝓛 c.1).window (φ a) (lab c.1 (φ a) c.2)))
    (fun a c k => L a ((𝓛 c.1).window (φ a) (lab c.1 (φ a) c.2) ⊓
      ((𝓛 c.1).team I z).window (φ a) fun q => lab c.1 (φ a) c.2 (I (φ a) k q))) ans
    ⟨hL.atoms.pull _ ptree_ext, .fin (ht.pull _ (hφ.pull _ ptree_ext)),
      (hL.pull _ PTree.self.fst.fst).uSpan (USpan.inf (H := fun _ => ⊤)
        (.of_listed (hL.letters.pull _ PTree.self.fst.fst)) (hlists.pull _ ptree_ext) hteams (fun _ => le_top)
        fun _ => le_top),
      (hL.pull _ ptree_ext).uSpan hlists, fun x _ => (hL.isLift x.1).mono inf_le_left, fun x => hL.lift_le x.1 _,
      fun x => (hL.isLift x.1).shared (((𝓛 x.2.1).get (φ x.1)).window_le_shared_team (I _) ((hnum _).2.2 x.2.1) _)⟩
    (hRow.pull _ hφ) hAns hTb (ht.pull _ hφ) hm hbud (fun a => let ⟨h₁, h₂, h₃, h₄, _⟩ := hnum' a
      ⟨le_of_max_le_left (hnum _).1, (hnum _).2.1, h₁, h₂, h₃, h₄⟩) p hp f hf
  have hs (a) : 1 ≤ t a ^ A' := Nat.pow_pos (ht₁ a)
  refine ⟨New, inferInstance, inferInstance, q, hask.mono le_rfl (fun a => (hnum' a).2.2.2.2.1)
    (fun _ => le_rfl) fun _ => le_rfl, ?_⟩
  -- every gate is a piece on some window of the join
  have hword : PTime (ext (ext e' fun a => Fin H → Row (φ a)) fun x => Fin H → Fin (t (φ x.1)))
      fun x q i => lab i (φ x.1.1) (x.1.2 i) (I (φ x.1.1) (x.2 i) q) :=
    .lam (.fin (hl'.pull _ (hφ.pull _ PTree.self.fst.fst))) (.pi_const fun i => PTime.unlam ((hlab i).pull
      (fun x : Σ x : Σ a, Fin H → Row (φ a), Fin H → Fin (t (φ x.1)) => ⟨x.1.1, x.1.2 i, x.2 i⟩)
      (PTree.self.fst.fst.node (PTime.pair (by ptime) (by ptime)))))
  have hterm : UAdditive D' (j + 1) (ext (ext e' fun a => Fin H → Row (φ a)) fun x => Fin H → Fin (t (φ x.1)))
      (fun x => m' x.1.1) (fun x => t (φ x.1.1) ^ A')
      (fun x c => L x.1.1 ((FamilyOn.join (fun i => (𝓛 i).team I z) z).window (φ x.1.1) c))
      (fun x => Sum.elim (ans x.1.1) (q x.1.1)) fun x => g x.1.1 x.1.2 x.2 := by
    refine .of_piece hword (.of_gate (fun _ => hs _)
      (hg.mono le_rfl (fun x => (hnum' x.1.1).2.2.2.2.2) (fun _ => le_rfl) fun x => iSup_le fun i => ?_))
    exact (hL.isLift _).mono (inf_le_right.trans (Family.window_le_join (fun i => ((𝓛 i).team I z).get (φ x.1.1))
      (fun _ => le_rfl) (fun q i => lab i (φ x.1.1) (x.1.2 i) (I (φ x.1.1) (x.2 i) q)) i))
  have hv : Listed (ext e' fun a => Fin H → Row (φ a)) fun x => Fin H → Fin (t (φ x.1)) :=
    .piConst _ (.fin (ht.pull _ (hφ.pull _ ptree_ext)))
  exact ((UAdditive.sum (T := fun _ => univ) (s := fun x => t (φ x.1) ^ A') (.univ hv)
    (hterm.pull _ ptree_sub)).mono le_rfl (fun _ => le_rfl) fun _ => by simp [pow_add]).congr fun x => hsum x.1 x.2

end Pke.UNormalForm
