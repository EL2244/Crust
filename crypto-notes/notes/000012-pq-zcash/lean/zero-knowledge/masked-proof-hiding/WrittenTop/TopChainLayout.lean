import WrittenTop.TopChainTheorems
/-! Every family of block proofs that meets `TopB.OK` has a chain that meets the hypotheses of the main theorems. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding
variable {K Msg Cell S X P0 : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell] [Nonempty Cell] [Finite X]

/-- The draws of one attempt, apart from the salts: the key, and masks for whichever statement is asked. -/
abbrev TopDraw {Nn : Type} (t : X → TowerProofs.TopB K Msg Cell S Nn) := (Fin (33 + 5 - 1) → K) × ∀ x, (t x).Ω
abbrev TopSalts {Nn : Type} (t : X → TowerProofs.TopB K Msg Cell S Nn) := ∀ x, (t x).J → Fin 5 → K

instance {Nn : Type} (t : TowerProofs.TopB K Msg Cell S Nn) : Nonempty t.Ω := ⟨0⟩

/-- An answer holds a part `G` from which `dec` reads the coins, and a 256-bit state.  Message i takes b i calls, and the
messages around the programmed step take one each.  The first call absorbs the statement, the call before the step the four
words, and the step nothing.  The column hash `col` and the words `oth` of the other calls are arbitrary and may read the
oracle's other tags.  The adversary is shown the whole record.  Any verifier whose first call absorbs the statement fits. -/
theorem top_chain_layout {Nn G : Type} [LinearOrder Nn] [Nonempty Nn] [Finite G] [Nonempty G] (t : X → TowerProofs.TopB K Msg Cell S Nn)
    (hK : Nat.card K = 2 ^ 128) (ok : ∀ x, (t x).OK) {n : ℕ} (hn : ∀ x, (t x).N.L0.c.n ≤ n)
    (dec : G → Cell) (y0 : ∀ x, {g // (t x).grd (t x).U.n0 (dec g)})
    (b : X → ℕ → ℕ) (hb : ∀ x i, 0 < b x i) (b1 : ∀ x, b x ((t x).U.n0 - 1) = 1 ∧ b x (t x).U.n0 = 1) :
    let St := Fin 256 → Bool
    let Wd := X ⊕ Option (Fin 4 → K)
    let Rc := Σ x, Rcd ((t x).M × Unit) (G × St) Nn (t x).J (t x).A (Fin 5 → K) St
    ∀ (col : (P0 → G × St) → ∀ x, (t x).J → (t x).A × (Fin 5 → K) → St)
      (oth : (P0 → G × St) → ∀ x, ((t x).J → St) → List ((t x).M × Unit) → Fin 4 → K),
    ∃ (m : ℕ) (c : (P0 → G × St) → X → Chunk (G × St) Cell Nn (Fin m) St Unit)
      (Hs : (P0 → G × St) → ∀ x, Hsh ((t x).M × Unit) (G × St) Nn St Wd (t x).J (t x).A (Fin 5 → K) St Rc)
      (cut : ∀ x, TopDraw t × TopSalts t → _) (fst : _),
      (∀ H0 x, (c H0 x).n = ∑ i ∈ range (t x).n, b x i ∧ (c H0 x).dec = dec ∘ Prod.fst ∧ (∀ j ν, (c H0 x).cap j ν) ∧
        (Hs H0 x).h = col H0 x ∧ (∀ r, (Hs H0 x).out r = ⟨x, r⟩) ∧
        ∀ T d ms o, ms.length ≠ 1 → ms.length ≠ (c H0 x).s → ms.length ≠ (c H0 x).s + 1 → (Hs H0 x).ab T d ms o = .inr (some (oth H0 x d ms))) ∧
      TopC t c Hs n (· = .inr none) ∧
      ∀ H0, Cut (topC t c Hs H0) cut ∧ ∀ {Pf : Type} (Vf : _ → X → Pf → Ver (G × St) Nn Wd), (∀ H0 x π, (Vf H0 x π).words [] = .inl x) →
        Chains (topC t c Hs H0) Hs Vf Prod.snd (fun _ x => x) fst := by
  intro St Wd Rc col oth
  let a := fun x i => ∑ k ∈ range i, b x k
  have ge : ∀ x i, i ≤ a x i := fun x i => by simpa using card_nsmul_le_sum (range i) (b x) 1 fun k _ => hb x k
  obtain ⟨m, hm⟩ : ∃ m, ∀ x, a x (t x).n ≤ m := (Set.finite_range fun x => a x (t x).n).bddAbove.imp fun _ h x => h ⟨x, rfl⟩
  have inj : ∀ i < m, ∀ j < m, Fin.ofNat (m + 1) i = Fin.ofNat _ j → i = j := fun i l j l' e => by
    have : i % _ = j % _ := congrArg Fin.val e
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  let c : X → Chunk (G × St) Cell Nn (Fin (m + 1)) St Unit := fun x =>
    ⟨fun j => ∃ i, j + 1 = a x (i + 1), a x (t x).n, a x (t x).U.n0, Fin.ofNat _, fun _ _ => True, ret (), dec ∘ Prod.fst,
      Prod.snd, ((y0 x).1, fun _ => false)⟩
  have cb := fun x => chain_blocks (c x) (b x) (hb x) fun _ => Iff.rfl
  have st : ∀ x, a x (t x).U.n0 = a x ((t x).U.n0 - 1) + 1 := fun x => by
    have := (ok x).len.1
    have e := sum_range_succ (b x) ((t x).U.n0 - 1)
    rwa [(b1 x).1, Nat.sub_add_cancel (by omega)] at e
  have s1 : ∀ x, a x ((t x).U.n0 + 1) = a x (t x).U.n0 + 1 := fun x => (sum_range_succ _ _).trans (congrArg _ (b1 x).2)
  have g1 : ∀ x, 1 ≤ a x ((t x).U.n0 - 1) := fun x => by have := (ok x).len.1; have := ge x ((t x).U.n0 - 1); omega
  let ab : ∀ H0 x, ((t x).J → St) → List ((t x).M × Unit) → Wd := fun H0 x d ms => if ms.length = 1 then .inl x else
    if ms.length = a x (t x).U.n0 + 1 then .inr none else
    .inr (some (if ms.length = a x (t x).U.n0 then fun i => (ms.head?.elim [] (·.1.1)).getD i 0 else oth H0 x d ms))
  refine ⟨m + 1, fun _ => c, fun H0 x => ⟨col H0 x, fun _ => false, fun _ d ms _ => ab H0 x d ms, fun r => ⟨x, r⟩⟩,
    fun x d => ((t x).pack.toAddMonoidHom.comp (hankel d.1.1), ((), d.1.2 x), d.2 x),
    fun _ x w => w = .inl x,
    fun _ _ => ⟨rfl, rfl, fun _ _ => trivial, rfl, fun _ => rfl,
      fun _ _ _ _ l1 l2 l3 => (if_neg l1).trans ((if_neg l3).trans (congrArg (fun w => Sum.inr (some w)) (if_neg l2)))⟩,
    ⟨hK, by simp [St], hn, ok, fun _ x => ⟨((cb x) _).2.2 0 (hb _ _), ((cb x) _).2.2 0 (hb _ _), ⟨_, (s1 x).symm⟩, (y0 x).2,
        fun i l j l' => inj i (l.trans_le (hm x)) j (l'.trans_le (hm x))⟩,
      fun _ x => ⟨a x ((t x).U.n0 - 1), fun l => .inr (some fun i => l.getD i 0), st x,
        ⟨(t x).U.n0 - 1, by have := (ok x).len.1; rw [Nat.sub_add_cancel (by omega), st]⟩, fun v w e => ?_, ((cb x) _).1,
        fun _ _ μ ms _ l => ?_⟩,
      fun _ x _ _ ms _ => ⟨fun l => ?_, fun l => ?_⟩, fun _ _ s => ?_⟩,
    fun H0 => ⟨fun x w _ => ext_E fun f => ?_, fun _ hV => ⟨fun _ => rfl,
      fun x x' i l j l' => inj i (l.trans_le (hm x)) j (l'.trans_le (hm x')), fun _ _ _ _ _ _ => rfl,
      hV, fun _ _ _ _ _ a b => Sum.inl.inj (a.symm.trans b)⟩⟩⟩
  · funext i; have := congrFun (Option.some.inj (Sum.inr.inj e)) i; fin_cases i <;> exact this
  · have := g1 x; have := st x
    simp only [ab, List.length_cons, l]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl
  · have := g1 x; have := st x
    have l : ms.length = a x (t x).U.n0 + 1 := l
    simp only [ab, l]; rw [if_neg (by omega), if_pos trivial]
  · have := g1 x; have := st x
    have l : ms.length = a x (t x).U.n0 := l
    simp only [ab, l]; rw [if_neg (by omega), if_neg (by omega)]; exact fun e => by cases e
  · have := w_unif s
    rw [w_eq] at this
    simp only [Pr, c, E_unif_prod]
    refine (le_of_eq ((E_congr _ fun _ => this).trans (E_const _ _))).trans (by simp only [St, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]; norm_num)
  · have := Fintype.ofFinite X
    have e1 := fun g => E_pi_coord (fun x => unif (t x).Ω) x g
    have e2 := fun g => E_pi_coord (fun x => unif ((t x).J → Fin 5 → K)) x g
    simp only [pi_unif] at e1 e2
    rw [E_map, E_unif_prod, E_unif_prod]
    simp only [topC, Chunk.iop, Chunk.prover, TowerProofs.TopB.iop, TowerProofs.TopB.prv, TowerProofs.MkG.prv, c, E_bind, E_map, E_ret, pi_unif]
    refine E_congr _ fun θ => ?_
    rw [← e1]
    exact E_congr _ fun ω => e2 fun s => f ((t x).pack.toAddMonoidHom.comp (hankel θ), ((), ω x), s)
end MaskedHiding.HidingStatements
