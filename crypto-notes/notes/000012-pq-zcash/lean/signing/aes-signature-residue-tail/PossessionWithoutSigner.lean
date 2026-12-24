import VerifierCalls
/-! Tools for possession without a signer (readTab, parsers, fair readers; the theorem is ls_calls). Ideal model. -/
open Finset Polynomial
namespace AesProofSig
open AesBytes
variable {Pt Ad Dg Out Y : Type} [Fintype Out] [DecidableEq Pt] [DecidableEq Ad] [DecidableEq Dg] [Fintype Y]
lemma Alg.val_mono {W W' : List (Pt × Out) → Prop} (h : ∀ l, W l → W' l) : ∀ {Q} (A : Alg Pt Out Q) l, A.val W l ≤ A.val W' l
  | _, .stop, l => by
    unfold Alg.val
    by_cases a : W l
    · rw [if_pos a, if_pos (h l a)]
    · rw [if_neg a]; split_ifs <;> norm_num
  | _, .ask x k, l => by
    unfold Alg.val; split
    · exact (k _).val_mono h l
    · exact div_le_div_of_nonneg_right (sum_le_sum fun o _ => (k o).val_mono h _) (by positivity)
/-- The table below the first coin point: follow the addresses tp p and read the column of the last point. -/
def readTab {P C : Type} (tp : P → Ad × List Ad) (lc : Pt → Option C) (ch : Ad → RT Pt Ad Out) (p : P) : Option C :=
  match Fmt.follow ch (tp p).1 (tp p).2 with
  | .miss => none
  | .node x _ _ => lc x
lemma uses_fair {Msg : Type} (ps : (M : Type) → ℕ → Msg → Option M) (rs : (C : Type) → ℕ → Option ((Out → C) ⊕ C)) {k}
    (hr : ∀ (C : Type) [Fintype C] i, Fintype.card C ∣ k → ∃ r, rs C i = some r ∧
      r.elim (fun f => ∀ P, pr (fun o => P (f o)) ≤ pr P) fun c0 => ∀ c, c = c0) :
    ∀ (p : Proto) i, Dv k p → ∃ e : Enc Msg Out p, Fair p e ∧ Uses ps rs i p e
  | .done _, _, _ => ⟨(), trivial, trivial⟩
  | @Proto.round M C _ next, i, d => by
    obtain ⟨r, a, b⟩ := hr C i d.1
    choose e h1 h2 using fun m c => uses_fair ps rs hr (next m c) (i + 1) (d.2 m c)
    exact ⟨(ps M i, r, e), ⟨b, h1⟩, rfl, a, h2⟩

/-- Any parsers given round by round extend to a family ps. -/
theorem parsers_ex (Ty : ℕ → Type) (parse : ∀ i, Pt → Option (Ty i)) :
    ∃ ps : (M : Type) → ℕ → Pt → Option M, ∀ i, ps (Ty i) i = parse i := by
  classical
  exact ⟨fun M i x => if h : Ty i = M then h ▸ parse i x else none, fun i => funext fun x => dif_pos rfl⟩

/-- The hypothesis on the readers holds when k divides the number of outputs. -/
theorem readers_ex [Nonempty Out] {k} (h : k ∣ Fintype.card Out) : ∃ rs : (C : Type) → ℕ → Option ((Out → C) ⊕ C),
    ∀ (C : Type) [Fintype C] i, Fintype.card C ∣ k → ∃ r, rs C i = some r ∧
      r.elim (fun f => ∀ P, pr (fun o => P (f o)) ≤ pr P) fun c0 => ∀ c, c = c0 := by
  obtain ⟨rs, _, a⟩ := enc_ex (Out := Out) (Msg := Unit) fun _ _ _ => none
  refine ⟨rs, fun C _ i d => ?_⟩
  obtain ⟨e, f, u⟩ := a (.round Unit C fun _ _ => .done False) i ⟨d.trans h, fun _ _ => trivial⟩
  exact ⟨_, u.2.1, f.1⟩

end AesProofSig
#print axioms AesProofSig.readers_ex
#print axioms AesProofSig.parsers_ex
