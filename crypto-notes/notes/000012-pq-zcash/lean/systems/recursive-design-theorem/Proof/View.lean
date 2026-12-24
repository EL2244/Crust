import Proof.FileTests
import Validator.Validator
/-! What acc sees of the files: the test of sizes, the header key, three matrix values, and for a root the hints of its text. Inner acc sees nothing. -/
set_option linter.deprecated false
namespace ReadStatement.NodeTexts
open CompiledCircuits TowerField List RecursiveVerifier.NodeText RecursiveGate RecursiveGate.RootCheck
def hint (Y : Fl) (i : ℕ) := hintsW (fun k _ _ => (k, k)) Y.k (Y.b i)
/-- the hints that read files, as a term asks them -/
def asks (ρ : Env) : Tm → List (ℕ × List K)
  | .nil => []
  | .cons h t => asks ρ h ++ asks ρ t
  | .app o a => (match o with | .ext q => if q ∈ [1, 3, 8, 20] then [] else [(q, a.ev ρ)] | _ => []) ++ asks ρ a
  | .out _ t => asks ρ t
def cnt : Ev → ℕ | .d _ (.out (_ + 1) _) => 0 | .d _ t => (asks (en noC fun _ => 0) t).length | _ => 0
theorem asks_len (ρ ρ') : ∀ t, (asks ρ t).length = (asks ρ' t).length
  | .nil => rfl
  | .cons a b => by simp only [asks, length_append, asks_len ρ ρ' a, asks_len ρ ρ' b]
  | .out _ a => asks_len ρ ρ' a
  | .app o a => by simp only [asks, length_append, asks_len ρ ρ' a]; cases o <;> first | rfl | (dsimp only; split <;> rfl)
variable {Y Z : Fl} {c : CompiledCircuits.Cf} {X : ℕ → List K → List K}
def Like (X X' : ℕ → List K → List K) (A : List (ℕ × List K)) : Prop := (∀ q ∈ [1, 3, 8, 20], X' q = X q) ∧ ∀ a ∈ A, X' a.1 a.2 = X a.1 a.2
theorem Like.cut {X' A B} (k : Like X X' (A ++ B)) : Like X X' A ∧ Like X X' B := (forall_mem_append.1 k.2).imp (⟨k.1, ·⟩) (⟨k.1, ·⟩)
theorem ev_asks {X' σ} : ∀ {t : Tm}, Like X X' (asks (en c σ X) t) → t.ev (en c σ X') = t.ev (en c σ X) ∧ cs' (en c σ X') t = cs' (en c σ X) t
  | .nil, _ => ⟨rfl, rfl⟩
  | .cons a b, k => by simp only [Tm.ev, cs', ev_asks k.cut.1, ev_asks k.cut.2, and_self]
  | .out _ a, k => by simp only [Tm.ev, cs', ev_asks (t := a) k, and_self]
  | .app o a, k => by
    simp only [Tm.ev, cs', ev_asks k.cut.2, and_true]
    cases o; all_goals try rfl
    replace k := k.cut.1; dsimp only at k; split at k; exacts [congrFun (k.1 _ ‹_›) _, k.2 _ (.head _)]
theorem fill_asks : ∀ (l : List Ev) s, ∃ A : List (ℕ × List K), A.length = (l.map cnt).sum ∧ ∀ X', Like X X' A → l.foldl (step c X') s = l.foldl (step c X) s
  | [], _ => ⟨[], rfl, fun _ _ => rfl⟩
  | q :: l, s => by
    obtain ⟨A, n, h⟩ := fill_asks l (step c X s q)
    obtain ⟨B, m, g⟩ : ∃ B : List (ℕ × List K), B.length = cnt q ∧ ∀ X', Like X X' B → step c X' s q = step c X s q := by
      rcases q with _ | ⟨v, _ | _ | _ | ⟨_ | _, t⟩⟩ | _ | _ | _ | _ | _ <;> first | exact ⟨[], rfl, fun _ _ => rfl⟩ | exact ⟨asks (en c (s.σ.getD · 0) X) t, asks_len .., fun Z k => by simp only [step, ev_asks k]⟩ |
        exact ⟨asks (en c (s.σ.getD · 0) X) _, asks_len .., fun Z k => by simp only [step, ev_asks k]⟩
    exact ⟨B ++ A, by simp [n, m], fun Z k => by rw [foldl_cons, g Z k.cut.1]; exact h Z k.cut.2⟩
theorem rg_cg : Z.rg 0 = { Y.rg 0 with k := Z.k, C := (Z.rg 0).C } := by
  have : ∀ i, (spec (DerivationTables.reg (S := shpR) Z.b) i).e = (spec (DerivationTables.reg (S := shpR) Y.b) i).e ∧ (spec (DerivationTables.reg (S := shpR) Z.b) i).ib = (spec (DerivationTables.reg (S := shpR) Y.b) i).ib := fun i => by
    simp only [spec, DerivationTables.reg, List.find?_toArray, find?_map, show ∀ b, (fun s : LedgerRules.BackendDecider.Sp => decide (s.id = i)) ∘ DerivationTables.sp (S := shpR) b = fun j => decide (j = i) from fun _ => rfl]; cases find? _ DerivationTables.ids <;> exact ⟨rfl, rfl⟩
  simp only [Fl.rg, Rg.of, this]; simp only [dimB, DerivationTables.reg, List.foldl_toArray', foldl_map]; rfl
theorem txt_cg (k : Z.ka = Y.ka) (x i) : txt x Z i = txt x Y i := by
  have : ∀ (G : RecursiveGate.Rg) a b V X, GenericNodeText.hl V { G with k := a, C := b } i = GenericNodeText.hl V G i ∧ GenericNodeText.nd V { G with k := a, C := b } X i = GenericNodeText.nd V G X i := fun _ _ _ _ _ => ⟨rfl, rfl⟩
  unfold txt; dsimp only; rw [rg_cg (Y := Y), (this _ _ _ _ (fx x Z)).1, (this ..).2, fx, fxR, k]; rfl
theorem np_cg (i) : (Z.rg 0).np i = (Y.rg 0).np i := congrArg (·.np i) (rg_cg (Y := Y))
theorem like {i A} (a : ∀ a ∈ A, hint Z i a.1 a.2 = hint Y i a.1 a.2) : Like (hint Y i) (hint Z i) A := ⟨by simp [funext_iff, hint, hintsW, RootCheck.hints], a⟩
attribute [local irreducible] res text txt Fl.rg step hintsW
theorem view (x Y f κ y) : let i := num y 1; ∃ (b : ℕ → U) (A : List (ℕ × List K)), A.length = (if num y 0 = 0 then ((text x y).2.ev.toList.map cnt).sum else 0) ∧
    ∀ Z : Fl, Z.ka = Y.ka → okA Z = okA Y → (∀ t < 3, res Z i b t = res Y i b t) → (∀ a ∈ A, hint Z i a.1 a.2 = hint Y i a.1 a.2) → accN x Z f κ y = accN x Y f κ y := by
  have p : ∀ t e, ∃ b, ∀ Z, (∀ t < 3, res Z (num y 1) b t = res Y (num y 1) b t) → proof Z f κ y t e = proof Y f κ y t e := fun t e =>
    ⟨us ((blk (num y 8) t.1.1).map e).toArray, fun Z r => by simp only [proof, r 1 (by omega), r 2 (by omega)]⟩
  unfold accN acc; by_cases h : num y 0 = 2
  · refine ⟨fun j => ⟨(FrameRows.v j).v (en (cf f) (vals y.toArray (16 + 1536 * (txt x Y (num y 1)).1.2.length)))⟩, [], by simp [h], fun Z k o r _ => ?_⟩
    simp only [o, h, txt_cg k, fold, if_true, r 0 (by omega)]
  by_cases g : num y 0 = 0; swap
  · exact (p _ _).imp fun b e => ⟨[], by simp [g], fun Z k o r _ => by simp only [o, h, g, if_false]; rw [e Z r]⟩
  obtain ⟨A, n, q⟩ := fill_asks (X := hint Y (num y 1)) (c := cf f) (text x y).2.ev.toList _
  refine (p (text x y) (·.v (root Y f κ y (text x y)))).imp fun b e => ⟨A, by simp [g, n], fun Z k o r a => ?_⟩
  have : root Z f κ y (text x y) = root Y f κ y (text x y) := by
    unfold root fill; simp only [← Array.foldl_toList, np_cg (Y := Y) (Z := Z)]; exact congrArg (fun s : Fi => en _ (s.σ.getD · 0)) (q _ (like a))
  simp only [o, g, this, if_true, e Z r, OfNat.zero_ne_ofNat, if_false]
theorem blind (pk f κ κ' fl fl' y) (h : ¬ y.headD 0 < 3) : (mkR pk).acc f κ fl y = (mkR pk).acc f κ' fl' y := (if_neg h).trans (if_neg h).symm
#print axioms view
end ReadStatement.NodeTexts
